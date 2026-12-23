//! Public configuration and its validation.

use crate::schedule::{MAX_Q, MIN_Q};
use core::fmt;

/// Smallest physical slot width in bits.
pub(crate) const MIN_SLOT_BITS: u8 = 4;
/// Largest physical slot width in bits.
pub(crate) const MAX_SLOT_BITS: u8 = 32;
/// Permitted load thresholds, in thousandths.
const LOAD_RANGE: (u16, u16) = (500, 950);

/// How the slot width evolves as the filter doubles.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum Regime {
    /// Slot width never changes. Memory per entry stays flat and the false
    /// positive rate rises slowly with every doubling.
    #[default]
    Fixed,
    /// Slot width is `w0 + 2 * floor(log2(p + 1))` after `p` doublings. Only
    /// digests inserted after a widening benefit from the extra bits.
    ///
    /// Slots cannot exceed 32 bits, and a doubling that would need more reports
    /// [`Error::WidthLimit`](crate::Error::WidthLimit). A filter that starts with
    /// 31 or 32 bits can therefore not double at all, one with 29 or 30 bits
    /// only twice, and one with 27 or 28 bits six times.
    Widening,
}

/// Construction parameters for a [`ZenoFilter`](crate::ZenoFilter).
///
/// Building a `Config` never fails; [`Config::validate`] and
/// [`ZenoFilter::new`](crate::ZenoFilter::new) report the first value that is
/// out of range.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Config {
    pub(crate) q: u8,
    pub(crate) slot_bits: u8,
    pub(crate) growth_steps: u8,
    pub(crate) regime: Regime,
    pub(crate) load_permille: u16,
    pub(crate) max_q: u8,
    pub(crate) auto_grow: bool,
}

impl Default for Config {
    /// `Config::new(12, 16, 2)`.
    fn default() -> Self {
        Self::new(12, 16, 2)
    }
}

impl Config {
    /// Starts with `2^q` canonical slots of `slot_bits` bits each and doubles
    /// every `growth_steps` expansions.
    ///
    /// Defaults: [`Regime::Fixed`], 900‰ load threshold, automatic growth, and
    /// a quotient limit of 40 bits.
    ///
    /// A freshly inserted digest is remembered to `q + slot_bits - 1` bits.
    #[must_use]
    pub const fn new(q: u8, slot_bits: u8, growth_steps: u8) -> Self {
        Self {
            q,
            slot_bits,
            growth_steps,
            regime: Regime::Fixed,
            load_permille: 900,
            max_q: MAX_Q,
            auto_grow: true,
        }
    }

    /// Selects the slot-width policy.
    #[must_use]
    pub const fn with_regime(mut self, regime: Regime) -> Self {
        self.regime = regime;
        self
    }

    /// Sets the load, in thousandths of the canonical slots, at which an insert
    /// first grows the filter. Valid range: `500..=950`.
    #[must_use]
    pub const fn with_load_permille(mut self, threshold: u16) -> Self {
        self.load_permille = threshold;
        self
    }

    /// Bounds the quotient width. Growth past `limit` bits reports
    /// [`Error::CapacityLimit`](crate::Error::CapacityLimit).
    #[must_use]
    pub const fn with_max_q(mut self, limit: u8) -> Self {
        self.max_q = limit;
        self
    }

    /// Enables or disables growth on insert. When disabled, an insert at the
    /// load threshold reports [`Error::Full`](crate::Error::Full).
    #[must_use]
    pub const fn with_auto_grow(mut self, enabled: bool) -> Self {
        self.auto_grow = enabled;
        self
    }

    /// Checks every parameter of the initial state.
    ///
    /// Limits that only a later expansion can reach are reported by that
    /// expansion instead.
    ///
    /// # Errors
    ///
    /// Returns the first out-of-range parameter.
    pub fn validate(&self) -> Result<(), ConfigError> {
        if self.max_q < MIN_Q || self.max_q > MAX_Q {
            return Err(ConfigError::MaxQ {
                got: self.max_q,
                min: MIN_Q,
                max: MAX_Q,
            });
        }
        if self.q < MIN_Q || self.q > self.max_q {
            return Err(ConfigError::Quotient {
                got: self.q,
                min: MIN_Q,
                max: self.max_q,
            });
        }
        if self.slot_bits < MIN_SLOT_BITS || self.slot_bits > MAX_SLOT_BITS {
            return Err(ConfigError::SlotBits {
                got: self.slot_bits,
                min: MIN_SLOT_BITS,
                max: MAX_SLOT_BITS,
            });
        }
        // Widened before adding, so no input can wrap.
        let hash_bits = u16::from(self.q) + u16::from(self.slot_bits) - 1;
        if hash_bits > 64 {
            return Err(ConfigError::HashBits { needed: hash_bits });
        }
        if !matches!(self.growth_steps, 1 | 2 | 3 | 4 | 8) {
            return Err(ConfigError::GrowthSteps {
                got: self.growth_steps,
            });
        }
        if self.load_permille < LOAD_RANGE.0 || self.load_permille > LOAD_RANGE.1 {
            return Err(ConfigError::LoadPermille {
                got: self.load_permille,
                min: LOAD_RANGE.0,
                max: LOAD_RANGE.1,
            });
        }
        Ok(())
    }
}

/// A configuration parameter outside its supported range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ConfigError {
    /// The initial quotient width is unsupported or exceeds `max_q`.
    Quotient {
        /// Supplied value.
        got: u8,
        /// Smallest accepted value.
        min: u8,
        /// Largest accepted value.
        max: u8,
    },
    /// The physical slot width is unsupported.
    SlotBits {
        /// Supplied value.
        got: u8,
        /// Smallest accepted value.
        min: u8,
        /// Largest accepted value.
        max: u8,
    },
    /// The number of growth steps per doubling is not 1, 2, 3, 4 or 8.
    GrowthSteps {
        /// Supplied value.
        got: u8,
    },
    /// The load threshold is unsupported.
    LoadPermille {
        /// Supplied value.
        got: u16,
        /// Smallest accepted value.
        min: u16,
        /// Largest accepted value.
        max: u16,
    },
    /// The quotient limit is unsupported.
    MaxQ {
        /// Supplied value.
        got: u8,
        /// Smallest accepted value.
        min: u8,
        /// Largest accepted value.
        max: u8,
    },
    /// The initial state would need more than 64 digest bits.
    HashBits {
        /// Required digest bits, `q + slot_bits - 1`.
        needed: u16,
    },
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Quotient { got, min, max } => {
                write!(f, "q is {got}, expected {min}..={max}")
            }
            Self::SlotBits { got, min, max } => {
                write!(f, "slot_bits is {got}, expected {min}..={max}")
            }
            Self::GrowthSteps { got } => {
                write!(f, "growth_steps is {got}, expected 1, 2, 3, 4 or 8")
            }
            Self::LoadPermille { got, min, max } => {
                write!(
                    f,
                    "load threshold is {got} permille, expected {min}..={max}"
                )
            }
            Self::MaxQ { got, min, max } => {
                write!(f, "max_q is {got}, expected {min}..={max}")
            }
            Self::HashBits { needed } => {
                write!(f, "q + slot_bits - 1 is {needed}, a digest has 64 bits")
            }
        }
    }
}

impl std::error::Error for ConfigError {}
