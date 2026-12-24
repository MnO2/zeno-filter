//! Public error types.

use crate::config::ConfigError;
use core::fmt;

/// Why an operation was refused.
///
/// An operation that returns an error has changed neither
/// [`len`](crate::ZenoFilter::len) nor the answer for any digest still present. An
/// insert that had to grow first may leave completed growth steps behind, and
/// digests removed earlier may stop testing positive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// The configuration was rejected.
    InvalidConfig(ConfigError),
    /// The load threshold is reached and automatic growth is disabled.
    Full,
    /// Growing would exceed the configured quotient limit.
    CapacityLimit,
    /// Growing would need slots wider than 32 bits.
    WidthLimit,
    /// Growing would need more than 64 digest bits.
    HashBitsExhausted,
    /// A counter reached its largest representable value.
    CountOverflow,
    /// The storage layout does not fit the address space.
    LayoutOverflow,
    /// Growing would need more temporary memory than permitted.
    ///
    /// Reserved. The current algorithm needs one data block of temporary memory
    /// at most and never reports this.
    ScratchLimit,
    /// The allocator refused a request.
    Allocation,
    /// Nothing stored matches the digest to remove.
    NoMatch,
    /// Stored data does not decode or contradicts itself. Never expected; see
    /// [`ZenoFilter::validate`](crate::ZenoFilter::validate).
    Corrupted,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidConfig(e) => write!(f, "invalid configuration: {e}"),
            Self::Full => f.write_str("load threshold reached and automatic growth is disabled"),
            Self::CapacityLimit => f.write_str("quotient limit reached"),
            Self::WidthLimit => f.write_str("slot width limit reached"),
            Self::HashBitsExhausted => f.write_str("digest bits exhausted"),
            Self::CountOverflow => f.write_str("counter overflow"),
            Self::LayoutOverflow => f.write_str("storage layout exceeds the address space"),
            Self::ScratchLimit => f.write_str("temporary memory limit exceeded"),
            Self::Allocation => f.write_str("memory allocation failed"),
            Self::NoMatch => f.write_str("no stored entry matches the digest"),
            Self::Corrupted => f.write_str("stored data does not decode"),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::InvalidConfig(e) => Some(e),
            _ => None,
        }
    }
}

impl From<ConfigError> for Error {
    fn from(e: ConfigError) -> Self {
        Self::InvalidConfig(e)
    }
}

/// The class of a broken internal invariant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum InvariantKind {
    /// The recorded geometry disagrees with the growth schedule.
    Geometry,
    /// A directory block has the wrong size or layout.
    Directory,
    /// Occupied and run-end bits do not pair up.
    RunCount,
    /// A run lies outside the allocated slots or left of its canonical slot.
    RunBounds,
    /// A stored block offset disagrees with the runs.
    Offset,
    /// A run is stored at a slot no quotient maps to.
    Gap,
    /// A run does not decode, or decodes to a non-canonical form.
    Encoding,
    /// Void markers of neighbouring runs are inconsistent.
    Marker,
    /// A maintained counter disagrees with the stored contents.
    Count,
}

/// A broken internal invariant found by
/// [`ZenoFilter::validate`](crate::ZenoFilter::validate).
///
/// Never expected in practice. Treat the filter as unusable, query the backing
/// store directly, and rebuild from authoritative data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvariantError {
    kind: InvariantKind,
    index: u64,
}

impl InvariantError {
    pub(crate) const fn new(kind: InvariantKind, index: u64) -> Self {
        Self { kind, index }
    }

    /// What was violated.
    #[must_use]
    pub const fn kind(&self) -> InvariantKind {
        self.kind
    }

    /// Slot, block or quotient index at which it was detected.
    #[must_use]
    pub const fn index(&self) -> u64 {
        self.index
    }
}

impl fmt::Display for InvariantError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "invariant {:?} violated at index {}",
            self.kind, self.index
        )
    }
}

impl std::error::Error for InvariantError {}
