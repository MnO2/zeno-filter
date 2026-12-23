//! Reading one run: ordered counted entries, then an optional marker section.

use crate::codec::{covers, decode_entry, mid_code, Marks};
use crate::storage::Reader;
use crate::table::Table;

/// A decoded entry and where it is stored.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Entry {
    pub code: u64,
    pub count: u64,
    pub at: usize,
    pub len: usize,
}

/// Cursor over the entries of one run.
///
/// A slot sequence that does not decode ends the iteration with
/// [`Entries::broken`] set; it cannot arise from this crate's own writes.
pub(crate) struct Entries<'a> {
    slots: Reader<'a>,
    w: u32,
    /// Next slot to read.
    pub at: usize,
    pub end: usize,
    pub broken: bool,
}

impl<'a> Entries<'a> {
    #[inline]
    pub fn new(table: &'a Table, start: usize, end: usize) -> Self {
        Self {
            slots: Reader::new(&table.dir, table.w()),
            w: table.w(),
            at: start,
            end,
            broken: false,
        }
    }

    /// Decodes the marker section the cursor stopped at, if there is one.
    pub fn marks(&mut self) -> Marks {
        if self.at > self.end || self.broken {
            return Marks::default();
        }
        let got = Marks::decode(|p| self.slots.get(p), self.at, self.end, self.w);
        self.broken = got.is_none();
        got.unwrap_or_default()
    }
}

impl Iterator for Entries<'_> {
    type Item = Entry;

    #[inline]
    fn next(&mut self) -> Option<Entry> {
        if self.at > self.end || self.broken {
            return None;
        }
        let code = self.slots.get(self.at);
        if code >= mid_code(self.w) {
            return None;
        }
        let slots = &mut self.slots;
        let Some((count, len)) = decode_entry(|p| slots.get(p), self.at, self.end, self.w) else {
            self.broken = true;
            return None;
        };
        let at = self.at;
        self.at += len;
        Some(Entry {
            code,
            count,
            at,
            len,
        })
    }
}

/// Outcome of looking for a digest's longest stored prefix in one run.
pub(crate) enum Hit {
    /// The entry with the most matching bits.
    Entry(Entry),
    /// No entry matches; the marker section starts here (possibly empty).
    Marks(usize, Marks),
    /// The run does not decode.
    Broken,
}

/// Codes ascend as remembered bits decrease, so the first match is the longest.
///
/// Reads the whole run even so. Taking slots out of one that does not decode can
/// join its neighbours into something that does, and digests would be lost.
pub(crate) fn longest_match(table: &Table, start: usize, end: usize, fresh: u64) -> Hit {
    let mut it = Entries::new(table, start, end);
    let w = table.w();
    let found = it.find(|e| covers(e.code, fresh, w));
    it.by_ref().for_each(drop);
    let marks = it.marks();
    match found {
        _ if it.broken => Hit::Broken,
        Some(e) => Hit::Entry(e),
        None => Hit::Marks(it.at, marks),
    }
}
