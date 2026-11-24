//! Open points: where K's text fixes no answer, and the catalogue entry that says so.
//!
//! An evaluation that reaches an open point does not pick one of its readings. It stops there
//! with the entry's id, so that the answer it gives (none, at that configuration) is true in
//! every reading.

/// A point K's text leaves open, named by the catalogue entry that rules it open.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct OpenPoint {
    /// The entry's full id, as `kk:<id>` (`SCHEMA.md`:17).
    pub id: &'static str,
}

impl OpenPoint {
    /// kk:t207-hook-result-sort: what a collection hook gives at a sort other than its library
    /// sort. At a cell `Set` collection's sort ((5)) and at any other `SET.Set` sort that is not
    /// the library's ((7)), the concatenation of two sets with an element in common is no value
    /// under one reading and a value under another.
    pub const T207: Self = Self {
        id: "kk:t207-hook-result-sort",
    };

    /// kk:t410-two-priority-attributes: the number of a rewrite axiom whose priority attributes
    /// state two or more numbers, where the order of the rewrite axioms at the run's sort differs
    /// between them (`rule_order`).
    pub const T410: Self = Self {
        id: "kk:t410-two-priority-attributes",
    };

    /// kk:t424-rewrite-owise-beside-another-priority: the number of a rewrite axiom marked
    /// `owise{}()` beside a priority of another number, where the order of the rewrite axioms at
    /// the run's sort differs between the two (`rule_order`).
    pub const T424: Self = Self {
        id: "kk:t424-rewrite-owise-beside-another-priority",
    };
}

impl std::fmt::Display for OpenPoint {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(self.id)
    }
}
