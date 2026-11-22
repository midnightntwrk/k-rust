//! The cells a run compares its states up to where it looks for a return (Foldiboy round 4,
//! R4-2): for every candidate cell of k-rust's unread-cell analysis (k-rust-backend
//! `rewrite::unread_cells`), whether the runs of a declaration leave its content out of the
//! comparison (it is *blanked*), and otherwise why they keep it ([`crate::observation`],
//! "Cycles").
//!
//! A cell is kept where some rule or equation of the definition reads it, which k-rust names
//! ([`CellReader`]), or where the run itself reads it: its probe reads every point class's content
//! cells, every log's cell and the cells of the front end's observer functions
//! ([`Resolved::cells`](crate::observation)), and a run with a stop condition also reads the
//! condition's cells ([`StopWhen::cells`](crate::StopWhen::cells)), the condition being asked at
//! the stop's rules. k-rust decides what is blanked from those reads
//! ([`BackendDefinition::blanked_cell_paths`], the rule every run's cycle watch applies), so the
//! report and the runs cannot disagree; the report adds only which read keeps a cell, by k-rust's
//! rule: a read whose path is a prefix of the cell's (it reads an ancestor) or of which the cell's
//! path is a prefix (it reads a part of the cell).
//!
//! The report is the baseline's: a mutant's run compares its states up to the mutant's own unread
//! cells, which its edit may change.

use k_rust::k_rust_backend::definition::BackendDefinition;
use k_rust::k_rust_backend::rewrite::CellReader;
use k_rust::kore::ast::Definition as KoreDefinition;

use crate::cells::CellLayout;
use crate::observation::{Observe, Reader};
use crate::runner::Stop;

/// The cells a declaration's runs compare their states up to where they look for a return
/// ([module documentation](self)).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CycleCells {
    /// The states a run keeps to recognize a return ([`Observe::cycle_states`]); 0 where it keeps
    /// none, so that no return is recognized and nothing is compared.
    pub cycle_states: usize,
    /// Every candidate cell, in k-rust's path order.
    pub cells: Vec<CycleCell>,
}

/// A candidate cell of k-rust's unread-cell analysis and what the runs do with it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CycleCell {
    /// The cell's K name.
    pub name: String,
    /// The KORE cell symbols from the configuration's top cell down to the cell.
    pub path: Vec<String>,
    pub status: CycleCellStatus,
}

/// Whether the runs leave a cell's content out of the comparison, and why not.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CycleCellStatus {
    /// No step reads the cell and nothing the run reads keeps it: a return is recognized up to
    /// its content.
    Blanked,
    /// A sentence of the definition reads the cell: the first one k-rust found.
    Read(CellReader),
    /// No step reads the cell, and the run reads it: every read that keeps it.
    Kept(Vec<CycleCellKeeper>),
}

/// A read of the run that keeps a cell no step reads. `cell` is the K name of the cell read, the
/// kept cell itself, an ancestor or a part of it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CycleCellKeeper {
    /// The point class `channel` reads `cell` as a content cell.
    Point { channel: String, cell: String },
    /// The log `channel` is the cell `cell`.
    Log { channel: String, cell: String },
    /// The front end's observer functions read `cell`.
    Functions { cell: String },
    /// The stop condition reads `cell`.
    StopCondition { cell: String },
}

impl CycleCells {
    /// The report of the declaration `observe` with the stop `stop` on the baseline whose
    /// configuration is `layout`, KORE `kore` and loaded definition `definition`.
    ///
    /// # Errors
    ///
    /// Why the declaration states no observation of the configuration ([`Observe::resolve`]'s
    /// refusal, which admission reports first).
    pub fn of(
        observe: Observe,
        stop: Stop,
        layout: &CellLayout,
        kore: &KoreDefinition,
        definition: &BackendDefinition,
    ) -> Result<Self, String> {
        let resolved = observe.resolve(layout, kore)?;
        // As the runs ask it: a stop condition is asked at the stop's rules, and declares its
        // cells (`condition::Recording::read_cells`).
        let condition = stop.when().map(|when| when.cells().to_vec());
        let blanked =
            definition.blanked_cell_paths(resolved.cells(), condition.as_deref().map(Some));
        let name = |path: &[String]| {
            path.last()
                .and_then(|symbol| {
                    layout
                        .cells()
                        .iter()
                        .find(|cell| cell.kore_symbol == *symbol)
                })
                .map_or_else(
                    || path.last().cloned().unwrap_or_default(),
                    |cell| cell.name.clone(),
                )
        };
        let reads = |read: &[String], cell: &[String]| {
            read.iter().zip(cell).all(|(read, cell)| read == cell)
        };
        let cells = definition
            .unread_cell_candidates()
            .into_iter()
            .map(|candidate| {
                let status = if blanked.contains(&candidate.path) {
                    CycleCellStatus::Blanked
                } else if let Some(reader) = candidate.reader {
                    CycleCellStatus::Read(reader)
                } else {
                    let mut keepers = resolved
                        .readers()
                        .iter()
                        .filter(|(read, _)| reads(read, &candidate.path))
                        .map(|(read, reader)| match reader {
                            Reader::Point(channel) => CycleCellKeeper::Point {
                                channel: channel.clone(),
                                cell: name(read),
                            },
                            Reader::Log(channel) => CycleCellKeeper::Log {
                                channel: channel.clone(),
                                cell: name(read),
                            },
                            Reader::Functions => CycleCellKeeper::Functions { cell: name(read) },
                        })
                        .collect::<Vec<_>>();
                    keepers.extend(
                        condition
                            .iter()
                            .flatten()
                            .filter(|read| reads(read, &candidate.path))
                            .map(|read| CycleCellKeeper::StopCondition { cell: name(read) }),
                    );
                    keepers.dedup();
                    CycleCellStatus::Kept(keepers)
                };
                CycleCell {
                    name: name(&candidate.path),
                    path: candidate.path,
                    status,
                }
            })
            .collect();
        Ok(Self {
            cycle_states: resolved.cycle_states(),
            cells,
        })
    }
}
