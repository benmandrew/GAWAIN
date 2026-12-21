//! Exact repair: every closest repair of φ, with proof that none is closer.
//!
//! `dag` holds formulas as a shared graph, `words` evaluates them on lassos
//! and finite words, and `tableau` decides satisfiability in process.
//! `implies` settles implications, splitting them before it asks the
//! tableau. `edits` finds the formulas at each edit cost from φ that hold on
//! the known runs of a model, subtree by subtree, and leaves out the
//! `families` of them that a repair implies. `repair` finds the strongest
//! repairs among those of the least cost that has one. See
//! `docs/dev/exact.md`.

#[cfg(test)]
mod ball;
pub mod dag;
pub mod edits;
mod families;
pub mod implies;
pub mod repair;
pub mod tableau;
pub mod words;
