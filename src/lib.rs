//! Specification weakening against a model, by genetic search over LTL
//! formulas. `ltl` holds the formulas, `oracle` decides whether a model
//! satisfies one, `instance` drops instances not worth weakening, `search`
//! breeds repairs and gates them, `exact` finds the closest repairs and the
//! strongest of those, `rers` with `kripke` builds explicit models, `mcc`
//! reads Model Checking Contest nets and properties, and `diversity` measures
//! how far apart repairs lie in behaviour.

#![deny(missing_docs)]

pub mod count;
pub mod diversity;
pub mod exact;
pub mod instance;
pub mod kripke;
pub mod ltl;
pub mod mcc;
pub mod oracle;
pub mod rers;
pub mod search;
