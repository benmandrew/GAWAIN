//! Tier 1 of the oracle: evaluating a formula on a stored lasso.
//!
//! A lasso `prefix · cycle^ω` has only `prefix.len() + cycle.len()` distinct
//! positions, because position `i` past the end of the cycle behaves as
//! position `i - cycle.len()`. So the truth of each subformula is one bit per
//! distinct position, computed bottom-up. The temporal operators are
//! fixpoints of their one-step unfolding; on the cycle the least fixpoint
//! (`U`, `F`) starts from false and the greatest (`W`, `R`, `G`) from true.
//!
//! A finite word is the same computation with no cycle. The value read past
//! its last position is the fixpoint's starting value, false for the strong
//! operators and true for the weak ones, which is LTLf: `F` and `U` need a
//! witness inside the word, `G`, `W` and `R` hold to its end, and `X` is weak
//! next, true at the last position. Strong next is `!X!φ`.

use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

use crate::ltl::{BinaryOp, Formula, Node, UnaryOp};

use super::Lasso;

impl Lasso {
    /// Does the run satisfy `formula` from its first position? A lasso is
    /// the infinite word `prefix · cycle^ω` under LTL; a finite word is read
    /// under LTLf with weak `X`, as Spot's `--from-ltlf` reads it. An atom
    /// holds at a position iff its name is in that position's valuation.
    /// Takes time linear in the formula size times the run length.
    pub fn satisfies(&self, formula: &Formula) -> bool {
        self.truth(formula, &|name| self.atom(name))[0]
    }

    /// The truth of atom `name` at every distinct position.
    fn atom(&self, name: &str) -> Vec<bool> {
        self.prefix
            .iter()
            .chain(&self.cycle)
            .map(|valuation| valuation.contains(name))
            .collect()
    }

    /// Every atom true at some position, with its truth at every distinct
    /// position.
    fn atoms(&self) -> HashMap<Arc<str>, Vec<bool>> {
        let names: BTreeSet<&Arc<str>> = self.prefix.iter().chain(&self.cycle).flatten().collect();
        names
            .into_iter()
            .map(|name| (name.clone(), self.atom(name)))
            .collect()
    }

    fn len(&self) -> usize {
        self.prefix.len() + self.cycle.len()
    }

    /// The position after `i`: the last cycle position loops back.
    fn succ(&self, i: usize) -> usize {
        if i + 1 < self.len() {
            i + 1
        } else {
            self.prefix.len()
        }
    }

    /// The truth of `formula` at every distinct position, with `atom` giving
    /// each atom's.
    fn truth(&self, formula: &Formula, atom: &dyn Fn(&str) -> Vec<bool>) -> Vec<bool> {
        let n = self.len();
        match formula.node() {
            Node::True => vec![true; n],
            Node::False => vec![false; n],
            Node::Atom(name) => atom(name),
            Node::Unary(op, child) => {
                let x = self.truth(child, atom);
                match op {
                    UnaryOp::Not => x.iter().map(|b| !b).collect(),
                    // Weak next: true past the end of a finite word.
                    UnaryOp::Next if self.is_finite() => {
                        (0..n).map(|i| i + 1 == n || x[i + 1]).collect()
                    }
                    UnaryOp::Next => (0..n).map(|i| x[self.succ(i)]).collect(),
                    UnaryOp::Eventually => self.fixpoint(false, |i, next| x[i] || next),
                    UnaryOp::Globally => self.fixpoint(true, |i, next| x[i] && next),
                }
            }
            Node::Binary(op, lhs, rhs) => {
                let (l, r) = (self.truth(lhs, atom), self.truth(rhs, atom));
                match op {
                    BinaryOp::And => zip(&l, &r, |a, b| a && b),
                    BinaryOp::Or => zip(&l, &r, |a, b| a || b),
                    BinaryOp::Implies => zip(&l, &r, |a, b| !a || b),
                    BinaryOp::Iff => zip(&l, &r, |a, b| a == b),
                    BinaryOp::Until => self.fixpoint(false, |i, next| r[i] || (l[i] && next)),
                    BinaryOp::WeakUntil => self.fixpoint(true, |i, next| r[i] || (l[i] && next)),
                    BinaryOp::Release => self.fixpoint(true, |i, next| r[i] && (l[i] || next)),
                }
            }
        }
    }

    /// Solves `v[i] = step(i, v[succ(i)])` for a monotone `step`, as the
    /// least fixpoint when `init` is false and the greatest when it is true.
    ///
    /// The first backward pass over the cycle reads `init` at the loop-back,
    /// which makes the cycle's first position exact: every position it can
    /// reach is in that one pass. The second pass then reads that exact
    /// value, and the prefix needs only one pass.
    ///
    /// A finite word has no cycle, and its last position reads `init` as
    /// the value past the end.
    fn fixpoint(&self, init: bool, step: impl Fn(usize, bool) -> bool) -> Vec<bool> {
        let n = self.len();
        let start = self.prefix.len();
        let mut v = vec![init; n + 1];
        for _ in 0..2 {
            for i in (start..n).rev() {
                v[i] = step(i, v[self.succ(i)]);
            }
        }
        for i in (0..start).rev() {
            v[i] = step(i, v[i + 1]);
        }
        v.truncate(n);
        v
    }
}

fn zip(l: &[bool], r: &[bool], op: impl Fn(bool, bool) -> bool) -> Vec<bool> {
    l.iter().zip(r).map(|(&a, &b)| op(a, b)).collect()
}

/// The runs of the model seen so far, each violating some earlier candidate.
/// A candidate that fails on any of them is false on the model.
#[derive(Debug, Default)]
pub struct LassoCache {
    lassos: Vec<Lasso>,
    /// The truth of each atom on each stored run, so that a check reads an
    /// atom once rather than searching each position's valuation.
    atoms: Vec<HashMap<Arc<str>, Vec<bool>>>,
}

impl LassoCache {
    /// An empty cache.
    pub fn new() -> Self {
        Self::default()
    }

    /// Stores a run of the model.
    pub fn insert(&mut self, lasso: Lasso) {
        self.atoms.push(lasso.atoms());
        self.lassos.push(lasso);
    }

    /// The first stored run that violates `formula`, if any.
    pub fn refutes(&self, formula: &Formula) -> Option<&Lasso> {
        self.refutes_from(formula, 0)
    }

    /// [`LassoCache::refutes`] among the runs stored from index `start` on,
    /// for a caller that knows the earlier runs satisfy `formula`.
    pub fn refutes_from(&self, formula: &Formula, start: usize) -> Option<&Lasso> {
        self.first_violation(formula, start)
            .map(|i| &self.lassos[i])
    }

    /// The index of the first run from `start` on that violates `formula`.
    pub fn first_violation(&self, formula: &Formula, start: usize) -> Option<usize> {
        (start..self.lassos.len()).find(|&i| {
            let (lasso, atoms) = (&self.lassos[i], &self.atoms[i]);
            let atom = |name: &str| {
                atoms
                    .get(name)
                    .cloned()
                    .unwrap_or_else(|| vec![false; lasso.len()])
            };
            !lasso.truth(formula, &atom)[0]
        })
    }

    /// Every stored run, oldest first. The list only grows.
    pub fn lassos(&self) -> &[Lasso] {
        &self.lassos
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::oracle::Valuation;

    /// A lasso from strings of atom letters: `"ab"` is a position where `a`
    /// and `b` hold, `""` one where nothing does.
    fn lasso(prefix: &[&str], cycle: &[&str]) -> Lasso {
        let positions = |letters: &[&str]| -> Vec<Valuation> {
            letters
                .iter()
                .map(|s| s.chars().map(|c| c.to_string().into()).collect())
                .collect()
        };
        Lasso::new(positions(prefix), positions(cycle)).unwrap()
    }

    fn holds(l: &Lasso, text: &str) -> bool {
        l.satisfies(&text.parse().unwrap())
    }

    #[test]
    fn constants_atoms_and_boolean_operators() {
        let l = lasso(&["a"], &[""]);
        assert!(holds(&l, "true"));
        assert!(!holds(&l, "false"));
        assert!(holds(&l, "a"));
        assert!(!holds(&l, "b"));
        assert!(holds(&l, "!b"));
        assert!(!holds(&l, "a & b"));
        assert!(holds(&l, "a | b"));
        assert!(!holds(&l, "a -> b"));
        assert!(holds(&l, "b -> a"));
        assert!(!holds(&l, "a <-> b"));
        assert!(holds(&l, "b <-> c"));
    }

    #[test]
    fn next_crosses_into_and_around_the_cycle() {
        // Positions: a, then cycle (b, c) forever.
        let l = lasso(&["a"], &["b", "c"]);
        assert!(holds(&l, "X b"));
        assert!(holds(&l, "X X c"));
        // The last cycle position loops back to the first.
        assert!(holds(&l, "X X X b"));
        assert!(!holds(&l, "X X X a"));
        // A one-position cycle is its own successor.
        let l = lasso(&[], &["a"]);
        assert!(holds(&l, "X X X a"));
    }

    #[test]
    fn eventually_and_globally() {
        let l = lasso(&["", ""], &["", "a"]);
        assert!(holds(&l, "F a"));
        assert!(!holds(&l, "G a"));
        assert!(holds(&l, "G F a"));
        assert!(!holds(&l, "F G a"));
        assert!(holds(&l, "F G (a | X a)"));
        let l = lasso(&["a"], &[""]);
        assert!(holds(&l, "F a"));
        assert!(!holds(&l, "G F a"));
        assert!(holds(&l, "F G !a"));
    }

    #[test]
    fn until_with_its_witness_only_in_the_cycle() {
        // b first holds at the cycle's last position.
        let l = lasso(&["a", "a"], &["a", "a", "b"]);
        assert!(holds(&l, "a U b"));
        assert!(holds(&l, "G (a U b)"));
        // A gap before the witness breaks it.
        let l = lasso(&["a"], &["", "b"]);
        assert!(!holds(&l, "a U b"));
        // a forever but no b: strong until fails, weak until holds.
        let l = lasso(&["a"], &["a"]);
        assert!(!holds(&l, "a U b"));
        assert!(holds(&l, "a W b"));
        assert!(!holds(&l, "X a U b"));
    }

    #[test]
    fn weak_until() {
        assert!(holds(&lasso(&["a"], &["b"]), "a W b"));
        assert!(!holds(&lasso(&["a"], &["", "b"]), "a W b"));
        assert!(holds(&lasso(&[], &["a", "a"]), "a W b"));
        assert!(holds(&lasso(&["", ""], &["a"]), "F (a W b)"));
    }

    #[test]
    fn release_with_its_releaser_only_in_the_cycle() {
        // b holds throughout until a and b hold together, in the cycle.
        let l = lasso(&["b"], &["b", "ab", ""]);
        assert!(holds(&l, "a R b"));
        assert!(!holds(&l, "G (a R b)"));
        // b forever with no releaser: release holds.
        assert!(holds(&lasso(&["b"], &["b"]), "a R b"));
        // b stops before a releases it.
        assert!(!holds(&lasso(&["b"], &["", "ab"]), "a R b"));
        // b stops in the cycle with no a ever.
        assert!(!holds(&lasso(&["b", "b"], &["b", ""]), "a R b"));
    }

    #[test]
    fn long_lasso() {
        let mut prefix = vec![""; 200];
        prefix[0] = "a";
        let mut cycle = vec![""; 300];
        cycle[299] = "b";
        let l = lasso(&prefix, &cycle);
        assert!(holds(&l, "G F b"));
        assert!(!holds(&l, "F G !b"));
        assert!(holds(&l, "a & X G !a"));
        assert!(holds(&l, "!b U b"));
    }

    /// A finite word from strings of atom letters.
    fn word(letters: &[&str]) -> Lasso {
        let positions = letters
            .iter()
            .map(|s| s.chars().map(|c| c.to_string().into()).collect())
            .collect();
        Lasso::finite(positions).unwrap()
    }

    #[test]
    fn a_finite_word_reads_ltlf_with_weak_next() {
        let w = word(&["a", "b"]);
        assert!(holds(&w, "X b"));
        // Weak next holds at the last position, strong next fails there.
        assert!(holds(&w, "X X a"));
        assert!(holds(&w, "X X false"));
        assert!(!holds(&w, "X !X !true"));
        assert!(holds(&w, "!X !true"));
        // F and U need a witness inside the word.
        assert!(holds(&w, "F b"));
        assert!(!holds(&w, "F c"));
        assert!(holds(&w, "a U b"));
        assert!(!holds(&word(&["a", "a"]), "a U b"));
        // G, W and R hold to the end of the word.
        assert!(holds(&word(&["a", "a"]), "G a"));
        assert!(holds(&word(&["a", "a"]), "a W b"));
        assert!(holds(&word(&["b", "b"]), "a R b"));
        assert!(!holds(&word(&["b", ""]), "a R b"));
        // G F a and F G a both mean "a at the last position".
        assert!(holds(&word(&["", "a"]), "G F a & F G a"));
        assert!(!holds(&word(&["a", ""]), "G F a | F G a"));
    }

    #[test]
    fn the_cache_reads_atoms_as_each_lasso_does() {
        // `c` holds nowhere, so the cache has no vector for it.
        let runs = [
            lasso(&["a"], &[""]),
            lasso(&["", "b"], &["ab", "a"]),
            lasso(&[], &["b"]),
            lasso(&["ab"], &["", "a", "b"]),
        ];
        let mut cache = LassoCache::new();
        for run in &runs {
            cache.insert(run.clone());
        }
        for text in [
            "a",
            "!c",
            "c | X b",
            "G F a",
            "a U b",
            "b R !a",
            "F (a & X b)",
            "G (a -> F b)",
            "a W c",
            "X X !b",
        ] {
            let f: Formula = text.parse().unwrap();
            let naive = runs.iter().position(|run| !run.satisfies(&f));
            assert_eq!(cache.first_violation(&f, 0), naive, "{text}");
            for start in 0..=runs.len() {
                let naive = (start..runs.len()).find(|&i| !runs[i].satisfies(&f));
                assert_eq!(
                    cache.first_violation(&f, start),
                    naive,
                    "{text} from {start}"
                );
            }
        }
    }

    #[test]
    fn cache_returns_the_first_refuting_lasso() {
        let mut cache = LassoCache::new();
        let f: Formula = "G F a".parse().unwrap();
        assert!(cache.refutes(&f).is_none());
        let good = lasso(&[], &["a"]);
        let bad = lasso(&["a"], &[""]);
        let worse = lasso(&[], &[""]);
        cache.insert(good.clone());
        assert!(cache.refutes(&f).is_none());
        cache.insert(bad.clone());
        cache.insert(worse);
        assert_eq!(cache.refutes(&f), Some(&bad));
        assert_eq!(cache.refutes(&"F a".parse().unwrap()), cache.lassos.get(2));
        assert!(cache.refutes(&"true".parse().unwrap()).is_none());
        // A scan from a later index skips the earlier runs.
        assert_eq!(cache.first_violation(&f, 0), Some(1));
        assert_eq!(cache.first_violation(&f, 2), Some(2));
        assert_eq!(cache.first_violation(&f, 3), None);
        assert_eq!(cache.refutes_from(&f, 4), None);
    }
}
