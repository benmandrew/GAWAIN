//! The finite-word count of a conjunction on the product of its operands'
//! automata, so that `φ & φ'` needs no translation of its own.
//!
//! `ltlf2dfa`'s automata are deterministic and accept a word by its last
//! transition, so a word is in both languages exactly when the pair of runs
//! ends on two accepting transitions, and no subset construction is needed.
//! The product is built forwards from the initial pair, only as deep as
//! [`BOUND`] letters reach.
//!
//! An edge of the product reads the valuations that both labels accept. The
//! number of them is looked up by the pair of labels, each label a truth
//! table over the atoms of both automata, and the pair counted the first
//! time it is met. A state costs the product of its two out-degrees, and
//! never the 2^n letters of the alphabet. See "Conjunctions on a product"
//! in `docs/dev/search.md`.

use std::collections::{BTreeSet, HashMap};
use std::hash::BuildHasherDefault;

use super::{
    evaluate, log_sum, renamed, table_mask, table_words, WordHasher, BOUND, LABEL_TABLE_ATOMS,
};
use crate::oracle::hoa::{Guard, Raw};

/// The most work one product may do, in steps: one per pair of edges looked
/// up and per word of a table, and [`EDGE_WORK`] per edge of the product,
/// which pays for its [`BOUND`] uses. It bounds the memory too.
pub const PRODUCT_WORK: usize = 1 << 28;

/// The steps that one stored edge costs.
const EDGE_WORK: usize = 16;

/// The pairs of states built between two questions whether to stop.
const STOP_PAIRS: usize = 64;

/// One automaton with its labels interned as truth tables. φ's are the
/// same for every candidate over the same atoms, and building them can cost
/// more than the product does, so the caller keeps them.
pub struct Operand {
    /// The atoms of the tables, in order.
    atoms: Vec<String>,
    start: u32,
    /// Per state, each edge's label, target and whether it accepts.
    edges: Vec<Vec<(u32, u32, bool)>>,
    /// The truth table of each label.
    tables: Vec<Vec<u64>>,
}

impl Operand {
    /// `automaton` with its labels over `atoms`, which holds its own atoms
    /// in order, or `None` past [`LABEL_TABLE_ATOMS`] atoms.
    pub fn new(automaton: &Raw, atoms: &[String]) -> Option<Self> {
        if atoms.len() > LABEL_TABLE_ATOMS {
            return None;
        }
        let place = |ap: &String| atoms.binary_search(ap).expect("an atom of the automaton");
        let index: HashMap<usize, usize> = (automaton
            .aps
            .iter()
            .enumerate()
            .map(|(i, ap)| (i, place(ap))))
        .collect();
        let words = table_words(atoms.len());
        let mut ids: HashMap<&Guard, u32> = HashMap::new();
        let mut tables = Vec::new();
        let edges = (automaton.edges.iter().zip(&automaton.state_marks))
            .map(|(out, &marks)| {
                out.iter()
                    .map(|edge| {
                        let label = *ids.entry(&edge.guard).or_insert_with(|| {
                            let mut table = evaluate(&renamed(&edge.guard, &index), words);
                            table[0] &= table_mask(atoms.len());
                            tables.push(table);
                            tables.len() as u32 - 1
                        });
                        (label, edge.target, edge.marks | marks != 0)
                    })
                    .collect()
            })
            .collect();
        Some(Operand {
            atoms: atoms.to_vec(),
            start: automaton.start,
            edges,
            tables,
        })
    }
}

/// The atoms of two automata, in order.
pub fn atoms(left: &Raw, right: &Raw) -> Vec<String> {
    let atoms: BTreeSet<&String> = left.aps.iter().chain(&right.aps).collect();
    atoms.into_iter().cloned().collect()
}

/// The log2 count of the finite words of length 1 to [`BOUND`] over a
/// universe of `universe` atoms that both DFAs accept, or `None` when their
/// product takes more than `work` steps or `stopped` says so, which it asks
/// every [`STOP_PAIRS`] pairs and at every letter. Both have tables over the
/// same atoms.
pub fn log_count(
    left: &Operand,
    right: &Operand,
    universe: usize,
    work: usize,
    stopped: impl Fn() -> bool,
) -> Option<f64> {
    let atoms = &left.atoms;
    debug_assert_eq!(*atoms, right.atoms);
    let free = 2f64.powi((universe - atoms.len()) as i32);
    let mut left_work = work;
    let mut spend = |steps: usize| {
        left_work = left_work.checked_sub(steps)?;
        Some(())
    };
    let words = table_words(atoms.len());
    // The models of each pair of labels, by `l * right labels + r`, once met.
    let width = right.tables.len();
    spend(left.tables.len() * width)?;
    let mut models = vec![f64::NAN; left.tables.len() * width];
    // The pairs in breadth-first order, and the place of each in it.
    let mut pairs = vec![(left.start, right.start)];
    let mut places: HashMap<u64, u32, BuildHasherDefault<WordHasher>> = HashMap::default();
    let key = |(p, q): (u32, u32)| p as u64 * right.edges.len() as u64 + q as u64;
    places.insert(key(pairs[0]), 0);
    let mut edges: Vec<Edge> = Vec::new();
    let mut ends = Vec::new();
    // The place in `edges` of the current pair's edge to each pair.
    let mut place: Vec<usize> = vec![usize::MAX];
    for _ in 0..BOUND {
        for source in ends.len()..pairs.len() {
            if source % STOP_PAIRS == 0 && stopped() {
                return None;
            }
            let (p, q) = pairs[source];
            let first = edges.len();
            let (out, across) = (&left.edges[p as usize], &right.edges[q as usize]);
            spend(out.len() * across.len())?;
            for &(l, to, accepts) in out {
                for &(r, beside, also) in across {
                    let met = &mut models[l as usize * width + r as usize];
                    if met.is_nan() {
                        spend(words)?;
                        let tables = (&left.tables[l as usize], &right.tables[r as usize]);
                        let common =
                            (tables.0.iter().zip(tables.1)).map(|(a, b)| (a & b).count_ones());
                        *met = common.map(f64::from).sum::<f64>() * free;
                    }
                    let met = *met;
                    if met == 0.0 {
                        continue;
                    }
                    let fresh = pairs.len() as u32;
                    let target = *places.entry(key((to, beside))).or_insert(fresh);
                    if target == fresh {
                        pairs.push((to, beside));
                        place.push(usize::MAX);
                    }
                    let at = &mut place[target as usize];
                    // An older place belongs to an earlier source.
                    if *at == usize::MAX || *at < first {
                        spend(EDGE_WORK)?;
                        *at = edges.len();
                        edges.push(Edge {
                            target,
                            models: 0.0,
                            accepted: 0.0,
                        });
                    }
                    edges[*at].models += met;
                    if accepts && also {
                        edges[*at].accepted += met;
                    }
                }
            }
            ends.push(edges.len());
        }
    }

    let mut weights = vec![0.0; pairs.len()];
    weights[0] = 1.0;
    let mut scale = 0.0;
    let mut terms = Vec::with_capacity(BOUND);
    for _ in 0..BOUND {
        if stopped() {
            return None;
        }
        let mut next = vec![0.0; pairs.len()];
        let mut accepted = 0.0;
        let mut from = 0;
        for (&weight, &end) in weights.iter().zip(&ends) {
            if weight != 0.0 {
                for edge in &edges[from..end] {
                    next[edge.target as usize] += weight * edge.models;
                    accepted += weight * edge.accepted;
                }
            }
            from = end;
        }
        if accepted > 0.0 {
            terms.push(f64::log2(accepted) + scale);
        }
        let top = next.iter().copied().fold(0.0, f64::max);
        if top == 0.0 {
            break;
        }
        next.iter_mut().for_each(|w| *w /= top);
        scale += top.log2();
        weights = next;
    }
    Some(log_sum(&terms))
}

/// The valuations that lead from one pair to `target`, and those of them on
/// which both edges accept.
struct Edge {
    target: u32,
    models: f64,
    accepted: f64,
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::*;
    use crate::count::Counter;
    use crate::ltl::Formula;
    use crate::oracle::hoa::RawEdge;
    use crate::oracle::process::Limits;
    use crate::oracle::Semantics;

    fn ap(i: usize) -> Box<Guard> {
        Box::new(Guard::Ap(i))
    }

    fn not(guard: Guard) -> Guard {
        Guard::Not(Box::new(guard))
    }

    /// A random DFA over `aps`, two of them: each state splits the
    /// valuations in up to four labels, some with no edge, as `ltlf2dfa`
    /// leaves out the edges to a rejecting sink.
    fn automaton(random: &mut impl FnMut() -> u64, aps: [&str; 2]) -> Raw {
        let n = 1 + random() % 6;
        let splits = [
            vec![Guard::True],
            vec![Guard::Ap(0), not(Guard::Ap(0))],
            vec![
                Guard::And(ap(0), ap(1)),
                Guard::And(ap(0), Box::new(not(Guard::Ap(1)))),
                not(Guard::Ap(0)),
            ],
            vec![Guard::Or(ap(0), ap(1)), not(Guard::Or(ap(0), ap(1)))],
        ];
        let edges: Vec<Vec<RawEdge>> = (0..n)
            .map(|_| {
                let mut out = Vec::new();
                for guard in &splits[(random() % 4) as usize] {
                    if !random().is_multiple_of(5) {
                        out.push(RawEdge {
                            guard: guard.clone(),
                            target: (random() % n) as u32,
                            marks: random() % 2,
                        });
                    }
                }
                out
            })
            .collect();
        Raw {
            aps: aps.map(String::from).to_vec(),
            start: 0,
            all_marks: 1,
            state_marks: edges.iter().map(|_| (random() % 4) / 3).collect(),
            edges,
        }
    }

    /// The product as an automaton of its own, every pair a state, over the
    /// atoms a, b and c.
    fn explicit(left: &Raw, right: &Raw) -> Raw {
        let width = right.edges.len() as u32;
        let place = |aps: &[String]| -> HashMap<usize, usize> {
            let index = |ap: &String| ["a", "b", "c"].iter().position(|x| x == ap).unwrap();
            aps.iter().map(index).enumerate().collect()
        };
        let (l, r) = (place(&left.aps), place(&right.aps));
        let mut edges = Vec::new();
        for (out, &marks) in left.edges.iter().zip(&left.state_marks) {
            for (across, &beside) in right.edges.iter().zip(&right.state_marks) {
                let pairs = out.iter().flat_map(|e| across.iter().map(move |f| (e, f)));
                edges.push(
                    pairs
                        .map(|(e, f)| RawEdge {
                            guard: Guard::And(
                                Box::new(renamed(&e.guard, &l)),
                                Box::new(renamed(&f.guard, &r)),
                            ),
                            target: e.target * width + f.target,
                            marks: (e.marks | marks) & (f.marks | beside),
                        })
                        .collect(),
                );
            }
        }
        Raw {
            aps: ["a", "b", "c"].map(String::from).to_vec(),
            start: left.start * width + right.start,
            all_marks: 1,
            state_marks: vec![0; edges.len()],
            edges,
        }
    }

    #[test]
    fn products_count_as_their_explicit_automata() {
        let mut seed = 0x2545_F491_4F6C_DD1Du64;
        let mut random = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed >> 8
        };
        let limits = Limits {
            timeout: Duration::from_secs(1),
            memory_bytes: 1 << 30,
        };
        let mut counter = Counter::new(&Formula::tt(), Semantics::Finite, limits);
        let mut accepting = 0;
        for _ in 0..500 {
            // b is shared, and d is in the universe alone.
            let left = automaton(&mut random, ["b", "a"]);
            let right = automaton(&mut random, ["b", "c"]);
            let whole = explicit(&left, &right);
            let expected = counter.log_count_finite(&whole, 4).unwrap();
            let atoms = atoms(&left, &right);
            assert_eq!(atoms, ["a", "b", "c"]);
            let [l, r] = [&left, &right].map(|a| Operand::new(a, &atoms).unwrap());
            let found = log_count(&l, &r, 4, PRODUCT_WORK, || false).unwrap();
            assert!(
                found == expected || (found - expected).abs() < 1e-12 * expected.abs(),
                "{found} against {expected} on {left:?} and {right:?}"
            );
            accepting += usize::from(found.is_finite());
            // Past its bound a product gives nothing, and never a part.
            if found.is_finite() {
                assert_eq!(log_count(&l, &r, 4, 1, || false), None);
                // Nor does one that is stopped, before its states or after them.
                for after in [0, 1] {
                    let asked = std::cell::Cell::new(0);
                    let stopped = || asked.replace(asked.get() + 1) == after;
                    assert_eq!(log_count(&l, &r, 4, PRODUCT_WORK, stopped), None);
                }
            }
        }
        // Enough of the products accept something for the check to bite.
        assert!(accepting > 200, "{accepting} products accept a word");
    }
}
