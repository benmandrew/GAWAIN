//! Words as bit vectors, and the value of a formula graph on them.
//!
//! A [`Word`] is one lasso or finite word of at most 64 positions, with one
//! machine word per atom. A *bank* word packs eight words of eight positions
//! into the same 64 bits, all with the same loop start, so one operation
//! evaluates eight words ([`Shape::Lanes`]). Both use the same evaluator.

use std::sync::Arc;

use super::dag::{Dag, Node, Ref};
use crate::oracle::{Lasso, Packed, Valuation};

/// How the 64 bits of a value are laid out.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Shape {
    /// One word of `len` positions that loops to `start`, or is finite when
    /// `start == len`.
    One {
        /// The number of positions, 1 to 64.
        len: u8,
        /// The first position of the loop.
        start: u8,
    },
    /// Eight words of eight positions that loop to `start`, or are finite
    /// when `start == 8`.
    Lanes {
        /// The first position of the loop.
        start: u8,
    },
}

const LOW: u64 = 0x0101_0101_0101_0101;

impl Shape {
    /// The bits that are positions.
    pub fn mask(self) -> u64 {
        match self {
            Shape::One { len, .. } => u64::MAX >> (64 - len),
            Shape::Lanes { .. } => u64::MAX,
        }
    }

    /// `x` at the next position; true past the end of a finite word.
    fn next(self, x: u64) -> u64 {
        match self {
            Shape::One { len, start } => {
                let wrap = if start == len { 1 } else { x >> start & 1 };
                (x >> 1) | (wrap << (len - 1))
            }
            Shape::Lanes { start } => {
                let wrap = if start == 8 { LOW } else { x >> start & LOW };
                (x >> 1 & !(LOW << 7)) | (wrap << 7)
            }
        }
    }

    /// `a U b` along the positions, with nothing past the last one.
    fn until_once(self, mut a: u64, mut b: u64) -> u64 {
        let (steps, lane): (&[u32], bool) = match self {
            Shape::One { .. } => (&[1, 2, 4, 8, 16, 32], false),
            Shape::Lanes { .. } => (&[1, 2, 4], true),
        };
        for &n in steps {
            // The positions with another one `n` later in the same word.
            let inner = if lane { LOW * (0xff >> n) } else { u64::MAX };
            b |= a & (b >> n) & inner;
            a &= (a >> n) & inner;
        }
        b
    }

    /// `a U b`. Once along the word gives the value at the loop start, since
    /// a witness from there lies inside the loop, and that value then holds
    /// past the last position.
    fn until(self, a: u64, b: u64) -> u64 {
        let once = self.until_once(a, b);
        let past = match self {
            Shape::One { len, start } if start < len => (once >> start & 1) << (len - 1),
            Shape::Lanes { start } if start < 8 => (once >> start & LOW) << 7,
            _ => return once,
        };
        self.until_once(a, b | (a & past))
    }

    /// The value of `node`, given the values of its children.
    pub fn apply(self, node: Node, atoms: &[u64], get: impl Fn(Ref) -> u64) -> u64 {
        match node {
            Node::True => self.mask(),
            Node::Atom(a) => atoms[a as usize],
            Node::And(a, b) => get(a) & get(b),
            Node::Iff(a, b) => !(get(a) ^ get(b)) & self.mask(),
            Node::Next(a) => self.next(get(a)),
            Node::Eventually(a) => self.until(self.mask(), get(a)),
            Node::Until(a, b) => self.until(get(a), get(b)),
            Node::WeakUntil(a, b) => {
                // !(!b U (!a & !b))
                let (a, b, all) = (get(a), get(b), self.mask());
                !self.until(!b & all, !a & !b & all) & all
            }
        }
    }
}

/// A word of any length over indexed atoms, kept packed when it has at most
/// 64 positions.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Word {
    len: usize,
    start: usize,
    /// Per atom, the positions where it holds, 64 to a machine word.
    atoms: Vec<Vec<u64>>,
}

impl Word {
    /// The word with `letters[i][a]` the value of atom `a` at position `i`,
    /// looping to `start`, or finite when `start` is the length.
    pub fn new(letters: &[Vec<bool>], start: usize) -> Self {
        assert!(!letters.is_empty() && start <= letters.len());
        let atoms = (0..letters[0].len())
            .map(|a| {
                (letters.chunks(64))
                    .map(|c| {
                        c.iter()
                            .enumerate()
                            .fold(0, |w, (i, l)| w | u64::from(l[a]) << i)
                    })
                    .collect()
            })
            .collect();
        Word {
            len: letters.len(),
            start,
            atoms,
        }
    }

    /// `run` projected onto `atoms`.
    pub fn from_lasso(run: &Lasso, atoms: &[Arc<str>]) -> Self {
        let letter = |v: &Valuation| atoms.iter().map(|a| v.contains(a)).collect();
        let letters: Vec<Vec<bool>> = [run.prefix(), run.cycle()]
            .concat()
            .iter()
            .map(letter)
            .collect();
        Word::new(&letters, run.prefix().len())
    }

    /// This word over `atoms`, named, as a run.
    pub fn lasso(&self, atoms: &[Arc<str>]) -> Lasso {
        let letter = |p: usize| -> Valuation {
            (atoms.iter().zip(&self.atoms))
                .filter(|(_, values)| values[p / 64] >> (p % 64) & 1 == 1)
                .map(|(a, _)| a.clone())
                .collect()
        };
        let mut letters: Vec<Valuation> = (0..self.len).map(letter).collect();
        let cycle = letters.split_off(self.start);
        match cycle.is_empty() {
            true => Lasso::finite(letters),
            false => Lasso::new(letters, cycle),
        }
        .expect("a word has a position")
    }

    /// A word in the oracle's packed form.
    pub(super) fn from_packed(run: &Packed) -> Self {
        let (len, start, atoms) = run.parts();
        Word {
            len,
            start,
            atoms: atoms.iter().map(|&a| vec![a]).collect(),
        }
    }

    /// The values of each atom at the first eight positions, the loop
    /// unrolled, or the last position of a finite word repeated.
    pub(super) fn head(&self) -> Vec<u8> {
        let at = |p: usize| match p.checked_sub(self.len) {
            None => p,
            Some(_) if self.start == self.len => self.len - 1,
            Some(past) => self.start + past % (self.len - self.start),
        };
        (self.atoms.iter())
            .map(|a| {
                (0..8).fold(0, |w, p| {
                    w | ((a[at(p) / 64] >> (at(p) % 64) & 1) as u8) << p
                })
            })
            .collect()
    }

    /// This word with every atom outside `keep` false throughout.
    pub(super) fn only(mut self, keep: &[usize]) -> Self {
        for (a, values) in self.atoms.iter_mut().enumerate() {
            if !keep.contains(&a) {
                values.fill(0);
            }
        }
        self
    }

    /// The number of positions.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Never true: a word has a position.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// The word's shape and atom values, when it fits in 64 positions.
    pub fn packed(&self) -> Option<(Shape, Vec<u64>)> {
        (self.len <= 64).then(|| {
            let shape = Shape::One {
                len: self.len as u8,
                start: self.start as u8,
            };
            (shape, self.atoms.iter().map(|a| a[0]).collect())
        })
    }

    /// Whether the formula at `r` holds at the first position.
    pub fn satisfies(&self, dag: &Dag, r: Ref) -> bool {
        match self.packed() {
            Some((shape, atoms)) => evaluate(dag, r, shape, &atoms) & 1 == 1,
            None => self.long(dag, r)[0],
        }
    }

    /// The value at every position, one at a time.
    fn long(&self, dag: &Dag, r: Ref) -> Vec<bool> {
        let n = self.len;
        let finite = self.start == n;
        let next = |v: &[bool], i: usize, end: bool| match i + 1 {
            j if j < n => v[j],
            _ if finite => end,
            _ => v[self.start],
        };
        let fix = |a: &[bool], b: &[bool], init: bool| {
            let mut v = vec![init; n];
            for _ in 0..2 {
                for i in (0..n).rev() {
                    v[i] = b[i] || (a[i] && next(&v, i, init));
                }
            }
            v
        };
        let go = |c| self.long(dag, c);
        let mut v = match dag.nodes()[r.index()] {
            Node::True => vec![true; n],
            Node::Atom(a) => (0..n)
                .map(|i| self.atoms[a as usize][i / 64] >> (i % 64) & 1 == 1)
                .collect(),
            Node::And(a, b) => go(a).iter().zip(go(b)).map(|(&a, b)| a && b).collect(),
            Node::Iff(a, b) => go(a).iter().zip(go(b)).map(|(&a, b)| a == b).collect(),
            Node::Next(a) => {
                let a = go(a);
                (0..n).map(|i| next(&a, i, true)).collect()
            }
            Node::Eventually(a) => fix(&vec![true; n], &go(a), false),
            Node::Until(a, b) => fix(&go(a), &go(b), false),
            Node::WeakUntil(a, b) => fix(&go(a), &go(b), true),
        };
        if r.negated() {
            v.iter_mut().for_each(|b| *b = !*b);
        }
        v
    }
}

/// The value of `r` by recursion, for a graph whose other nodes are not
/// wanted.
pub fn evaluate(dag: &Dag, r: Ref, shape: Shape, atoms: &[u64]) -> u64 {
    let value = shape.apply(dag.nodes()[r.index()], atoms, |c| {
        evaluate(dag, c, shape, atoms)
    });
    value ^ (r.sign() & shape.mask())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ltl::tests::random_formulas;
    use crate::search::Rng;

    #[test]
    fn a_word_named_reads_back_the_same() {
        let atoms: Vec<Arc<str>> = ["a", "b"].map(Arc::from).to_vec();
        let letters = |bits: &[[bool; 2]]| bits.iter().map(|l| l.to_vec()).collect::<Vec<_>>();
        for (bits, start) in [
            (letters(&[[true, false], [false, true], [true, true]]), 1),
            (letters(&[[false, false], [true, false]]), 2),
        ] {
            let word = Word::new(&bits, start);
            let run = word.lasso(&atoms);
            assert_eq!(run.is_finite(), start == bits.len());
            assert_eq!(Word::from_lasso(&run, &atoms), word);
        }
    }

    /// Every layout agrees with `Lasso::satisfies`.
    #[test]
    fn agrees_with_the_lasso_evaluator() {
        let mut rng = Rng::new(5);
        for f in random_formulas(300, 9) {
            let atoms: Vec<Arc<str>> = f.atoms().into_iter().collect();
            let mut dag = Dag::default();
            let r = dag.add(&f, &atoms).unwrap();
            for len in [1, 5, 8, 64, 70] {
                let letter = |rng: &mut Rng| -> Valuation {
                    atoms.iter().filter(|_| rng.coin()).cloned().collect()
                };
                let all: Vec<Valuation> = (0..len).map(|_| letter(&mut rng)).collect();
                let start = rng.below(len + 1);
                let run = if start == len {
                    Lasso::finite(all).unwrap()
                } else {
                    Lasso::new(all[..start].to_vec(), all[start..].to_vec()).unwrap()
                };
                let word = Word::from_lasso(&run, &atoms);
                let want = run.satisfies(&f);
                assert_eq!(word.satisfies(&dag, r), want, "{f} on {run:?}");
                assert_eq!(word.long(&dag, r)[0], want, "{f} on {run:?}");
                if let (8, Some((_, bits))) = (len, word.packed()) {
                    let lanes = Shape::Lanes { start: start as u8 };
                    // Lane 3 holds the word; the others hold its negation.
                    let bits: Vec<u64> = (bits.iter())
                        .map(|b| (!b & 0xff).wrapping_mul(LOW) ^ 0xff << 24)
                        .collect();
                    let got = evaluate(&dag, r, lanes, &bits) >> 24 & 1 == 1;
                    assert_eq!(got, want, "{f} in a lane");
                }
            }
        }
    }
}
