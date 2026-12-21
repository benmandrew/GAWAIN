//! Which edits at one place a known formula implies, told without building
//! them.
//!
//! An edit at a place of φ is a context with a hole, filled by an operator
//! over two parts. Going down the context by the rules of
//! [`split`] turns *r implies the edit* into what r asks of the parts, such
//! as *b implied by g*. The same answer serves every edit at that place, and
//! whether `g` implies a part is asked once per part. Thus one question
//! stands for a family: all the edits that share the part.

use std::collections::HashMap;

use super::dag::{Node, Ref};
use super::implies::{split, Answered};
use crate::oracle::Semantics;

/// References from here on stand for formulas that are not in the graph:
/// the two parts, and then the context from the outermost operator in.
const OPEN: usize = (u32::MAX >> 1) as usize - (1 << 16);

/// The first part, which is also the hole of a context.
pub(super) const FIRST: usize = OPEN;

/// The second part.
pub(super) const SECOND: usize = OPEN + 1;

/// The operator at depth `i` of the context.
pub(super) fn level(i: usize) -> Ref {
    Ref::new(OPEN + 2 + i)
}

/// Machine words of a set of the formulas asked about at one place.
const WIDTH: usize = 8;

/// The most ways kept for one formula to imply one kind of edit.
const WAYS: usize = 64;

/// That `by` implies `part`, which is open.
pub(super) type Need = (Ref, Ref);

/// Ways to prove an implication. Each is enough, and needs all of its parts.
#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct Ways(pub(super) Vec<Vec<Need>>);

impl Answered for Ways {
    fn settled(holds: bool) -> Self {
        Ways(if holds { vec![vec![]] } else { vec![] })
    }

    fn and(self, other: impl FnOnce() -> Self) -> Self {
        if self.0.is_empty() {
            return self;
        }
        let other = other();
        let both = |a: &Vec<Need>| {
            let a = a.clone();
            (other.0.iter()).map(move |b| a.iter().chain(b).copied().collect())
        };
        Ways(self.0.iter().flat_map(both).take(WAYS).collect())
    }

    fn or(mut self, other: impl FnOnce() -> Self) -> Self {
        if self.0.iter().any(Vec::is_empty) {
            return Self::settled(true);
        }
        for way in other().0 {
            if self.0.len() < WAYS && !self.0.contains(&way) {
                self.0.push(way);
            }
        }
        self
    }
}

/// How `a` can imply `b`, where one of them may have open parts. `node` gives
/// the operator of a formula or of a level, and `below` answers for formulas
/// without open parts.
pub(super) fn ways(
    semantics: Semantics,
    node: &impl Fn(Ref) -> Option<Node>,
    a: Ref,
    b: Ref,
    below: &mut impl FnMut(Ref, Ref) -> bool,
) -> Ways {
    within(semantics, node, a, b, below, &mut HashMap::new())
}

/// [`ways`], with the questions answered so far. Without them a deep context
/// is gone down in exponentially many orders.
fn within(
    semantics: Semantics,
    node: &impl Fn(Ref) -> Option<Node>,
    a: Ref,
    b: Ref,
    below: &mut impl FnMut(Ref, Ref) -> bool,
    known: &mut HashMap<(Ref, Ref), Ways>,
) -> Ways {
    let open = |r: Ref| r.index() >= OPEN;
    let part = |r: Ref| r.index() == FIRST || r.index() == SECOND;
    let (na, nb) = (a.flip(true), b.flip(true));
    if !open(a) && !open(b) {
        return Ways::settled(below(a, b));
    }
    if part(b) {
        return Ways(vec![vec![(a, b)]]);
    }
    if part(a) {
        return Ways(vec![vec![(nb, na)]]);
    }
    let question = (a, b).min((nb, na));
    if let Some(ways) = known.get(&question) {
        return ways.clone();
    }
    let mut go = |a, b| within(semantics, node, a, b, below, known);
    let forward = split(semantics, node, a, b, &mut go);
    let ways = forward.or(|| split(semantics, node, nb, na, &mut go));
    known.insert(question, ways.clone());
    ways
}

/// Some of the formulas asked about at one place.
type Set = [u64; WIDTH];

fn meet(a: &Set, b: &Set) -> bool {
    a.iter().zip(b).any(|(a, b)| a & b != 0)
}

/// Per formula, a set of others.
type Rows = Vec<(usize, Set)>;

/// The ways to imply one kind of edit. A part has two sides, itself and its
/// negation, so there are four.
#[derive(Debug, Default)]
struct Kind {
    /// Per side, the formulas of which one is enough when it implies it.
    one: [Set; 4],
    /// Two sides, and per formula that implies the first, those of which one
    /// has to imply the second.
    two: Vec<(usize, usize, Rows)>,
    /// Whether it is implied whatever the parts are.
    always: bool,
}

/// The families at one place that known formulas imply.
#[derive(Debug, Default)]
pub(super) struct Families {
    /// The formulas asked whether they imply a part.
    asked: Vec<Ref>,
    index: HashMap<Ref, usize>,
    kinds: Vec<Kind>,
    /// Per part, which of `asked` imply it.
    parts: HashMap<Ref, Set>,
}

impl Families {
    /// The formulas that [`Families::implied`] asks about, by index.
    pub(super) fn asked(&self) -> &[Ref] {
        &self.asked
    }

    /// Adds a kind of edit, which each of `ways` implies, as the next one.
    /// A way that needs more than two implications is left out.
    pub(super) fn push<'a>(&mut self, ways: impl Iterator<Item = &'a Vec<Need>>) {
        let mut kind = Kind::default();
        for way in ways {
            let mut needs: Vec<(usize, usize)> = Vec::new();
            for &(by, part) in way {
                let i = *self.index.entry(by).or_insert(self.asked.len());
                if i == self.asked.len() {
                    self.asked.push(by);
                }
                let side = 2 * usize::from(part.index() == SECOND) + usize::from(part.negated());
                needs.push((side, i));
            }
            needs.sort_unstable();
            needs.dedup();
            if needs.iter().any(|n| n.1 >= 64 * WIDTH) {
                continue;
            }
            match needs[..] {
                [] => kind.always = true,
                [(side, i)] => kind.one[side][i / 64] |= 1 << (i % 64),
                [(s, i), (t, j)] => {
                    let at = kind.two.iter().position(|two| (two.0, two.1) == (s, t));
                    let at = at.unwrap_or_else(|| {
                        kind.two.push((s, t, Vec::new()));
                        kind.two.len() - 1
                    });
                    let rows = &mut kind.two[at].2;
                    let row = rows.iter().position(|row| row.0 == i);
                    let row = row.unwrap_or_else(|| {
                        rows.push((i, Set::default()));
                        rows.len() - 1
                    });
                    rows[row].1[j / 64] |= 1 << (j % 64);
                }
                _ => {}
            }
        }
        self.kinds.push(kind);
    }

    /// Whether the edit of `kind` with the parts `a` and `b` is implied.
    /// `below` says whether the formula asked about at an index implies a
    /// part.
    pub(super) fn implied(
        &mut self,
        kind: usize,
        a: Ref,
        b: Ref,
        below: &mut impl FnMut(usize, Ref) -> bool,
    ) -> bool {
        let Families {
            asked,
            kinds,
            parts,
            ..
        } = self;
        let asked = asked.len().min(64 * WIDTH);
        let sides = [a, a.flip(true), b, b.flip(true)];
        let mut by = |side: usize| -> Set {
            *parts.entry(sides[side]).or_insert_with(|| {
                let mut set = Set::default();
                for i in (0..asked).filter(|&i| below(i, sides[side])) {
                    set[i / 64] |= 1 << (i % 64);
                }
                set
            })
        };
        let kind = &kinds[kind];
        kind.always
            || (0..4).any(|s| kind.one[s] != Set::default() && meet(&kind.one[s], &by(s)))
            || kind.two.iter().any(|(s, t, rows)| {
                let first = by(*s);
                let mut second = None;
                (rows
                    .iter()
                    .filter(|(i, _)| first[i / 64] >> (i % 64) & 1 == 1))
                .any(|(_, needs)| meet(needs, second.get_or_insert_with(|| by(*t))))
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_deep_context_asks_few_questions() {
        // `(x & x) & …` against `x | (x | … | hole)`, where a step goes down
        // either side.
        const DEEP: usize = 30;
        let x = Ref::new(0);
        let node = |r: Ref| match r.index() {
            0 => Some(Node::Atom(0)),
            i if i <= DEEP => Some(Node::And(Ref::new(i - 1), x)),
            i if i >= level(0).index() => Some(match i - level(0).index() {
                i if i + 1 == DEEP => Node::And(Ref::new(FIRST).flip(true), x),
                i => Node::And(level(i + 1), x),
            }),
            _ => None,
        };
        let mut asked = 0;
        let (a, b) = (Ref::new(DEEP), level(0).flip(true));
        let ways = ways(Semantics::Infinite, &node, a, b, &mut |_, _| {
            asked += 1;
            assert!(asked < 100_000);
            false
        });
        assert!(ways.0.contains(&vec![(x, Ref::new(FIRST))]), "{ways:?}");
    }
}
