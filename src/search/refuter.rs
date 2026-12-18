//! The output gate's implication calls, with words tried before Spot.
//!
//! A word that satisfies ψ and violates χ refutes ψ ⇒ χ. A [`Refuter`]
//! holds such words for one gate: the random ones of [`Words`], then those
//! of each implication that Spot refutes (`oracle::witness`). The gate's
//! maximality step and its climb send a pair to Spot only when every word
//! held agrees with it. A word never proves a pair, so every "implied" is
//! still Spot's, and a pair a word refutes is one Spot refutes too, or
//! leaves undecided, which reads the same.
//!
//! The words are lassos under LTL and finite words under LTLf. The two are
//! never mixed: `G F a -> F G a` holds on every finite word and fails on a
//! lasso that alternates `a`. See "Words before Spot" in
//! `docs/dev/search.md`.

use std::collections::BTreeSet;
use std::sync::Arc;

use crate::ltl::Formula;
use crate::oracle::process::Limits;
use crate::oracle::{
    implications_each, implications_with_witnesses, Packed, Program, Semantics, Words,
};

/// The seed of the random words and of the walks that draw witnesses. The
/// words only decide which pairs go to Spot, so any fixed seed does.
const SEED: u64 = 0x5EED;

/// The words of one gate, over a fixed list of atoms.
pub(super) struct Refuter {
    semantics: Semantics,
    atoms: Vec<Arc<str>>,
    words: Vec<Packed>,
    rng: u64,
    /// Whether words are used at all. The tests turn them off to get the
    /// plain gate to compare with.
    enabled: bool,
    stack: Vec<u64>,
}

impl Refuter {
    /// The random words over `atoms`, which must hold every atom of the
    /// formulas asked about later.
    pub(super) fn new(atoms: BTreeSet<Arc<str>>, semantics: Semantics, enabled: bool) -> Self {
        let atoms: Vec<Arc<str>> = atoms.into_iter().collect();
        let words = match (enabled, semantics) {
            (false, _) => Vec::new(),
            (true, Semantics::Infinite) => {
                Words::sample(atoms.iter().cloned(), SEED).packed(&atoms)
            }
            (true, Semantics::Finite) => {
                Words::sample_finite(atoms.iter().cloned(), SEED).packed(&atoms)
            }
        };
        Refuter {
            semantics,
            atoms,
            words,
            rng: SEED,
            enabled,
            stack: Vec::new(),
        }
    }

    /// The words held that satisfy `formula`.
    pub(super) fn satisfying(&mut self, formula: &Formula) -> Vec<Packed> {
        let program = Program::new(formula, &self.atoms);
        (self.words.iter())
            .filter(|w| program.satisfies(w, &mut self.stack))
            .cloned()
            .collect()
    }

    /// Whether `formula` fails on one of `words`, so that no formula that
    /// all of them satisfy implies it.
    pub(super) fn refutes(&mut self, words: &[Packed], formula: &Formula) -> bool {
        if words.is_empty() {
            return false;
        }
        let program = Program::new(formula, &self.atoms);
        (words.iter()).any(|w| !program.satisfies(w, &mut self.stack))
    }

    /// Whether Spot proves each pair (ψ, χ), in one exec, and the error of a
    /// batch that failed and was retried one pair per exec. With `witness`,
    /// the words of the refuted pairs are kept and also returned.
    pub(super) fn ask(
        &mut self,
        pairs: &[(&Formula, &Formula)],
        witness: bool,
        limits: Limits,
    ) -> (Vec<bool>, Vec<Packed>, Option<String>) {
        if self.enabled && witness {
            let asked = implications_with_witnesses(
                pairs,
                self.semantics,
                &self.atoms,
                &mut self.rng,
                limits,
            );
            if let Ok((proved, found)) = asked {
                self.words.extend(found.iter().cloned());
                return (proved, found, None);
            }
        }
        let (proved, error) = implications_each(pairs, self.semantics, limits);
        (proved, Vec::new(), error)
    }
}

/// Which of a [`Refuter`]'s words satisfy each formula of a fixed list, one
/// bit per word, for pairs among them.
pub(super) struct Prints<'a> {
    formulas: &'a [Formula],
    programs: Vec<Program>,
    bits: Vec<Vec<u64>>,
    /// The words already in `bits`.
    read: usize,
}

impl<'a> Prints<'a> {
    pub(super) fn new(formulas: &'a [Formula], refuter: &Refuter) -> Self {
        Prints {
            formulas,
            programs: (formulas.iter())
                .map(|f| Program::new(f, &refuter.atoms))
                .collect(),
            bits: vec![Vec::new(); formulas.len()],
            read: 0,
        }
    }

    /// For each pair (i, j), whether formula i is proved to imply formula j,
    /// with the number of pairs that went to Spot and the error of a failed
    /// batch. The words of the pairs refuted join `refuter`.
    pub(super) fn ask(
        &mut self,
        pairs: &[(usize, usize)],
        refuter: &mut Refuter,
        limits: Limits,
    ) -> (Vec<bool>, usize, Option<String>) {
        for (k, word) in refuter.words.iter().enumerate().skip(self.read) {
            for (program, bits) in self.programs.iter().zip(&mut self.bits) {
                if k % 64 == 0 {
                    bits.push(0);
                }
                let holds = program.satisfies(word, &mut refuter.stack);
                bits[k / 64] |= u64::from(holds) << (k % 64);
            }
        }
        self.read = refuter.words.len();
        let open: Vec<usize> = (0..pairs.len())
            .filter(|&k| {
                let (i, j) = pairs[k];
                (self.bits[i].iter().zip(&self.bits[j])).all(|(a, b)| a & !b == 0)
            })
            .collect();
        let asked: Vec<(&Formula, &Formula)> = (open.iter())
            .map(|&k| (&self.formulas[pairs[k].0], &self.formulas[pairs[k].1]))
            .collect();
        let (answers, _, error) = refuter.ask(&asked, true, limits);
        let mut proved = vec![false; pairs.len()];
        for (&k, answer) in open.iter().zip(answers) {
            proved[k] = answer;
        }
        (proved, open.len(), error)
    }
}

#[cfg(test)]
mod tests {
    use std::process::Command;
    use std::time::Duration;

    use super::*;
    use crate::ltl::tests::f;
    use crate::ltl::{BinaryOp, UnaryOp};
    use crate::search::{maximal_set, Rng};

    const LIMITS: Limits = Limits {
        timeout: Duration::from_secs(60),
        memory_bytes: 2 << 30,
    };

    fn refuter(semantics: Semantics) -> Refuter {
        let atoms = ["a", "b", "c"].into_iter().map(Arc::from).collect();
        Refuter::new(atoms, semantics, true)
    }

    /// Whether the random words alone refute ψ ⇒ χ.
    fn refuted(semantics: Semantics, psi: &str, chi: &str) -> bool {
        let mut refuter = refuter(semantics);
        let words = refuter.satisfying(&f(psi));
        refuter.refutes(&words, &f(chi))
    }

    #[test]
    fn each_semantics_is_refuted_by_its_own_words() {
        let (infinite, finite) = (Semantics::Infinite, Semantics::Finite);
        // Valid on finite words, where both say that a holds at the end.
        assert!(refuted(infinite, "G F a", "F G a"));
        assert!(!refuted(finite, "G F a", "F G a"));
        // Valid on infinite words; X is weak at the end of a finite one.
        assert!(!refuted(infinite, "X a", "F a"));
        assert!(refuted(finite, "X a", "F a"));
        // A valid pair is refuted under neither.
        assert!(!refuted(infinite, "G a", "a"));
        assert!(!refuted(finite, "G a", "a"));
    }

    #[test]
    fn a_word_refutes_only_what_fails_on_it() {
        let mut refuter = refuter(Semantics::Finite);
        // a then b: one word of a & X b.
        let word = [Packed::from_words(2, 2, vec![0b01, 0b10, 0])];
        assert!(refuter.refutes(&word, &f("G a")));
        assert!(!refuter.refutes(&word, &f("F b")));
        assert!(!refuter.refutes(&[], &f("G a")));
    }

    fn formula(rng: &mut Rng, depth: usize) -> Formula {
        const UNARY: [UnaryOp; 4] = [
            UnaryOp::Not,
            UnaryOp::Next,
            UnaryOp::Eventually,
            UnaryOp::Globally,
        ];
        const BINARY: [BinaryOp; 4] = [
            BinaryOp::And,
            BinaryOp::Or,
            BinaryOp::Until,
            BinaryOp::WeakUntil,
        ];
        if depth == 0 {
            return Formula::atom(["a", "b", "c"][rng.below(3)]);
        }
        let child = formula(rng, depth - 1);
        match rng.below(2) {
            0 => Formula::unary(UNARY[rng.below(4)], child),
            _ => Formula::binary(BINARY[rng.below(4)], child, formula(rng, depth - 1)),
        }
    }

    /// Checks that the maximal sets of `formulas` with the words and from
    /// every pair by Spot alone are the same. Returns the pairs that Spot
    /// proved, that a word refuted, and that still went to Spot.
    fn check(formulas: &[Formula], shares: &[Option<f64>], semantics: Semantics) -> [usize; 3] {
        let n = formulas.len();
        let all: Vec<(&Formula, &Formula)> = (formulas.iter())
            .flat_map(|a| formulas.iter().map(move |b| (a, b)))
            .collect();
        let (proved, error) = implications_each(&all, semantics, LIMITS);
        assert_eq!(error, None);
        let plain = maximal_set(n, shares, |pairs| {
            pairs.iter().map(|&(i, j)| proved[i * n + j]).collect()
        });
        let atoms = formulas.iter().flat_map(Formula::atoms).collect();
        let mut refuter = Refuter::new(atoms, semantics, true);
        let mut prints = Prints::new(formulas, &refuter);
        let (mut refuted, mut sent) = (0, 0);
        let kept = maximal_set(n, shares, |pairs| {
            let (answers, asked, error) = prints.ask(pairs, &mut refuter, LIMITS);
            assert_eq!(error, None);
            for (&(i, j), &answer) in pairs.iter().zip(&answers) {
                assert_eq!(answer, proved[i * n + j], "{} => {}", all[i].1, all[j].1);
            }
            sent += asked;
            refuted += pairs.len() - asked;
            answers
        });
        assert_eq!(kept, plain, "{formulas:?}");
        [proved.iter().filter(|&&p| p).count(), refuted, sent]
    }

    #[test]
    fn the_words_leave_the_maximal_set_unchanged() {
        for (semantics, tools) in [
            (Semantics::Infinite, ["ltlfilt", "ltl2tgba"]),
            (Semantics::Finite, ["ltlfilt", "ltlf2dfa"]),
        ] {
            let missing = |tool: &&str| Command::new(tool).arg("--version").output().is_err();
            if let Some(tool) = tools.iter().find(|t| missing(t)) {
                eprintln!("skipping the maximal sets under {semantics:?}: {tool} not on PATH");
                continue;
            }
            let mut rng = Rng::new(5);
            let mut total = [0; 3];
            for _ in 0..12 {
                // Strengthenings and weakenings of one formula give chains.
                let mut formulas = vec![formula(&mut rng, 3)];
                while formulas.len() < 20 {
                    let of = formulas[rng.below(formulas.len())].clone();
                    let op = [BinaryOp::And, BinaryOp::Or][rng.below(2)];
                    let depth = rng.below(3);
                    formulas.push(Formula::binary(op, of, formula(&mut rng, depth)));
                }
                let shares = vec![Some(0.0); formulas.len()];
                let counts = check(&formulas, &shares, semantics);
                (total.iter_mut().zip(counts)).for_each(|(t, c)| *t += c);
            }
            let [proved, refuted, sent] = total;
            eprintln!("{semantics:?}: {proved} proved, {refuted} refuted, {sent} sent to Spot");
            assert!(proved > 200 && refuted > sent, "{total:?}");
        }
    }
}
