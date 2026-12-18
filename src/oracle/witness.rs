//! Witness words for refuted implications, for the output gate.
//!
//! Spot decides ψ ⇒ φ by building an automaton of ψ ∧ ¬φ
//! ([`implications`](super::implications)). When the pair is refuted that
//! automaton accepts something. [`implications_with_witnesses`] returns a
//! few of its words with the verdicts. Each is a word of ψ, so a later
//! candidate c that fails on one is refuted (ψ ⇏ c) without another exec.
//! A word only ever refutes: a pair is proved by Spot alone.
//!
//! Under [`Semantics::Infinite`], `ltl2tgba --format=%w` prints one
//! accepted lasso of each line, or nothing for an empty language, so the
//! exec that decides a batch also gives the words. Under
//! [`Semantics::Finite`] the words cost only a walk over the DOT that
//! `ltlf2dfa` already printed.
//!
//! The MTDFA in DOT has one box per state, pointing at the root of a BDD
//! over the atoms. A BDD path (dotted edge for 0, solid for 1) ends at a
//! terminal: the rejecting sink `0`, the accepting sink `1` (every
//! continuation is accepted), or a box naming the next state, drawn with
//! `peripheries=2` when a word that ends on that letter is accepted.

use std::collections::HashMap;
use std::process::Command;
use std::sync::Arc;

use super::packed::{Packed, MAX_LEN};
use super::process::{self, Limits};
use super::spot::{mtdfa_blocks, pair_lines, parse_mtdfas, stdin, MTDFA_ARGS};
use super::Semantics;
use crate::ltl::{BinaryOp, Formula, Node as Ltl, UnaryOp};

/// The `ltl2tgba` arguments that print one accepted word of each stdin
/// line, or an empty line when it has none. Both switches skip work on an
/// automaton that nobody reads.
const LASSO_ARGS: &[&str] = &["--low", "--any", "--format=%w", "-F", "-"];

/// Words drawn from each refuted LTLf pair.
pub const WITNESSES_PER_PAIR: usize = 4;
/// The longest witness word drawn.
pub const WITNESS_LENGTH: usize = 32;

/// No accepting end within reach.
const FAR: u32 = u32::MAX / 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Node {
    /// The rejecting sink.
    Reject,
    /// The accepting sink: every continuation is accepted.
    Accept,
    /// A BDD node on atom `.0`, with its 0 and 1 children.
    Test(usize, usize, usize),
    /// The next state, and whether a word ending here is accepted.
    Next(usize, bool),
}

/// One MTDFA, read from its DOT.
#[derive(Debug)]
struct Mtdfa {
    initial: usize,
    /// The BDD root of each state.
    roots: Vec<usize>,
    nodes: Vec<Node>,
    /// The fewest letters from each node to an accepted end.
    distance: Vec<u32>,
}

/// The value of `key=` in a DOT attribute list, unquoted.
fn attribute<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let at = [' ', '[']
        .iter()
        .find_map(|c| line.find(&format!("{c}{key}=")))?;
    let rest = &line[at + key.len() + 2..];
    match rest.strip_prefix('"') {
        Some(quoted) => quoted.find('"').map(|end| &quoted[..end]),
        None => Some(&rest[..rest.find([',', ']']).unwrap_or(rest.len())]),
    }
}

fn numbered(name: &str, prefix: char) -> bool {
    name.strip_prefix(prefix)
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// Reads one MTDFA, with each BDD variable an index into `atoms`.
fn parse(dot: &str, atoms: &[Arc<str>]) -> Result<Mtdfa, String> {
    let mut ids: HashMap<&str, usize> = HashMap::new();
    let mut nodes = Vec::new();
    let mut states: HashMap<&str, usize> = HashMap::new();
    let mut edges = Vec::new();
    let mut initial = None;
    for line in dot.lines().map(str::trim) {
        if let Some((from, rest)) = line.split_once(" -> ") {
            let to = rest.split([' ', '[', ';']).next().unwrap_or("");
            if from == "I" {
                initial = Some(to);
            } else {
                edges.push((from, to, !line.contains("style=dotted")));
            }
            continue;
        }
        let name = line.split([' ', '[']).next().unwrap_or("");
        let label = attribute(line, "label").unwrap_or("");
        if numbered(name, 'S') {
            let state = label
                .parse()
                .map_err(|_| format!("state label {label:?}"))?;
            states.insert(name, state);
        } else if numbered(name, 'B') {
            let node = match attribute(line, "shape") {
                Some("square") if label == "0" => Node::Reject,
                Some("square") if label == "1" => Node::Accept,
                Some("box") => Node::Next(
                    label
                        .parse()
                        .map_err(|_| format!("terminal label {label:?}"))?,
                    line.contains("peripheries=2"),
                ),
                _ => {
                    let atom = (atoms.iter().position(|a| **a == *label))
                        .ok_or_else(|| format!("unknown atom {label:?}"))?;
                    Node::Test(atom, usize::MAX, usize::MAX)
                }
            };
            ids.insert(name, nodes.len());
            nodes.push(node);
        }
    }
    let mut roots = vec![usize::MAX; states.len()];
    for (from, to, high) in edges {
        let to = *ids.get(to).ok_or_else(|| format!("edge to {to}"))?;
        if let Some(&state) = states.get(from) {
            *roots.get_mut(state).ok_or("state out of range")? = to;
        } else if let Some(Node::Test(_, low, one)) = ids.get(from).map(|&i| &mut nodes[i]) {
            *if high { one } else { low } = to;
        }
    }
    let initial = *states
        .get(initial.ok_or("no initial state")?)
        .ok_or("unknown initial state")?;
    let complete = |&i: &usize| match nodes.get(i) {
        Some(Node::Test(_, low, one)) => *low < nodes.len() && *one < nodes.len(),
        Some(Node::Next(state, _)) => *state < roots.len(),
        Some(_) => true,
        None => false,
    };
    if !roots.iter().all(complete) || !(0..nodes.len()).all(|i| complete(&i)) {
        return Err("incomplete MTDFA".into());
    }
    // Shortest accepted ends, by relaxation to a fixpoint.
    let mut distance = vec![FAR; nodes.len()];
    loop {
        let mut changed = false;
        for i in 0..nodes.len() {
            let d = match nodes[i] {
                Node::Reject => FAR,
                Node::Accept | Node::Next(_, true) => 1,
                Node::Test(_, low, one) => distance[low].min(distance[one]),
                Node::Next(state, false) => (1 + distance[roots[state]]).min(FAR),
            };
            if d < distance[i] {
                distance[i] = d;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    Ok(Mtdfa {
        initial,
        roots,
        nodes,
        distance,
    })
}

/// SplitMix64, for the walks. Witnesses need variety, not quality.
fn next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Up to `n` accepted words of `m`, each of at most `max_len` letters, as
/// random walks that never leave the states from which the walk can still
/// end accepted in time. An atom the path does not test is drawn at random.
fn words(m: &Mtdfa, n_atoms: usize, n: usize, max_len: usize, rng: &mut u64) -> Vec<Packed> {
    let max_len = max_len.min(MAX_LEN);
    let shortest = m.distance[m.roots[m.initial]] as usize;
    if shortest > max_len {
        return Vec::new();
    }
    let mut found = Vec::with_capacity(n);
    for _ in 0..n {
        let target = shortest.max(1 + (next(rng) % max_len as u64) as usize);
        let mut bits = vec![0u64; n_atoms];
        let mut position = 0;
        let mut state = Some(m.initial);
        while position < target {
            for word in bits.iter_mut() {
                *word |= (next(rng) & 1) << position;
            }
            let Some(at) = state else {
                // Past the accepting sink every letter is accepted.
                position += 1;
                continue;
            };
            let left = (target - position) as u32;
            let mut node = m.roots[at];
            let (to, accepted) = loop {
                match m.nodes[node] {
                    Node::Test(atom, low, one) => {
                        let high = match (m.distance[low] <= left, m.distance[one] <= left) {
                            (true, true) => next(rng) & 1 == 1,
                            (low_ok, _) => !low_ok,
                        };
                        bits[atom] &= !(1 << position);
                        bits[atom] |= u64::from(high) << position;
                        node = if high { one } else { low };
                    }
                    Node::Accept => break (None, true),
                    Node::Next(to, accepted) => break (Some(to), accepted),
                    Node::Reject => unreachable!("a reachable node within the distance"),
                }
            };
            position += 1;
            match to {
                None => state = None,
                Some(to) => {
                    let can_go = m.distance[m.roots[to]] as usize <= target - position;
                    if accepted && !can_go {
                        break;
                    }
                    state = Some(to);
                }
            }
        }
        found.push(Packed::from_words(position, position, bits));
    }
    found
}

/// The letters of a word as `ltl2tgba --format=%w` prints it: a prefix and
/// `cycle{…}`, each letter a conjunction of literals. `None` for any other
/// text, or a word longer than [`MAX_LEN`]. An atom a letter leaves open is
/// drawn at random.
fn lasso(text: &str, atoms: &[Arc<str>], rng: &mut u64) -> Option<Packed> {
    let (prefix, cycle) = text.strip_suffix('}')?.split_once("cycle{")?;
    let mut letters: Vec<&str> = prefix.split(';').collect();
    letters.pop();
    let start = letters.len();
    letters.extend(cycle.split(';'));
    if letters.len() > MAX_LEN {
        return None;
    }
    let mut bits: Vec<u64> = atoms.iter().map(|_| next(rng)).collect();
    for (position, letter) in letters.iter().enumerate() {
        let letter: Formula = letter.trim().parse().ok()?;
        let mut open = vec![&letter];
        while let Some(literal) = open.pop() {
            let (atom, holds) = match literal.node() {
                Ltl::True => continue,
                Ltl::Binary(BinaryOp::And, l, r) => {
                    open.extend([l, r]);
                    continue;
                }
                Ltl::Unary(UnaryOp::Not, atom) => (atom, false),
                _ => (literal, true),
            };
            let Ltl::Atom(name) = atom.node() else {
                return None;
            };
            let word = &mut bits[atoms.iter().position(|a| a == name)?];
            *word &= !(1 << position);
            *word |= u64::from(holds) << position;
        }
    }
    let mask = u64::MAX >> (64 - letters.len());
    bits.iter_mut().for_each(|word| *word &= mask);
    Some(Packed::from_words(letters.len(), start, bits))
}

/// Reads one line `%w` per pair: a pair is proved when its line is empty.
fn parse_lassos(
    stdout: &str,
    n_pairs: usize,
    atoms: &[Arc<str>],
    rng: &mut u64,
) -> Result<(Vec<bool>, Vec<Packed>), String> {
    let proved: Vec<bool> = stdout.lines().map(str::is_empty).collect();
    if proved.len() != n_pairs {
        return Err(format!(
            "ltl2tgba: {} lines for {n_pairs} pairs",
            proved.len()
        ));
    }
    let found = (stdout.lines())
        .filter(|line| !line.is_empty())
        .filter_map(|line| lasso(line, atoms, rng))
        .collect();
    Ok((proved, found))
}

/// For each pair (ψ, φ), whether Spot proved ψ ⇒ φ under `semantics`, as
/// [`implications`](super::implications) decides it, and words of ψ ∧ ¬φ
/// from the pairs that Spot refuted, all in one exec. Under LTLf that is
/// the same `ltlf2dfa` exec, with up to [`WITNESSES_PER_PAIR`] words a pair
/// of at most [`WITNESS_LENGTH`] positions. Under LTL it is `ltl2tgba`,
/// which prints one lasso a pair and takes about as long as `ltlfilt`. Each
/// word is packed over `atoms`, which must hold every atom of the pairs.
/// `rng` seeds the free choices. An `Err` is "unknown" for the whole batch,
/// as there.
pub(crate) fn implications_with_witnesses(
    pairs: &[(&Formula, &Formula)],
    semantics: Semantics,
    atoms: &[Arc<str>],
    rng: &mut u64,
    limits: Limits,
) -> Result<(Vec<bool>, Vec<Packed>), String> {
    let lines = pair_lines(pairs);
    if lines.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let (tool, args) = match semantics {
        Semantics::Infinite => ("ltl2tgba", LASSO_ARGS),
        Semantics::Finite => ("ltlf2dfa", &MTDFA_ARGS[..]),
    };
    let mut command = Command::new(tool);
    command.args(args);
    let output =
        process::run(&mut command, &stdin(&lines)?, limits).map_err(|e| format!("{tool}: {e}"))?;
    if output.status.code() != Some(0) {
        return Err(format!("{tool}: {}", output.stderr.trim()));
    }
    if semantics == Semantics::Infinite {
        return parse_lassos(&output.stdout, pairs.len(), atoms, rng);
    }
    let proved = parse_mtdfas(&output.stdout, pairs.len())?;
    let mut found = Vec::new();
    for (block, &proved) in mtdfa_blocks(&output.stdout).zip(&proved) {
        if !proved {
            let m = parse(block, atoms)?;
            found.extend(words(
                &m,
                atoms.len(),
                WITNESSES_PER_PAIR,
                WITNESS_LENGTH,
                rng,
            ));
        }
    }
    Ok((proved, found))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::oracle::Program;

    fn f(text: &str) -> Formula {
        text.parse().unwrap()
    }

    fn have_ltlf2dfa(test: &str) -> bool {
        let found = Command::new("ltlf2dfa").arg("--version").output().is_ok();
        if !found {
            eprintln!("skipping {test}: ltlf2dfa not on PATH");
        }
        found
    }

    const LIMITS: Limits = Limits {
        timeout: std::time::Duration::from_secs(30),
        memory_bytes: 1 << 30,
    };

    #[test]
    fn refuted_pairs_give_words_of_the_left_side_that_fail_the_right() {
        if !have_ltlf2dfa("refuted_pairs_give_words_of_the_left_side_that_fail_the_right") {
            return;
        }
        let atoms: Vec<Arc<str>> = ["a", "b", "c"].into_iter().map(Arc::from).collect();
        let pairs = [
            (f("a U (b & X c)"), f("F c")),
            (f("G a & F b"), f("a")),
            (f("a U (b & X c)"), f("G a")),
            (f("F (a & b)"), f("F c")),
        ];
        let pairs: Vec<(&Formula, &Formula)> = pairs.iter().map(|(p, q)| (p, q)).collect();
        let mut rng = 7;
        let (proved, words) =
            implications_with_witnesses(&pairs, Semantics::Finite, &atoms, &mut rng, LIMITS)
                .unwrap();
        // X is weak, so a U (b & X c) holds on a word ending at b.
        assert_eq!(proved, [false, true, false, false]);
        assert_eq!(words.len(), 3 * WITNESSES_PER_PAIR);
        let mut stack = Vec::new();
        for (k, (psi, phi)) in [
            (0, (&pairs[0].0, &pairs[0].1)),
            (1, (&pairs[2].0, &pairs[2].1)),
            (2, (&pairs[3].0, &pairs[3].1)),
        ] {
            let both = Program::new(
                &Formula::binary(
                    crate::ltl::BinaryOp::And,
                    (*psi).clone(),
                    Formula::unary(crate::ltl::UnaryOp::Not, (*phi).clone()),
                ),
                &atoms,
            );
            for word in &words[k * WITNESSES_PER_PAIR..(k + 1) * WITNESSES_PER_PAIR] {
                assert!(both.satisfies(word, &mut stack), "{word:?}");
            }
        }
    }

    #[test]
    fn refuted_ltl_pairs_give_a_lasso_of_the_left_side_that_fails_the_right() {
        if Command::new("ltl2tgba").arg("--version").output().is_err() {
            eprintln!(
                "skipping refuted_ltl_pairs_give_a_lasso_of_the_left_side_that_fails_the_right: \
                 ltl2tgba not on PATH"
            );
            return;
        }
        // Spot needs `a[0]` quoted.
        let atoms: Vec<Arc<str>> = ["a[0]", "b", "c"].into_iter().map(Arc::from).collect();
        let pairs = [
            (f("G F \"a[0]\" & G F !\"a[0]\""), f("F G b")),
            (f("G \"a[0]\" & F b"), f("\"a[0]\"")),
            (f("X X c"), f("c")),
            (f("\"a[0]\" U (b & X c)"), f("F c")),
            (f("true"), f("G !(b & \"a[0]\")")),
        ];
        let pairs: Vec<(&Formula, &Formula)> = pairs.iter().map(|(p, q)| (p, q)).collect();
        let (proved, words) =
            implications_with_witnesses(&pairs, Semantics::Infinite, &atoms, &mut 7, LIMITS)
                .unwrap();
        assert_eq!(proved, [false, true, false, true, false]);
        assert_eq!(words.len(), 3);
        let mut stack = Vec::new();
        for ((psi, phi), word) in [pairs[0], pairs[2], pairs[4]].into_iter().zip(&words) {
            assert!(Program::new(psi, &atoms).satisfies(word, &mut stack));
            assert!(!Program::new(phi, &atoms).satisfies(word, &mut stack));
        }
    }

    #[test]
    fn the_lasso_parser_reads_cubes_and_rejects_the_rest() {
        let atoms: Vec<Arc<str>> = ["a", "b"].into_iter().map(Arc::from).collect();
        let mut stack = Vec::new();
        let word = lasso("a & !b; 1; cycle{!a & b; a}", &atoms, &mut 3).unwrap();
        for text in ["a & !b", "X X (!a & b)", "X X X a", "X X G F (!a & b)"] {
            assert!(
                Program::new(&f(text), &atoms).satisfies(&word, &mut stack),
                "{text}"
            );
        }
        for bad in ["", "a; b", "cycle{a | b}", "cycle{d}"] {
            assert!(lasso(bad, &atoms, &mut 3).is_none(), "{bad:?}");
        }
        assert!(lasso(&format!("{}cycle{{a}}", "a; ".repeat(64)), &atoms, &mut 3).is_none());
    }

    #[test]
    fn the_parser_reads_states_tests_and_terminals() {
        // a U b with weak next: state 0 tests a then b.
        let dot = r#"digraph mtdfa {
  I [label="", style=invis, width=0];
  S0 [shape=box, style="filled,rounded", label="0", tooltip="[0]"];
  B5 [shape=circle, style=filled, label="b", tooltip="bdd(5)"];
  B4 [shape=circle, style=filled, label="a", tooltip="bdd(4)"];
  B0 [shape=square, style=filled, label="0", tooltip="bdd(0)" ];
  B1 [shape=square, style=filled, label="1", tooltip="bdd(1)" , peripheries=2];
  B3 [shape=box, style="filled,rounded", label="0", tooltip="bdd(3)=term(0)=[0]"];
  I -> S0 [tooltip="initial state"]
  S0 -> B5 [tooltip="[0]"];
  B5 -> B4 [style=dotted, tooltip="b=0"];
  B5 -> B1 [style=filled, tooltip="b=1"];
  B4 -> B0 [style=dotted, tooltip="a=0"];
  B4 -> B3 [style=filled, tooltip="a=1"];
}"#;
        let atoms: Vec<Arc<str>> = ["a", "b"].into_iter().map(Arc::from).collect();
        let m = parse(dot, &atoms).unwrap();
        assert_eq!(m.roots, [0]);
        assert_eq!(m.nodes[0], Node::Test(1, 1, 3));
        assert_eq!(m.nodes[1], Node::Test(0, 2, 4));
        assert_eq!(m.nodes[4], Node::Next(0, false));
        assert_eq!(m.distance[0], 1);
        let mut rng = 1;
        let program = Program::new(&f("a U b"), &atoms);
        let mut stack = Vec::new();
        for word in words(&m, atoms.len(), 50, 8, &mut rng) {
            assert!(program.satisfies(&word, &mut stack), "{word:?}");
        }
        assert!(parse(dot, &atoms[..1]).is_err(), "b is not an atom");
    }
}
