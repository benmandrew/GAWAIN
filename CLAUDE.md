# GAWAIN

GAWAIN (Genetic Algorithm for Weakening Against Implementations under NSGA-II) weakens a specification against a model by genetic search, in Rust. `PLAN.md` holds the goal and the open tasks only. The oracle design is in `docs/dev/oracle-performance.md`, the search loop and output gate in `docs/dev/search.md`, the evaluation and its results in `docs/dev/evaluation.md`, the exact solver for the closest repairs in `docs/dev/exact.md`, the benchmark sources in `bench/notes/sources.md`, and the Lean proofs of the operator orders and rule soundness in `proofs/README.md`.

## Decisions

- PEREDUR's core (formulas, operators, model-counting similarity, NSGA-II) is rewritten in Rust here, never linked.
- Every back end (nuXmv, SPIN, the explicit Kripke product, TAPAAL, trace sets) sits behind one `Backend` interface, under the tiered cache of `docs/dev/oracle.md`. The search is feasible only with that cache.
- A repair is any φ' with M ⊨ φ', non-trivial on M (not valid modulo I, not true at the initial state alone) and close to φ; φ ⇒ φ' is not required. The output gate drops a candidate that Spot proves implies ¬φ, unless Spot proves φ unsatisfiable, keeps one front over all repairs (r drops only when another repair strictly implies it at no greater share), and flags each that Spot proves a weakening ("The output gate" in `docs/dev/search.md`). Weakening mode, which enforced φ ⇒ φ' and demoted other holders, was removed on 2026-11-30, and every earlier result in `docs/dev/` was measured in it ("Repair mode" in `docs/dev/search.md`).
- When a task finishes, move its result into the matching note in `docs/dev/` or `bench/notes/` and delete it from `PLAN.md`.

## Rust code standards

- **Minimal.** Write only what a current caller or test needs. Do not port PEREDUR code ahead of its first use, and add no option, feature flag or abstraction without a second use.
- **Tested.** Every module has unit tests. Every path that reaches an external tool (SPIN, nuXmv, Spot) has an end-to-end test under `tests/` that runs the real tool. A test skips with a printed reason when the tool is not on `PATH`, and never passes silently.
- **Documented.** `#![deny(missing_docs)]` holds in the crate root. Every module has a `//!` header saying what it is for. Design reasons that span modules go in `docs/dev/`.
- `cargo fmt`, `cargo clippy --all-targets -- -D warnings`, `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps` and `cargo test` are clean before every commit.
- The pre-commit hook in `.githooks/` runs `cargo fmt --check` and clippy. Enable it once per clone with `git config core.hooksPath .githooks`. CI (`.github/workflows/ci.yml`) runs those two, the doc build and the tests inside `nix develop`.

## Running tools

- `flake.nix` pins every dependency: the Rust toolchain, Spot 2.15.1 (built from source, as nixpkgs lacks it), SPIN, nuXmv, gcc and Python. Run cargo, tests and benchmarks inside `nix develop`, wrapped in the limits below. av2 and av3 have no nix, so remote runs use the binaries in `~/.local/bin`.
- Every tool launch, including cargo, goes through `systemd-run --user --scope -q -p MemoryMax=<n>G -p MemorySwapMax=0 nice -n 10 timeout <s> …`, so a runaway process cannot kill the terminal. Run at most 6 at once locally.
- Expensive runs go to `ssh av2` or `ssh av3` (32 cores and 125 GB each). Never use av1. The home directory is not shared: rsync inputs to `~/aragon/` and copy the results back. spin and nuXmv are in `~/.local/bin` there.
- Agents working in a worktree do not edit `PLAN.md`; the main session keeps the task list, so parallel branches do not conflict on it.
- `bench/data/` is gitignored, so a worktree lacks it and data tests skip there. Link it first: `ln -s ~/projects/aragon/bench/data bench/data`.
- Atoms are tied to the model, so a cache key that renames atoms is unsound here, unlike in PEREDUR.
