# GAWAIN

GAWAIN (Genetic Algorithm for Weakening Against Implementations under NSGA-II) weakens a temporal specification against a model by genetic search. It takes a model M and a linear temporal logic (LTL) property φ that M violates, and searches for weakenings: properties that φ implies and M satisfies, as close to φ as it can find.

## Quickstart

[`examples/ack.smv`](examples/ack.smv) is a nuXmv model on which `G (req -> X ack)` fails. Inside `nix develop`, to weaken it:

```sh
cargo run --release --bin weaken -- --model examples/ack.smv --atoms req,slow,ack,late \
    --ltl 'G (req -> X ack)' --seed 4 --generations 30 --population 40
```

Each `repair` line is one weakening, here `G(req -> F ack)`. `--traces t.trace` replaces `--model` and `--atoms` when M is a set of traces. The header of [`src/main.rs`](src/main.rs) documents every flag, column and exit status.

## Building

[`flake.nix`](flake.nix) pins the toolchain and every solver. With [Nix](https://nixos.org/download/) and flakes enabled:

```sh
nix develop
cargo build --release
cargo test
```

## Documentation

The API reference is published at [benmandrew.com/docs/gawain](https://benmandrew.com/docs/gawain/).

| Link | Description |
|---|---|
| [Report](docs/report.md) | the problem, the approach and the results |
| [Design notes](docs/dev/) | the search, the oracle and the evaluation |
| [Proofs](proofs/README.md) | Lean 4 proofs of the operator orders and rewrite soundness |
