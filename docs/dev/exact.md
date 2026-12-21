# The closest repairs, exactly

The genetic search returns the best repairs it met, and nothing says how far they are from the best there are. The solver in `src/exact/` finds the least *edit cost* at which φ has a repair on M, and returns every strongest repair at that cost. It also proves that no formula of *linear temporal logic* (LTL) over the atoms, of any size, is a repair at a lower cost.

## The problem

A *repair* of φ on M is a formula φ' with M ⊨ φ' that is not *trivial*. A trivial formula is one that the first letter of a run settles, meaning that every letter that can start a run of M implies it ("The output gate" in `search.md`). Where the solver does not know the initial letters, only a formula that holds on every word counts as trivial, and the row says `"init":false`.

Nothing relates φ' to φ by implication. Many faults leave a formula that the intended one neither implies nor follows from. If `G(a -> F b)` was written with the wrong atom, as `G(a -> F c)`, the repair is neither weaker nor stronger than φ.

**Why closeness is counted in edits.** A distance that counts the words on which φ and φ' differ always prefers a weakening. For any ψ that holds on M, φ ∨ ψ holds too, and it differs from φ only on words where ψ also does (`or_closer` in `proofs/Gawain/Optimal.lean`). A repair that swaps one atom would then lose to a disjunction that lists the failures. Strength alone has no best repair either. Any repair that accepts an ultimately periodic word outside M can be strengthened by excluding that word (`no_strongest`).

**The order.** The solver ranks repairs by edit cost first and by strength second. Finitely many formulas have a given cost, so there is always a least cost with a repair, and strongest repairs at that cost. The repairs of one cost form a *tier*. Later tiers hold the repairs that no repair of a lower cost implies.

**Edit cost.** A formula is read as a tree whose negations are signs on its nodes. The operands of `&`, `|`, and `<->` have no order. The edit cost of φ' is the least sum of the moves that turn φ into it:

| Move | Cost |
|---|---|
| Add or remove a negation | 1 |
| Replace an atom by another | 1 |
| Replace an operator by another with as many operands | 1 |
| Add or remove `X`, `F`, or `G` | 1 |
| Add or remove a two-operand operator together with one operand, an atom | 2 |

A longer operand comes or goes one symbol at a time, so it costs its size. No move writes `true` or `false`, because `a | false` would otherwise drop a conjunct for 1. Every formula has an equivalent one without constants over the same atoms (`plain_form` in `proofs/Gawain/Edits.lean`), and every such formula has a cost from φ (`exists_tcost`), so the order leaves out no meaning. Atoms outside the given ones would not lower any cost (`chain_over`).

**What the answer claims.** With `"status":"exact"` and `"cost":c`, every formula over the atoms with a cost below c fails on M or is trivial, and each repair of cost c is implied by a member of the first tier (`answer_is_global`). The claim covers all LTL formulas over the given atoms, on infinite words and on finite ones. That the Rust code establishes the premises of the Lean theorem is tested and not proved, and on a model it rests on the verdicts of the back end.

## How the solver works

**Edits of the parts.** An edit of a formula is an edit of each operand, with the operator kept, replaced, or taken away, or something put above it. `src/exact/edits.rs` lists the formulas of cost c by this rule, from the edits of the subformulas of φ at lower costs, stored once per meaning. A formula of cost c is evaluated from the values of its parts, and built only when it passes the two filters below. `edits_are_reached` in `proofs/Gawain/Edits.lean` proves that the rule lists a formula for every meaning that chains of moves reach, at no greater cost. The tests compare it with `src/exact/ball.rs`, which applies the moves one by one.

**Known runs first.** Each formula is evaluated on the runs of M seen so far, packed into machine words (`src/exact/words.rs`). Most formulas fail on one of them and never reach the model checker.

**Families of implied formulas.** A repair found earlier rules out every formula that it implies, and this is told before the formula is built. An edit at one place of φ is a context with a hole, and going down the context turns *r implies the edit* into what r asks of the parts of the edit (`src/exact/families.rs`). The answer for one part then serves every edit that has it. The 64 repairs that ruled out the most formulas so far are asked in this way, as bit sets.

**Strongest first.** What remains is taken in batches of 8,192 and ordered by how many of 512 sample words each formula accepts. The solver takes the strongest candidate, skips it when a repair found earlier implies it, and otherwise asks whether M satisfies it. A *no* comes with a run of M, which refutes other candidates too. The members of a tier are compared once more at its end, since a later batch can hold a stronger one.

**Implication.** The rules of `src/exact/implies.rs` first try to prove an implication from the operators at the roots and the answers for their operands. `src/exact/tableau.rs` decides the rest in process. A question with many atoms and temporal nodes is first cut to its upper 7 and the deeper parts are read as atoms, which can prove an implication but never refute one. Above 14 atoms and temporal nodes the question goes to Spot. On RERS models at most one input or output holds at a time, and implication is decided over the words that respect this.

**Undecided questions.** A formula on which the back end gives no verdict is counted in `undecided`. When such a formula is as cheap as the first repair or cheaper, the row's `status` is `bracket`: its members are still repairs, but a better one can be among the undecided.

```
exact --dir DIR --name NAME [--table FILE] [--tiers N] [--cost MAX] [--budget SECS] [--timeout SECS]
```

`tests/exact.rs` compares the tableau with Spot on 600 random implications for each kind of word, and runs the solver with every back end.

## Limits

- The least edit cost is a fact about formulas as written. Two spellings of φ can have different closest repairs.
- Strong next has no node of its own: `X[!] a` is read as `!X !a`, so changing it to a weak next costs 2.
