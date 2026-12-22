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

`bench/repair_check.py` repeats the solver's work on trace sets without sharing code with it. It lists every formula up to the reported cost by its own moves, evaluates each on every trace, and leaves implication to Spot. It requires that no cheaper formula is a repair, that the members hold and are not trivial, and that a member implies every other repair of their cost. It found no fault in 414 rows with balls of up to 8,000 formulas (`--sample 350 --trees 8000 --seed 2`), and 23 more were not checked because the ball was larger or Spot gave up. On 24 rows that were altered on purpose, it checked 22 and flagged all of them.

## Planted faults

A repair can only be judged against the formula that was meant. The benchmark starts from a formula ψ that holds on M, and plants one fault in it to give φ. The *recovery* of a method is how often it returns ψ or an equivalent formula. Repairs stronger than ψ can exist, so the tables also count how often a method returns a repair at least as strong as ψ.

The fault classes were fixed before any solver was measured. They follow the [mutation operators for specifications](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=917185) of Black, Okun, and Yesha, and the misconceptions that Greenman et al. found in how people write LTL ([2022](https://arxiv.org/pdf/2211.01677), [2024](https://cs.brown.edu/~tbn/publications/ltlf-misconceptions.pdf)).

| Class | Fault |
|---|---|
| `atom` | An atom in place of another |
| `negate` | A negation too many or too few |
| `boolop` | One of `&`, `\|`, `->`, and `<->` in place of another |
| `tempop` | `F` for `G`, or one of `U`, `W`, and `R` for another |
| `implicit`, `extra` | An `F` or `G` lost, or added |
| `index` | An `X` lost or added |
| `dropcond`, `addcond` | An operand lost, or an atom joined with `&` or `\|` |
| `regroup` | `(a . b) : c` written as `a . (b : c)` |
| `scope` | `op(a . b)` written as `op(a) . b` |
| `exclusive` | `a U b` for `a U (!a & b)`, or the reverse |
| `swap` | The sides of `->` or `U` exchanged |
| `pair` | Two faults of the first nine classes |

On trace sets ψ is the formula that labelled the traces (`trace-sets.md`). On models it is a property that M satisfies and that is not trivial, from the parallel problems of the RERS challenge and the nets of the Model Checking Contest (MCC). A fault is kept when φ fails on M. Each RERS instance has 8 atoms, those of ψ and others drawn at random, and the searches get the same atoms as the solver. The solver and the searches were developed on one split and measured on the other, which share no trace set, no model, and no net at two sizes. The development split has 168 faults on 87 trace sets and 102 on 11 models, and the test split 392 on 146 and 184 on 21. On the test split ψ neither implies φ nor follows from it on 185 of the 576 faults, and it contradicts φ on another 38.

```
bench/repair_sources.py traces SRC
bench/repair_sources.py models > CANDIDATES
exact --dir bench/data/repair --table CANDIDATES --name NAME --cost 0      # for each candidate, into ROWS
bench/repair_sources.py held CANDIDATES ROWS SRC
bench/repair_faults.py SRC/src-traces-dev.tsv bench/data/repair --per-class 12 --seed 1 --split dev > DEV
bench/repair_faults.py SRC/src-traces-test.tsv bench/data/repair --per-class 28 --seed 2 --split test > TEST
bench/repair_faults.py SRC/src-models-dev.tsv bench/data/repair --per-class 70 --drafts 3 --seed 3 --split dev > DRAFTS
bench/repair_faults.py DRAFTS bench/data/repair --per-class 8 --pick ROWS > MODELS    # ROWS: exact --cost 0 on DRAFTS
```

The model faults of the test split take `--per-class 170 --seed 4` and `--per-class 14`. The tables together make `bench/results/repair-faults.tsv`, which the other scripts read by default.

## Results

```
exact --dir bench/data/repair --table bench/results/repair-faults.tsv --name NAME --tiers 2 --budget 20
exact --dir bench/data/repair --table bench/results/repair-faults.tsv --name NAME --tiers 2 --cost 3 --budget 60 --timeout 20
bench/repair_search.py bench/results/repair-faults.tsv --out FILE --arm ga,mutation,ga-tuned --limit 45 --flags '--deadline 30'
bench/repair_score.py bench/results/repair-faults.tsv FILE --exact ROWS > SCORES
bench/repair_stats.py --runs SCORES... > bench/results/repair-runs.csv
bench/repair_stats.py
```

The first two commands run the solver on trace sets and on models. Models take `--flags '--deadline 20 --timeout 15'` in the search. The last command writes `bench/results/repair-summary.csv`, which holds every figure of the tables below, for the test split.

**Optimality.** The solver proves the least edit cost on all 392 trace sets and on 170 of 184 models. One edit is enough on 376 of the trace sets and on 165 of the models, even where the planted fault was larger. The 14 models without a proof are MCC nets with formulas that the back end did not decide in 20 s, or that ran out of the 60 s.

**Time.** The median time to the end of the first tier is 3 ms on trace sets and 0.58 s on models, and the longest times are 2.9 s and 79 s. On models nearly all of it is the model checker. The median trace set needs 16 checks by the back end in two tiers, and the median model 31.

**Against the searches.** `bench/repair_search.py` runs the genetic search and random mutation with the same atoms as the solver. `ga` is the search at its default settings, at the budget of `evaluation.md`. `ga-tuned` adds `--monotone-share 0.75`, the best setting tried on the development split. `mutation` is random mutation at the same budget (`--search random`). `ga` and `mutation` have 30 seeds each, and `ga-tuned` 10. Each rate averages the runs of an instance first and the instances second. The searches do not optimise edit cost, so *least cost* shows how often a search meets one of the solver's first-tier repairs. *ψ first* depends on the order of each list: the solver puts the strongest repair first, and the searches the one most similar to φ.

| Trace sets (392) | ψ first | ψ listed (95% interval) | At least as strong | Least cost | Repairs listed | Time |
|---|---|---|---|---|---|---|
| Solver, first tier | 47.4% | 63.3% (58.4–68.1) | 77.8% | 100% | 2 | 0.003 s |
| `ga-tuned` | 19.3% | 30.5% (26.7–34.5) | 38.0% | 39.9% | 5 | 0.76 s |
| `ga` | 14.6% | 24.7% (21.4–28.1) | 30.4% | 33.0% | 8 | 0.87 s |
| `mutation` | 13.3% | 20.5% (17.4–24.0) | 24.6% | 29.0% | 10.75 | 0.84 s |

| Models (184) | ψ first | ψ listed (95% interval) | At least as strong | Least cost | Repairs listed | Time |
|---|---|---|---|---|---|---|
| Solver, first tier | 23.4% | 40.8% (33.7–48.4) | 80.4% | 99.5% | 2 | 0.58 s |
| `ga-tuned` | 6.4% | 15.6% (12.3–19.0) | 42.9% | 33.8% | 10.25 | 9.8 s |
| `ga` | 8.1% | 14.6% (11.3–18.0) | 36.8% | 30.4% | 15 | 10.6 s |
| `mutation` | 8.4% | 14.5% (11.1–17.8) | 36.0% | 28.9% | 18 | 10.6 s |

The number of repairs and the time are medians. The first two tiers hold ψ on 75% of the trace sets and 45% of the models, and a repair at least as strong as ψ on 97% and 93%. On models the deadline leaves the searches 10 s, which cut many short of 30 generations. Five more seeds of each arm with 60 s of search, the limit of the solver, raise the share of runs that list ψ by 1 to 3 points. Spot left 679 of the comparisons with ψ open among the 235,419 repairs that the searches listed on trace sets, and each counts as a miss.

**Against ATLAS.** [ATLAS](https://doi.org/10.5281/zenodo.14578202) (Zhang et al., ICSE 2025) learns LTL from traces by MaxSAT. In its repair mode it keeps as many edges of the old formula's DAG as it can, then makes the formula as small as it can, within a bound on the nodes.

```
bench/repair_atlas.py FAULTS --atlas ATLAS-main --out FILE [--negatives] [--learn]
```

The script writes that task for each trace set: φ as the old formula, the positive traces, every operator ATLAS has, and the nodes of φ plus 4 as the bound, solved by OpenWBO in 60 s. ATLAS has no finite words, `W`, `R`, or constants, so it takes 211 of the 392 test trace sets. On these it returns ψ on 19.9%, where the solver puts ψ first on 59.2%, and it takes 1.9 s at the median. 45% of its answers are trivial. Its edges have no order, so exchanging the sides of `->` or `U` keeps every edge: ATLAS returns ψ on 16 of the 18 `swap` faults, where the solver's first tier has it on 4, and on none of the 21 `atom` faults, where the first tier has it on all. Given also the negative traces of the set (`--negatives`), which ψ labelled, ATLAS returns ψ on 76.3% and runs out of time on 26; given the same traces ("Negative words" below), the solver puts ψ first on 82.5%. Given the negatives without φ (`--learn`), it returns ψ on 37.0% and runs out of time on 103, at 6 jobs on 20 cores. On the students' answers ATLAS returns ψ on none of the 46 of Little Tricky Logic and the 44 under LTL of FM 2024, and on 6.2% of the 320 it takes of Alloy4Fun at 1 file, where the solver puts ψ first on 21.7%, 34.1%, and 13.8%.

**Incomparable and contradicting faults.** When neither ψ nor φ implies the other, the solver lists ψ on 56.7% of 127 trace sets, against 19.1% for `ga-tuned`. The first tier contains ψ on all 28 trace sets and all 14 models with the fault `atom`, and no search lists it on more than 39.6% and 37.1%. The output gate of the searches drops a repair that contradicts φ ("Overlap with φ" in `search.md`), so they list ψ on none of the 29 trace sets where ψ does.

**Where the searches do better.** On trace sets `ga-tuned` lists ψ more often than the first tier for `addcond` (75.0% against 57.1%) and `exclusive` (68.2% against 42.9%), and on models, in the runs of 60 s, a search is ahead for `addcond`, `exclusive`, `dropcond`, `tempop`, and `regroup`, each on 14 faults. Except for `tempop`, these faults need more than one edit to undo, and a cheaper repair comes first; for `addcond` and `exclusive` it is usually stronger than ψ. The advantage of the solver falls as ψ gets further from φ: on trace sets it lists ψ on 88.8% of the faults where ψ costs 1 edit as written, 43.9% at 2, and 30.3% beyond, where `ga-tuned` has 29.7%.

**Negative words.** A trace set from a learning benchmark also has words that its formula rejects, and ψ labelled them. A model has no such words: they stand for what the user knows. With `exact --negatives on`, a repair has to reject each of them too, and a formula that accepts one is dropped before it is checked, as one that a known run refutes is. ψ is then first on 70.4% of the 392 test trace sets in place of 47.4%, and in the first tier on 73.2%. On 2 no formula up to cost 4 rejects every negative word.

**Spelling.** The edit cost is counted on φ as written. `bench/repair_respell.py bench/results/repair-faults.tsv FLAGS > TABLE` spells each test trace-set φ otherwise with `ltlfilt`, and the solver ran on each table as above. Spot's own printing, with no flags, joins chains of `&` and drops repeated operands and `G G`, which changes the tree of 176 of the 392 φ. ψ is then in the first tier on 61.0% against 63.3%, and every row whose tree is unchanged is as before. Spot's simplified form (`-r`) gives 43.6%, and negation normal form (`--nnf`) 50.8%; against Spot's printing, they change the least cost on 20 and 12 trace sets and whether ψ is in the first tier on 70 and 40. The fault was planted in the spelling of ψ, so the spelling of φ is evidence of what was meant, and rewriting it loses some.

**All atoms on RERS.** `bench/repair_full.py` gives each of the 119 RERS faults every atom of its model, from 10 to 69 with a median of 32. The solver proves the least cost on all 119, and it is the same as with 8 atoms on 117. The median time to the end of the first tier rises from 0.19 s to 0.27 s, and the longest is 59.6 s, nearly all of it in the model checker. On the 81 test faults ψ is in the first tier on 42, against 43 with 8 atoms.

## Several faults and higher costs

```
bench/repair_many.py > MANY
exact --dir bench/data/repair --table MANY --name NAME --tiers 9 --cost 4 --budget 30
bench/repair_many.py --scores SCORES --table MANY
```

`bench/repair_many.py` plants 1 to 4 faults, one after another, in the ψ of each test trace set, from the nine classes that `pair` draws on. The solver had 30 s to list every tier up to cost 4.

| Faults | Instances | ψ and φ apart | ψ in the first tier | ψ in a tier up to cost 4 | A repair at least as strong in the first tier |
|---|---|---|---|---|---|
| 1 | 145 | 44.1% | 81.4% | 82.8% | 95.9% |
| 2 | 146 | 70.5% | 26.7% | 63.7% | 38.4% |
| 3 | 145 | 79.3% | 14.5% | 49.0% | 26.9% |
| 4 | 145 | 92.4% | 9.0% | 48.3% | 11.7% |

*Apart* counts the instances where neither ψ nor φ implies the other, or where they contradict, so a method that only weakens φ would return ψ on at most 7.6% of the instances with 4 faults. The median least cost is 1 for every number of faults, and a cheaper repair that does not imply ψ comes first in most instances, so the first tier falls faster than the tiers up to cost 4.

With `--tiers 9 --cost 4 --budget 90`, cost 4 is finished on all 19 of 30 sampled trace-set faults whose φ has at most 14 nodes, and on 1 of the 11 larger ones. On the larger ones, a tier that is cut short already holds 28 to 17,259 strongest repairs, each of which needs a check and comparisons with the others. On the 184 test models with 120 s, cost 4 is finished on 36, cost 3 on a further 84, and cost 2 on a further 41. A repair at least as strong as ψ is in the first three tiers on 96% of them.

## Students' faults

The planted faults imitate mistakes. Three datasets hold real ones, each giving the intended formula ψ and a student's wrong answer φ. Each instance is a trace set of random words on which ψ holds, plus one word of ψ ∧ ¬φ, so the set refutes φ. An answer that ψ implies holds on every model of ψ, so no repair against a model can find the fault, and it is counted but not written.

```
bench/repair_human.py SHEETS bench/data/human > TABLE
ssconvert -S --export-type=Gnumeric_stf:stf_csv GROUP/GROUP.ods 'SHEETS/GROUP/%s.csv'
bench/repair_human.py SHEETS bench/data/human-fm --source fm > TABLE
bench/repair_alloy.py 9jPK8KBWzjFmBx4Hb.json bench/data/alloy-nN --files N > TABLE
exact --dir bench/data/repair --table TABLE --name NAME --tiers 9 --cost 4 --budget 60
```

- **[Little Tricky Logic](https://zenodo.org/records/16756051).** The English-to-LTL sheets of rounds 2 to 4 (SHEETS is `Little-Tricky-Logic-Coded-Responses_tsv`). Of the 185 answers marked wrong, 43 do not translate, 9 mean what ψ means, and 84 are implied by ψ. 46 distinct instances remain: 29 incomparable with ψ, 9 contradicting it, and 8 where ψ is weaker. Every one of the 180 answers marked correct that translates means what ψ means (`--check`).
- **[FM 2024](https://doi.org/10.5281/zenodo.12770102).** Four groups of students, each answering every prompt in LTL and then in LTLf, where the surveys' `X` is the strong next. Its spreadsheets are exported to CSV first. 56 instances remain, 44 under LTL and 12 under LTLf.
- **[Alloy4Fun](https://doi.org/10.5281/zenodo.4676413).** The Trash LTL exercise, whose hidden answers are not released, so ψ is the student's own later fix: the first submission below a failing one, along `derivationOf`, that passes the same check. `bench/repair_alloy.py` grounds both to propositional LTL over N files, with the signature's facts as an invariant that every word satisfies. All 1,202 passing answers that ground mean what their predicate's first passing answer means (`--check`). 324 instances remain at 1 file and 411 at 2, from 17 predicates.

The searches ran as on the planted faults. At 2 files they stopped at a 30,000 s limit with seeds 1 to 5 of every arm complete, and that row averages those. At 1 file, 5 seeds move each rate by at most 0.5 points from the 30-seed rate. The table gives the share of instances where each method lists ψ: the solver in its first tier or in any tier up to cost 4, and the searches in their output.

| Set | Instances | Solver, first tier | Solver, up to cost 4 | `ga-tuned` | `ga` | `mutation` |
|---|---|---|---|---|---|---|
| Little Tricky Logic | 46 | 21.7% | 60.9% | 6.1% | 7.2% | 6.1% |
| FM 2024 | 56 | 32.1% | 80.4% | 8.6% | 6.6% | 5.7% |
| Alloy4Fun, 1 file | 324 | 18.2% | 50.3% | 8.6% | 10.5% | 10.5% |
| Alloy4Fun, 2 files | 411 | 4.1% | 18.2% | 1.8% | 1.0% | 0.5% |

The solver's answer is a list: its tiers one after another, each strongest first. `bench/repair_rank.py SCORES` gives where ψ stands in it. ψ is in the first 5 places on 45.7% of Little Tricky Logic, 53.6% of FM 2024, 31.2% of Alloy4Fun at 1 file, and 5.1% at 2 files, and the median place where it is listed is 2, 3, 4, and 164.

Every instance finished every tier up to cost 4 with every repair proved. The longest took 5.3 s on Little Tricky Logic, 32 s on FM 2024, and 127 s on Alloy4Fun. On Alloy4Fun the least cost is 1 on 256 of the 324 and 310 of the 411, but ψ moves deeper as files are added: grounding copies a student's single fix once per file, and ψ is in no tier up to cost 4 on 161 instances at 1 file and 336 at 2. A tier holds only the repairs that no cheaper repair implies, so ψ is also missing when a cheaper repair stronger than ψ holds on every word of the set.

**More words.** Each set has 20 random words of ψ. With `--words 200` the instances are the same, and the solver lists ψ up to cost 4 on 87.0% of Little Tricky Logic in place of 60.9%, on 80.4% of FM 2024 as before, and on 54.9% of Alloy4Fun at 1 file in place of 50.3%. ψ is in the first 5 places of the list on 82.6%, 57.1%, and 34.0%. On Little Tricky Logic the 20 words left 12 answers with a cheaper repair stronger than ψ, which the 200 refute: `(F r) & (F !r)`, for one, reaches `r U G !r` in 3 edits.

An unsatisfiable answer makes ¬φ valid, and the overlap rule of the output gate used to drop every candidate. This happens on 7 Little Tricky Logic instances, 5 of FM 2024, and 17 and 7 of Alloy4Fun at 1 and 2 files. The gate now skips the rule when Spot proves φ unsatisfiable ("Overlap with φ" in `search.md`), and the searches were run again on these instances, so the table counts them. Every run then lists a repair on Little Tricky Logic and FM 2024, and `ga-tuned` lists ψ on 17.1% and 4.0% of these instances, averaged over its runs, where the solver lists it on 6 of the 7 Little Tricky Logic ones. On Alloy4Fun no run lists a repair for two answers that are the constant `false`. No search run lists a repair on 4 satisfiable answers of FM 2024 and on the Alloy4Fun answer `e0` either, for a reason not yet found.

## Questions

A tier with several members leaves the choice to the user. With `exact --ask N` the solver asks up to N questions, each a word that some of the first 8 repairs of the list accept and the others reject. ψ answers in the benchmark. A word that ψ accepts joins the runs of M, one that it rejects joins the negative words, and the solver lists the repairs again from cost 0. An answer that agrees with ψ never removes ψ, and it can bring back a repair that a cheaper one hid. The solver stops asking when the list holds one repair.

```
exact --dir bench/data/repair --table bench/results/repair-faults.tsv --name NAME --tiers 2 --budget 20 --ask N
exact --dir bench/data/repair --table TABLE --name NAME --tiers 9 --cost 4 --budget 60 --ask N
```

*Distinguishing traces* come from interactive specification learning. LTLTalk (Gavran, Darulova, and Majumdar, 2020) shows a word of Φ1 ∧ ¬Φ2 for the two likeliest candidates, which removes one or more per answer. ARTEMIS (Mendoza et al., ICSE 2026) chooses the word that maximises min(n_allow, n_disallow) over all candidates, so that about half go whatever the answer, and it keeps the words to few variables. Their candidates come from a language model, and a fixed set can lack the intended formula. Here the candidates are every repair at the least costs, and each answer is a constraint under which the tiers are found again.

`Solver::question` takes every split of the first 8 repairs into those that accept and those that reject, skips the splits that an implication or an exclusion between two of them rules out, and asks the tableau for a word of the others, most even first. The repair at place i weighs 1/(i+1), so a question settles the first places before the later ones. Every atom that the split does not need is then made false throughout. On the 168 development trace sets ψ comes first after 3 and 10 questions on 69.0% and 85.1% with these weights, 64.9% and 78.6% when every repair weighs the same, as in ARTEMIS, and 70.2% and 84.5% with LTLTalk's word for the pair that splits best.

| Questions at most | Planted trace sets (392) | Little Tricky Logic (46) | FM 2024 (56) |
|---|---|---|---|
| 0 | 47.4% | 21.7% | 30.4% |
| 1 | 60.5% | 34.8% | 39.3% |
| 3 | 74.5% | 60.9% | 51.8% |
| 10 | 88.8% | 73.9% | 80.4% |

The table gives the share of instances where ψ comes first, scored by `bench/repair_score.py` and `bench/repair_rank.py` on the test split. With up to 10 questions the solver asks 8.05, 5.61, and 5.23 on average, and the list ends with one repair on 189 of the planted trace sets, 44 of Little Tricky Logic, and all 56 of FM 2024. A question's word has 3.09 positions and 3.20 atoms that ever hold on average on the planted sets, and 4.12 and 1.65 on Little Tricky Logic. On Little Tricky Logic ψ is listed on 73.9% after the questions against 60.9% before, as with 200 words in place of 20 ("More words"); on FM 2024 it is first on every instance where any tier up to cost 4 lists it. With the negative words as well, 10 questions put ψ first on 85.2% of the planted trace sets. The list ends with one repair on 237, and on 12 that repair is stronger than ψ: no question can tell apart repairs of which one is not listed. The median instance takes 2.3 s with 10 questions on planted trace sets, and the longest 292 s, since every answer starts the tiers again.

## Limits

- The least edit cost is a fact about formulas as written. Two spellings of φ can have different closest repairs ("Spelling" above).
- ψ is known in the benchmark because it was planted or written down. A user sees a tier with a median of 2 members and has to choose, or answers questions ("Questions"). Other orders within a tier do no better on the 562 planted test faults with a proof: ψ comes first on 40.4% strongest first, 42.0% when the member that agrees most with φ on the sample words comes first, and 39.5% when the one with the fewest symbols does (`bench/repair_rank.py SCORES --rows ROWS --faults bench/results/repair-faults.tsv`).
- Strong next has no node of its own: `X[!] a` is read as `!X !a`, so changing it to a weak next costs 2.
