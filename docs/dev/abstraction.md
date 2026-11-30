# Localisation abstraction on RERS

`Abstraction` (`src/oracle/abstraction.rs`) puts an over-approximation M̂ of a RERS model in front of the explicit back end: a query that holds on M̂ holds on M, so the product with M is skipped. "Localisation abstraction" in `oracle.md` defines M̂, proves it sound and describes how each query's M̂ is chosen. This file records what four policies for that choice cost and save on whole searches, and why `support` is the one kept. `support` is now the only policy: `search_bench --backend explicit` uses it by default, so `tuned` on RERS includes it, and the arm `tuned-explicit` is `tuned` without it. The arm names below are those of the runs: `tuned` there is `tuned-explicit` now, and `tuned-support` is `tuned`. The builds named by hash are commits of the branch that made these measurements, kept under the tag `archive/abstraction-policies`.

Every policy gives exactly the verdicts of `Explicit`, so a seeded search takes the same course with or without it, and only times change. `tests/abstraction.rs` checks this on RERS 2016 problems 101 to 104 and 2018 problem 101: 1,920 abstract checks were sound and 320 verdicts equal on 2016, and 480 and 80 on 2018. In the campaign at 30 × 40 below, 2,639 of 2,640 pairs made the same back-end calls and repairs; the exception is discussed with the ladder.

## The policies

A RERS 2016 model is a set of components that send each other messages, and an atom of φ tests the last action, which one component records. M̂ keeps the local state of the components in a *kept set* and makes the others *chaos*, so they offer every branch in every state.

- **`shared`** keeps one set for every query: the components that record an action of φ, grown by one component on each refinement, when M̂ fails a query that M decides as holding.
- **`support`** gives each query the components that record its own atoms, with no refinement.
- **`support-refined`** keeps one set per support and refines each one apart.
- **`ladder`** starts a query at its support and adds one component at a time until an M̂ proves it or the next one is too large, and only then asks M.

An M̂ with more than half of M's states is not used. Every M̂ explored is kept, so none is explored twice.

## Whole searches at 30 × 40

Every RERS instance of `bench/data/graded/instances.tsv` ran with `tuned` and each policy's arm on av2, seeds 1 to 10, at 30 generations of 40, 120 s and 4 GB per back-end call (`bench/graded_run.py`, 16 jobs, build `c86f4c9`). The *small* group is the 30 instances of 2016 problems 101 to 104, and the *large* group the 36 of 2016 problems 105 and 106 and 2018 problem 101. For each instance the table takes the median over seeds of the log of the paired wall-time ratio. It gives the Hodges–Lehmann estimate of those medians, as a ratio, the Wilcoxon signed-rank p over instances, and how many instances got faster (`bench/abstraction_stats.py`).

| Policy | Small: ratio | Small: p | Large: ratio | Large: p | Large: faster |
|---|---|---|---|---|---|
| `shared` | 1.005 | 0.058 | 1.075 | 0.056 | 13 of 36 |
| `support` | 1.002 | 0.64 | 0.784 | 4.9 × 10⁻⁹ | 32 of 36 |
| `support-refined` | 1.005 | 0.31 | 1.062 | 0.23 | 16 of 36 |
| `ladder` | 1.000 | 0.87 | 1.038 | 0.75 | 17 of 36 |

`support` cut the wall time of the large group by a fifth, and left the small group unchanged. Per problem its ratio was 0.665 on 105 (11 of 11 faster), 0.766 on 106 (10 of 11) and 0.914 on 2018 101 (11 of 14). The large group's back-end time fell by a median of 2.0 s per run, and 40% of its abstract checks proved the query.

`shared` and `support-refined` lose because refinement grows a kept set towards M. On the large group, `shared` refined a median of 3.5 times per run and proved only 19% of its abstract checks. Each refinement explores a larger M̂, which costs a median of 0.87 s per run, and the queries that fail on the larger M̂ pay for both products. `ladder` proved the most, 51% of its abstract checks, and saved 0.9 s of back-end time per run, but it spent a median of 1.59 s per run exploring and checking abstractions, and its ratio on 2018 101 was 1.857. Ladder's one differing pair, 2016 104 p16 seed 1, had 2 failed counts where `tuned` had none, and a count that fails scores its candidate 0, which changes the search. The counter's `ltl2tgba` limit is a wall-clock one, so it can fail under load.

## Whole searches at 120 × 80

The 36 large instances ran locally at 120 generations of 80, seeds 1 to 10, with `tuned` and `tuned-support` (20 cores, 6 jobs, 3600 s per run). 698 runs finished, and 22 reached 3600 s, all on 2018 101 p5 and p13. Of the 349 pairs, 8 took a different course, 6 of them on 2018 101 p13, where the counter's 2 s `ltl2tgba` limit fails under load. Over 35 instances (every `tuned` run of p5 reached 3600 s, so it has no pair), `support` gave a ratio of 0.936 (p = 5.3 × 10⁻⁸, 32 of 35 faster): 0.879 on 105, 0.940 on 106 and 0.976 on 2018 101.

The ratio was smaller at 120 × 80 because the back end was a smaller share of a longer run. A later rerun of 2016 105 p17 seed 1 with the timers of "Where the time goes" spent 139.0 s in the search with `support`: 33.5 s in the back end, 83.8 s in tier 2's Spot execs and 14.7 s waiting on the counter.

The same comparison then ran twice more with seeds 1 to 3 (local machine, 5 jobs, 3600 s per run): once after the Spot batches of `ca5ec52` ("Batches of queries" in `oracle.md`), and once on `646943e`, which adds batched evictions and the lasso cache's atom vectors. In each, 213 runs finished, the 3 `tuned` runs of 2018 101 p5 reached 3600 s, and all 105 pairs took the same course. Over seeds 1 to 3, the median `tuned` run of the large group took 66.7 s on `c86f4c9`, 38.4 s on `ca5ec52` and 32.6 s on `646943e`. On `646943e`, `support` gave a ratio of 0.894 (p = 9.8 × 10⁻⁹, 33 of 35 faster): 0.812 on 105 (11 of 11), 0.906 on 106 (10 of 11) and 0.943 on 2018 101 (12 of 13). Per run, in medians over the pairs:

| Problem | Arm | Back end | Spot | Lassos | Count wait | Rest | Wall |
|---|---|---|---|---|---|---|---|
| 2016 105 | `tuned` | 19.45 s | 8.37 s | 0.16 s | 1.46 s | 3.68 s | 38.13 s |
| 2016 105 | `support` | 9.63 s | 8.49 s | 0.15 s | 1.66 s | 3.78 s | 29.11 s |
| 2016 106 | `tuned` | 25.33 s | 6.39 s | 0.14 s | 1.28 s | 3.50 s | 39.53 s |
| 2016 106 | `support` | 22.06 s | 6.35 s | 0.15 s | 1.34 s | 3.56 s | 38.99 s |
| 2018 101 | `tuned` | 8.80 s | 4.88 s | 0.18 s | 0.94 s | 3.46 s | 22.58 s |
| 2018 101 | `support` | 7.26 s | 4.71 s | 0.18 s | 0.97 s | 3.59 s | 21.30 s |

The back end is now half of a 2016 run, and `support` halves it on 105. On 106 and 2018 101 it saves less: M̂ proved a median of 57% of the back-end queries on 105, 31% on 106 and 23% on 2018 101, and every other query pays for M after M̂. Spot is the next largest cost, at 4.7 to 8.5 s per run. Tier 1's lasso checks, 0.9 to 1.3 s per run on `ca5ec52`, now take under 0.2 s. The rest of the search, outside the oracle and the wait on the counter, is under 3.8 s per run in every row. The medians hide 2018 101 p13: on `646943e` its 6 runs took 1,438 to 1,797 s, of which 1,094 to 1,254 s was waiting on the counter, with 52 to 60 failed counts per run. The counter, not the oracle, sets the length of that search.

## Whole searches on 2016 problem 107

RERS 2016 problem 107 is the largest model in the corpus, and one back-end call on it took a median of 38.0 s with `tuned`. Its 11 instances ran with `tuned` and `tuned-support` at 30 × 40, seeds 1 to 10, on av3 (seeds 1 to 5, 9 and 10) and av2 (seeds 6 to 8), build `c86f4c9`, 3 to 8 jobs. A pair is always on one host. The first pass allowed 3600 s per run, and the 12 runs that reached it ran again with 14,400 s, 3 at a time. All 110 pairs finished, and all 110 took the same course. `support` gave a ratio of 0.417 (p = 0.00098, the smallest p that 11 instances allow, 11 of 11 faster). Per instance the ratio ran from 0.146 on p11 to 0.731 on p5, and per pair from 0.045 to 0.993.

| Arm | Wall | Back end | Back-end calls | Per call |
|---|---|---|---|---|
| `tuned` | 1957.1 s | 1824.4 s | 48 | 38.0 s |
| `tuned-support` | 759.9 s | 644.2 s | 48 | 14.1 s |

The back end is 93% of a `tuned` run on 107, so the saving on the back end shows almost in full in the wall time. M̂ proved a median of 60% of each instance's back-end queries, against 57% on 105, and the abstract checks cost a median of 0.11 s per run. The median run never waited on the counter, and the longest wait was 7.0 s.

The reruns are the longest searches. 7 `tuned` runs took more than 3600 s, from 3,751 s to 4,251 s, and their `support` runs took 608 s to 3,761 s. Over seeds 1 to 8, the ratio was 0.414 without the reruns (77 pairs) and 0.432 with them (87 pairs).

## Replays of the back end

`examples/abstraction_replay.rs` replays the queries one `tuned` search sent to the back end, logged with `search_bench --log-queries`, through `Explicit` and each policy, with each negation translated once outside the timers. Over 198 logs (66 instances, seeds 1 to 3, 30 × 40), the product time of `support` relative to `Explicit` was 0.403 on 105, 0.613 on 106 and 0.595 on 2018 101. Before `c86f4c9`, which memoises the chaos sends of each abstract state, `support` on 2018 101 had a ratio of 1.007. `ladder` replayed at 2.58 on 2018 101 and `shared` at 1.85.

## Where the time goes

At 30 × 40 the back end is most of a large run, and `support` cuts it. Medians per run, `tuned` then `tuned-support`:

| Problem | Back end | Wall |
|---|---|---|
| 2016 105 | 5.92 → 2.44 s | 10.04 → 6.71 s |
| 2016 106 | 9.93 → 5.95 s | 14.97 → 11.19 s |
| 2018 101 | 6.65 → 3.97 s | 25.77 → 24.44 s |

On 2018 101 the search waits on the model-counting thread for 12.95 s then 14.18 s, half the run, so the back end's saving barely shows in the wall time. The rest of the search took 2.2 to 2.9 s per run on 2016 and 5.2 s on 2018.

Four changes on this branch follow from that. The counter's monoid rows are cut to their accepting components ("Rows cut to accepting components" in `search.md`), which cut the count's time in process from 216.8 s to 145.3 s over one dump of each of the 66 instances. And `spot_time` showed that tier 2's `ltlfilt` execs were the largest unmeasured cost at 120 × 80: on 2016 106 p3 seed 1 with `support`, 4,222 execs took 99.2 s of a 127.4 s run, against 15.5 s for the back end. One exec per generation for all queries ("Batches of queries" in `oracle.md`) brought that run to 51.2 s with the same repairs. Evictions batched the same way brought it to 50.0 s, and atom vectors in the lasso cache ("Atom vectors in the lasso cache" in `oracle.md`) cut tier 1's time on it from 1.70 s to 0.35 s.

## Decisions

`support` is the policy to use with the explicit back end on RERS: it is never slower on the small problems, a fifth faster on the large ones at 30 × 40, and 2.4 times faster on 2016 107, where the back end is nearly all of a run. Refinement does not pay on these models, since the components a query does not mention rarely decide it, and a kept set that grows towards M makes every later abstract check cost nearly as much as M. `shared`, `support-refined` and `ladder` were removed after these measurements; the tag `archive/abstraction-policies` has them.
