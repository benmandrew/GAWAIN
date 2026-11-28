# Localisation abstraction on RERS

`Abstraction` (`src/oracle/abstraction.rs`) puts an over-approximation M̂ of a RERS model in front of the explicit back end: a query that holds on M̂ holds on M, so the product with M is skipped. "Localisation abstraction" in `oracle.md` defines M̂, proves it sound and describes the four policies that choose which M̂ a query meets. This file records what the policies cost and save on whole searches, and why `support` is the one to use.

Every policy gives exactly the verdicts of `Explicit`, so a seeded search takes the same course with or without it, and only times change. `tests/abstraction.rs` checks this on RERS 2016 problems 101 to 104 and 2018 problem 101: 1,920 abstract checks were sound and 1,280 verdicts equal on 2016, and 480 and 320 on 2018. In the campaign at 30 × 40 below, 2,639 of 2,640 pairs made the same back-end calls and repairs; the exception is discussed with the ladder.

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

After the Spot batches of `ca5ec52` ("Batches of queries" in `oracle.md`), the same comparison ran again with seeds 1 to 3 (local machine, 5 jobs, 3600 s per run). 213 runs finished; the 3 `tuned` runs of 2018 101 p5 reached 3600 s. All 105 pairs took the same course. The median `tuned` run of the large group fell from 67.9 s to 38.5 s, and `support` now gave a ratio of 0.905 (p = 7.8 × 10⁻⁶, 29 of 35 faster): 0.808 on 105, 0.921 on 106 and 0.947 on 2018 101. Per run, in medians:

| Problem | Arm | Back end | Spot | Lassos | Count wait | Rest | Wall |
|---|---|---|---|---|---|---|---|
| 2016 105 | `tuned` | 21.84 s | 9.56 s | 1.24 s | 1.38 s | 3.85 s | 41.89 s |
| 2016 105 | `support` | 11.00 s | 9.16 s | 1.30 s | 1.71 s | 4.01 s | 32.05 s |
| 2016 106 | `tuned` | 29.40 s | 6.66 s | 0.87 s | 1.07 s | 3.66 s | 46.55 s |
| 2016 106 | `support` | 25.42 s | 6.70 s | 0.86 s | 1.24 s | 3.74 s | 41.21 s |
| 2018 101 | `tuned` | 10.00 s | 5.28 s | 1.01 s | 0.65 s | 3.66 s | 25.88 s |
| 2018 101 | `support` | 9.09 s | 5.31 s | 0.99 s | 0.58 s | 3.76 s | 24.76 s |

The back end is now half of a 2016 run, and `support` halves it on 105. On 106 and 2018 101 it saves less: M̂ proved a median of 56% of the back-end queries on 105, 35% on 106 and 23% on 2018 101, and every other query pays for M after M̂. The rest of the search, outside the oracle and the wait on the counter, is under 4.1 s per run in every row.

## Whole searches on 2016 problem 107

RERS 2016 problem 107 is the largest model in the corpus, and one back-end call on it took a median of 39.7 s with `tuned`. Its 11 instances ran with `tuned` and `tuned-support` at 30 × 40, seeds 1 to 8, on av3 (seeds 1 to 5) and av2 (seeds 6 to 8), build `c86f4c9`, 3 to 8 jobs, 3600 s per run. A pair is always on one host. 77 pairs finished, and all 77 took the same course. `support` gave a ratio of 0.414 (p = 0.00098, the smallest p that 11 instances allow, 11 of 11 faster). Per instance the ratio ran from 0.160 on p11 to 0.747 on p5, and per pair from 0.045 to 0.993.

| Arm | Wall | Back end | Back-end calls | Per call |
|---|---|---|---|---|
| `tuned` | 1983.8 s | 1825.2 s | 47 | 39.7 s |
| `tuned-support` | 817.9 s | 676.4 s | 47 | 17.0 s |

The back end is 92% of a `tuned` run on 107, so the saving on the back end shows almost in full in the wall time. M̂ proved a median of 60% of each instance's back-end queries, against 56% on 105, and the abstract checks cost a median of 0.11 s per run. The counter never made the search wait.

12 runs on av3 reached 3600 s and are missing from the pairs, so the ratio above leaves out the longest searches. 10 of them are the two runs of 5 pairs: p11 and p18 seed 2, p17 seeds 2 and 5, and p5 seed 4. The other 2 are `tuned` runs of p17, seeds 3 and 4, whose `support` runs finished in 947 s and 379 s. The 12 rerun with a limit of 14,400 s.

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

Two changes on this branch follow from that. The counter's monoid rows are cut to their accepting components ("Rows cut to accepting components" in `search.md`), which cut the count's time in process from 216.8 s to 145.3 s over one dump of each of the 66 instances. And `spot_time` showed that tier 2's `ltlfilt` execs were the largest unmeasured cost at 120 × 80: on 2016 106 p3 seed 1 with `support`, 4,222 execs took 99.2 s of a 127.4 s run, against 15.5 s for the back end. One exec per generation for all queries ("Batches of queries" in `oracle.md`) brought that run to 51.2 s with the same repairs.

## Decisions

`support` is the policy to use with the explicit back end on RERS: it is never slower on the small problems, a fifth faster on the large ones at 30 × 40, and 2.4 times faster on 2016 107, where the back end is nearly all of a run. Refinement does not pay on these models, since the components a query does not mention rarely decide it, and a kept set that grows towards M makes every later abstract check cost nearly as much as M. `shared`, `support-refined` and `ladder` stay in the code for the measurements here; a second use would justify keeping them.
