# Evaluation

GAWAIN weakens a *linear temporal logic* (LTL) property φ that a model M violates into a φ' that φ implies and M satisfies. Specification weakening has no ground truth, and ⊤ always holds, so a repair is ranked by its strength against baselines. This note fixes the research questions, instance sets, configuration, metrics and commands. The first results below are the 10-seed headline run. The paper reports the 30-seed runs of "Paper protocol" at the end.

## Ranking without a ground truth

No ground-truth weakening exists, and none is needed. ⊤ always holds, so repairs are ranked by *strength*: the model-counting similarity between φ and φ', or the rejection strength (`bench/notes/baselines.md`). Closer to φ is better, and ⊤ scores worst. The baselines are ⊤, CEGIW's interval-only weakening where φ has intervals, and the implication order between the outputs of two arms where they are comparable. An instance on which M ⊨ ¬φ is excluded, since every repair that holds there is a truth of M to which φ contributes nothing ("The degeneracy filter" in `docs/dev/search.md`).

## Research questions

Each question names its metric, its current status and where the existing evidence lives.

**RQ1, effectiveness.** How often does GAWAIN find a non-trivial weakening? The metric is the *found rate* per family under the final default configuration. The ablations ran with the initial-state filter off, so the headline run below is the first at the defaults.

**RQ2, strength.** How strong are the repairs? Three comparisons answer this. The first is the *closed share* against ⊤ under the rejection strength ("⊤ under the rejection strength" in `bench/notes/baselines.md`). At the ablation configuration its median was 0.9912 [0.9833, 0.9957] over 87 instances. The second is a comparison with CEGIW on its 8 case studies plus abp4 (`bench/notes/baselines.md`). The third compares φ' with the source formula ψ on trace sets (`vs_psi` in `bench/traces_run.py`).

**RQ3, cost of the genetic search.** Does the search earn its cost? The baseline is *random mutation* with the same operators, filters, scoring and number of candidate evaluations, and with no selection during the run. Its final P survivors are chosen by the same NSGA-II (Non-dominated Sorting Genetic Algorithm II) ranking and pass the same output gate ("Random-mutation baseline" in `docs/dev/search.md`). Both searches breed 1 + G × P candidates; the number scored differs slightly, because the validity filter drops a varying share, and each run reports both. The metrics are the found rate, the *net subsumption* between the two arms' pooled maximal repair sets, the *net containment share* between the same sets ("Diversity" below), the closed share under rejection, back-end calls and wall time. Results are paired by instance and seed, with Wilcoxon signed-rank tests and bootstrap 95% intervals, as in "Graded status against binary" in `docs/dev/search.md`.

**RQ4, cost.** The metrics are wall time, back-end calls and cache hit rate per tier. On real genetic algorithm (GA) runs, the cheap tiers answer 91.6% of queries ("Hit rates on GA populations" in `docs/dev/oracle-measurements.md`).

**RQ5, design ablations.** These are already measured and stay in `docs/dev/search.md`, cited rather than rerun. They cover the status variants (binary, graded, graded-feasible and graded-reserve, with binary kept), the model-counting objective, the initial-state filter and the budget (4×8 against 30×40). Filtering at the initial state in the loop raised the found rate from 0.70 to 0.90.

**Qualitative.** A few case studies show readable repairs, among them abp4 `p2false` and the CEGIW foraging robots. A hand classification of the best repair on each of the 89 headline instances with a repair goes with them. Both are in `bench/notes/case-studies.md`.

## Instance sets

`bench/eval_prep.sh` builds three directories. It leaves `bench/data/graded` unchanged, because earlier results read it.

| Directory | Instances | Contents |
|---|---|---|
| `bench/data/eval` | 107 | From `bench/graded_prep.py`: RERS parallel 2016 (52), RERS 2018 problem 101 (14, new), MCC (20), BEEM ERROR pairs (20), LMCS abp4 `p2false` (1) |
| `bench/data/eval-traces` | 126 | The trace-set instances of "Search on a sample" in `docs/dev/trace-sets.md`, 5 per family, seed 1 |
| `bench/data/cegiw` | 9 | CEGIW's 8 case studies, 3 of them degenerate, plus abp4 `p2false`, run with the `forced-` arms |

RERS is the Rigorous Examination of Reactive Systems challenge, and MCC is the Model Checking Contest. BEEM is the BEnchmarks for Explicit Model checkers set, and LMCS names the 2006 benchmarks of a paper in *Logical Methods in Computer Science*. In `bench/data/eval`, the 93 rows outside RERS 2018 are identical to `bench/data/graded`.

**Exclusions.** Seven model instances are left out, as in the ablations. Six are large BEEM instances that gave no result there: anderson 3-2, 3-4, 5-2, 5-4 and 7-4, and lamport 8-4. The seventh is MCC MedleyA-PT-09, which failed on every seed. That leaves 100 model instances.

**Limitations.** The set carries three known biases. The RERS parallel unknowns cluster in the largest models ("The degeneracy filter" in `docs/dev/search.md`), so the proper instances lean towards smaller state spaces. RERS 2018 problems 102 and 103 are out of reach of the explicit front end: 102 was still exploring at 46 GB when a 3,000 s timeout stopped it, and 103 needs more than the 128-bit state key holds. On 2018 problem 101, the explicit structure keeps deadlocking runs, as SPIN does, while the official answers count only infinite runs (`docs/dev/rers-kripke.md`).

## Configuration

The headline run uses the `search_bench` defaults. These are binary status with the initial-state filter on.

| Setting | Value |
|---|---|
| Budget on models | 30 generations of 40 |
| Budget on trace sets | 30 generations of 30, as in `docs/dev/trace-sets.md` |
| Seeds | 1–10 |
| Per back-end call | 120 s, 4 GB |
| Per run | 3,600 s, 8 GB `systemd` scope |

The arms in `bench/graded_run.py` are `default` and `mutation`. The CEGIW set uses `forced-default` and `forced-mutation`. These runs predate the weakening filter, which became `search_bench`'s default on 2026-11-03, so every arm here passes `--weakening ignore`. Against the filter's `weakening` arm, `default` finds a repair on as many model runs and on fewer trace runs (1,124 of 1,260 against 1,154), with no difference in strength ("Keeping the search on weakenings" in `docs/dev/search.md`).

## Commands

Preparation runs locally in `nix develop`. The directories and a release build are then copied to av2 and av3. Other users share those hosts, so check `uptime` and `free -g` before starting and keep within the job count. Spot 2.15.1 must come first on `PATH` there, since `/usr/local/bin` holds Spot 2.14.5.

The model runs split the seeds between the hosts, with `S` = `1-5` on av2 and `6-10` on av3. The trace runs ran on av2 alone, in one systemd scope. The CEGIW run and the 15×20 budget run ran locally. `F` stands for the filter of the first run, which drops the excluded instances.

```
nix develop -c bench/eval_prep.sh
F='^(?!beem-anderson\.(3-2|3-4|5-2|5-4|7-4)$|beem-lamport\.8-4$|mcc-MedleyA-PT-09-)'
python3 -I bench/graded_run.py bench/data/eval 8 --seeds S --arms default,mutation --out runs-eval --filter "$F"
systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0 -p OOMPolicy=continue \
  python3 -I bench/graded_run.py bench/data/eval-traces 16 --seeds 1-10 --arms default,mutation --budget 30x30 --out runs-eval-dfa --memory-gb 16
python3 bench/graded_run.py bench/data/cegiw 3 --seeds 1-10 --arms forced-default,forced-mutation --out runs-eval
```

The budget runs and the probe of the large BEEM instances use the same arms. The 15×20 run ran locally with 3 jobs. The 60×80 run split its seeds between the hosts (1–3 on av2, 4–5 on av3) and the 120×80 run ran on av2, both with 8 jobs. The probe ran seeds 1–3 locally with 2 jobs and seeds 4–10 on av3 with 4 and then 6 jobs.

```
python3 -I bench/graded_run.py bench/data/eval 3 --seeds 1-5 --arms default,mutation --filter "$F" \
    --budget 15x20 --out runs-b15x20
python3 -I bench/graded_run.py bench/data/eval 8 --seeds S --arms default,mutation --filter "$F" \
    --budget 60x80 --out runs-b60x80 --run-timeout 14400
python3 -I bench/graded_run.py bench/data/eval 8 --seeds 1-2 --arms default,mutation --filter "$F" \
    --budget 120x80 --out runs-b120x80 --run-timeout 14400
python3 -I bench/graded_run.py bench/data/eval J --seeds S --arms default,mutation \
    --filter '^beem-(anderson\.(3-2|3-4|5-2|5-4|7-4)|lamport\.8-4)$' --out runs-beem-probe \
    --memory-gb 10 --run-timeout 14400
```

The probe used `--memory-gb 16` on av3.

Four scripts do the analysis. `bench/graded_stats.py` pairs the arms. `bench/baselines_top.py --arm <arm>` gives the closed share against ⊤ in its `closed_rejection` column, and `bench/ga_hit_rates.py --arm <arm>` gives the hit rates. `bench/budget_curve.py` sets the budgets side by side. `bench/side_stats.py` rescores the repairs of the rejected-side ablation on one scale.

```
python3 bench/budget_curve.py bench/data/eval 15x20=runs-b15x20 30x40=runs-eval 60x80=runs-b60x80 120x80=runs-b120x80
```

## Results

The model runs use the search of commit `7fae687`, and the trace runs that of commit `1c71d8f`. The rows are in `bench/results/eval-{instances,runs,top-default,top-mutation,hit-rates-default,hit-rates-mutation,simplify,traces-instances,traces-runs,beem-probe,cegiw-forced-default,cegiw-forced-mutation}.csv` and `bench/results/eval-budget-{15x20,60x80,120x80}-{instances,runs}.csv`. In the paired tables, the medians are over instances and the p-values come from Wilcoxon signed-rank tests. "Higher/lower/equal" counts the instances on which default is higher than mutation, lower or equal.

### Spot version

The first attempt at the remote runs picked up Spot 2.14.5 from `/usr/local/bin` on av2 and av3. That version lacks `ltlfilt --satisfiable`, so the output gate failed on every run, and all 1,992 model runs reported no repairs. Those runs are set aside in `runs-eval-spot2145`, and the rerun used Spot 2.15.1. `bench/graded_run.py` now refuses to start under any other Spot version.

### Models

The model set ran at 30×40 on 100 instances × 10 seeds × 2 arms. 1,994 of the 2,000 runs gave a result. The 6 without one are on mcc-SieveSingleMsgMbox-PT-d2m06-LTLFireability-00, 1 default and 5 mutation, all at the 3,600 s cap. The *best semantic score* is the model-counting similarity of a run's best repair to φ.

| Measure | Mutation | Default | Paired difference | p | Higher/lower/equal |
|---|---|---|---|---|---|
| Found rate | 0.70 | 0.85 | mean +0.085 | <0.0001 | 36/7/57 |
| Best semantic score | 0.994 | 0.995 | | 0.0004 | 31/14/35 |
| Net subsumption | | | median 0.000 [0.000, 0.222], mean +0.188 | <0.0001 | 38/7/35 |
| Back-end calls | 55 | 65.75 | +6.0 | <0.0001 | 64/28/8 |
| Wall time | 9.0 s | 11.9 s | +0.7 s | 0.029 | |

The GA finds a repair more often than random mutation, and its repairs are stronger. It pays for this with 6.0 more back-end calls per run and 0.7 s more wall time. The gain is in RERS and MCC. On the 66 RERS instances the found rate is 0.60 against 0.50 (p = 0.0001, 27/6/33), and net subsumption favours the GA (p = 0.0008, 22/4/21). On the 19 MCC instances the found rate gives p = 0.042 (6/1/12), and net subsumption has a median of 0.361 (p = 0.0092, 15/2/1). The 14 BEEM instances are level on every measure: the found rate is 2/0/12 (p = 0.5), and net subsumption 0/1/13. On LMCS abp4 the found rate is 1.0 against 0.9.

**Against ⊤.** `bench/baselines_top.py --arm` gives a median closed share under the semantic score of 0.122 [0.029, 0.408] for default and 0.046 [0.016, 0.100] for mutation. Under the rejection strength the median closed share is 0.971 [0.955, 0.988] and 0.953 [0.923, 0.969]. No repair is valid, so every repair is strictly stronger than ⊤. Default's repairs still tie ⊤'s semantic score on 47 instances, and mutation's on 56. By family, default's closed share is 0.294 on RERS (mutation 0.067) and 0.399 on MCC (mutation 0.184). On BEEM it is 0.0007 for both arms, and 100 of the 111 BEEM runs that found a repair score exactly ⊤'s value, with a closed rejection of 0.31. On BEEM the semantic score therefore cannot separate the repairs from ⊤.

**Cache hit rates.** `bench/ga_hit_rates.py --arm` gives the share of queries that the cheap tiers answer. For default this is 92.1% of 963,457 queries over 999 runs. The memo answers 22.0%, the lasso tier 44.0% and the implication tier 26.1%, and 7.9% reach the back end. For mutation the cheap tiers answer 93.6% of 946,630 queries.

**Simplification.** `bench/simplify_stats.py` rewrites each distinct repair with `ltlfilt -r` and proves the rewrite equivalent in both directions. Over 2,008 distinct repairs the median size falls from 13 to 11 nodes, 889 repairs get shorter, and the total node count falls by 6.9%. By family it falls by 12.5% on MCC, 3.6% on RERS and 2.8% on BEEM, and it rises by 4.4% on LMCS. The search output keeps Spot's form only when it is smaller (the `simplified` field, commit `aa69274`).

### Trace sets

The trace sets ran at 30×30 on 126 instances × 10 seeds × 2 arms, and all 2,520 runs gave a result. They ran on av2 from 22:31 on 30 October to 01:47 on 31 October, 16 at a time at nice 19, in one systemd scope capped at 32 GB. A stub `systemd-run` on `PATH` sent `bench/graded_run.py` to its `prlimit` fallback, so every run stayed inside that scope. No run reached the cap.

A first trace run used the search of commit `7fae687`, whose oracle decided LTLf implications with `ltlfilt --from-ltlf`. Its output gate failed on 318 runs with 427 errors, against 111 runs with 124 errors on commit `1c71d8f`. All 124 later errors are time-outs, 123 of them in `ltlf2dfa`. The first run gave 2,516 results, since 4 runs of ltlf-learning RandomBooleanCombinationsofFactors (trace_length=16, seed=47) died at 16 GB, and its repair sets match the second run's on 2,239 of them. Analysed with `ltlf2dfa`, it gave a net subsumption median of 0.090 [0.000, 0.225] and a mean of +0.151 (p<0.0001, 65/23/30), with calls and wall time level (p = 0.87 and 0.91). Its runs are in `bench/data/eval-traces/runs-eval` and its analysis in `stats-eval`. A 16 GB rerun of it on av3 repeated all 1,254 seed 1–5 runs by mistake, and those repeats are kept in `runs-eval-av3-rerun`.

| Measure | Mutation | Default | Paired difference | p | Higher/lower/equal |
|---|---|---|---|---|---|
| Found rate | | | | 0.66 | 17/11/98 |
| Best semantic score | 0.989 | 0.989 | | <0.0001 | 57/6/55 |
| Net subsumption | | | median 0.077 [0.000, 0.233], mean +0.152 | <0.0001 | 64/24/30 |
| Back-end calls | 661 | 684 | | 0.81 | |
| Wall time | 1.815 s | 1.797 s | median +0.041 s, mean −16.6 s | 0.022 | 78/48/0 |

Both arms find a repair on nearly every run, so the found rate does not separate them. The GA's repairs are stronger at the same number of calls. Default takes a median of 41 ms longer per instance and 16.6 s less on the mean, which a few long instances decide. The gain is in ltlf-learning and scarlet, where on most 5-instance families default has the higher best semantic score on 4 or 5 of the 5. Flie is level. `bench/graded_stats.py` decides the LTLf implications with `ltlf2dfa`, from the minimal DFA of x & !y, and 433 pairs on 4 DoubleCounter and SingleCounter instances stay undecided and count as not implied. On the first run, `ltlfilt --from-ltlf` left 27,727 pairs undecided and gave a median of 0.126 and a mean of +0.162. On 2,000 pairs that route decided, `ltlf2dfa` agrees on 1,999 and times out on 1. The simplification measurement ran out of memory at 16 GB on the trace repairs and was dropped. The search computes the simplified form only under infinite-word semantics.

### CEGIW cases and the precedes set

These two sets ran on the search of commit `ec8a3f9`. On the nine CEGIW instances the GA finds a repair on 66 of 90 runs against 53 for random mutation, and on both foraging absence cases its single maximal repair is equivalent to CEGIW's interval (`bench/notes/case-studies.md`). On the RERS precedes set, on the 7 instances where the intended weakening ψ holds, the GA reached ψ on 32 of 70 runs against 19 of 70 for mutation, ahead on all 7 (sign test p = 0.016; `bench/notes/precedes-reference.md`).

### Budget

`bench/budget_curve.py` compares four budgets on the 198 instance and seed pairs, from seeds 1 and 2, that gave a result at every budget under both arms. Wall time and back-end calls are medians.

| Budget | Found, default | Found, mutation | Wall, default | Wall, mutation | Calls, default | Calls, mutation |
|---|---|---|---|---|---|---|
| 15×20 | 0.485 | 0.449 | 3.4 s | 3.0 s | 26 | 23 |
| 30×40 | 0.677 | 0.566 | 11.5 s | 8.3 s | 64 | 50 |
| 60×80 | 0.864 | 0.672 | 39.9 s | 32.1 s | 124 | 120 |
| 120×80 | 0.939 | 0.697 | 78.7 s | 59.0 s | 164 | 180 |

The gap in found rate widens from 3.6 points at 15×20 to 24.2 points at 120×80. Random mutation levels off near 0.70, while the GA keeps gaining. `bench/graded_stats.py` pairs the arms over all seeds of each budget.

- **15×20, 5 seeds.** Found rate 32/9/59 (p = 0.0004). Net subsumption gives p = 0.15, with a mean of 0.093.
- **60×80, 5 seeds.** Found rate 33/4/63 (p < 0.0001). Net subsumption has median 0.200 and mean 0.314 (p < 0.0001, 50/2/31). Default makes 7 more back-end calls (p = 0.0001).
- **120×80, 2 seeds.** 398 of 400 runs gave a result. Two Sieve mutation runs hit the 14,400 s cap. Two rers2018-101-p5 mutation runs died at about 183 s under the 8 GB cap, and a rerun on av3 at 16 GB finished each in 168 s. Found rate 33/1/65 (p < 0.0001). Net subsumption has median 0.325 and mean 0.313 (p < 0.0001, 43/7/26). Back-end calls give p = 0.18.

### Large BEEM instances

The probe ran the 6 BEEM instances that the headline excludes (anderson 3-2, 3-4, 5-2, 5-4 and 7-4, and lamport 8-4) at 30×40, with 4 h and 10–16 GB per run. All 120 runs completed (6 instances, 2 arms, seeds 1–10). No run hit the cap, and the longest took 6,609 s. Default found a repair on 51 of 60 runs, and mutation on 37 of 60. Over the 60 paired runs, default alone found a repair on 14 and mutation alone on none (sign test p = 0.0001). The gap is on anderson 3-2 and 5-2, where default found a repair on all 10 seeds and mutation on 3. Both arms found one on every seed of anderson 3-4, 5-4 and 7-4, and on 1 of 10 seeds of lamport 8-4. The median run took 1,089 s for default and 1,192 s for mutation, with 21 and 22 back-end calls. These instances fail under the headline's 3,600 s cap, and not in general.

## Diversity

Diversity is how far apart the repairs of a set lie in behaviour, and GAWAIN reports it as PEREDUR's paper does (`evaluation.tex` and `experiments/2026-10-06-repair-diversity` in the PEREDUR artifact). `bench/diversity_stats.py` computes it from the same runs and maximal sets as `bench/graded_stats.py`, with A the arm and B the baseline.

**Distance.** `src/bin/diversity.rs` samples 2^16 traces per instance over its atoms, each a lasso with a stem of 0 to 8 positions and a loop of 1 to 8, both uniform, and each atom true at each position by a fair coin. These are the settings of PEREDUR's `sample_words` in its separation run. The distance between two repairs is |a xor b| / |a or b| over their satisfying sets, and 0 when neither holds on any trace. The evaluator is the trace-set back end's packed one (`src/oracle/packed.rs`), so a formula is compiled once and nothing is allocated per trace. On the largest pool of the model set, 232 repairs of rers2016-104-p2, the binary takes 1.6 s for 15.2 million evaluations and the distance matrix on one core.

**Containment.** Each repair's ball reaches to its third-nearest neighbour in its own maximal set (K = 3), and a side's region is the union of its balls. The containment of B in A is the share of B's repairs inside A's region, which is the *improved recall* of Kynkäänniemi et al. The net containment share is the containment of B in A less that of A in B, and it is positive when A's repairs spread wider.

**Pooling and control.** These follow PEREDUR's `pooled_div2.py`. The seeds both arms ran are split at random into two halves S and S', 5 times. Each side's repairs over one half are pooled and reduced to a maximal set. Cross containment pairs A on S with B on S' and the reverse, so no cross pair shares a seed. The control of A is A on S against A on S', both ways, and likewise for B. All four sets are subsampled to the smallest of their sizes, capped at 200, twice per split, and every figure is the mean over splits and subsamples. A split counts only when that size exceeds K, and an instance enters when some split counts.

**Tests.** Over the instances that enter, the script tests the net share and each direction against its own side's control: B in A against A's control, and A in B against B's. Each test gives the Hodges–Lehmann shift with its exact 95% interval, the exact Wilcoxon signed-rank p, the Holm-adjusted p over the three tests, the rank-biserial r and the signs. `bench/graded_stats.py` now prints the same columns for every measure beside its bootstrap intervals, with Holm over the measures of one block. It also reports net subsumption under PEREDUR's two readings of an undecided pair, and whether its verdict holds under both.

**Deviations from PEREDUR.**

- The trace stream is SplitMix64 (`search::Rng`), not mt19937_64, so the samples are reproducible but differ from PEREDUR's.
- Under LTLf a sampled word is finite, with the stem and loop lengths drawn as above and summed, so the length runs from 1 to 16 positions. A lasso has the same number of distinct positions.
- The atoms are the instance's `atoms` column together with every atom of its repairs. An atom no repair mentions cannot change a distance, so the choice of interface does not matter.
- The 10 seeds split 5 and 5, and an odd count splits floor and ceiling. PEREDUR split 30 seeds 15 and 15.
- The split order is seeded by instance and arm through Python's `random`, so the draws differ from PEREDUR's numpy stream.
- PEREDUR's `hodges_lehmann` helper takes its bounds one Walsh average too far in. On 1, …, 10 it gives [3.5, 7.5] against the textbook [3.0, 8.0], and on (1, …, 8, −9, 10) it excludes zero at p = 0.064, which trips its own assertion. GAWAIN uses the textbook bound, which excludes zero exactly when the exact p is below 0.05 without ties. With 5 or fewer non-zero differences the interval is unbounded.
- Where ties break that duality, PEREDUR's helper raises an error. GAWAIN counts the mismatches and prints the count instead.
- PEREDUR decides a pair in one comparison, so under its `non` reading a pair with either direction undecided is incomparable. GAWAIN's current reading keeps a decided direction, so `net_share_non` can differ from `net_share` as well as from `net_share_imp`.
- The Hodges–Lehmann shift drops zero differences, as PEREDUR's does. Where most instances tie at zero it lies far from the median difference, so the found rate on the model set has a median difference of 0.000 and a shift of 0.200.

**Commands.** A release build of `diversity` goes to the host with the run directory. Copying the stats directory's `implications.json` into OUT first means Spot is asked only about pairs `bench/graded_stats.py` has not seen. Spot 2.15.1 must be first on `PATH`, and LTLf instances also need `ltlf2dfa`.

```
cargo build --release --bin diversity
cp bench/data/eval/stats-eval/implications.json OUT/
python3 -I bench/diversity_stats.py bench/data/eval OUT --runs runs-eval --baseline mutation --jobs 16
python3 -I bench/diversity_stats.py --self-check
```

**Validation.** On the 19 MCC instances of `runs-eval`, 8 enter. The net containment share has median 0.010, mean +0.104 and shift 0.077 [−0.060, 0.349] (p = 0.47, 4/3/1). B in A against A's control gives a shift of 0.020 (p = 0.38), and A in B against B's control −0.068 (p = 0.44). The mean containments are 0.963 for B in A and 0.859 for A in B, against controls of 0.942 and 0.934. The run took 5.7 s on 2 threads with the implication cache warm, and 0.1 to 1.0 s per instance. The other 11 stay out because on every split some half's maximal set holds 3 repairs or fewer. At 10 seeds the MCC set is too small to show a difference in diversity.

## Statistics for repair mode

Repair mode drops the output gate φ ⇒ φ'. A repair is then any φ' that holds on M, is not trivial and lies close to φ. Net subsumption and diversity still apply, because they compare repairs with each other. The scripts below add five figures for the repair-mode campaign, and none of them assumes that φ implies a repair. Each was checked on the 30-seed headline (`runs-30`, `tuned` against `mutation-tuned`), and each reproduces the earlier figure where one exists: the one-off analysis made for the paper critique, or `div-30`. The ψ comparison on trace sets is in "Repairs against ψ" in `docs/dev/trace-sets.md`.

**Per-run net subsumption.** The pooled share of `bench/graded_stats.py` compares the maximal sets of all seeds together, so one good seed can decide it. The script now also compares the two arms seed by seed. Each arm's repairs of one seed are reduced to their maximal set, the two sets are compared, and the instance's figure is the mean over its seeds. `per-run net` averages the seeds where both arms found a repair. `per-run net +-1` averages every seed, with +1 where only the arm found a repair, −1 where only the baseline did and 0 where neither did. Both rows stay out of the Holm family, and the cache already holds every pair they need. The pooled share is undefined where a side found no repair on any seed, and such an instance used to be dropped without a word. The `empty_side` column now names the empty side, and each block prints how many instances it leaves out. The pooled figures are unchanged, instance by instance.

| `runs-30`, tuned against mutation-tuned | Models | Trace sets |
|---|---|---|
| Pooled net subsumption | +0.533 [0.460, 0.619], 64/3/25 | +0.308 [0.230, 0.373], 79/15/25 |
| Left out of the pooled share | 8 (mutation empty on 3, both on 5) | 7 (both empty) |
| Per-run, seeds where both found a repair | +0.245 [0.189, 0.295], 68/14/7 | +0.183 [0.153, 0.214], 95/9/15 |
| Per-run, an empty side scored ±1 | +0.283 [0.225, 0.338], 75/15/10 | +0.189 [0.160, 0.222], 95/9/22 |

All four per-run results have p < 10⁻¹⁰. The model pass took 49 s with 2 jobs and 0.6 GB. The trace pass took 9.5 min and 1.8 GB at most, most of it spent asking `ltlf2dfa` again about the 253 LTLf pairs that stay undecided. The cache is now read and written in pieces, with its formulas interned, so the 1.9 GB trace cache loads in about as much memory as its file size.

**Disjunct share.** A repair of the form φ ∨ χ keeps φ and adds the behaviour χ beside it. It is the cheapest way to make φ hold on M, so a high share of such repairs means shallow repairs. `bench/disjunct_stats.py` splits each distinct repair into its disjuncts with `bench/ltl_tree.py`. It counts the repair as φ ∨ χ when φ' ≡ φ ∨ χ for some candidate χ: the `or` of all its disjuncts but one, or a subformula of φ' or of one of its disjuncts. Equivalence is decided as φ ⇒ φ', χ ⇒ φ' and φ' ⇒ φ ∨ χ, with `graded_stats.py`'s implication route, so LTLf instances use `ltlf2dfa`. The earlier classifier asked whether some disjunct implies φ, which gives φ ∨ χ only when φ ⇒ φ'. The test here asks for the equivalence directly and finds a superset of what the earlier one found. The script reports each arm's share over every repair of every run, over distinct repairs and over the best repair of each run. It pairs the arms by instance on the per-instance shares.

| Models, `runs-30` | GA | Mutation | Paired by instance (GA − mutation, 92 instances) |
|---|---|---|---|
| All repairs | 714 of 4,836 (14.8%) | 503 of 3,934 (12.8%) | HL −0.017 [−0.047, 0.010], p = 0.25, 32/33/27 |
| Best repair of each run | 355 of 2,267 runs (15.7%) | 290 of 1,932 runs (15.0%) | HL −0.033 [−0.077, 0.010], p = 0.12, 22/29/41 |

The earlier classifier counted 713 and 494. φ implies every repair in these runs, which predate repair mode, so the extra 1 and 9 come from the wider set of candidates. The model pass took 22 s with 3 jobs, asking Spot about every candidate. On the trace sets, under LTLf where the semantics is finite, the arms are level: 1,844 of 8,362 GA repairs (22.1%) against 1,962 of 8,687 (22.6%), per instance HL −0.006 [−0.022, 0.010] (p = 0.43, 43/59/17), and best repairs 23.4% against 24.7%, HL −0.017 [−0.035, 0.000] (p = 0.12). That pass took 18 min and 3.6 GB with 3 jobs, and left 34 pairs undecided.

**Coverage of the union.** `bench/coverage_stats.py` pools each arm's repairs of an instance over the seeds all arms ran. It joins the pools of all arms and reduces the union to its maximal set U, the strongest repairs any arm found. An arm reaches a member of U when one of its repairs is equivalent to it or stronger, and its coverage is the share of U it reaches. The script takes two or more arms and tests every pair of them by instance. For arms that `graded_stats.py` has compared already, a copy of its cache answers every pair, and only the pairs among the run's formulas are loaded.

| `runs-30`, GA against mutation | Models (95 instances) | Trace sets (119 instances) |
|---|---|---|
| Size of U | median 6, mean 11.5, max 73 | median 13, mean 19.1, max 113 |
| GA coverage, mean and median | 0.805, 0.818 (full on 32, none on 0) | 0.653, 0.667 (full on 18, none on 2) |
| Mutation coverage, mean and median | 0.429, 0.333 (full on 18, none on 14) | 0.592, 0.560 (full on 24, none on 3) |
| Paired (GA − mutation) | HL +0.458 [0.333, 0.583], p < 10⁻¹⁰, 68/16/11 | HL +0.075 [−0.021, 0.187], p = 0.13, 58/39/22 |

The other 5 model and 7 trace instances have no repair in either arm. With the stats cache copied in, the model pass asked Spot nothing and took 10 s. The trace pass took 5.2 min and 1.6 GB with 2 jobs, nearly all of it asking `ltlf2dfa` again about the 197 pairs that stay undecided. On the models the GA reaches most of the strongest known repairs and mutation fewer than half. On the trace sets the GA's lead in net subsumption does not carry over to coverage: each arm misses about a third of U.

**Diversity at K = 1, 2 and 3.** `bench/diversity_stats.py --k` takes a list, by default `3,1,2`. The first K is the primary figure, with plain column names and the full report, as in PEREDUR. Each other K adds columns suffixed `_k1` and `_k2` and an `all` block. Every K draws its splits from a fresh stream seeded as the primary's, so each K gives what a run with that K alone gives, and K = 3 gives what the script gave before.

| `runs-30`, net containment share, GA against mutation | Models | Trace sets |
|---|---|---|
| K = 3 (primary) | 34 enter, HL −0.042 [−0.105, 0.025], p = 0.19 | 68 enter, HL +0.053 [0.017, 0.107], p = 0.0032 |
| K = 2 | 45 enter, HL −0.038 [−0.107, 0.035], p = 0.26 | 79 enter, HL +0.092 [0.044, 0.146], p = 0.0001 |
| K = 1 | 59 enter, HL −0.029 [−0.085, 0.027], p = 0.37 | 97 enter, HL +0.126 [0.080, 0.176], p < 0.0001 |

K = 3 matches `div-30` on both sets. A smaller K lets more instances enter, since a split needs more than K repairs per side, and it does not change a verdict: the models stay level and the GA's repairs stay more spread on the trace sets. On the trace sets mutation's region covers the GA's repairs less than its own control at every K (HL −0.046, −0.078 and −0.079 for K = 3, 2 and 1, all Holm p < 0.001). The passes took 38 s on the models and 6.3 min on the trace sets with 2 jobs.

**More BEEM instances.** `bench/beem/search_models.py --any-twin` drops the rule that φ holds on the correct twin. It keeps every erroneous variant where φ and ¬φ both fail, which adds the 61 pairs where φ fails on both variants to the 20 of the headline, 81 in all. The list is `bench/results/beem-pairs-any-twin.tsv`, in the format of `pairs.tsv` with the model paths relative to OUT. No search has run on the 61. The 20 pairs it shares with the headline have the same atoms and φ. The 81 come from 11 models, with at most 4 pairs per model and property. By shape, 22 are `GF p`, 33 the response `G (p -> F q)`, 21 `G (!p -> F p)` and 5 ordering properties, against 15, 4 and 0 and 1 among the 20 (`bench/notes/beem.md`).

**Commands.** Run these in `nix develop`, which supplies Spot 2.15.1 and `ltlf2dfa`. `RUNS2` holds links to the `tuned` and `mutation-tuned` runs only, so that `graded_stats.py` and `diversity_stats.py` compare only those two. The trace-set passes take `bench/data/eval-traces` and its stats directory in place of `bench/data/eval`.

```
python3 -I bench/graded_stats.py bench/data/eval OUT --runs RUNS2 --baseline mutation-tuned --jobs 2
python3 -I bench/disjunct_stats.py bench/data/eval OUT --runs runs-30 --arms tuned,mutation-tuned --jobs 3
cp bench/data/eval/stats-30-mutation-tuned/implications.json OUT/
python3 -I bench/coverage_stats.py bench/data/eval OUT --runs runs-30 --arms tuned,mutation-tuned --jobs 2
python3 -I bench/diversity_stats.py bench/data/eval OUT --runs RUNS2 --baseline mutation-tuned --jobs 2 --k 3,1,2
python3 -I bench/beem/search_models.py bench/data/beem/data bench/results/beem-verdicts.csv OUT --any-twin
sed "s|OUT/||" OUT/pairs.tsv > bench/results/beem-pairs-any-twin.tsv
```

## Paper protocol

The paper follows the protocol of PEREDUR's `evaluation.tex` (`~/projects/writing/peredur-paper/paper/`). It uses 30 seeds per subject, pairs results by subject, and tests them with the exact Wilcoxon signed-rank test, the Hodges–Lehmann (HL) shift and its exact 95% interval. Holm's correction applies within each research question, and undecided implication pairs are scored both ways. Diversity is the net containment share of "Diversity" above, with a 15/15 seed split of one arm as the control. The runs live under `~/aragon/next` on av2 and av3, and the tables in `bench/results/paper-*`. Signs read higher/lower/equal for the first arm.

**Phase 1, the configuration.** Commit `e0321fd` ran on 2026-11-04 from 14:00 to 17:22, seeds 1–5 on av2 and 6–10 on av3, 32 jobs each. All 8,780 runs finished (out `runs-next`, stats in `stats-p1-weakening` and `stats-p1-mutation-tuned`). The models ran `tuned`, `monotone-1`, `mutation-tuned`, `mutation-weakening` and `weaken-walk` at 30×40, and the trace sets `tuned`, `mutation-tuned` and `weaken-walk` at 30×30. The `weakening` arm (seeds 1–10) is in `runs-weak`.

**Freezing rule.** The trace sets were not in the rate sweep, so they decided, by a rule fixed before the results. `tuned` would replace PEREDUR's rates if its net subsumption against `weakening` on the 126 trace instances was positive at p < 0.05 and its found rate was not lower at p < 0.05. `tuned` passed and is frozen. On the traces its net subsumption is HL +0.204 [0.111, 0.280], p = 0.0001, Holm 0.0006, signs 60/23/34, positive under both readings, and its found rate is level (9/4/113, p = 0.18). On the models, which are in-sample, it is ahead on net subsumption (HL +0.312 [0.200, 0.463]) and found rate (HL +0.25 [0.15, 0.35]), both p < 0.0001. A first analysis on av3 ran under Spot 2.14.5 and scored every new LTL pair undecided. Its outputs are kept as `*-spot2145`, and every figure here comes from the rerun under 2.15.1.

**Phase 2, the headline.** `tuned`, `mutation-tuned` and `weaken-walk` ran seeds 11–30 on both sets (`bench/paper_phase2.sh`, 2026-11-04 19:36–23:16, seeds 11–20 on av2 and 21–30 on av3, 32 jobs each). All 13,560 runs finished. Seeds 1–30 are linked in `runs-30`, with stats in `stats-30-mutation-tuned`, `stats-30-weakening` and `div-30`. `tuned` against `mutation-tuned`:

- Net subsumption: models HL +0.533 [0.460, 0.619], signs 64/3/25; traces HL +0.308 [0.230, 0.373], 79/15/25; both p < 0.0001 under both readings. By model family: RERS +0.542 (44/3/11), MCC +0.515 (17/0/2), BEEM 2/0/12 (not significant).
- Found rate: models HL +0.217 [0.150, 0.267], p < 0.0001; traces level (p = 0.061).
- Diversity: traces HL +0.053 [0.017, 0.107], p = 0.0032, Holm 0.0064, with 68 of 126 instances entering. Mutation's region covers the GA's repairs less than its own control does (−0.046, Holm 0.0005). Models are level, HL −0.042 [−0.105, 0.025], p = 0.19, with 34 of 100 entering (BEEM 1, MCC 14, RERS 18).
- `weaken-walk` finds a repair more often than `mutation-tuned` on the models (HL +0.283), but its repairs are weaker on both sets (net subsumption HL −0.546 on models and −0.211 on traces, both Holm < 0.05). Its diversity is level.

**Phase 3, 120×80.** GA against mutation, seeds 1–5, without SieveSingleMsgMbox (`bench/paper_phase3.sh`, av2, 2026-11-04 23:20 to 2026-11-05 04:30, out `runs-120`, stats in `stats-p3`). All 990 runs finished, the 10 of rers2018-101-p5 after a rerun at 32 GB. Net subsumption is HL +0.667 [0.583, 0.731], signs 72/2/18, and the found rate HL +0.40 [0.20, 0.50], both Holm < 0.001, with no pair undecided.

**Phase 4, the other figures.**

- Budget (`bench/paper_budget.sh`, seeds 1–3 on av2 and 4–5 on av3, 1,980 runs; `budget_curve.py --arms tuned,mutation-tuned`, 99 instances). Net subsumption is HL +0.333 at 15×20 (27/9/36, Holm 0.028), +0.523 at 30×40, +0.676 at 60×80 and +0.667 at 120×80 (72/2/18). The found rate, GA against mutation, is 0.596/0.519, 0.776/0.655, 0.865/0.766 and 0.907/0.802. The gap stays near 10 points, and random mutation does not level off at these rates. Back-end calls are level. At 120×80 the GA takes 113.5 s against 74.5 s, spent proving candidates that hold: a median of 47 of its 80 final candidates hold against 15, so more queries reach tier 2 (1,740 against 887) and fewer end at the lasso cache (2,896 against 4,533).
- Closed share against ⊤ (`baselines_top.py --arm tuned`). None of 3,388 distinct repairs is valid. The median rejection strength is 0.983 (0.991 outside BEEM, 0.264 on BEEM, where 13 of 14 instances are below 0.65), against 0.965 for mutation. The GA is higher on 40 instances, lower on 14 and tied on 38.
- Oracle tiers (`ga_hit_rates.py`). 95.6% of 2.66 million GA queries are answered before the back end: memo 30.5%, lasso 48.5%, known truths 16.6%. Mutation is at 95.5%.
- Precedes (`bench/paper_small.sh`, `forced-tuned` against `forced-mutation-tuned`). On the 7 instances where ψ holds, a repair implies ψ on 149 of 210 runs against 86, ahead on all 7 (sign test p = 0.016). No maximal GA repair is weaker than ψ.
- CEGIW cases. The GA is strictly stronger than CEGIW's interval on both foraging absence cases and on the 2 cases where CEGIW's answer is valid. It finds repairs on 4 and 14 of 30 runs where CEGIW proves that no interval works, and on 30 of 30 on abp4, where CEGIW's answer fails on M. CEGIW's optimum is stronger on both response-with-limit cases. Random mutation finds more on the two valid-answer cases (15 against 7 and 8 of 30).
- Repair shapes (hand classification, `paper-shapes.csv`, 95 instances): 40 local edits, 24 disjuncts (12 of the 14 BEEM, mostly `X(p -> G F p)`, which is `G F p | X !p`), 14 rewritten, 10 eventual, 4 dropped conjuncts and 3 prefixes. 68 of 95 are readable.

**Order arms.** `bench/paper_order.sh` and `bench/paper_mclimb.sh` ran the arms of `docs/dev/order-search.md` at 30 seeds against the stored `tuned` runs, finishing on 2026-11-15: 18,000 model runs and 22,680 trace runs. Net subsumption against `tuned`, models then traces: ordered rules HL +0.159 / +0.236, gated direction +0.278 / +0.298, demotion +0.021 / +0.064 (both not significant), climb +0.895 / +0.857, and all of them combined (`order`) +0.771 / +0.739. Every other result has Holm p ≤ 0.0024 under both readings. The climb and `order` are less spread on the models (−0.091, −0.175) and cover `tuned` better on the traces (+0.147, +0.173); the other arms' diversity is level. `mutation-climb` against `tuned-climb` gives net subsumption +0.298 [0.197, 0.393] on models and +0.083 [0.008, 0.155] on traces (Holm p 0.090, the readings disagree). The trace runs with demotion on (`tuned-demotion`, `tuned-order`) predate the fix of 2026-12-18 to the demotion words under LTLf, so on LTLf sets they can have missed demotions ("Maximality demotion" in `docs/dev/order-search.md`). They have not been rerun. The analysis outputs are in `bench/data/order-stats/`.

Four `tuned-order` runs on Nim heaps=2tokens=2_100 (seeds 3, 7, 11 and 25) hit the 4 h limit at up to 64 GB. The climb rebuilt prefix copies of every long conjunction chain in `canonical()`, and the search's counting threads kept freed automata in glibc arenas (PRs #1 and #2, merged as `6a0c3d7`). Rerun on av3 at 8 GB on 2026-11-16, all four finish in 4,579–8,853 s with 1 or 2 repairs each and a peak of at most 2.56 GB. They are not yet in the trace statistics.

**Climb timing.** `bench/paper_timing.sh` ran seeds 1–3 on an unloaded av2 with 8 jobs (2026-11-15, outputs in `bench/data/*/runs-timing`). The climb adds a median of 0.99 s per model run (5.97 s to 7.56 s, 86 of 100 instances higher, HL +1.95 s) and 0.08 s per trace run (1.31 s to 1.35 s, 112 of 126, HL +0.52 s). Total wall time rises by 25% on models and 67% on traces, led by MCC BridgeAndVehicles and Nim. Repairs match the stored runs on 598 of 600 model runs and 747 of 756 trace runs. This timing predates PRs #1 and #2, which make the climb about 3× cheaper per candidate.
