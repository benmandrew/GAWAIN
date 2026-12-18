# Oracle performance

A genetic algorithm asks the model-checking oracle "does M ⊨ φ'?" tens of thousands of times per run. This note measures what one such query costs on each back end, tests which cheaper checks can answer most queries before a model checker runs, and recommends a tiered oracle.

## How the numbers were taken

All numbers come from the local development box (20 cores, 30 GB, shared with other users; load average 6 to 16 during the runs). Unless marked otherwise, every tool ran under `systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 nice -n 10 timeout <s>`, so the figures include a niced, memory-capped scope. The first SPIN breakdowns and the first `gcc` timings on problem101 and problem120 ran before that rule, outside a scope; they are marked "unscoped". Heavy runs were meant to go to `av2` or `av3`, but the SSH call was refused by the permission system, so no number here comes from those hosts. Per-call costs will differ there.

Tool versions: SPIN 6.5.2, nuXmv 2.1.0, Spot 2.15.1 (CLI), gcc 11.4.0. The model is RERS 2016 parallel problems 101 to 106, plus RERS 2017 parallel 101 and 102 for state-space sizes. Candidates were mutants of the RERS properties made by Spot's `ltlgrind` (one and two mutations), which stand in for GA offspring.

The measurement scripts live in the session scratchpad and are not committed. Each was checked against the RERS 2016 solution file before its timings were used: SPIN matched 20 of 20 verdicts on problem101, nuXmv matched 20 of 20 on problem101 and 104, and the explicit-state route below matched 80 of 80 on problems 101 to 104.

## What carries over from PEREDUR

PEREDUR's `docs/dev/performance.md` and the code behind it give five ideas. Four carry over, one with a change.

**Memoised verdicts on a canonical key.** PEREDUR keys every tool cache on `formula_key::canonical()` (commutative operands flattened, ordered and deduplicated, double negation dropped) or `formula_key::renamed()`, which also renames atoms to a canonical sequence. `renamed()` is sound there because satisfiability and model counts do not change under a bijection on atoms. It is **not** sound here: the atoms name observations of M, so `G !p_a` and `G !p_b` have different verdicts on the same M. The oracle cache must use `canonical()` or a stronger *equivalence-preserving* normal form (for example Spot's `ltlfilt --simplify` output). Renaming is sound only by a permutation that is an automorphism of M, which is not worth computing. A model-specific normalisation is also sound: in RERS, at most one action atom holds at any position, so rewriting under that invariant (Spot's `--exclusive-ap`) keeps the verdict. PEREDUR measured that canonical keys remove 13.9% to 22.1% of tool execs depending on the cache; GAWAIN should expect the lower end, since the renaming that gave PEREDUR its extra 2 to 10 points is unavailable.

**Monotone subsumption.** PEREDUR's `RealizabilityChecker` answers a query from an earlier one when realisability is monotone in the change, and removed 26.2% of `ltlsynt` execs with it. The analogue here is the implication order: if M ⊨ ψ and ψ ⇒ φ' then M ⊨ φ', and if M ⊭ ψ and φ' ⇒ ψ then M ⊭ φ'. Both are measured below.

**Lasso-word fingerprints.** `fingerprint::prefilter` evaluates formulas on 256 random lasso words and refutes 95.9% of implication pairs with two machine-word compares. The evaluator (`src/fingerprint/lasso.hpp`) is the piece GAWAIN needs most, because it is also how a counterexample cache checks a candidate against a stored lasso. It caps a lasso at 64 positions (one bit per position). The RERS counterexamples below averaged 7 to 38 positions per property, so the cap fits most of them but needs a fallback path.

**Subprocess hygiene.** Formulas go to tools on stdin through a `memfd`, never as argv (Linux caps one argv string at 131,072 bytes); pipes use `pipe2(O_CLOEXEC)`; one function does every fork and sets `PR_SET_PDEATHSIG`. All of this carries over unchanged.

**Coalescing concurrent misses** was tried in PEREDUR and removed, since the mean batch size was 1.012 and wall time rose 37%. Batching does pay off here for SPIN, where one compile can serve many claims, but only because the GA can hand over a whole generation at once (see below).

## Back end 1: SPIN

A SPIN query has three stages: `spin -a` writes `pan.c`, `gcc` compiles it, and `pan` searches. Times in ms, three runs each, `gcc -O0`, `pan -a -m200000 -w18`:

| Problem | Property | `spin -a` | `gcc -O0` | `pan` | States stored |
|---|---|---|---|---|---|
| 2016/101 | p1 (true) | 15–21 | 358–633 | 10–25 | 14 |
| 2016/101 | p8 (false) | 18–21 | 345–397 | 10–12 | 14 |
| 2016/104 | p1 (false) | 23–26 | 629–766 | 16–19 | 596 |
| 2016/104 | p8 (true) | 18–23 | 605–652 | 573–625 | 113,218 |

The compile dominates every query except a true property on a non-trivial model. Four details matter:

- `gcc -O2` is the wrong default. It took 2.36 s against 0.51 s for `-O0` on problem101 and 15.6 s against 2.1 s on problem120 (hyperfine, 5 runs, unscoped). It speeds the search only on large ones: problem104 p8 took 381–460 ms in `pan` at `-O2` against 573–625 ms at `-O0`.
- `pan`'s default hash table (`-w24`) costs 128 MB and about 100 ms before the search starts: on problem101, `pan` took 0.10 s at 133,440 KB peak by default and under 0.01 s at 4,480 KB with `-w18`. A large `-m` costs the same way: `-m10000000` took 0.57 s at 679,840 KB on a 23-state search. Size `-w` and `-m` from the model's state count.
- One `pan.c` can hold many claims, and `pan -N name` picks one at run time. On problem104, 1 claim compiled in 0.81 s, 20 in 0.79 s, 100 in 1.74 s (`spin -a` plus `gcc`) and 400 in 10.9 s. At 100 claims that is 17 ms of compile per claim, against about 650 ms for a single-claim build.
- Batching has a hard ceiling that fails silently. With 260 or more claims in one file (problem104 has 6 processes), `pan` reported a violation, "end state in claim reached at depth 3", for a candidate that holds and that the 240-claim and 250-claim builds verified. This looks like SPIN's limit of 255 proctypes, since each claim is one. Batches must stay well under 255 minus the process count. The state vector also grows with the batch (176 bytes at 20 claims, 400 at 240), so large batches slow every search a little.

SPIN's state space for RERS is much larger than the model's. The Promela encoding routes each action through a `Listener` process by rendezvous and interleaves the components, so SPIN stores intermediate states that no property can observe. Without a claim and with partial-order reduction off, SPIN stored 34 / 1,537 / 70,933 / 1,870,810 states for 2016 problems 101 to 104 (unscoped), against 11 / 155 / 2,253 / 19,255 states in the action-level Kripke structure below, about 100 times more on problem104. On problem105 the unscoped run reached 5.4 GB in 71 s and was killed, so it **did not complete locally**. A scoped run of p1 with `-DMEMLIM=3500` stopped at 34,000,000 stored states after 311 s with no verdict. Partial-order reduction (on by default) is sound only for stutter-insensitive formulas, so a GA operator that introduces `X` must turn it off.

The back end (`src/oracle/spin.rs`) returns lassos over observable positions: the initial state and each receive into an atom variable, one per RERS action. SPIN's run is a stuttering of that lasso, so the two agree on every `X`-free formula. They need not agree on a formula with `X`, because SPIN's `X` counts its own steps, including the `Listener` and rendezvous steps. A SPIN verdict on such a formula is therefore about SPIN's run, not the model's, and the back end turns any counterexample that its lasso does not refute into `Unknown`. SPIN's translator also ends a safety violation with an `assert` in the claim, which gives a finite trail and no lasso, so the back end rewrites each claim to move to an accepting self-loop instead.

### Depth bound

`pan` runs with a *depth bound* of `-m200000` and a hash table of `-w18`, both sized on RERS models. `pan` allocates its depth-first search (DFS) stack up front, so the bound costs memory on every call: as measured above, `-m10000000` took 0.57 s at 679,840 KB on a 23-state search. A large bound on every call would slow every query on a RERS-size model.

On BEEM the bound was too small. A probe ran one GA run per instance (seed 1, 30 × 40, on av2). Of the `Unknown` back-end calls, 39 of 42 on lamport.6-4, 41 of 43 on peterson.6-4 and all 40 on rether.6-5 ended "search depth exhausted at -m200000", each after about a minute. Run directly on lamport.6-4 with the claim `[](p_someoneincs -> <>!p_someoneincs)`, `pan` at `-m200000` stopped after about 20 s with 11.5 million states stored and no verdict. At `-m10000000 -w26` it completed in 26 s, reached depth 289,939 and stored 12.9 million states with 0 errors, so the property holds. Its DFS stack took 534 MB at that bound.

The back end (`src/oracle/spin.rs`) therefore starts at 200,000. When a search reaches the bound, it reruns that search at 10,000,000, which needs no recompile, and keeps the deep bound for every later search of that back end. A search that reaches the deep bound is `Unknown`. The test `spin_raises_the_depth_bound_of_a_deep_search` in `tests/tools.rs` checks a 300,000-step counter, which the old code answered `Unknown`. The deep bound costs its memory only on the back ends that need it.

## Back end 2: nuXmv

nuXmv has no Promela front end, so the RERS models were translated to SMV from the same Promela (one enumerated variable per component plus `last`, the last action; one `TRANS` disjunct per action). nuXmv reports 19,255 reachable states for problem104, the same count as the explicit Kripke structure.

**Batch mode, one process per query** (hyperfine, 10 runs): 30 ms on problem101 and 786 ms on problem104 (property p2). A file with no specification takes 33 ms on problem104, so start-up is cheap and the cost is the check itself. `-dynamic` made it slower (1.37 s).

**Persistent session** (`nuXmv -source` script: `go` once, then repeated `check_ltlspec -p`): on problem101, 40 queries took 0.10 s, or 2.5 ms each against 30 ms in batch mode. On problem104 the session saves almost nothing, because the cost is the per-formula tableau and fair-state fixpoint, not the model build. Per query, in one session:

- 11 true properties: 0.03–0.13 s each.
- 9 false properties: 0.38–13.2 s each, with counterexample generation on. With `set counter_examples 0` the false ones took 0.38–6.18 s, but the oracle then loses the lasso it needs for the cache below.

**BMC** (`check_ltlspec_bmc -k 30`) took 389 ms per query on the 11-state problem101 and cannot prove a property true: it printed "no counterexample found" for all 60 true queries. It is a falsifier only. **IC3** (`check_ltlspec_ic3` after `build_boolean_model`) took 55 ms per query on problem101 and 1.9 s per query on problem104 (37.9 s for 20). Neither beats BDD checking here.

## Back end 3: explicit Kripke structure and an automaton product

RERS parallel models are finite and small at the action level. A Python script parsed each Promela file into component transition systems, composed them (local actions alone, channel actions as send/receive pairs), and explored the reachable states, where a state is the component states plus the last action. Deadlocked states get a self-loop, as SPIN's stutter extension does. This keeps exactly what an `X`-free property can observe.

| Problem | Components | States | Transitions | Python explore time |
|---|---|---|---|---|
| 2016/101 | 1 | 11 | 13 | < 0.01 s |
| 2016/102 | 2 | 155 | 358 | < 0.01 s |
| 2016/103 | 3 | 2,253 | 6,956 | 0.01 s |
| 2016/104 | 4 | 19,255 | 71,764 | 0.11–0.16 s |
| 2016/105 | 5 | 499,041 | 2,295,530 | 6.6 s |
| 2016/106 | 6 | 649,697 | 3,505,673 | 11.1 s |
| 2017/101 | 4 | 20,093 | 69,187 | 0.09 s |
| 2017/102 | 6 | 1,163,558 | 5,780,665 | 9.9 s |

2016 problems 107 to 112 did not complete locally inside 4 GB and 300 s. The Python explorer stores each state as a tuple of Python objects. The Rust explorer in `src/rers.rs` reproduces these counts and explores 2016/107 (64,021,489 states) in 54 s and 9.8 GB; `docs/dev/rers-kripke.md` has its semantics and timings. Above about 10^8 states, explicit exploration stops being an option and the symbolic back ends are the only route.

The explored structure was written as HOA (state-labelled, acceptance `t`), and each query ran `ltl2tgba '!φ'` and then `autfilt model.hoa --intersect=neg.hoa -c`. The negation took 11.5–13.1 ms per formula (mean over 20, almost all of it process start-up). The product cost:

- problem101 to 103: 12–22 ms per query.
- problem104: 75–90 ms per query (hyperfine), of which 69 ms is parsing the 5.2 MB HOA file. The product and emptiness check itself costs 6–21 ms.
- problem105, with the HOA projected onto the formula's 4–5 atoms (32–34 MB): parsing took 0.70–1.25 s, and the whole query 1.5–6.8 s while another experiment was running.

So per query, the parse is the main cost, and an oracle that keeps M in memory and builds the product with the ¬φ' automaton in process skips it. On problem104 that leaves the 6–21 ms product and the automaton translation. This is the cheapest complete check measured here, 20 to 30 times cheaper than SPIN's single-claim compile (about 650 ms) and comparable to nuXmv's best case on true properties, while a false verdict also yields the lasso for free (`autfilt --product ... --stats=%w`).

Neither model checker is a good source of that graph. `pan -d` and `-D` print the process automata, not the reachable graph. nuXmv's `print_fair_transitions -v -f csv` does dump it, but on problem104 it took 3.25 s and wrote 65,537 lines against 71,764 transitions, so the output looks truncated at 2^16 rows. For Promela inputs, a front end that explores M itself is the dependable route.

### The in-process back end

`Explicit` (`src/oracle/explicit.rs`) implements this route. It keeps the `Kripke` structure from `src/rers.rs` in memory, runs `ltl2tgba -H` on `!(φ')` through `process::run`, reads the generalised Büchi automaton (`src/oracle/hoa.rs`), and searches the product on the fly with Couvreur's SCC-based emptiness check. The check handles several acceptance sets directly, so the automaton needs no degeneralisation, and it uses an explicit stack, so a million-state product cannot overflow the thread stack. At most one action atom holds per Kripke state, so each edge label is read as a bit mask over "only AP i holds" and "no AP holds". Spot's `autfilt --exclusive-ap` would build that restriction into the automaton, but it costs a second process per query (`ltl2tgba` has no such option). A non-empty product gives the lasso directly: the DFS path to the root of the accepting SCC, then a breadth-first cycle inside it through every acceptance set.

`cargo test --test explicit -- --nocapture` checks it. All 80 properties of 2016 problems 101 to 104 get the official verdict, and every lasso fails its formula under `Lasso::satisfies`. SPIN refuses formulas with `X`, since its `X` counts SPIN steps, so this back end decides them, on the action-level positions of `docs/dev/rers-kripke.md`. The same test therefore writes problems 101 and 102 as SMV and compares 336 formulas against nuXmv, 195 of them with `X`, including random mutants of the properties. All 336 verdicts agree.

The per-query cost was measured on av2 (32 cores, load average 15 to 18 from other users, Spot 2.14.5) with `cargo run --release --example explicit_cost -- FILE.pml...` under `systemd-run --user --scope -p MemoryMax=16G -p MemorySwapMax=0 nice -n 10 timeout 1500`. The example times one `ltl2tgba -H` call alone and then the whole `Explicit::check`, and reports the difference as the product cost. The Spot figure includes the polling of `process::run`, whose interval grows 1, 2, 4, 8 ms, which is why it clusters at 7.7 and 15.9 ms on problem104.

| Problem | States | Spot translation, mean | Product and emptiness, mean | Product, max |
|---|---|---|---|---|
| 2016/104 | 19,255 | 11.4 ms | 0.3 ms | 2.7 ms |
| 2016/105 | 499,041 | 17.0 ms | 70.2 ms | 186.5 ms |
| 2017/102 | 1,163,558 | 16.4 ms | 88.9 ms | 370.2 ms |

Each row covers the 20 RERS properties of the problem. On 2016/105 all 20 verdicts also match the solution file. Peak RSS for the whole run, with the largest structure loaded, was 182 MB. On problem104 the product cost is below the noise of the subtraction, so a query costs one Spot process. On the larger models, true properties cost the most, because only they explore the whole product: on 2016/105 the product cost averaged 112 ms over the 9 true properties and 36 ms over the 11 false ones. A whole query there costs about 90 ms, against 1.5–6.8 s for the `autfilt` route above, and SPIN did not finish problem105 at all.

## Back end 4: TAPAAL `verifypn` on Petri nets

`Tapaal` (`src/oracle/tapaal.rs`) checks Model Checking Contest P/T nets with `verifypn` 4.4.2 and replays its trace on the net to get a lasso. `bench/notes/mcc.md` gives the design, the survey of other tools and the full results. The per-query cost was measured on av3 (32 cores, 125 GB, load average about 15 from the run's own 12 jobs and other users) with `bench/mcc_run.sh`, which runs `mcc_check` on 12 instances at once, each under `systemd-run --user --scope -p MemoryMax=16G -p MemorySwapMax=0 nice -n 10`, with 60 s and 12 GB per `verifypn` call. Each time is one `Backend::check`, including every configuration tried, the confirmation of a TRUE under `-ltl -p` and the replay. The TRUE answers were timed in a second pass over the 4,756 candidates with a TRUE, at 6 instances at once next to a second 6-instance pass at similar load. Times cluster at 72 and 92 ms because `process::run` polls at up to 20 ms.

| Check | n | Median | Mean | p2.5–p97.5 | Within 1 s |
|---|---|---|---|---|---|
| FALSE (with lasso) | 9,779 | 93 ms | 1.13 s | 8 ms–12.4 s | 91.6% |
| TRUE, confirmed | 4,683 | 65 ms | 2.33 s | 16 ms–32.0 s | |
| TRUE, first run only | 4,737 | 32 ms | 1.31 s | 8 ms–17.5 s | |

The FALSE row covers the 9,779 of 9,942 FALSE oracle formulas on instances with at most 1e9 states that `verifypn` refuted within 60 s. The TRUE rows cover the negations of those formulas that hold. The last row is from the first pass, before the back end confirmed TRUE: there the default partial-order reduction answered TRUE on one formula that the oracle and `-ltl -p` say is FALSE. Confirmation costs a median of 33 ms per TRUE and turned 35 TRUE answers into timeouts.

## Counterexample (lasso) cache

Every false verdict yields a lasso u·v^ω of M with u·v^ω ⊭ φ'. The cache stores these lassos, and a new candidate whose evaluation on any stored lasso is false is refuted without a model-checking call. This is sound, because each lasso is a real run of M. It can never prove a candidate true.

**Measured hit rate.** For each false RERS property, the mutants were walked in a random order. Each candidate was checked against the stored lassos first, then given a ground-truth verdict by the explicit back end, and on a cache miss its counterexample was added.

| Problem | Candidates | False | Refuted by cache | Lassos stored | Cache check (Python) |
|---|---|---|---|---|---|
| 2016/101 (8 properties) | 378 | 277 | 265 (95.7%) | 12 | 38–142 µs |
| 2016/104 (9 properties) | 704 | 598 | 569 (95.2%) | 29 | 37–682 µs |

At most 6 lassos per property were enough, and the cache never refuted a true candidate. The rate is high because mutants of one φ fail for the same few reasons: most refutations happen on the run that already refutes φ. A GA population descends from φ in the same way, so the same holds there, but later generations contain more true candidates, which the cache cannot answer. Mean lasso length was 7 to 38 positions. The cache check took microseconds in Python, hundreds of times cheaper than the 150–470 ms model-checking call that produced each ground truth.

The cache also makes the negative half of the implication order redundant. If M ⊭ ψ and φ' ⇒ ψ, then the lasso stored for ψ violates ψ and therefore φ', so the lasso test already refutes φ' with no implication check. Only the positive half (M ⊨ ψ, ψ ⇒ φ') needs its own tier.

## Implication from known truths

On the same problem104 walk, 106 candidates were true. For each one, Spot was asked whether any earlier true candidate of the same property implies it (`ltlfilt -F known --imply=φ'`, one exec per candidate against a mean of 11.5 known truths). **66 of 106 (62%)** were proved true this way, at 10.8 ms per exec. A single implication exec costs 12.9 ms, the same as an `ltlfilt` that does nothing (13.9 ms), so start-up dominates. Batched, 2,400 implication checks ran in one 128 ms exec, about 53 µs each. Some of the 66 are equivalent rewrites that a canonical key would also catch; the experiment did not separate the two.

The known-true set can grow large, so it should be kept as an antichain of the strongest truths found so far, and pairs should go through PEREDUR's lasso fingerprint first (which refuted 95.9% of pairs there). A known-true ψ can imply φ' only if every sampled word that satisfies ψ also satisfies φ', and the fingerprint test finds most counterexamples to that. The GAWAIN port (`src/oracle/implication.rs`) refuted all 208 Spot-refuted pairs on 400 random formula and mutant pairs over three atoms, and ruled out none of the 192 implied ones. These counts use the batched `--satisfiable` check; `ltlfilt --imply` in Spot 2.15.1 rejects 4 of the 192 implications, including `false --imply=true`.

Overall, on problem104 the two cheap tiers answered 635 of 704 candidates (90.2%). Only 69 (9.8%) needed a model-checking call.

## Persistent processes, parallelism and resource limits

Fixed per-process costs: a Spot CLI call costs 13–14 ms before it does any work (the fork server below removes most of it), nuXmv 30–33 ms, and a SPIN query 350–970 ms of compile. The oracle should therefore (a) do the lasso and fingerprint tiers in process, (b) send implication queries in batches, one `ltlfilt` exec per candidate, or link Spot (C++) through FFI, (c) keep M in memory for the explicit back end, (d) use one long-lived nuXmv session per worker thread, and (e) for SPIN, compile one `pan.c` per generation with at most about 200 claims and run `pan -N` per candidate.

Queries are independent, so they parallelise without coordination. Measured peak RSS per query: `pan` 4.5 MB at `-w18` but 133 MB at the default `-w24`; nuXmv 48 MB on problem104; `autfilt` 24 MB on problem104 and 163 MB on problem105.

These figures are per call, and a SPIN search on problem105 grew to 5.4 GB in 71 s, so the oracle must cap its own children. The recommended order:

1. Put the whole worker pool in one cgroup v2 scope with `MemoryMax`, `MemorySwapMax=0` and a CPU weight, and give each child its own sub-cgroup with a per-query `MemoryMax`. The memory OOM killer then hits only that child, which the oracle reports as "unknown (out of memory)", never as a verdict. Under systemd that means starting GAWAIN under `systemd-run --user --scope -p MemoryMax=...`, or creating sub-cgroups under the delegated user subtree and writing the child's PID into `cgroup.procs` before `exec`.
2. Where cgroup delegation is unavailable (macOS, containers), set `RLIMIT_AS` and `RLIMIT_CPU` with `setrlimit` in the spawn path between fork and exec (`pre_exec` in Rust's `Command`). `RLIMIT_AS` counts virtual memory, so set it with headroom. macOS 26 rejects any `RLIMIT_AS` below the address space a process maps at start: 64 GiB returns `EINVAL` and 1 TiB is accepted. On macOS, `process::run` therefore polls the summed `ri_phys_footprint` of the child's process group on each wait poll (every 1 to 20 ms) and kills the group with `SIGKILL` past the cap. A fast allocator can overshoot by what it allocates in one poll interval.
3. Pass the tool's own limit too: `pan` takes `-DMEMLIM=<MB>` at compile time and stops cleanly, and nuXmv takes a time limit. A clean stop gives a better message than a kill.
4. Start each child in its own process group (`setsid`), kill the group on timeout, and keep PEREDUR's `PR_SET_PDEATHSIG`, since `pan` and `gcc` spawn their own children. `PR_SET_PDEATHSIG` is Linux-only, so on macOS a child can outlive GAWAIN if GAWAIN dies before it kills the group.

**Waiting for a tool.** `process::run` used to poll for a tool's exit after pauses of 1, 2, 4, 8, and 16 ms, then every 20 ms, so it found a 9 ms `ltlfilt` at about 15 ms. On Linux it now sleeps on a pidfd until the tool exits. Wall times in seconds, median of five interleaved runs per side at seed 1 on the shared development box, with every tool run as an exec:

| Instance | Poll | Pidfd | Poll, climb | Pidfd, climb |
|---|---|---|---|---|
| RERS 2016 102 p2 | 2.82 | 1.67 | 5.53 | 3.22 |
| RERS 2016 103 p9 | 6.45 | 4.42 | 12.34 | 8.02 |
| BEEM peterson.3-4 | 7.38 | 5.40 | 8.21 | 5.59 |
| flie equal_0039 | 1.77 | 1.06 | 1.76 | 1.26 |
| ltlf-learning universality3_100_64_42 | 1.08 | 0.75 | 1.25 | 0.83 |

The repairs and counters were the same in every run of an instance and arm.

A timed-out or killed query has no verdict. The oracle must not cache it as false, and must not let the GA treat it as true.

### Spot fork server

Where `<tool>-forkserver` sits beside `ltlfilt`, `ltl2tgba`, or `ltlf2dfa` on `PATH`, `process::run` sends the call there in place of an exec. Each binary is Spot's own tool linked with `tools/spot-forkserver.cpp`, which builds BuDDy's node table once and then forks a child per request to run the tool's `main`. The idea comes from PEREDUR's `spot-forkserver`. `flake.nix` builds the three binaries inside the Spot derivation, on Linux only. Elsewhere, and on av2 and av3, the calls are execs as before.

Most Spot calls of a search are small. Thirty logged runs of commit `4ec3b54` (15 instances of the evaluation sets, with and without `--climb on`, seed 1, 30 generations of 40 on models and 30 on trace sets) made between 62 and 2,023 Spot calls each in the 29 that finished within 200 s; the MCC instance Railroad-PT-010 with the climb did not. On the explicit back end, 45% to 95% of the wall time passed with at least one Spot call running. On those instances the climb multiplied the `ltlfilt` calls by 5 to 9. Since then the gate tries words before Spot (commit `6d5e15a`), which more than halved Spot's tier-2 calls with the climb on the two RERS instances below (457 to 192 and 822 to 412).

Replaying the 12,429 distinct calls that took under 200 ms in those runs, through an exec and through a warm server, gave the same exit code, stdout, and stderr on all of them:

| Call | Calls | Exec, median | Server, median |
|---|---|---|---|
| `ltlfilt -r2 --ap=0` | 7,792 | 8.73 ms | 1.86 ms |
| `ltlfilt -v --satisfiable` | 2,751 | 11.45 ms | 4.49 ms |
| `ltlfilt -r` | 19 | 11.69 ms | 4.86 ms |
| `ltl2tgba -H` | 794 | 9.58 ms | 3.23 ms |
| `ltl2tgba -D -H` | 585 | 16.95 ms | 11.28 ms |
| `ltlf2dfa --mtdfa-dot` | 318 | 12.46 ms | 5.92 ms |
| `ltlf2dfa -Ht` | 170 | 17.27 ms | 10.25 ms |

Whole runs on commit `6d5e15a`, wall time in seconds, median of three interleaved runs at seed 1 on the shared development box (load average about 12):

| Instance | Exec | Server | Exec, climb | Server, climb |
|---|---|---|---|---|
| RERS 2016 102 p2 | 2.49 | 0.89 | 4.91 | 1.19 |
| RERS 2016 103 p9 | 5.06 | 3.85 | 11.48 | 4.60 |
| MCC AutoFlight-PT-02a LTLFireability-02 | 17.57 | 18.12 | 22.49 | 21.81 |
| BEEM peterson.3-4 | 6.30 | 4.90 | 6.51 | 5.14 |
| flie equal_0039 | 1.53 | 0.70 | 1.65 | 0.76 |
| ltlf-learning universality3_100_64_42 | 1.07 | 0.35 | 1.21 | 0.35 |
| Scarlet f_01_nw_100_ml_45_2 | 2.01 | 1.13 | 2.33 | 1.57 |

Every run reported the same repairs and counters as the other runs of its instance and arm. AutoFlight shows no gain, because its time goes to `verifypn` and to a few long `ltl2tgba -D` batches: 99 replays of those batches took 21.5 s as execs and 20.9 s through a server. A faster call can also decide a formula that an exec leaves at its timeout, so a run with Spot calls near a limit can differ between a host with servers and a host without.

A call behaves as an exec does in every other respect:

- **Limits.** The child sets `RLIMIT_AS` and `RLIMIT_CPU` on itself before the tool starts. At the timeout, or at the run's cutoff, the client kills the server's process group, tool included, and the next call starts a new server.
- **Lifetime.** The server polls its stdin while a tool runs. The kernel closes that pipe however GAWAIN dies, the server then exits, and `PR_SET_PDEATHSIG` kills the tool. An idle server exits at end of input. On SIGTERM a busy server's group is killed with the other children.
- **History.** The server allocates no heap memory after start-up, so each child starts from the same heap and an answer depends only on its request. PEREDUR needs a second process, the zygote, for this, because its server does allocate.
- **Failure.** A server that breaks in any other way is killed, the call runs as an exec in the time left, and the run uses execs from then on, with one line on stderr.

PEREDUR links five tools into one server, which needs renamed symbols and a check for clashes between the tools' weak symbols. One binary per tool avoids both. The cost is one idle server per tool and concurrent caller, at 15 MB resident each. The server keeps Spot's own BuDDy settings; PEREDUR's smaller first table was not measured here.

## Recommended oracle

`docs/dev/oracle.md` describes the implemented tiers 0 to 2 and their counters.

Order the checks cheapest first and stop at the first answer:

| Tier | Check | Answers | Measured cost |
|---|---|---|---|
| 0 | Verdict memo keyed on `canonical()` or Spot-simplified text (never renamed atoms) | repeats, both verdicts | a hash lookup |
| 1 | Evaluate φ' on every stored lasso of M | false | 37–682 µs in Python; refuted 95.2–95.7% of false mutants |
| 2 | Fingerprint prefilter, then Spot implication from the antichain of known truths | true | 10.8 ms per candidate as one exec; 53 µs per pair batched; proved 62% of true mutants |
| 3a | Explicit M in memory, product with the ¬φ' automaton, emptiness check; store the lasso on failure | both | problem104: 12 ms translation + 6–21 ms product (75–90 ms through the CLI); in process (`Explicit`, av2): 11 ms + 0.3 ms on problem104, 17 ms + 70 ms on 105 |
| 3b | nuXmv, one persistent session per worker | both | problem104: 0.03–0.13 s true, 0.38–13.2 s false |
| 3c | SPIN, one `pan.c` per generation with ≤ 200 claims | both | problem104: 17 ms compile per claim at 100 claims, plus 16–625 ms search |

Tier 3a should be the default whenever M can be explored, which covers RERS 2016 parallel problems 101 to 106 and 2017 problems 101 and 102. Use nuXmv for models too large to explore. Keep SPIN for parity with CEGIW and for Promela models with data that neither of the others handles, and run it batched. Every complete check that fails feeds tier 1; every one that succeeds feeds tier 2.

With tiers 1 and 2 answering 90.2% of candidates on problem104, a run of 20,000 queries reaches a model checker about 2,000 times. At tier 3a's measured cost (about 30 ms on problem104) those 2,000 calls take about a minute; as single-claim SPIN builds (about 650 ms each) they would take about 22 minutes, and all 20,000 queries without the cheap tiers about 3.6 hours.

Open questions:

- These hit rates come from `ltlgrind` mutants. They should be re-measured on real GA populations, where later generations contain more true candidates.
- Formulas with `X` break both SPIN's partial-order reduction and the action-level Kripke structure. Either keep the GA's operators `X`-free (no RERS property uses `X`) or fix the model semantics before allowing `X`.
- None of these timings come from `av2` or `av3`. Re-run the tier 3 timings there before sizing a campaign.
