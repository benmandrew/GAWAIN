# PLAN

Open work only. Finished results live in `docs/dev/` and `bench/notes/`, and the history in git.

## Goal

Weaken a temporal property φ against a reference implementation M with M ⊭ φ: find φ' with φ ⇒ φ' and M ⊨ φ', as strong as possible. CEGIW (`~/projects/cegiw`) solves this for interval bounds only. The search is PEREDUR's genetic algorithm ([github.com/benmandrew/PEREDUR](https://github.com/benmandrew/PEREDUR), local checkout at `~/projects/peredur`), with the realisability check replaced by model checking against M.

## Tasks

- [ ] Paper: fold the four Nim heaps=2tokens=2_100 `tuned-order` reruns (seeds 3, 7, 11, 25; `runs-order` on av3) into the trace statistics, and resolve the two `\todo`s in the paper's `evaluation.tex`.
- [ ] Paper: model diversity. Only 34 of 100 model instances enter the diversity test, held back by random mutation's small maximal sets: a median of 3 repairs against the GA's 5, and more than 3 on 48 instances against the GA's 60. At 120×80 (`div-p3`, 30 of 99 enter) net containment is level (HL −0.005 [−0.162, 0.163], p = 0.99), but each arm covers the other less than its own seed-half control (GA in mutation −0.116, mutation in GA −0.102, both Holm < 0.01). BEEM stays a limitation: no rate moved it, and 1 of 14 BEEM instances enters.
- [ ] Consistent wall times (deferred 2026-11-16). The paper's times come from at least four builds (`e0321fd`, `cf920c3`, `bbc61ff` and the ablation builds), and PRs #1 and #2 made the climb about 3× cheaper per candidate. Both options freeze `src/` first, at `6a0c3d7` unless more changes land.
  - Full rerun: every campaign the paper reports, about 91,000 runs and 1,970 h of summed wall on the old builds (headline 283 h, order arms 958 h, budget 190 h, rate sweep 186 h, ablations 334 h, the rest 16 h), so about 8 days on av2 and av3. Repairs reproduce closely but not exactly, so every statistic is recomputed, and the hosts must stay free of other jobs.
  - Timing pass (recommended): keep the 30-seed result runs, and take every time from one pass on the frozen build on one unloaded host, 8 runs at once, seeds 1–3, the result runs' limits. Times are paired by instance and seed within the pass, and its repairs are checked against the stored runs. Extend `bench/paper_timing.sh` to take a list of arms. About 20 h: headline 2 h, the 5 order arms and `mutation-climb` 5 h, budget 10 h, rate sweep 3 h, more if ablations are timed. Open choice: time every arm, or only those the paper gives times for now (headline, climb, budget).
- [ ] Repair mode as the default (decided 2026-11-04; weakening mode stays the default until then). Repair mode (`search_bench --output any`) reports holders that φ does not imply, and drift (`Counter::drifts`, `score --drift`) scores how far each departs from φ. Both are on branch `repair-incremental` (`4ca4dfd`), with "Repair mode", "Drift" and "Incremental maximality" in its `docs/dev/search.md`. On seed 1, 236 of 629 model non-weakenings reject less than 0.1% of φ's lassos, and in 31 of 99 model runs such a near-weakening keeps more of φ's rejections than every weakening. Steps:
  - Merge `repair-incremental` and measure the batched maximal set (`MAXIMAL_BATCH` = 8) against every pair and per survivor, on the repair-mode runs.
  - One maximality rule for the output: today each class is pruned on its own, so a reported weakening can be implied by a reported non-weakening.
  - The search setting: repair mode runs with `--weakening ignore`, which reverses `8602c8b`. Ablate repair mode against `weakening` at 30 seeds on found rate, net subsumption and diversity.
  - Strength: report *kept* and *share* in place of the rejection strength, which assumes φ ⇒ φ', and decide how to report or filter high-drift repairs (one model repair has share 1).
  - Restate the problem in Goal and the paper: the output is a property of M close to φ, and the CEGIW comparison stays on the weakening subset only.
  - Rerun the headline arms in repair mode, or report repair mode as its own research question beside the weakening-mode headline.
- [ ] Counter cost on large RERS models. On 2018 101 p13 at 120×80 the search waits on the model counter for 1,094 to 1,254 s of a 1,438 to 1,797 s run, with 52 to 60 failed counts per run ("Localisation abstraction" results in `docs/dev/abstraction.md`).
- [ ] Order-guided operators still unbuilt ("Proposed order of work" in `docs/dev/order-search.md`): counterexample-guided sites, then join crossover, each as an arm against the best order arm, reporting repair size beside net subsumption.
- [ ] MTL: a wider interval order and, first, a benchmark set with timed requirements (`docs/dev/order-search.md`, "MTL").
- [ ] Optional: a SYNTCOMP-generated set, with `ltlsynt` controllers as M (`bench/notes/sources.md`).
