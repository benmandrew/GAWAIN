#!/bin/sh
# Timing pass: wall times for every arm the paper reports, from one build, at
# seeds 1-3, 8 jobs on 32 cores so the runs do not contend. Result runs stay
# the stored 30-seed ones; this pass only supplies times, and its repairs are
# checked against the stored runs. Every paired comparison runs on one host:
#   a (av2): models, headline, order arms, rate sweep with `default`, budget
#            15x20 and 60x80
#   b (av3): budget 120x80, then the trace sets, headline and order arms
# The pass first waits until no other campaign (PEREDUR's `peredur` and
# `run_experiments.py`) has run on the host for 5 minutes. Caps, filters and
# nice match the result runs. Outputs go to runs-timing-main.
# usage: paper_timing.sh a|b [JOBS]
set -u
cd ~/aragon/timing
export PATH=$HOME/aragon/spot/bin:$HOME/aragon/eval/bin:$HOME/.local/bin:$PATH
[ "$(ltlfilt --version | head -1 | awk '{print $NF}')" = 2.15.1 ] || { echo 'need Spot 2.15.1' >&2; exit 1; }
F='^(?!beem-anderson\.(3-2|3-4|5-2|5-4|7-4)$|beem-lamport\.8-4$|mcc-MedleyA-PT-09-)'
FB='^(?!beem-anderson\.(3-2|3-4|5-2|5-4|7-4)$|beem-lamport\.8-4$|mcc-MedleyA-PT-09-|mcc-SieveSingleMsgMbox-)'
J=${2:-8}
OUT=runs-timing-main

quiet=0
while [ $quiet -lt 10 ]; do
  if pgrep -x peredur >/dev/null || pgrep -f 'scripts/run_experiments[.]py' >/dev/null; then
    quiet=0
  else
    quiet=$((quiet + 1))
  fi
  sleep 30
done
echo "start $(date -u +%FT%TZ)" > TIMING_STATE

models() { # BUDGET FILTER ARMS
  nice -n 19 python3 -I bench/graded_run.py bench/data/eval $J --seeds 1-3 --arms $3 \
    --budget $1 --out $OUT --filter "$2" --memory-gb 8 --run-timeout 14400 \
    >> bench/data/eval/run-timing-main.log 2>&1
  echo "models $1 $3 $(date -u +%FT%TZ)" >> TIMING_STATE
}
traces() { # ARMS
  nice -n 19 python3 -I bench/graded_run.py bench/data/eval-traces $J --seeds 1-3 --arms $1 \
    --budget 30x30 --out $OUT --memory-gb 12 --run-timeout 14400 \
    >> bench/data/eval-traces/run-timing-main.log 2>&1
  echo "traces $1 $(date -u +%FT%TZ)" >> TIMING_STATE
}

ORDER=tuned-ordered,tuned-gated,tuned-demotion,tuned-climb,tuned-order,mutation-climb
RATES=default,crossover-0,crossover-0.5,crossover-0.9,monotone-0,monotone-0.5,monotone-0.75,rates-0.5
case $1 in
  a)
    models 60x80 "$FB" tuned,mutation-tuned
    models 15x20 "$FB" tuned,mutation-tuned
    models 30x40 "$F" tuned,mutation-tuned,$ORDER
    models 30x40 "$F" $RATES
    ;;
  b)
    models 120x80 "$FB" tuned,mutation-tuned
    traces tuned,mutation-tuned,$ORDER
    ;;
  *) echo 'usage: paper_timing.sh a|b [JOBS]' >&2; exit 2 ;;
esac
echo "done $(date -u +%FT%TZ)" >> TIMING_STATE
