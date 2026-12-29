#!/usr/bin/env bash
# Proofs made in several parts, through the CLI, with real proofs (tests/MATRIX.md, "Split proofs
# (proved)"): a split proof of examples/quick and its verification, the two steps as commands of
# their own, and the refusal of leaf proofs the aggregator does not claim. Slow: every case that
# proves takes minutes on a CPU host, about an hour in all on 64 threads.
# Prints one line per case: <id> <PASS|FAIL|SKIP> <note>. Exit status 1 if any case fails.
#
# Each wrong leaf proof is given to `aggregate` twice: with pico-lean's own comparison of the
# aggregator's claims with the leaf proofs (it must be refused at once, by leaf), and with that
# comparison off (`--fault split-unchecked:own`), where Pico's prover has to refuse: when it
# takes the stored proof as a sub-proof, or when the guest's claims are not the sub-proofs it
# was given. Nothing is proved in either case.
#
# Environment:
#   PL     pico-lean built with `--features test-faults`   (required). A build with `cuda`
#          proves on its cards: give it `--gpu` in PROVE
#   W      scratch dir                                    (default: ./split-prove-work)
#   PROVE  extra arguments of every command that plans or proves, such as
#          "--threads 64 --concurrency 2" or "--gpu": settings that `prove`, `prove-leaf` and
#          `aggregate` all take
#   OTHER_PROGRAM  optional: a command `<cmd> <bytes file> <out file>` that proves, in whitelist
#          mode at the pinned Pico revision, a program other than the leaf that commits the bytes
#          of the first file, and writes the root envelope (v3) of that proof to the second.
#          Without it the case of a leaf proof of another program (SR1) is skipped.
set -uo pipefail
ulimit -c 0
HERE=$(cd "$(dirname "$0")" && pwd)
: "${PL:?set PL to the pico-lean binary}"
W=${W:-$PWD/split-prove-work}
mkdir -p "$W"
read -r -a PROVE <<<"${PROVE:-}"
# A build without cards starts the workers of a card, and the aggregator's child, as if it saw one.
PRETEND=()
[[ " ${PROVE[*]} " == *" --gpu "* ]] || PRETEND=(PICO_LEAN_PRETEND_CARDS=1)
ONE_CARD=${CUDA_VISIBLE_DEVICES:-0}
ONE_CARD=${ONE_CARD%%,*}
FAILS=0

record() { # id ok note
  local verdict=PASS
  if [[ $2 != 1 ]]; then verdict=FAIL; FAILS=$((FAILS + 1)); fi
  printf '%-12s %-5s %s\n' "$1" "$verdict" "$3"
}
skip() { printf '%-12s %-5s %s\n' "$1" SKIP "$2"; } # id note
say() { echo "---- $* ($(date -u +%H:%M:%S))"; }

rm -rf "$W/quick"; cp -r "$HERE/../examples/quick" "$W/quick"
Q=$W/quick; QT=Quick.eq_chain
SPLIT=(--split always --split-cycles 100000)
AGG=$("$PL" vkey --program agg 2>/dev/null)
SINGLE=$("$PL" vkey --program single 2>/dev/null)
LEAF=$("$PL" vkey --program leaf 2>/dev/null)

# prove_quick <out> <args...>: `prove` on the example; sets RC.
prove_quick() {
  local out=$1; shift
  mkdir -p "$(dirname "$out")"
  (cd "$Q" && "$PL" prove MyProof.lean --theorem $QT --challenge Challenge.lean --out "$out" "$@") \
    >"$out.stdout" 2>"$out.stderr"
  RC=$?
}
# verify_quick <public dir> <vkey args...>: sets RC; the output is in $W/verify.out.
verify_quick() {
  local pub=$1; shift
  (cd "$Q" && "$PL" verify "$pub" --challenge Challenge.lean --theorem $QT "$@") >"$W/verify.out" 2>&1
  RC=$?
}
L1=private/split/leaf-000000-000001

# SV1: one command proves the two leaves and the aggregator; the proof verifies with the
# aggregator's id.
say "SV1: prove --split"
A=$W/a/out
prove_quick "$A" "${SPLIT[@]}" "${PROVE[@]}"
ok=0
if [[ $RC == 0 ]] && grep -q 'in 2 leaf proof(s) and an aggregator proof' "$A.stdout"; then
  verify_quick "$A/public" --vkey "$AGG"
  [[ $RC == 0 ]] && grep -q '^VERIFIED' "$W/verify.out" && ok=1
fi
record SV1 $ok "prove --split always, 2 leaves: verify rc=$RC $(grep -E '^error' "$A.stderr" | cut -c1-90)"

# SV2: the id of such a proof is the aggregator's alone.
verify_quick "$A/public" --vkey "$SINGLE"; r1=$RC
verify_quick "$A/public" --vkey "$LEAF"; r2=$RC
verify_quick "$A/public" --vkey "$SINGLE" --vkey "$AGG"; r3=$RC
ok=0; [[ $r1 == 3 && $r2 == 3 && $r3 == 0 ]] && ok=1
record SV2 $ok "verify with the single-run id rc=$r1, the leaf's rc=$r2, both single and aggregator rc=$r3"

# SV3: the leaves are not proved twice: `prove-leaf` on the finished run finds both proofs.
"$PL" prove-leaf "$A" "${PROVE[@]}" >"$W/sv3.stdout" 2>"$W/sv3.stderr"; RC=$?
ok=0
[[ $RC == 0 && $(grep -c 'verifies; not proved again' "$W/sv3.stderr") == 2 ]] &&
  ! grep -q 'proving' "$W/sv3.stderr" && ok=1
record SV3 $ok "prove-leaf on a finished run: rc=$RC, $(grep -c 'not proved again' "$W/sv3.stderr") leaf proof(s) found"

# SV3:cut: the count `prove-leaf` ends with is of leaf proofs it has looked at, not of files:
# with leaf 2's file cut short it is one of two, and `aggregate` is not named.
X=$W/x/out
rm -rf "$W/x"; mkdir -p "$W/x"; cp -r "$A" "$X"
L2=$(ls -d "$X"/private/split/leaf-*/ | sed -n 2p)
head -c 1000 "${L2}root.v3" >"${L2}root.cut" && mv "${L2}root.cut" "${L2}root.v3"
"$PL" prove-leaf "$X" --leaf 1 "${PROVE[@]}" >"$W/sv3cut.stdout" 2>"$W/sv3cut.stderr"; RC=$?
ok=0
[[ $RC == 0 ]] && grep -q '^1 of 2 leaf proof(s) are in' "$W/sv3cut.stdout" &&
  ! grep -q 'makes the proof' "$W/sv3cut.stdout" &&
  grep -q "leaf 2 of 2: the file .* is not this leaf's proof" "$W/sv3cut.stderr" && ok=1
record SV3:cut $ok "leaf 2's file cut to 1000 bytes: rc=$RC, $(head -1 "$W/sv3cut.stdout" | cut -c1-40)"

# SV4: the unsplit proof of the same theorem commits the same bytes but for the checker id
# (bytes 4..36), and is not accepted under the aggregator's id. Its run is counted in the
# emulator first (the estimate's band is given for the test, so that it cannot tell), and the
# proof is made on that count.
say "SV4: the unsplit proof, counted first"
U=$W/u/out
prove_quick "$U" --split never --fault one-run-band:1:1000000000 "${PROVE[@]}"; rp=$RC
grep -q '^one run holds this proof: .* its count in the emulator is [0-9]* units' "$U.stderr" &&
  grep -qE '^cycles=[0-9]+ chunks=[0-9]+ rows=[0-9]+ ' "$U/private/emulated.txt" || rp="$rp (no count)"
verify_quick "$U/public" --vkey "$SINGLE"; r1=$RC
verify_quick "$U/public" --vkey "$AGG"; r2=$RC
same_but_checker_id() { # <committed A> <committed B>
  python3 -I - "$1" "$2" <<'PY'
import sys
a, b = (open(p, 'rb').read() for p in sys.argv[1:3])
sys.exit(0 if a[:4] == b[:4] and a[36:] == b[36:] and a[4:36] != b[4:36] else 1)
PY
}
ok=0
[[ $rp == 0 && $r1 == 0 && $r2 == 3 ]] &&
  same_but_checker_id "$U/public/committed.bin" "$A/public/committed.bin" && ok=1
record SV4 $ok "unsplit: prove rc=$rp, verify with its own id rc=$r1, with the aggregator's rc=$r2; same committed bytes but for the checker id"

# Leaf proofs the aggregator of run A does not claim.
# B: the same split planned again (other salts), leaf 1 proved.
say "inputs: a second run of the split, and one under another public environment"
B=$W/b/out
prove_quick "$B" "${SPLIT[@]}" --execute-only "${PROVE[@]}"
"$PL" prove-leaf "$B" --leaf 1 "${PROVE[@]}" >"$W/b.stdout" 2>"$W/b.stderr"; rb=$RC$?
# C: the same split under another public environment (one more public module), leaf 1 proved.
C=$W/c/out
prove_quick "$C" "${SPLIT[@]}" --execute-only --public-module Std.Data.HashMap.Basic "${PROVE[@]}"
"$PL" prove-leaf "$C" --leaf 1 "${PROVE[@]}" >"$W/c.stdout" 2>"$W/c.stderr"; rc_=$RC$?
ok=0
[[ $rb == 00 && $rc_ == 00 && -f $B/$L1/root.v3 && -f $C/$L1/root.v3 ]] &&
  ! cmp -s "$B/$L1/record.bin" "$A/$L1/record.bin" &&
  ! cmp -s "$C/private/split/statement.bin" "$A/private/split/statement.bin" && ok=1
record SR:inputs $ok "a leaf of another run (rc $rb) and of another public environment (rc $rc_)"
# O: another program that committed exactly leaf 1's record of run A.
OTHER=
if [[ -n ${OTHER_PROGRAM:-} ]]; then
  if $OTHER_PROGRAM "$A/$L1/record.bin" "$W/other.root.v3" >"$W/other.log" 2>&1 && [[ -s $W/other.root.v3 ]]; then
    OTHER=$W/other.root.v3
  else
    record SR1:input 0 "OTHER_PROGRAM made no root envelope (see $W/other.log)"
  fi
fi

# refuse <id> <left|moved> <pattern> <fault args...>: `aggregate` on a copy of run A must fail
# with a message that matches, and leave no proof of its own in public/. What becomes of run
# A's proof there is the second argument. `left`: the run is refused before it changes
# anything, the proof is still in public/, and the last line says that it is an earlier run's.
# `moved`: the run fails after it took public/ over, public/ holds no proof, and run A's is in
# the one directory private/earlier/compress-<time>.
R=$W/r/out
rm -rf "$W/r"; mkdir -p "$W/r"; cp -r "$A" "$R"
refuse() {
  local id=$1 where=$2 pattern=$3; shift 3
  local t0=$SECONDS
  "$PL" aggregate "$R" "${PROVE[@]}" "$@" >"$W/r/$id.stdout" 2>"$W/r/$id.stderr"; RC=$?
  local ok=0 at=lost
  if cmp -s "$R/public/proof.bin" "$A/public/proof.bin" && [[ ! -e $R/private/earlier ]] &&
    tail -1 "$W/r/$id.stderr" | grep -q '^earlier proof: .* was not changed: it holds the COMPRESS proof of an earlier run'; then
    at=left
  elif [[ ! -e $R/public/proof.bin ]] && cmp -s "$(echo "$R"/private/earlier/compress-*)/proof.bin" "$A/public/proof.bin"; then
    at=moved
  fi
  [[ $RC != 0 && $at == "$where" ]] && grep -qE "$pattern" "$W/r/$id.stderr" && ok=1
  record "$id" $ok "rc=$RC in $((SECONDS - t0)) s, the earlier proof $at: $(grep -E '^error' "$W/r/$id.stderr" | cut -c1-230)"
}
UNCHECKED=(--fault split-unchecked:own)

say "refusals with pico-lean's own checks: at once, by leaf"
if [[ -n $OTHER ]]; then
  refuse SR1 left 'leaf 1 of 2.*proof of another program' --fault "leaf-root:1=$OTHER"
else
  skip SR1 "no OTHER_PROGRAM: a leaf proof of another program is not tried"
fi
refuse SR2 left 'leaf 1 of 2.*committed another record' --fault "leaf-root:1=$B/$L1/root.v3"
refuse SR3 left 'leaf 1 of 2.*is the proof of leaf 2' --fault leaf-roots-swap:1,2
refuse SR4 left 'claims 2 leaf proof\(s\) and 1 are given' --fault leaf-root-drop:2
refuse SR5 left 'leaf 1 of 2.*committed another record' --fault "leaf-root:1=$C/$L1/root.v3"

say "the same without them: Pico's prover must refuse, by leaf, before anything is proved"
if [[ -n $OTHER ]]; then
  refuse SR1:pico moved 'proof given for leaf 1 is a proof of another program' \
    --fault "leaf-root:1=$OTHER" "${UNCHECKED[@]}"
else
  skip SR1:pico "no OTHER_PROGRAM"
fi
NOT_ITS_RECORD="proof given for leaf 1 is not a proof of that leaf's record"
refuse SR2:pico moved "$NOT_ITS_RECORD" --fault "leaf-root:1=$B/$L1/root.v3" "${UNCHECKED[@]}"
refuse SR3:pico moved "$NOT_ITS_RECORD" --fault leaf-roots-swap:1,2 "${UNCHECKED[@]}"
refuse SR4:pico moved 'none of them is the proof of leaf 2' --fault leaf-root-drop:2 "${UNCHECKED[@]}"
refuse SR5:pico moved "$NOT_ITS_RECORD" --fault "leaf-root:1=$C/$L1/root.v3" "${UNCHECKED[@]}"

# SC: the control. With no fault the same command proves, and the proof verifies.
say "SC: control"
"$PL" aggregate "$R" "${PROVE[@]}" >"$W/r/SC.stdout" 2>"$W/r/SC.stderr"; ra=$?
verify_quick "$R/public" --vkey "$AGG"
ok=0; [[ $ra == 0 && $RC == 0 ]] && ok=1
record SC $ok "aggregate with no fault rc=$ra, verify rc=$RC"

# SV5: a run made by the three commands of their own: plan (B, above), the remaining leaf, the
# aggregator. It verifies, with other leaf records than run A and the same statement.
say "SV5: prove-leaf and aggregate on the stored split"
"$PL" prove-leaf "$B" "${PROVE[@]}" >"$W/sv5.stdout" 2>"$W/sv5.stderr"; r1=$?
"$PL" aggregate "$B" "${PROVE[@]}" >>"$W/sv5.stdout" 2>>"$W/sv5.stderr"; r2=$?
verify_quick "$B/public" --vkey "$AGG"
ok=0
[[ $r1 == 0 && $r2 == 0 && $RC == 0 && $(grep -c 'not proved again' "$W/sv5.stderr") == 1 ]] &&
  cmp -s "$B/public/committed.bin" "$A/public/committed.bin" && ok=1
record SV5 $ok "prove-leaf rc=$r1 (leaf 1 found, leaf 2 proved), aggregate rc=$r2, verify rc=$RC"

# SV6: streaming resilience with real leaf proofs: when a streaming worker proves its first leaf
# (`.part`) and then fails on its second leaf, `split::run` still finishes `plan.json`, the first
# leaf's `.part` is verified and atomically promoted to `root.v3`, any `.part` remnant is cleaned,
# a fresh `prove` refuses over the kept leaf proof naming `prove-leaf`, and `prove-leaf` +
# `aggregate` resume without re-proving the kept leaf. The run sees one card: the example has two
# leaves, and a worker proves a second one only where it is the only worker.
say "SV6: streaming partial failure keeps proved leaf and resumes via prove-leaf"
S6=$W/s6/out
rm -rf "$W/s6"; mkdir -p "$W/s6"
(cd "$Q" && env "${PRETEND[@]}" CUDA_VISIBLE_DEVICES="$ONE_CARD" \
  PICO_LEAN_TEST_STREAM=fail-second-leaf "$PL" prove MyProof.lean --theorem $QT --challenge Challenge.lean \
  --out "$S6" "${SPLIT[@]}" "${PROVE[@]}") >"$S6.stdout" 2>"$S6.stderr"; r_fail=$?
s6_roots=$(find "$S6/private/split" -name 'root.v3' 2>/dev/null | wc -l | tr -d ' ')
s6_parts=$(find "$S6/private/split" -name 'root.v3.part' 2>/dev/null | wc -l | tr -d ' ')
prove_quick "$S6" "${SPLIT[@]}" "${PROVE[@]}"; r_refuse=$RC
"$PL" prove-leaf "$S6" "${PROVE[@]}" >"$W/sv6.leaf.out" 2>"$W/sv6.leaf.err"; r_resume=$?
"$PL" aggregate "$S6" "${PROVE[@]}" >"$W/sv6.agg.out" 2>"$W/sv6.agg.err"; r_agg=$?
verify_quick "$S6/public" --vkey "$AGG"
ok=0
if [[ $r_fail == 1 && -f $S6/private/split/plan.json && $s6_roots == 1 && $s6_parts == 0 &&
      $r_refuse == 1 && $r_resume == 0 && $r_agg == 0 && $RC == 0 ]] &&
   grep -q 'holds the proof of 1 leaf(s)' "$S6.stderr" &&
   [[ $(grep -c 'not proved again' "$W/sv6.leaf.err") == 1 ]]; then
  ok=1
fi
record SV6 $ok "partial fail rc=$r_fail (kept=$s6_roots, parts=$s6_parts), refuse prove rc=$r_refuse, resume rc=$r_resume/$r_agg, verify rc=$RC"

# SV7: post-EOF worker crash after all leaves are proved does not fail `prove`, and `--no-overlap`
# also proves and verifies end-to-end.
say "SV7: post-EOF worker crash recovery and --no-overlap"
S7=$W/s7/out
rm -rf "$W/s7"; mkdir -p "$W/s7"
(cd "$Q" && env "${PRETEND[@]}" PICO_LEAN_TEST_STREAM=crash-on-eof \
  "$PL" prove MyProof.lean --theorem $QT --challenge Challenge.lean \
  --out "$S7" "${SPLIT[@]}" "${PROVE[@]}") >"$S7.stdout" 2>"$S7.stderr"; r_eof=$?
verify_quick "$S7/public" --vkey "$AGG"; v_eof=$RC
S8=$W/s8/out
prove_quick "$S8" "${SPLIT[@]}" --no-overlap "${PROVE[@]}"; r_noov=$RC
verify_quick "$S8/public" --vkey "$AGG"; v_noov=$RC
ok=0
[[ $r_eof == 0 && $v_eof == 0 && $r_noov == 0 && $v_noov == 0 ]] &&
  ! grep -q 'warming .* GPU leaf worker' "$S8.stderr" && ok=1
record SV7 $ok "crash-on-eof rc=$r_eof (verify=$v_eof), --no-overlap rc=$r_noov (verify=$v_noov)"

# SV8: a `prove` that is killed while its child proves the aggregator takes the child with it, and
# leaves the leaf proofs, no proof in `public/` and a directory that `aggregate` finishes. The child
# is given the first visible card alone.
say "SV8: prove killed during the aggregator's proof"
S9=$W/s9/out
rm -rf "$W/s9"; mkdir -p "$W/s9"
(cd "$Q" && exec env "${PRETEND[@]}" "$PL" prove MyProof.lean --theorem $QT \
  --challenge Challenge.lean --out "$S9" "${SPLIT[@]}" "${PROVE[@]}") \
  >"$S9.stdout" 2>"$S9.stderr" & killed=$!
while kill -0 $killed 2>/dev/null && ! grep -q '^aggregator: prove' "$S9.stderr"; do sleep 0.2; done
child=$(pgrep -P $killed -f __aggregate)
given=$(tr '\0' '\n' <"/proc/${child:-self}/environ" | sed -n 's/^CUDA_VISIBLE_DEVICES=//p')
kill -KILL $killed 2>/dev/null; wait $killed 2>/dev/null; r_kill=$?
for _ in $(seq 50); do [[ -n $child && -e /proc/$child ]] || break; sleep 0.2; done
ended=0; [[ -n $child && ! -e /proc/$child ]] && ended=1
s9_roots=$(find "$S9/private/split" -name 'root.v3' | wc -l | tr -d ' ')
s9_public=$(find "$S9/public" -name 'proof*' 2>/dev/null | wc -l | tr -d ' ')
"$PL" aggregate "$S9" "${PROVE[@]}" >"$W/sv8.agg.out" 2>"$W/sv8.agg.err"; r_agg=$?
verify_quick "$S9/public" --vkey "$AGG"
ok=0
[[ $ended == 1 && $given == "$ONE_CARD" && $r_kill == 137 && $s9_roots == 2 && $s9_public == 0 && $r_agg == 0 && $RC == 0 ]] && ok=1
record SV8 $ok "killed rc=$r_kill, child ended=$ended (given card $given of ${CUDA_VISIBLE_DEVICES:-all}), leaf proofs=$s9_roots, public proofs=$s9_public, aggregate rc=$r_agg, verify rc=$RC"

# SV9: where no streaming worker proves the leaves (with this fault none is started), `prove` leaves
# them to a worker all the same: proved in its own process, they would keep the card from the child
# that proves the aggregator.
say "SV9: no streaming worker, one card, the aggregator's child on it"
S10=$W/s10/out
mkdir -p "$W/s10"
(cd "$Q" && env "${PRETEND[@]}" CUDA_VISIBLE_DEVICES="$ONE_CARD" "$PL" prove MyProof.lean \
  --theorem $QT --challenge Challenge.lean --out "$S10" "${SPLIT[@]}" "${UNCHECKED[@]}" \
  "${PROVE[@]}") >"$S10.stdout" 2>"$S10.stderr"; r_prove=$?
verify_quick "$S10/public" --vkey "$AGG"
ok=0; [[ $r_prove == 0 && $RC == 0 ]] && grep -q '^\[gpu ' "$S10.stderr" && ok=1
record SV9 $ok "prove rc=$r_prove, verify rc=$RC $(grep -E '^error' "$S10.stderr" | cut -c1-90)"

# SV10: `aggregate --gpu` proves on the first visible card and touches no other. Needs two cards.
if [[ " ${PROVE[*]} " == *" --gpu "* && ${CUDA_VISIBLE_DEVICES:-} == *,* ]]; then
  say "SV10: aggregate --gpu with more than one card visible"
  first=$(nvidia-smi -i "$ONE_CARD" --query-gpu=uuid --format=csv,noheader)
  "$PL" aggregate "$S10" "${PROVE[@]}" >"$W/sv10.out" 2>"$W/sv10.err" & agg=$!
  : >"$W/sv10.cards"
  while kill -0 $agg 2>/dev/null; do
    nvidia-smi --query-compute-apps=pid,gpu_uuid --format=csv,noheader |
      sed -n "s/^$agg, //p" >>"$W/sv10.cards"; sleep 0.5
  done
  wait $agg; r_agg=$?
  used=$(sort -u "$W/sv10.cards" | paste -sd' ')
  if [[ $r_agg == 0 && -z $used ]]; then
    skip SV10 "nvidia-smi shows the process on no card, as in a container"
  else
    ok=0; [[ $r_agg == 0 && $used == "$first" ]] && ok=1
    record SV10 $ok "aggregate rc=$r_agg, on $(wc -w <<<"$used") card(s), the first visible: $([[ $used == "$first" ]] && echo yes || echo no)"
  fi
else
  skip SV10 "needs --gpu in PROVE and two or more cards in CUDA_VISIBLE_DEVICES"
fi

# SV11: what the runs above said of their leaves: by number, without the name of a leaf's
# directory, whose numbers count declarations, and without the name a proof has before the plan
# is stored. In SV1, where workers prove leaves while others are counted, each leaf proof is
# said to be kept: at once, or once the plan is stored.
said=("$W"/*.stdout "$W"/*.stderr "$W"/*.out "$W"/*.err "$W"/r/*.stdout "$W"/r/*.stderr
  "$W"/*/out.stdout "$W"/*/out.stderr)
read_a=0; [[ " ${said[*]} " == *" $A.stderr "* && -s $A.stderr ]] && read_a=1
ranges=$(cat "${said[@]}" 2>/dev/null | grep -cE 'leaf-[0-9]+-[0-9]|root\.v3\.part')
proved=$(grep -cE 'leaf [12] of 2: proved in [0-9]+ s.*; (kept|to be kept once the plan is stored)$' "$A.stderr")
late=$(grep -c 'to be kept once the plan is stored$' "$A.stderr")
with_plan=$(sed -nE 's/^the plan is stored: ([0-9]+) leaf proof.*/\1/p' "$A.stderr")
ok=0; [[ $read_a == 1 && $ranges == 0 && $proved == 2 && $late == "${with_plan:-0}" ]] && ok=1
record SV11 $ok "directory or .part names: $ranges; leaves said to be proved: $proved, before the plan: $late, kept with it: ${with_plan:-0}"

# SU: the unit tests that need real leaf proofs, on run A's: every refusal of the comparison of
# the aggregator's claims with the leaf proofs, one at a time. Nothing is proved. This builds
# the test binary of this checkout, which has to be the source $PL was built from: other guests
# make other leaf proofs.
say "SU: unit tests on run A's leaf proofs"
if command -v cargo >/dev/null; then
  (cd "$HERE/.." && PICO_LEAN_PROVED_SPLIT=$A cargo test --release -p pico-lean -- \
    --ignored real_leaf_proofs) >"$W/su.out" 2>&1; RC=$?
  ok=0
  [[ $RC == 0 ]] && grep -qE '^test result: ok\. [1-9][0-9]* passed' "$W/su.out" && ok=1
  record SU $ok "rc=$RC $(grep -E '^test result: ok\. [1-9]' "$W/su.out" | head -1 | cut -c1-60)"
else
  printf '%-12s %-5s %s\n' SU SKIP "no cargo on PATH: the unit tests on real leaf proofs were not run"
fi

echo "---- $FAILS failed"
[[ $FAILS == 0 ]]
