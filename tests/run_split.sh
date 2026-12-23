#!/usr/bin/env bash
# The split check through the CLI (tests/MATRIX.md, "Split proofs"): `prove --split always
# --execute-only` on the two small examples, and the stored split read back by `prove-leaf` and
# `aggregate`. Nothing is proved here.
# Prints one line per case: <id> <PASS|FAIL> <note>. Exit status 1 if any case fails.
#
# Environment:
#   PL  pico-lean binary built with `--features test-faults`  (required)
#   W   scratch dir                                           (default: ./split-work)
set -uo pipefail
ulimit -c 0
HERE=$(cd "$(dirname "$0")" && pwd)
: "${PL:?set PL to the pico-lean binary}"
W=${W:-$PWD/split-work}
mkdir -p "$W"
FAILS=0
PRIVATE_RE='symm_aux|sumList_append|small_fact|_private|reach_zero|depth_zero|harmless'

record() { # id ok note
  local verdict=PASS
  if [[ $2 != 1 ]]; then verdict=FAIL; FAILS=$((FAILS + 1)); fi
  printf '%-10s %-5s %s\n' "$1" "$verdict" "$3"
}
norm_json() { python3 -I -c 'import json,sys; print(json.dumps(json.load(sys.stdin), sort_keys=True))'; }

# split <id> <project> <theorem> <prove args...>: run in $W/<id>; sets RC and D.
split() {
  local id=$1 proj=$2 thm=$3; shift 3
  D=$W/$id; rm -rf "$D"; mkdir -p "$D"
  (cd "$proj" && "$PL" prove MyProof.lean --theorem "$thm" --challenge Challenge.lean \
      --out "$D/out" --execute-only "$@") >"$D/stdout" 2>"$D/stderr"
  RC=$?
}
# The committed statement is the one the Challenge implies: for a split, under the split
# checker's identity (`statement --split`); for one run, the single run's.
same_statement() { # dir project theorem [split]
  "$PL" decode "$1/out/public/committed.bin" 2>/dev/null | norm_json >"$1/got.json"
  (cd "$2" && "$PL" statement Challenge.lean --theorem "$3" ${4:+--split} 2>/dev/null) | norm_json >"$1/want.json"
  [[ -s $1/want.json ]] && cmp -s "$1/got.json" "$1/want.json"
}
leaves_of() { grep -oE 'checked in [0-9]+ leaf' "$1/stdout" | grep -oE '[0-9]+'; }
units_of() { python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["leaves"][-1]["units"][1])' "$1/out/private/split/plan.json"; }
# No private name in what a case printed. A case that left no output is not clean: it did not run.
clean() { [[ -f $1/stdout && -f $1/stderr ]] && ! grep -qE "$PRIVATE_RE" "$1"/std*; }

for p in quick sum-list-reverse; do
  rm -rf "$W/$p"; cp -r "$HERE/../examples/$p" "$W/$p"
done
Q=$W/quick; QT=Quick.eq_chain
S=$W/sum-list-reverse; ST=Bar.sumList_reverse

# SP1: a proof that fits one leaf, split on request: one leaf, the unsplit statement.
split SP1 "$Q" $QT --split always
ok=0; [[ $RC == 0 && $(leaves_of "$D") == 1 ]] && same_statement "$D" "$Q" $QT split && ok=1
record SP1 $ok "quick, default budgets: rc=$RC leaves=$(leaves_of "$D")"

# SP2: a budget below one declaration: every declaration a leaf of its own.
split SP2 "$Q" $QT --split always --split-cycles 1000000
ok=0; [[ $RC == 0 && $(leaves_of "$D") == 2 ]] && same_statement "$D" "$Q" $QT split && ok=1
record SP2 $ok "quick, 1M cycles a leaf: rc=$RC leaves=$(leaves_of "$D")"

# SP3: sum-list-reverse under a small budget.
split SP3 "$S" $ST --split always --split-cycles 20000000
n=$(leaves_of "$D"); ok=0
[[ $RC == 0 && ${n:-0} -ge 2 ]] && same_statement "$D" "$S" $ST split && ok=1
record SP3 $ok "sum-list-reverse, 20M cycles a leaf: rc=$RC leaves=$n"
UNITS=$(units_of "$D")

# SP12: in that dry run every leaf's guest ran in the emulator, committed the record of its
# native check (or the run would have failed) and left its exact count of global rows.
ok=$(python3 -I -c '
import glob, json, sys
d = sys.argv[1] + "/out/private/split"
plan = json.load(open(d + "/plan.json"))
counts = [open(c).read() for c in sorted(glob.glob(d + "/leaf-*/emulated.txt"))]
good = (len(counts) == len(plan["leaves"])
        and all(l["emulated"] and l["emulated"]["global_rows"] > 0 for l in plan["leaves"])
        and all(" chunk_log2=%d " % plan["chunk_log2"] in c and " input=" in c for c in counts))
print(1 if good else 0)' "$D")
grep -q "; $n leaf guest(s) run in the emulator)" "$D/stdout" || ok=0
grep -q "^leaf guests run in the emulator (no proof): $n of $n" "$D/stderr" || ok=0
record SP12 $ok "every leaf's guest ran in the emulator and left its count"

# SP4: every way of cutting it in two, and one unit a leaf.
bad=""
for ((c = 1; c < UNITS; c++)); do
  split "SP4-$c" "$S" $ST --split always --fault "split-at:$c"
  [[ $RC == 0 && $(leaves_of "$D") == 2 ]] && same_statement "$D" "$S" $ST split || bad="$bad $c"
done
ok=0; [[ -z $bad ]] && ok=1
record SP4 $ok "every two-leaf cut of $UNITS units${bad:+; failed at$bad}"
all=$(seq -s, 1 $((UNITS - 1)))
split SP4-all "$S" $ST --split always --fault "split-at:$all"
ok=0; [[ $RC == 0 && $(leaves_of "$D") == "$UNITS" ]] && same_statement "$D" "$S" $ST split && ok=1
record SP4:all $ok "one unit a leaf: rc=$RC leaves=$(leaves_of "$D")"

# SP5: two runs of one split give the same statement and other leaf records (fresh salts).
split SP5 "$S" $ST --split always --fault "split-at:$all"
ok=0
cmp -s "$D/out/public/committed.bin" "$W/SP4-all/out/public/committed.bin" &&
  ! cmp -s "$D/out/private/split/leaf-000000-000001/record.bin" \
           "$W/SP4-all/out/private/split/leaf-000000-000001/record.bin" && ok=1
record SP5 $ok "same statement, another record for the same leaf"

# SP6: a leaf input changed after the host built it is refused by the leaf's check.
split SP6 "$S" $ST --split always --fault "split-at:1" --fault "leaf-witness-flip:0"
L=$D/out/private/split/leaf-000000-000001
ok=0
[[ $RC != 0 && ! -e $D/out/public/committed.bin && ! -e $L/record.bin ]] &&
  grep -q 'the check of leaf 1 of 2 did not pass' "$D/stderr" &&
  grep -qE '^error: ' "$L/precheck.log" && ok=1
record SP6 $ok "rc=$RC $(grep -E '^error' "$D/stderr" | cut -c1-90)"

# SP13: the stored split of SP2 through the leaf guest in the emulator (`prove-leaf
# --execute-only`): every leaf commits the record of its native check. No proof is made.
D=$W/SP13; rm -rf "$D"; mkdir -p "$D"; cp -r "$W/SP2/out" "$D/out"
"$PL" prove-leaf "$D/out" --execute-only >"$D/stdout" 2>"$D/stderr"; RC=$?
ok=0
[[ $RC == 0 && $(grep -c 'commits the record of its native check' "$D/stderr") == 2 ]] && ok=1
record SP13 $ok "rc=$RC $(grep -c 'executed in' "$D/stderr") leaf run(s) in the emulator"

# SP14: the aggregator is not proved over leaves that have no proof: refused by leaf, at once.
D=$W/SP14; rm -rf "$D"; mkdir -p "$D"; cp -r "$W/SP2/out" "$D/out"
"$PL" aggregate "$D/out" >"$D/stdout" 2>"$D/stderr"; RC=$?
ok=0
[[ $RC != 0 && ! -e $D/out/public/proof.bin ]] &&
  grep -q 'leaf 1 of 2 has no proof yet' "$D/stderr" && grep -q 'prove-leaf' "$D/stderr" && ok=1
record SP14 $ok "rc=$RC $(grep -E '^error' "$D/stderr" | cut -c1-90)"
"$PL" prove-leaf "$D/out" --leaf 3 >"$D/stdout" 2>"$D/stderr"; RC=$?
ok=0; [[ $RC != 0 ]] && grep -q 'there is no leaf 3' "$D/stderr" && ok=1
record SP14:leaf $ok "rc=$RC $(grep -E '^error' "$D/stderr" | cut -c1-90)"

# SP15: a stored split is not trusted to be the one that was written: a changed record is
# refused when the split is read back, before anything is run or proved.
D=$W/SP15; rm -rf "$D"; mkdir -p "$D"; cp -r "$W/SP2/out" "$D/out"
python3 -I - "$D/out/private/split/leaf-000000-000001/record.bin" <<'PY'
import sys
b = bytearray(open(sys.argv[1], 'rb').read()); b[150] ^= 1; open(sys.argv[1], 'wb').write(b)
PY
"$PL" prove-leaf "$D/out" --execute-only >"$D/stdout" 2>"$D/stderr"; RC=$?
ok=0; [[ $RC != 0 ]] && grep -qE 'disagree|does not hold together' "$D/stderr" && ok=1
record SP15 $ok "rc=$RC $(grep -E '^error' "$D/stderr" | cut -c1-90)"

# SP16: a leaf is not proved without its count of global rows: refused at once, before the leaf
# program's keys are made. `prove-leaf --execute-only` takes the count again.
D=$W/SP16; rm -rf "$D"; mkdir -p "$D"; cp -r "$W/SP2/out" "$D/out"
rm -f "$D/out/private/split/leaf-000000-000001/emulated.txt"
"$PL" prove-leaf "$D/out" --leaf 1 >"$D/stdout" 2>"$D/stderr"; RC=$?
ok=0
[[ $RC != 0 && ! -e $D/out/private/split/leaf-000000-000001/root.v3 ]] &&
  grep -q 'leaf 1 of 2 is not proved' "$D/stderr" && ! grep -q 'keygen' "$D/stderr" && ok=1
"$PL" prove-leaf "$D/out" --leaf 1 --execute-only >"$D/stdout2" 2>"$D/stderr2"; r2=$?
[[ $r2 == 0 && -s $D/out/private/split/leaf-000000-000001/emulated.txt ]] || ok=0
record SP16 $ok "rc=$RC $(grep -E '^error' "$D/stderr" | cut -c1-90); counted again rc=$r2"

# SP9, SP10: a proof that needs the proof of an earlier private theorem unfolded. The statement
# crate's fixture `Unfold` as a project: its `Lib` part and the target's statement are the
# Challenge, the whole file is the proof. `UnfoldDef` states that theorem as a definition.
unfold_project() { # name -> project dir
  local d=$W/$1; rm -rf "$d"; mkdir -p "$d"
  cp "$HERE/../examples/quick/lakefile.toml" "$HERE/../examples/quick/lean-toolchain" "$d/"
  cp "$HERE/../guest/statement/tests/split/$1.lean" "$d/MyProof.lean"
  python3 -I -c '
import sys
src = open(sys.argv[1] + "/MyProof.lean").read()
lib = src[src.index("namespace Lib"):src.index("end Lib") + len("end Lib")]
open(sys.argv[1] + "/Challenge.lean", "w").write(
    "set_option autoImplicit false\nuniverse u\n\n" + lib
    + "\n\ntheorem Priv.target : Lib.Same Lib.one Lib.one := sorry\n")' "$d"
  echo "$d"
}
U=$(unfold_project Unfold)
# In one run the proof passes: the single run does not seal a checked theorem.
split SP9-never "$U" Priv.target --split never
ok=0; [[ $RC == 0 ]] && same_statement "$D" "$U" Priv.target && ok=1
record "SP9:never" $ok "rc=$RC: one run accepts the proof that unfolds a private theorem"
# In several parts every leaf seals, so it is refused, with the advice.
split SP9-always "$U" Priv.target --split always
ok=0
[[ $RC == 1 && ! -e $D/out/public/committed.bin ]] &&
  grep -q 'native precheck rejected the proof' "$D/stderr" &&
  grep -q 'state the theorem whose proof it unfolds as a definition' "$D/stderr" &&
  grep -q 'linter.defProp' "$D/stderr" &&
  grep -q 'depth_zero' "$D/out/private/refused-declaration.log" && ok=1
record "SP9:always" $ok "rc=$RC $(grep -c 'Why:' "$D/stderr") advice line(s)"
UD=$(unfold_project UnfoldDef)
split SP10 "$UD" Priv.target --split always --fault "split-at:1,2,3,4"
ok=0; [[ $RC == 0 && $(leaves_of "$D") == 5 ]] && same_statement "$D" "$UD" Priv.target split && ok=1
record SP10 $ok "the theorem stated as a definition, one unit a leaf: rc=$RC leaves=$(leaves_of "$D")"

# SP11: with everything its units reach in every leaf, the same statement.
split SP11 "$S" $ST --split always --fault "split-at:$all" --fault "split-whole-reach:"
ok=0; [[ $RC == 0 && $(leaves_of "$D") == "$UNITS" ]] && same_statement "$D" "$S" $ST split && ok=1
more=$(python3 -I -c '
import json, sys
a, b = (json.load(open(p + "/out/private/split/plan.json"))["leaves"] for p in sys.argv[1:3])
print(sum(l["public"] for l in a) > sum(l["public"] for l in b)
      and not any(l["given_its_whole_reach"] or l["refused_when_reduced"] for l in b))' "$D" "$W/SP4-all")
[[ $more == True ]] || ok=0
grep -q "^$UNITS of $UNITS leaf input(s) reduced to what their checks look up; 0 refused when reduced" "$W/SP4-all/stderr" || ok=0
grep -q "^0 of $UNITS leaf input(s) reduced" "$D/stderr" || ok=0
record SP11 $ok "leaves given their whole reach load more than leaves given their lookups: $more"

# SP17: a valid proof of another statement than the Challenge's is refused in several parts, by
# the comparison of statements and not by the check.
O=$W/other-statement; rm -rf "$O"; cp -r "$Q" "$O"; rm -rf "$O/out"
python3 -I - "$O/MyProof.lean" <<'PY'
import sys
p = sys.argv[1]; s = open(p).read()
old = "(h₂ : c = b) : a = c :=\n  h₁.trans (symm_aux h₂)"
assert s.count(old) == 1
open(p, "w").write(s.replace(old, "(h₂ : c = b) : c = a :=\n  h₂.trans (symm_aux h₁)"))
PY
split SP17 "$O" $QT --split always
ok=0
# Refused at the first of the two comparisons, the unsplit check's statement, before any leaf
# is built. (The second, of what the aggregator commits, has its own unit test.)
[[ $RC == 1 && ! -e $D/out/public/committed.bin ]] &&
  grep -q "the native check accepted the proof, but for a different statement than the challenge's" "$D/stderr" &&
  ! ls -d "$D"/out/private/split/leaf-* >/dev/null 2>&1 && ok=1
record SP17 $ok "rc=$RC $(grep -E '^error' "$D/stderr" | cut -c1-90)"

# SP18: the advice is given only where it applies. `Forged` is refused by the checker for another
# reason (the body of `reach_zero` is no proof of it), with theorems sealed or not.
F=$(unfold_project Forged)
for mode in never always; do
  split "SP18-$mode" "$F" Priv.target --split $mode
  ok=0
  [[ $RC == 1 && ! -e $D/out/public/committed.bin ]] &&
    grep -q 'native precheck rejected the proof' "$D/stderr" && ! grep -q 'Why:' "$D/stderr" && ok=1
  record "SP18:$mode" $ok "rc=$RC $(grep -c 'Why:' "$D/stderr") advice line(s): $(grep -E '^error' "$D/stderr" | cut -c1-90)"
done

# SP19: --elf names the single-run guest, so a proof in several parts refuses it before proving.
D=$W/SP19; rm -rf "$D"; mkdir -p "$D"
(cd "$Q" && "$PL" prove MyProof.lean --theorem $QT --challenge Challenge.lean --out "$D/out" \
  --split always --elf "$HERE/../guest/elf/pico-lean-guest.elf") >"$D/stdout" 2>"$D/stderr"; RC=$?
ok=0
[[ $RC == 1 && ! -e $D/out/public/proof.bin ]] && grep -q -- '--elf names the single-run guest' "$D/stderr" && ok=1
record SP19 $ok "rc=$RC $(grep -E '^error' "$D/stderr" | cut -c1-90)"

# SP20: a leaf is counted at the chunk size the count is kept under: the same leaf takes more
# chunks at 2^22 than at 2^23.
split SP20 "$S" $ST --split always --split-cycles 20000000
C=$(ls -d "$D"/out/private/split/leaf-*/ | sed -n 2p)emulated.txt
at23=$(cat "$C" 2>/dev/null)
"$PL" prove-leaf "$D/out" --leaf 2 --execute-only --chunk-size-log2 22 >>"$D/stdout" 2>>"$D/stderr"; r2=$?
at22=$(cat "$C" 2>/dev/null)
chunks() { sed -nE 's/.*chunks=([0-9]+) .*/\1/p' <<<"$1"; }
ok=0
[[ $RC == 0 && $r2 == 0 && $at23 == *" chunk_log2=23 "* && $at22 == *" chunk_log2=22 "* &&
   $(chunks "$at22") -gt $(chunks "$at23") ]] && ok=1
record SP20 $ok "leaf 2: $(chunks "$at23") chunk(s) at 2^23, $(chunks "$at22") at 2^22"

# SP8: no private name on the terminal in any of the runs above.
leaks=""
for d in "$W"/SP*; do clean "$d" || leaks="$leaks $(basename "$d")"; done
ok=0; [[ -z $leaks ]] && ok=1
record SP8 $ok "terminal output${leaks:+ leaks in$leaks}"

echo "---- $FAILS failed"
[[ $FAILS == 0 ]]
