#!/usr/bin/env bash
# The split check through the CLI (tests/MATRIX.md, "Split proofs"): `prove --split always
# --execute-only` on the two small examples, and the stored split read back by `prove-leaf` and
# `aggregate`. Nothing is proved here.
# Prints one line per case: <id> <PASS|FAIL> <note>. Exit status 1 if any case fails.
#
# Environment:
#   PL  pico-lean binary built with `--features test-faults` and without `cuda`: no
#       command here is given `--gpu`                         (required)
#   W   scratch dir                                           (default: ./split-work)
#   NO_SKIP=1  a case the binary cannot run fails            (default: it is skipped, with a line)
set -uo pipefail
ulimit -c 0
HERE=$(cd "$(dirname "$0")" && pwd)
: "${PL:?set PL to the pico-lean binary}"
W=${W:-$PWD/split-work}
mkdir -p "$W"
FAILS=0
SKIPS=0
PRIVATE_RE='symm_aux|sumList_append|small_fact|_private|reach_zero|depth_zero|harmless|spin_many'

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
# Neither a private name, nor the name of a leaf's directory, whose numbers count declarations.
clean() { [[ -f $1/stdout && -f $1/stderr ]] && ! grep -qE "$PRIVATE_RE|leaf-[0-9]+-[0-9]" "$1"/std*; }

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
split SP2 "$Q" $QT --split always --split-cycles 100000
ok=0; [[ $RC == 0 && $(leaves_of "$D") == 2 ]] && same_statement "$D" "$Q" $QT split && ok=1
record SP2 $ok "quick, 0.1M cycles a leaf: rc=$RC leaves=$(leaves_of "$D")"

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
# The refusal ends with where the guide has it and with the prompt for a coding agent, which
# `prompt` prints: the dry run of this command, and the declaration, which the terminal never
# names. The next run on the directory removes the prompt and the file that names the
# declaration before it looks at the proof.
ok=0
grep -q '^guide: PROVING.md, section 6, ' "$D/stderr" &&
  grep -q "^prompt: $D/out/private/agent-prompt.txt holds a prompt" "$D/stderr" &&
  "$PL" prompt "$D/out" >"$D/prompt" 2>/dev/null &&
  grep -q -- "--out $D/out --split always --execute-only" "$D/prompt" &&
  grep -q 'stopped at: `Priv.depth_zero`' "$D/prompt" && clean "$D" && ok=1
(cd "$U" && "$PL" prove MyProof.lean --theorem Priv.target --challenge Challenge.lean \
    --out "$D/out" --execute-only --split never) >"$D/stdout2" 2>"$D/stderr2"
[[ $? == 0 && ! -e $D/out/private/agent-prompt.txt && ! -e $D/out/private/refused-declaration.log ]] || ok=0
"$PL" prompt "$D/out" >/dev/null 2>"$D/noprompt"; [[ $? == 1 ]] && grep -q '^error: no prompt in ' "$D/noprompt" || ok=0
record "SP9:prompt" $ok "the prompt of the refusal, printed by \`prompt\`; gone after the next run: $(cut -c1-60 "$D/noprompt")"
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

# SP21 to SP30 hold changes to the commands that work on a stored split (SP21 to SP28), to the
# start of `prove` (SP29) and to what a leaf's count holds for (SP30). A binary that does not
# have the change a case holds does not run the case: its line says SKIP and why, and the last
# line counts the skipped cases. NO_SKIP=1 makes such a case fail instead, which is what a
# binary with all the changes is to be run with.
# A change is told in the binary by a message only it prints. `stored` stands for all the
# changes to the commands on a stored split, told by the message of the one that lets a single
# pico-lean work on an output directory.
has() { LC_ALL=C grep -aqF -- "$1" "$PL"; }
change_stored() { has 'another pico-lean is working on this output directory'; }
change_replan() { has 'from an earlier run, and a new `prove` on this directory would delete them'; }
change_forget() { has 'removes the split an earlier run stored'; }
change_tier() { has 'were counted for cards of the '; }
change_stream_overlap() { has '__prove-leaf-stream'; }
# with <id> <change>...: whether the binary has every change the case needs. If not: the case's
# line, and nothing of an earlier run of the case left for SP8 to read.
with() {
  local id=$1 c; shift
  for c in "$@"; do
    "change_$c" && continue
    rm -rf "${W:?}/$id"
    if [[ ${NO_SKIP:-0} == 1 ]]; then
      record "$id" 0 "the binary under test does not have the change this case holds ($c)"
    else
      SKIPS=$((SKIPS + 1))
      printf '%-10s %-5s %s\n' "$id" SKIP "the binary under test does not have the change this case holds ($c)"
    fi
    return 1
  done
}
L1=private/split/leaf-000000-000001

# SP21: a leaf that does not exist is refused with --execute-only too.
if with SP21 stored; then
  D=$W/SP21; rm -rf "$D"; mkdir -p "$D"; cp -r "$W/SP2/out" "$D/out"
  "$PL" prove-leaf "$D/out" --leaf 99 --execute-only >"$D/stdout" 2>"$D/stderr"; RC=$?
  ok=0; [[ $RC == 1 ]] && grep -q 'there is no leaf 99: this proof has 2' "$D/stderr" && ok=1
  record SP21 $ok "rc=$RC $(grep -E '^error' "$D/stderr" | cut -c1-90)"
fi

# SP22: a leaf counted at another chunk size is not proved, --uncounted does not admit
# it, and the refusal names counting again and not the flag.
if with SP22 stored; then
  D=$W/SP22; rm -rf "$D"; mkdir -p "$D"; cp -r "$W/SP2/out" "$D/out"
  "$PL" prove-leaf "$D/out" --leaf 1 --chunk-size-log2 22 --uncounted >"$D/stdout" 2>"$D/stderr"; RC=$?
  ok=0
  [[ $RC == 1 && ! -e $D/out/$L1/root.v3 ]] && grep -q 'leaf 1 of 2 is not proved' "$D/stderr" &&
    grep -q 'counts its global rows again' "$D/stderr" && grep -q 'another chunk size' "$D/stderr" &&
    ! grep -E '^error' "$D/stderr" | grep -q -- '--uncounted' && ! grep -q 'keygen' "$D/stderr" && ok=1
  record SP22 $ok "rc=$RC $(grep -E '^error' "$D/stderr" | cut -c1-90)"
fi

# SP23: without --chunk-size-log2 a stored split is proved at the chunk size of its
# plan, whatever the RAM of this host would choose.
if with SP23 stored; then
  D=$W/SP23; rm -rf "$D"; mkdir -p "$D"; cp -r "$W/SP2/out" "$D/out"
  sed -i.bak 's/"chunk_log2": 23/"chunk_log2": 22/' "$D/out/private/split/plan.json"
  "$PL" prove-leaf "$D/out" --leaf 1 --execute-only >"$D/stdout" 2>"$D/stderr"; RC=$?
  "$PL" prove-leaf "$D/out" --leaf 1 --execute-only --chunk-size-log2 23 >"$D/stdout2" 2>"$D/stderr2"; r2=$?
  ok=0
  [[ $RC == 0 && $r2 == 0 ]] && grep -q "chunk size 2^22 (the plan's)" "$D/stderr" &&
    grep -q 'chunk size 2^23,' "$D/stderr2" && ok=1
  record SP23 $ok "rc=$RC $(grep -oE 'chunk size [^,]*' "$D/stderr"); with the flag rc=$r2 $(grep -oE 'chunk size [^,]*' "$D/stderr2")"
fi

# SP24: an `aggregate` that is refused for its stored split changes nothing of an earlier run:
# what public/ holds stays, nothing is moved under private/earlier/, and the last line says
# that the proof there is an earlier run's. A directory without a stored split is left as it
# is, with the same line.
if with SP24 stored; then
  D=$W/SP24; rm -rf "$D"; mkdir -p "$D"; cp -r "$W/SP2/out" "$D/out"
  echo earlier >"$D/out/public/proof.bin"; echo earlier >"$D/out/public/bundle.bin"
  python3 -I - "$D/out/$L1/record.bin" <<'PY'
import sys
b = bytearray(open(sys.argv[1], 'rb').read()); b[150] ^= 1; open(sys.argv[1], 'wb').write(b)
PY
  "$PL" aggregate "$D/out" >"$D/stdout" 2>"$D/stderr"; RC=$?
  mkdir -p "$D/none"; cp -r "$D/out/public" "$D/none/public"
  "$PL" aggregate "$D/none" >"$D/stdout2" 2>"$D/stderr2"; r2=$?
  ok=0
  said='^earlier proof: .* was not changed: it holds the COMPRESS proof of an earlier run, not of this command$'
  [[ $RC == 1 && $(LC_ALL=C ls -A1 "$D/out/public") == $'bundle.bin\ncommitted.bin\nproof.bin\nstatement.json' &&
     ! -e $D/out/private/earlier && $r2 == 1 && -e $D/none/public/proof.bin ]] &&
    [[ $(tail -1 "$D/stderr") =~ $said && $(tail -1 "$D/stderr2") =~ $said ]] && ok=1
  record SP24 $ok "refused rc=$RC, earlier proof $([[ -e $D/out/public/proof.bin ]] && echo left || echo gone); no split rc=$r2"
fi

# SP25: private/ of a copied directory is closed to other users before anything is
# written into it.
if with SP25 stored; then
  D=$W/SP25; rm -rf "$D"; mkdir -p "$D"; cp -r "$W/SP2/out" "$D/out"
  chmod 755 "$D/out/private"
  "$PL" prove-leaf "$D/out" --leaf 1 --execute-only >"$D/stdout" 2>"$D/stderr"; RC=$?
  mode=$(python3 -I -c 'import os,sys; print(oct(os.stat(sys.argv[1]).st_mode & 0o777))' "$D/out/private")
  ok=0; [[ $RC == 0 && $mode == 0o700 ]] && ok=1
  record SP25 $ok "rc=$RC private/ is $mode"
fi

# SP26: one pico-lean at a time on an output directory. While another process holds
# the directory's lock, `aggregate` and `prove-leaf` are refused at once and change nothing;
# two `prove-leaf` share it.
if with SP26 stored; then
  D=$W/SP26; rm -rf "$D"; mkdir -p "$D"; cp -r "$W/SP2/out" "$D/out"
  if command -v flock >/dev/null; then
    touch "$D/out/private/run.lock"
    # Each holder ends by itself: the commands under it are refused, or take the lock, at once.
    flock -x "$D/out/private/run.lock" sleep 4 & holder=$!
    sleep 1
    "$PL" prove-leaf "$D/out" --leaf 1 --execute-only >"$D/stdout" 2>"$D/stderr"; RC=$?
    "$PL" aggregate "$D/out" >"$D/stdout2" 2>"$D/stderr2"; r2=$?
    wait $holder
    flock -s "$D/out/private/run.lock" sleep 4 & holder=$!
    sleep 1
    "$PL" prove-leaf "$D/out" --leaf 1 --execute-only >"$D/stdout3" 2>"$D/stderr3"; r3=$?
    wait $holder
    ok=0
    [[ $RC == 1 && $r2 == 1 && $r3 == 0 ]] && grep -q 'another pico-lean is working on this output directory' "$D/stderr" &&
      grep -q 'run.lock' "$D/stderr2" && ok=1
    record SP26 $ok "held alone: prove-leaf rc=$RC, aggregate rc=$r2; shared: prove-leaf rc=$r3"
  else
    : >"$D/stdout"; : >"$D/stderr"
    SKIPS=$((SKIPS + 1))
    printf '%-10s %-5s %s\n' SP26 SKIP "no flock(1) to hold the lock with"
  fi
fi

# SP27: a wrap goes with a split. With keys that do not exist, --groth16 with --split always is
# refused for the keys, before the export, and not for the split.
if with SP27 stored; then
  D=$W/SP27; rm -rf "$D"; mkdir -p "$D"
  (cd "$Q" && "$PL" prove MyProof.lean --theorem $QT --challenge Challenge.lean --out "$D/out" \
    --split always --groth16 --keys "$D/keys") >"$D/stdout" 2>"$D/stderr"; RC=$?
  ok=0
  [[ $RC == 1 && ! -e $D/out/private/export.ndjson ]] &&
    grep -q -- 'missing pk in --keys' "$D/stderr" &&
    ! grep -q 'several parts' "$D/stderr" && ok=1
  record SP27 $ok "rc=$RC $(grep -E '^error' "$D/stderr" | cut -c1-90)"
fi

# SP28: `aggregate` takes --gpu, as `prove` does, and has no --emulation-workers. On the stored
# dry run --gpu gets as far as the build (without `cuda`) or the leaf proofs, which are missing.
if with SP28 stored; then
  D=$W/SP28; rm -rf "$D"; mkdir -p "$D"
  "$PL" aggregate "$W/SP2/out" --gpu >"$D/stdout" 2>"$D/stderr"; r1=$?
  "$PL" aggregate "$W/SP2/out" --emulation-workers 2 >/dev/null 2>&1; r2=$?
  ok=0
  [[ $r1 == 1 && $r2 == 2 ]] &&
    grep -Eq -- '--gpu needs a pico-lean built with|has no proof yet' "$D/stderr" && ok=1
  record SP28 $ok "aggregate --gpu rc=$r1 ($(grep -E '^error' "$D/stderr" | cut -c1-60)), --emulation-workers rc=$r2"
fi

# SP29: a repeated `prove` over the leaf proofs of an earlier
# run is refused at its start: public/ keeps the proof it holds, and nothing is exported.
if with SP29 stored replan; then
  D=$W/SP29; rm -rf "$D"; mkdir -p "$D"; cp -r "$W/SP2/out" "$D/out"
  echo "a leaf proof" >"$D/out/$L1/root.v3"; echo earlier >"$D/out/public/proof.bin"
  rm -f "$D/out/private/export.ndjson"
  (cd "$Q" && "$PL" prove MyProof.lean --theorem $QT --challenge Challenge.lean --out "$D/out" \
    --execute-only) >"$D/stdout" 2>"$D/stderr"; RC=$?
  ok=0
  [[ $RC == 1 && -e $D/out/public/proof.bin && -e $D/out/$L1/root.v3 && ! -e $D/out/private/export.ndjson ]] &&
    grep -q 'holds the proof of 1 leaf(s) from an earlier run' "$D/stderr" && grep -q 'prove-leaf' "$D/stderr" && ok=1
  record SP29 $ok "rc=$RC $(grep -E '^error' "$D/stderr" | cut -c1-90)"
fi

# SP30: a leaf counted for another memory tier than the one this
# machine proves at is not proved; --uncounted does not admit it; the refusal names counting
# again. Counting again on this machine takes its tier.
if with SP30 stored tier; then
  D=$W/SP30; rm -rf "$D"; mkdir -p "$D"; cp -r "$W/SP2/out" "$D/out"
  PICO_GPU_MEM=24gb "$PL" prove-leaf "$D/out" --leaf 1 --execute-only >"$D/stdout" 2>"$D/stderr"; r1=$?
  at24=$(cat "$D/out/$L1/emulated.txt")
  env -u PICO_GPU_MEM "$PL" prove-leaf "$D/out" --leaf 1 --uncounted >"$D/stdout2" 2>"$D/stderr2"; RC=$?
  env -u PICO_GPU_MEM "$PL" prove-leaf "$D/out" --leaf 1 --execute-only >"$D/stdout3" 2>"$D/stderr3"; r3=$?
  at32=$(cat "$D/out/$L1/emulated.txt")
  ok=0
  [[ $r1 == 0 && $at24 == *" gpu_mem=24 "* && $RC == 1 && ! -e $D/out/$L1/root.v3 && $r3 == 0 && $at32 == *" gpu_mem=32 "* ]] &&
    grep -q 'counted for cards of the 24 GB tier' "$D/stderr2" && grep -q -- '--leaf 1 --execute-only' "$D/stderr2" &&
    ! grep -E '^error' "$D/stderr2" | grep -q -- '--uncounted' && ! grep -q 'keygen' "$D/stderr2" && ok=1
  record SP30 $ok "counted for 24 GB rc=$r1; proved at 32 GB rc=$RC $(grep -E '^error' "$D/stderr2" | cut -c1-60); counted again rc=$r3"
fi

# SP31: a plan on an output directory that holds an earlier one leaves nothing of it, and is
# not made over a leaf proof: that run is refused and removes nothing.
split SP31 "$Q" $QT --split always --split-cycles 100000; r1=$RC
# The leaf directories of the plan that is there, and how many they are.
plan() { (cd "$D/out/private/split" 2>/dev/null && ls -d leaf-* 2>/dev/null | tr '\n' ' '); }
leaves() { set -- $(plan); echo $#; }
again() { # <suffix of the output files> <prove args...>: one more `prove` on the same directory
  local to=$1; shift
  (cd "$Q" && "$PL" prove MyProof.lean --theorem $QT --challenge Challenge.lean \
      --out "$D/out" --execute-only "$@") >"$D/stdout$to" 2>"$D/stderr$to"
}
first=$(plan); n1=$(leaves)
again 2 --split always; r2=$?
second=$(plan); n2=$(leaves)
proved=$D/out/private/split/${second%% *}/root.v3
echo "a leaf proof" >"$proved"
again 3 --split always --split-cycles 100000; r3=$?
ok=0
[[ $r1 == 0 && $r2 == 0 && $n1 == 2 && $n2 == 1 && $first != *"$second"* && $r3 == 1 &&
   $(plan) == "$second" && -s $proved ]] &&
  grep -q 'holds the proof of 1 leaf(s) from an earlier run' "$D/stderr3" && ok=1
record SP31 $ok "leaves planned: $n1, then $n2; over a leaf proof rc=$r3, leaves left: $(leaves)"

# SP32: without --split the tool chooses, and a small proof is one run: no leaf, the single
# run's statement, and the line that states the choice with its figures.
D=$W/SP32; rm -rf "$D"; mkdir -p "$D"
auto() { # <prove args...>: `prove` without --split on the small example; sets RC
  (cd "$Q" && "$PL" prove MyProof.lean --theorem $QT --challenge Challenge.lean \
      --out "$D/out" "$@") >"$D/stdout" 2>"$D/stderr"; RC=$?
}
auto --execute-only
ok=0
[[ $RC == 0 && ! -e $D/out/private/split && ! -e $D/out/private/emulated.txt ]] &&
  same_statement "$D" "$Q" $QT &&
  grep -qE '^choice: one run, on the estimate: even the high end .* \([0-9.]+% to [0-9.]+% of the limit\); guest heap [0-9]+ of [0-9]+ MiB$' "$D/stderr" &&
  grep -q '^global rows of this run: not counted (even the high end' "$D/stderr" && ok=1
record SP32 $ok "rc=$RC $(grep -E '^choice' "$D/stderr" | cut -c1-90)"

# SP33: the same command on a proof that does not fit one run makes several parts by itself.
# The limit of one proof is moved for the choice alone (`--fault one-run-rows:`), so that even
# the low end of the small example's estimate is over it: leaves, the split's statement, the
# choice and its case, and no count of the single run.
D=$W/SP33; rm -rf "$D"; mkdir -p "$D"
auto --execute-only --fault one-run-rows:1 --split-cycles 100000
ok=0
[[ $RC == 0 && $(leaves_of "$D") == 2 && ! -e $D/out/private/emulated.txt ]] &&
  same_statement "$D" "$Q" $QT split &&
  grep -q '^choice: several parts, on the estimate: even the low end of the estimate of one run.s global rows is over the limit' "$D/stderr" && ok=1
record SP33 $ok "rc=$RC leaves=$(leaves_of "$D") $(grep -E '^choice' "$D/stderr" | cut -c1-70)"

# SP34: --checker both has no leaf program. With even the low end of its estimate over the
# limit it is not refused on the estimate: its guest is counted, and the refusal names the
# count, before anything is proved or committed, with the way that exists.
D=$W/SP34; rm -rf "$D"; mkdir -p "$D"
auto --execute-only --checker both --fault one-run-rows:1
ok=0
[[ $RC == 1 && ! -e $D/out/public/committed.bin && ! -e $D/out/private/split &&
   -s $D/out/private/emulated.txt ]] &&
  grep -qE '^error: one run does not hold this proof: .* its count in the emulator (is [0-9]+ units|passed the 1 units)' "$D/stderr" &&
  grep -q 'there is no leaf program for the second checker' "$D/stderr" && ok=1
record SP34 $ok "rc=$RC $(grep -E '^error' "$D/stderr" | cut -c1-90)"

# SP35 to SP42: where the estimate does not decide whether one run holds the proof, the
# single-run guest is run once in the emulator and its count decides. The estimate's band is
# given for the test (`--fault one-run-band:`), from one unit to far over the limit, so that
# the small example stands in the middle whatever the model's constants are; the limit is moved
# to the count itself and to one unit under it. Where a split is excluded (`--split never`:
# SP39, SP36 and SP38, SP41; `--checker both`: SP42, SP40, SP34) each of the three cases of the
# estimate is held: within, in the middle, and with its low end over the limit.
BAND=(--fault one-run-band:1:1000000000)
counted_rows() { sed -n 's/.* rows=\([0-9]*\) .*/\1/p' "$1/out/private/emulated.txt" 2>/dev/null; }

# SP35: the count is within the limit: one run, chosen by count. The count is kept with what
# it was taken on, the dry run gives the exact figure, and the guest is not run a second time.
D=$W/SP35; rm -rf "$D"; mkdir -p "$D"
auto --execute-only "${BAND[@]}"
N=$(counted_rows "$D")
ok=0
[[ $RC == 0 && -n $N && ! -e $D/out/private/split ]] && same_statement "$D" "$Q" $QT &&
  grep -qE "^cycles=[0-9]+ chunks=[0-9]+ rows=$N gpu_mem=(24|32) chunk_log2=2[23] input=[0-9a-f]{64} program=[0-9a-f]{64}\$" "$D/out/private/emulated.txt" &&
  grep -q '^the estimate does not decide whether one run holds' "$D/stderr" &&
  grep -q "^choice: one run, by count: .* its count in the emulator is $N units" "$D/stderr" &&
  grep -q "^global rows of this run: $N units" "$D/stderr" &&
  ! grep -q '^executing the guest' "$D/stderr" && ok=1
# What a dry run prints and writes is all there, from the run that counted, and is what the
# plain dry run of SP32 printed and wrote: cycles and chunks, the committed bytes, whether they
# match the challenge's, and the statement.
P=$W/SP32
[[ $ok == 1 ]] && ok=0 &&
  grep -qE '^executed: [0-9]+ cycle\(s\) in [0-9]+ chunk\(s\)$' "$D/stderr" &&
  [[ $(grep '^executed: ' "$D/stderr") == "$(grep '^executed: ' "$P/stderr")" ]] &&
  grep -q "^executed: the guest committed a statement for .*; matches the challenge's: true$" "$D/stdout" &&
  [[ $(cat "$D/stdout") == "$(cat "$P/stdout")" ]] &&
  cmp -s "$D/out/public/committed.bin" "$P/out/public/committed.bin" &&
  cmp -s "$D/out/public/statement.json" "$P/out/public/statement.json" &&
  [[ $(LC_ALL=C ls -A1 "$D/out/public") == $'committed.bin\nstatement.json' ]] && ok=1
record SP35 $ok "rc=$RC rows=$N $(grep -E '^choice' "$D/stderr" | cut -c1-40); $(grep '^executed: ' "$D/stderr")"

# SP36: at the limit the count still fits, with --split never too.
D=$W/SP36; rm -rf "$D"; mkdir -p "$D"
auto --execute-only "${BAND[@]}" --fault "one-run-rows:$N" --split never
ok=0
[[ $RC == 0 && $(counted_rows "$D") == "$N" && ! -e $D/out/private/split ]] &&
  same_statement "$D" "$Q" $QT &&
  grep -q "^one run holds this proof: .* its count in the emulator is $N units, 100% of the $N units one proof holds" "$D/stderr" && ok=1
record SP36 $ok "rc=$RC rows=$(counted_rows "$D") at a limit of $N"

# SP37: one unit under the count, the default makes several parts, by count.
D=$W/SP37; rm -rf "$D"; mkdir -p "$D"
auto --execute-only "${BAND[@]}" --fault "one-run-rows:$((N - 1))" --split-cycles 100000
ok=0
[[ $RC == 0 && $(leaves_of "$D") == 2 ]] && same_statement "$D" "$Q" $QT split &&
  grep -q "^choice: several parts, by count: .* its count in the emulator is $N units" "$D/stderr" && ok=1
record SP37 $ok "rc=$RC leaves=$(leaves_of "$D") $(grep -E '^choice' "$D/stderr" | cut -c1-40)"

# SP38: the same with --split never is refused before anything is proved or committed, with
# the figure and the way out.
D=$W/SP38; rm -rf "$D"; mkdir -p "$D"
auto --execute-only "${BAND[@]}" --fault "one-run-rows:$((N - 1))" --split never
ok=0
[[ $RC == 1 && ! -e $D/out/public/committed.bin && ! -e $D/out/private/split ]] &&
  grep -q "^error: one run does not hold this proof: .* its count in the emulator is $N units" "$D/stderr" &&
  grep -q 'with --split auto, the proof is made in several parts. Nothing was proved' "$D/stderr" && ok=1
record SP38 $ok "rc=$RC $(grep -E '^error' "$D/stderr" | cut -c1-60)"

# SP39: --split never where even the high end of the estimate is within the limit: one run on
# the estimate, no count. On the larger example, whose chunks SP41 compares with.
D=$W/SP39; rm -rf "$D"; mkdir -p "$D"
never_s() { # <prove args...>: `prove --split never --execute-only` on the larger example; sets RC
  (cd "$S" && "$PL" prove MyProof.lean --theorem $ST --challenge Challenge.lean \
      --out "$D/out" --split never --execute-only "$@") >"$D/stdout" 2>"$D/stderr"; RC=$?
}
never_s
KS=$(sed -n 's/^executed: [0-9]* cycle(s) in \([0-9]*\) chunk(s)$/\1/p' "$D/stderr")
ok=0
[[ $RC == 0 && -n $KS && $KS -gt 3 && ! -e $D/out/private/emulated.txt ]] &&
  same_statement "$D" "$S" $ST &&
  grep -q '^global rows of this run: not counted (even the high end' "$D/stderr" &&
  ! grep -q '^choice: ' "$D/stderr" && ok=1
record SP39 $ok "rc=$RC chunks=$KS"

# SP41: --split never where even the low end of the estimate is over the limit is not refused
# on the estimate. The run is counted, the count stops once it has passed the limit (here after
# a few of the run's chunks), and the refusal names the counted figure and the way out.
D=$W/SP41; rm -rf "$D"; mkdir -p "$D"
never_s --fault one-run-rows:1
K=$(sed -n 's/.* chunks=\([0-9]*\) .*/\1/p' "$D/out/private/emulated.txt" 2>/dev/null)
ok=0
[[ $RC == 1 && -n $K && $K -lt $KS && ! -e $D/out/public/committed.bin && ! -e $D/out/private/split ]] &&
  grep -q ' stopped_over=1$' "$D/out/private/emulated.txt" &&
  grep -qE "^error: one run does not hold this proof: .* its count in the emulator passed the 1 units one proof holds: [0-9]+ units after $K chunk\(s\), where the count was stopped" "$D/stderr" &&
  grep -q 'with --split auto, the proof is made in several parts. Nothing was proved' "$D/stderr" && ok=1
record SP41 $ok "rc=$RC stopped after $K of $KS chunks $(grep -E '^error' "$D/stderr" | cut -c1-40)"

# SP42: --checker both where even the high end of its estimate is within the limit: one run on
# the estimate, no count.
D=$W/SP42; rm -rf "$D"; mkdir -p "$D"
auto --execute-only --checker both
ok=0
[[ $RC == 0 && ! -e $D/out/private/emulated.txt && -s $D/out/public/committed.bin ]] &&
  grep -q '^global rows of this run: not counted (even the high end' "$D/stderr" && ok=1
record SP42 $ok "rc=$RC $(grep -E '^global rows' "$D/stderr" | cut -c1-50)"

# SP40: --checker both is counted with its own guest, and refused one unit under its count:
# it has no way to several parts.
D=$W/SP40; rm -rf "$D"; mkdir -p "$D/first"
(cd "$Q" && "$PL" prove MyProof.lean --theorem $QT --challenge Challenge.lean \
    --out "$D/first/out" --execute-only --checker both "${BAND[@]}") >"$D/first/stdout" 2>"$D/first/stderr"; r1=$?
NB=$(counted_rows "$D/first")
auto --execute-only --checker both "${BAND[@]}" --fault "one-run-rows:$((NB - 1))"
ok=0
[[ $r1 == 0 && -n $NB && $NB != "$N" && $RC == 1 && ! -e $D/out/public/committed.bin ]] &&
  ! cmp -s <(sed 's/.* program=//' "$D/first/out/private/emulated.txt") <(sed 's/.* program=//' "$W/SP35/out/private/emulated.txt") &&
  grep -q "^error: one run does not hold this proof: .* its count in the emulator is $NB units" "$D/stderr" &&
  grep -q 'there is no leaf program for the second checker' "$D/stderr" && ok=1
record SP40 $ok "counted rc=$r1 rows=$NB (default guest $N); one unit under: rc=$RC"

# SP43 and SP44: a declaration whose own check needs more than the guest's whole heap
# (`spin_many` of fixtures/lean/Big: the kernel evaluates 600000 steps of a recursion). No cut
# helps there, so it is refused as that: by the default at once, without a check in several
# parts, and by `--split always` in the profile, which stops at the declaration and does not
# run to the precheck's timeout. The refusal does not name the declaration (SP8): a private
# file does, and so does the prompt for a coding agent, which has this command's dry run.
B=$W/Big; rm -rf "$B"; cp -r "$HERE/fixtures/lean/Big" "$B"
alone() { # <id> <prove args...>: `prove --execute-only` of that theorem; sets RC and SECS
  D=$W/$1; rm -rf "$D"; mkdir -p "$D"; shift
  local t0=$SECONDS
  (cd "$B" && "$PL" prove MyProof.lean --theorem Big.main --challenge Challenge.lean \
      --out "$D/out" --execute-only --precheck-timeout 600 "$@") >"$D/stdout" 2>"$D/stderr"; RC=$?
  SECS=$((SECONDS - t0))
}
ALONE='^error: the guest would run out of heap on one declaration alone: its check needs at least [0-9]+ MiB of guest heap by itself, and the guest has [0-9]+ MiB\. Making the proof in several parts does not help'
prompted() { # <the command's --split, if any>: the lines after the error, and the prompt
  grep -q '^what to do: rewrite the proof of that declaration only' "$D/stderr" &&
    grep -q "^prompt: $D/out/private/agent-prompt.txt holds a prompt" "$D/stderr" &&
    "$PL" prompt "$D/out" >"$D/prompt" 2>/dev/null &&
    grep -q 'stopped at: `Big.spin_many' "$D/prompt" &&
    grep -q -- "--out $D/out --precheck-timeout 600$1 --execute-only" "$D/prompt"
}
alone SP43
ok=0
[[ $RC == 1 && ! -e $D/out/private/split && ! -e $D/out/public/committed.bin ]] &&
  grep -qE "$ALONE" "$D/stderr" && ! grep -q '^choice: ' "$D/stderr" &&
  grep -q 'spin_many' "$D/out/private/refused-declaration.log" && prompted "" && ok=1
record SP43 $ok "rc=$RC in $SECS s $(grep -E '^error' "$D/stderr" | cut -c1-70)"
alone SP44 --split always
ok=0
[[ $RC == 1 && $SECS -lt 600 && ! -e $D/out/public/committed.bin ]] &&
  grep -qE "$ALONE" "$D/stderr" &&
  grep -q 'the declaration is named in .*failure.log (private)' "$D/stderr" &&
  grep -q 'spin_many' "$D/out/private/split/failure.log" && prompted " --split always" &&
  ! grep -q 'timed out' "$D/stderr" && ok=1
record SP44 $ok "rc=$RC in $SECS s $(grep -E '^error' "$D/stderr" | cut -c1-70)"

# SP45: a stored split does not outlive the next `prove` on its directory. A split of the
# theorem is stored; its statement is then changed under the same name. A `prove` of the new
# statement that makes one run leaves no split behind, so `prove-leaf` and `aggregate` find
# none, where they used to prove the stored split of the old statement. The same for a `prove`
# that is refused once it has found its project, here because the proof file no longer builds.
# A `prove` that cannot find its project, as one started in the wrong directory, costs the
# stored split nothing.
if with SP45 forget; then
  D=$W/SP45; rm -rf "$D"; mkdir -p "$D"; cp -r "$HERE/../examples/quick" "$D/proj"
  rm -rf "$D/proj/proof" "$D/proj/.lake"
  again() { # <suffix of the output files> <prove args...>
    local to=$1; shift
    (cd "$D/proj" && "$PL" prove MyProof.lean --theorem $QT --challenge Challenge.lean \
        --out "$D/out" --execute-only "$@") >"$D/stdout$to" 2>"$D/stderr$to"
  }
  stored() { "$PL" decode "$D/out/private/split/statement.bin" 2>/dev/null |
    python3 -I -c 'import json,sys; print(json.load(sys.stdin)["statement_digest"])' 2>/dev/null; }
  again "" --split always; r1=$?
  d1=$(stored)
  # `prove-leaf` removes nothing of what a `prove` removes or `aggregate` releases, also when
  # another `pico-lean` started it as the worker of one card: here a kept proof and a prompt.
  mkdir "$D/out/private/release"; echo kept >"$D/out/private/release/state.json"
  echo prompt >"$D/out/private/agent-prompt.txt"
  PICO_LEAN_LEAF_WORKER=1 "$PL" prove-leaf "$D/out" --execute-only >"$D/stdout-leaf1" 2>"$D/stderr-leaf1"; l1=$?
  left1=0
  [[ $(stored) == "$d1" && $(cat "$D/out/private/release/state.json") == kept &&
     $(cat "$D/out/private/agent-prompt.txt") == prompt ]] && left1=1
  (cd "$D" && "$PL" prove nowhere/MyProof.lean --theorem $QT --challenge nowhere/Challenge.lean \
      --out "$D/out" --execute-only) >"$D/stdout-lost" 2>"$D/stderr-lost"; r0=$?
  kept0=0; [[ $(stored) == "$d1" ]] && kept0=1
  # The same with the project named and the proof file mistyped.
  (cd "$D/proj" && "$PL" prove MyProf.lean --theorem $QT --challenge Challenge.lean --project "$D/proj" \
      --out "$D/out" --execute-only) >"$D/stdout-typo" 2>"$D/stderr-typo"; r0=$((r0 * $?))
  [[ $(stored) == "$d1" ]] || kept0=0
  # The same name, another statement, in both files.
  python3 -I - "$D/proj" <<'PY'
import pathlib, re, sys
proj = pathlib.Path(sys.argv[1])
for name in ("Challenge.lean", "MyProof.lean"):
    text = (proj / name).read_text(encoding="utf-8")
    text = text.replace(": a = c :=", ": c = a :=")
    text = re.sub(r"^  (h.*)$", r"  symm_aux (\1)", text, flags=re.M)
    (proj / name).write_text(text, encoding="utf-8")
PY
  again 2; r2=$?
  gone2=0; [[ ! -e $D/out/private/split ]] && gone2=1
  "$PL" prove-leaf "$D/out" --execute-only >"$D/stdout-leaf2" 2>"$D/stderr-leaf2"; l2=$?
  "$PL" aggregate "$D/out" >"$D/stdout-agg2" 2>"$D/stderr-agg2"; a2=$?
  again 3 --split always; r3=$?
  d3=$(stored)
  echo "this is not Lean" >>"$D/proj/MyProof.lean"
  again 4 --split always; r4=$?
  gone4=0; [[ ! -e $D/out/private/split ]] && gone4=1
  ok=0
  [[ $r1 == 0 && $l1 == 0 && $left1 == 1 && -n $d1 && $r0 == 1 && $kept0 == 1 && $r2 == 0 && $gone2 == 1 && $l2 == 1 && $a2 == 1 &&
     $r3 == 0 && -n $d3 && $d3 != "$d1" && $r4 == 1 && $gone4 == 1 ]] &&
    grep -qF "the split stored here is for \`$QT\`, statement digest $d1" "$D/stderr-leaf1" &&
    grep -q "matches the challenge's: true" "$D/stdout2" &&
    grep -q 'no checked split here' "$D/stderr-leaf2" && grep -q 'no checked split here' "$D/stderr-agg2" &&
    grep -q 'lake build' "$D/stderr4" && ok=1
  record SP45 $ok "stored rc=$r1, prove-leaf rc=$l1 (as a card's worker; split, kept proof and prompt left=$left1); after a prove without its project (rc=$r0): split kept=$kept0; after a prove of the changed statement (rc=$r2): split gone=$gone2, prove-leaf rc=$l2, aggregate rc=$a2; after a refused prove (rc=$r4): gone=$gone4"
fi

# SP46: streaming GPU workers (`PICO_LEAN_PRETEND_CARDS=8`) that fail mid-stream do NOT abort CPU
# leaf row counting or wedge `<OUT>`: `split::run` still commits `plan.json`, no orphaned `root.v3`
# or `.part` file is left behind, `prove` exits 1 with the unmasked GPU worker error, and
# `prove-leaf --execute-only` as well as `--no-overlap` work cleanly afterwards.
if with SP46 stream_overlap; then
  D=$W/SP46; rm -rf "$D"; mkdir -p "$D"; cp -r "$HERE/../examples/quick" "$D/proj"
  rm -rf "$D/proj/proof" "$D/proj/.lake"
  (cd "$D/proj" && PICO_LEAN_PRETEND_CARDS=8 PICO_LEAN_TEST_STREAM=fail-all \
      "$PL" prove MyProof.lean --theorem $QT --challenge Challenge.lean \
      --out "$D/out" --split always --split-cycles 100000) >"$D/stdout" 2>"$D/stderr"; r1=$?
  roots=$(find "$D/out/private/split" -name 'root.v3' 2>/dev/null | wc -l | tr -d ' ')
  parts=$(find "$D/out/private/split" -name 'root.v3.part' 2>/dev/null | wc -l | tr -d ' ')
  "$PL" prove-leaf "$D/out" --execute-only >"$D/leaf.stdout" 2>"$D/leaf.stderr"; r2=$?
  (cd "$D/proj" && PICO_LEAN_PRETEND_CARDS=8 PICO_LEAN_TEST_STREAM=fail-all \
      "$PL" prove MyProof.lean --theorem $QT --challenge Challenge.lean \
      --out "$D/out2" --split always --split-cycles 100000 --no-overlap --execute-only) \
      >"$D/noov.stdout" 2>"$D/noov.stderr"; r3=$?
  ok=0
  [[ $r1 == 1 && -f $D/out/private/split/plan.json && $roots == 0 && $parts == 0 && $r2 == 0 && $r3 == 0 ]] &&
    grep -q 'warming 2 GPU leaf worker(s) (8 GPU(s) total)' "$D/stderr" &&
    grep -q 'GPU worker on device .* failed' "$D/stderr" &&
    ! grep -q 'warming .* GPU leaf worker' "$D/noov.stderr" && ok=1
  record SP46 $ok "pretend 8 cards mid-stream fail: rc=$r1, plan.json kept, roots=$roots, parts=$parts, prove-leaf rc=$r2, --no-overlap rc=$r3"
fi

# SP47: when `split::run` fails AFTER streaming workers have already written `root.v3.part` files
# (here on `sum-list-reverse` with `--split-cycles 65000000 --fault leaf-row-limit:5000`, where
# round 1 settles `leaf-000005-000006` at ~3,104 rows and writes `root.v3.part` while halving the
# multi-declaration >5,000-row leaves into round 2, where a single-declaration ~10,040-row leaf
# refuses the split prior to `plan.json`), `abort_before_plan` cleans up all `.part` files, leaves
# zero `root.v3` files, and the next `prove` on the same `<OUT>` runs cleanly without wedging.
if with SP47 stream_overlap; then
  D=$W/SP47; rm -rf "$D"; mkdir -p "$D"
  (cd "$S" && PICO_LEAN_PRETEND_CARDS=8 PICO_LEAN_TEST_STREAM=write-part-only \
      "$PL" prove MyProof.lean --theorem $ST --challenge Challenge.lean \
      --out "$D/out" --split always --split-cycles 65000000 --fault leaf-row-limit:5000) \
      >"$D/stdout" 2>"$D/stderr"; r1=$?
  plan1=0; [[ -e $D/out/private/split/plan.json ]] && plan1=1
  roots=$(find "$D/out/private/split" -name 'root.v3' 2>/dev/null | wc -l | tr -d ' ')
  parts=$(find "$D/out/private/split" -name 'root.v3.part' 2>/dev/null | wc -l | tr -d ' ')
  (cd "$S" && "$PL" prove MyProof.lean --theorem $ST --challenge Challenge.lean \
      --out "$D/out" --split always --split-cycles 20000000 --execute-only) \
      >"$D/stdout2" 2>"$D/stderr2"; r2=$?
  ok=0
  [[ $r1 == 1 && $plan1 == 0 && $roots == 0 && $parts == 0 && $r2 == 0 && -f $D/out/private/split/plan.json ]] &&
    grep -q 'warming 2 GPU leaf worker(s) (8 GPU(s) total)' "$D/stderr" &&
    grep -qE 'leaf [0-9]+ of [0-9]+: staged' "$D/stderr" &&
    grep -q 'one private declaration alone takes' "$D/stderr" && ok=1
  record SP47 $ok "pre-plan refusal after streaming .part: rc=$r1, plan1=$plan1, roots=$roots, parts=$parts, next prove rc=$r2"
fi

# SP8: no private name on the terminal in any of the runs above, and no count of declarations in
# the name of a leaf's directory.
leaks=""
for d in "$W"/SP*; do clean "$d" || leaks="$leaks $(basename "$d")"; done
ok=0; [[ -z $leaks ]] && ok=1
record SP8 $ok "terminal output${leaks:+ leaks in$leaks}"

echo "---- $FAILS failed$([[ $SKIPS == 0 ]] || echo ", $SKIPS skipped")"
[[ $FAILS == 0 ]]
