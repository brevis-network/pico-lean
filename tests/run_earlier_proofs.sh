#!/usr/bin/env bash
# Hold `pico-lean` to what it does with the proof of an earlier run. A later `prove` or
# `aggregate` on the same output directory first checks what it can be refused for without a
# build, and changes nothing if it is refused there. Otherwise it takes `public/` over, and a
# proof that `public/` holds is moved to a directory of its own under `private/earlier/`, not
# deleted. No proof there is replaced or removed, whatever the later runs come to.
# The cases start from the proofs that ship in examples/, copied into an output directory as
# the run that made them released them. No proof is made.
#
#   <case> <ok|DIFFERS> expected=<...> observed=<...>
#
# Observed is the exit status of the command, then where the proof is afterwards, if `verify`
# accepts it there:
#   public        in `public/`, as before the command: nothing was moved
#   earlier       in the one directory `private/earlier/compress-<time>`, and `public/` is empty
#   earlier+dry   the same, and `public/` holds the two files of a dry run
#   LOST          in neither place, or `verify` does not accept it
# and then what the command said of it: `:not-changed` for the last line of a run that was
# refused before it changed anything (the proof in `public/` is an earlier run's), `:moved` for
# the line of the run that moved it, `:moved+again` where a failed run named the place once
# more after its error. Exit status 1 if any row differs from its expectation or no row ran.
#
# Environment:
#   PL  pico-lean binary, built without `cuda`: no command here is given `--gpu`
#                                             (default: pico-lean on PATH)
#   W   scratch directory for the project copies and the outputs (default: a temporary
#       directory, removed at the end unless a row differs: then it is kept, for the logs)
# Usage: run_earlier_proofs.sh [case-regex]
set -uo pipefail
ulimit -c 0
PL=${PL:-pico-lean}
ONLY=${1:-.}
HERE=$(cd "$(dirname "$0")" && pwd)
# Used from inside the project copies: absolute from here on.
[[ $PL == */* ]] && PL=$(cd "$(dirname "$PL")" && pwd)/$(basename "$PL")
KEEP=1
if [[ -z ${W:-} ]]; then
  W=$(mktemp -d "${TMPDIR:-/tmp}/pico-lean-earlier.XXXXXXXX")
  KEEP=0
  trap 'if [[ $KEEP == 0 ]]; then rm -rf "$W"; else echo "the logs of this run are kept in $W" >&2; fi' EXIT
fi
mkdir -p "$W"
W=$(cd "$W" && pwd)

Q=$W/quick; S=$W/sum-list-reverse
rm -rf "$Q" "$S"
cp -r "$HERE/../examples/quick" "$Q"
cp -r "$HERE/../examples/sum-list-reverse" "$S"
# A copy whose proof file Lean does not accept: the helper is used at the wrong type.
B=$W/broken; rm -rf "$B"; cp -r "$Q" "$B"
sed -i.bak 's/h₁.trans (symm_aux h₂)/h₁.trans h₂/' "$B/MyProof.lean"
QT=Quick.eq_chain; ST=Bar.sumList_reverse
VK=$("$PL" vkey 2>/dev/null)
PROVE=(MyProof.lean --theorem "$QT" --challenge Challenge.lean)

fails=0; rows=0
# An output directory in which an earlier run released the shipped proof of an example.
released() { # out example-dir
  rm -rf "$1"; mkdir -p "$1/public"
  cp "$2"/proof/public/* "$1/public/"
}
verifies() { # proof-dir project theorem
  (cd "$2" && "$PL" verify "$1" --theorem "$3" --challenge Challenge.lean --vkey "$VK") >"$W/verify.log" 2>&1
}
# The directories under `private/earlier/` that hold a moved COMPRESS proof, oldest first.
kept() { # out
  ls -d "$1"/private/earlier/compress-* 2>/dev/null | LC_ALL=C sort
}
# Where the proof is after a command, and what the command said of it.
observed() { # out log
  local out=$1 log=$2 proj=$Q thm=$QT at said="" lines
  local slot; slot=$(kept "$out")
  if [[ -e $out/public/proof.bin && ! -e $out/private/earlier ]]; then
    at=public
    verifies "$out/public" "$proj" "$thm" || at=LOST
  elif [[ $(kept "$out" | grep -c .) == 1 && ! -e $out/public/proof.bin && ! -e $out/public/bundle.bin &&
      $(LC_ALL=C ls -A1 "$slot") == $'bundle.bin\ncommitted.bin\nproof.bin\nstatement.json' ]]; then
    case $(LC_ALL=C ls -A1 "$out/public") in
      "") at=earlier ;;
      $'committed.bin\nstatement.json') at=earlier+dry ;;
      *) at=LOST ;;
    esac
    verifies "$slot" "$proj" "$thm" || at=LOST
  else
    at=LOST
  fi
  lines=$(grep -c '^earlier proof: ' "$log")
  if [[ $lines == 1 ]] && tail -1 "$log" | grep -q '^earlier proof: .* was not changed: it holds the COMPRESS proof of an earlier run, not of this command$'; then said=:not-changed
  elif [[ $lines == 2 ]] && grep -q '^earlier proof: the COMPRESS proof that `public/` held when this run started is in ' "$log"; then said=:moved+again
  elif [[ $lines == 1 ]]; then said=:moved
  elif [[ $lines != 0 ]]; then said=:ERROR
  fi
  echo "$at$said"
}
row() { # name expected observed
  local verdict=ok
  if [[ $3 != "$2" ]]; then verdict=DIFFERS; fails=$((fails + 1)); KEEP=1; fi
  rows=$((rows + 1))
  printf '%-29s %-7s expected=%-24s observed=%s\n' "$1" "$verdict" "$2" "$3"
}
# case <name> <expected> <project> -- <pico-lean arguments, the output directory as OUT>
case_() {
  local name=$1 want=$2 proj=$3; shift 4
  [[ $name =~ $ONLY ]] || return 0
  local out=$W/$name/out args=()
  released "$out" "$Q"
  for a in "$@"; do args+=("${a//OUT/$out}"); done
  (cd "$proj" && "$PL" "${args[@]}") >"$W/$name/log" 2>&1
  row "$name" "$want" "rc=$? $(observed "$out" "$W/$name/log")"
}

# Refused before anything is changed: nothing is moved, the proof verifies where it was, and
# the last line says that it is an earlier run's.
case_ wrap-without-keys "rc=1 public:not-changed" "$Q" -- prove "${PROVE[@]}" --out OUT --groth16 --keys "$W/no-such-keys"
case_ plonk-without-srs "rc=1 public:not-changed" "$Q" -- prove "${PROVE[@]}" --out OUT --plonk \
  --keys "$W/new-keys" --setup --srs "$W/no-such-srs"
case_ no-such-file "rc=1 public:not-changed" "$Q" -- prove Missing.lean --theorem "$QT" --challenge Challenge.lean --out OUT
case_ split-with-skip-precheck "rc=1 public:not-changed" "$Q" -- prove "${PROVE[@]}" --out OUT --split always --skip-precheck
# The files the run is given are held to what they must be before anything is built: a
# Challenge of another project, an `--elf` that is no guest, an `--export` that is no export.
case_ challenge-of-another-project "rc=1 public:not-changed" "$Q" -- prove MyProof.lean --theorem "$QT" \
  --challenge "$S/Challenge.lean" --out OUT
case_ elf-is-no-guest "rc=1 public:not-changed" "$Q" -- prove "${PROVE[@]}" --out OUT --elf MyProof.lean
# A program of the machine this runs on, not of the guest's: this binary itself, by its path
# (`PL` can be a name that is found on PATH).
case_ elf-of-another-machine "rc=1 public:not-changed" "$Q" -- prove "${PROVE[@]}" --out OUT \
  --elf "$(command -v "$PL")"
case_ export-is-no-export "rc=1 public:not-changed" "$Q" -- prove --export MyProof.lean --theorem "$QT" \
  --challenge Challenge.lean --out OUT
# `--from-source` has Lake remove a build directory under the project's `.lake`, with all
# that is in it: an output directory there is refused before anything of it is moved.
if [[ out-in-lake-from-source =~ $ONLY ]]; then
  out=$Q/.lake/build/proof; released "$out" "$Q"; mkdir -p "$W/out-in-lake-from-source"
  (cd "$Q" && "$PL" prove "${PROVE[@]}" --out .lake/build/proof --from-source quick) \
    >"$W/out-in-lake-from-source/log" 2>&1
  row out-in-lake-from-source "rc=1 public:not-changed" "rc=$? $(observed "$out" "$W/out-in-lake-from-source/log")"
  rm -rf "$out"
fi
# A cache directory that everyone can write is not used.
if [[ cache-not-trusted =~ $ONLY ]]; then
  out=$W/cache-not-trusted/out; released "$out" "$Q"
  mkdir -p "$W/open-cache"; chmod 777 "$W/open-cache"
  (cd "$Q" && PICO_LEAN_CACHE=$W/open-cache "$PL" prove "${PROVE[@]}" --out "$out") >"$W/cache-not-trusted/log" 2>&1
  row cache-not-trusted "rc=1 public:not-changed" "rc=$? $(observed "$out" "$W/cache-not-trusted/log")"
fi
# A Groth16 wrap through Docker whose key directory Docker could not mount, for the colon in
# its path: refused at the start, and no container is started for it.
if [[ docker-keys-with-a-colon =~ $ONLY ]]; then
  out=$W/docker-keys-with-a-colon/out; released "$out" "$Q"; log=$W/docker-keys-with-a-colon/log
  (cd "$Q" && env -u PICO_GNARK_BIN PICO_GNARK_IMAGE=pico-gnark "$PL" prove "${PROVE[@]}" --out "$out" \
    --groth16 --keys "$W/keys:new" --setup) >"$log" 2>&1; rc=$?
  why=$(grep -q 'Docker volume path contains a colon' "$log" && echo " colon")
  row docker-keys-with-a-colon "rc=1 public:not-changed colon" "rc=$rc $(observed "$out" "$log")$why"
fi
if [[ foreign-file =~ $ONLY ]]; then
  out=$W/foreign-file/out; released "$out" "$Q"; echo mine >"$out/public/notes.txt"
  (cd "$Q" && "$PL" prove "${PROVE[@]}" --out "$out") >"$W/foreign-file/log" 2>&1; rc=$?
  kept=$([[ -e $out/public/notes.txt ]] && grep -q 'Nothing was changed' "$W/foreign-file/log" && echo " notes.txt-left")
  row foreign-file "rc=1 public:not-changed notes.txt-left" "rc=$rc $(observed "$out" "$W/foreign-file/log")$kept"
fi
# `public` as a link to the place of a proof that was moved: refused, and the proof is left
# where the link leads.
if [[ public-leads-into-private =~ $ONLY ]]; then
  out=$W/public-leads-into-private/out; released "$out" "$Q"; log=$W/public-leads-into-private/log
  mkdir -p "$out/private/earlier"; mv "$out/public" "$out/private/earlier/compress-20260101T000000Z"
  ln -s private/earlier/compress-20260101T000000Z "$out/public"
  (cd "$Q" && "$PL" prove "${PROVE[@]}" --out "$out" --execute-only) >"$log" 2>&1; rc=$?
  at=LOST
  [[ -L $out/public ]] && grep -q 'leads into .*Nothing was changed' "$log" &&
    verifies "$out/private/earlier/compress-20260101T000000Z" "$Q" "$QT" && at=where-the-link-leads
  row public-leads-into-private "rc=1 where-the-link-leads" "rc=$rc $at"
fi

# Refused, or done, after the run took `public/` over: the proof is in its place under
# `private/`, verifies from there, and a run that failed says where it is once more.
case_ other-theorem "rc=1 earlier:moved+again" "$Q" -- prove MyProof.lean --theorem Quick.eq_chian \
  --challenge Challenge.lean --out OUT
case_ proof-does-not-compile "rc=1 earlier:moved+again" "$B" -- prove "${PROVE[@]}" --out OUT
case_ dry-run "rc=0 earlier+dry:moved" "$Q" -- prove "${PROVE[@]}" --out OUT --execute-only

# A second dry run finds no proof in `public/`: it moves nothing, and the place is as it was.
if [[ dry-run-again =~ $ONLY ]]; then
  out=$W/dry-run-again/out; released "$out" "$Q"
  (cd "$Q" && "$PL" prove "${PROVE[@]}" --out "$out" --execute-only) >"$W/dry-run-again/log1" 2>&1
  (cd "$Q" && "$PL" prove "${PROVE[@]}" --out "$out" --execute-only) >"$W/dry-run-again/log" 2>&1
  row dry-run-again "rc=0 earlier+dry" "rc=$? $(observed "$out" "$W/dry-run-again/log")"
fi

# Three commands on one output directory, the default `--out` of every theorem: a proof, a
# second proof, and a third run that fails for a mistyped theorem. The second run moves the
# first proof, the third moves the second, and nothing is replaced: both are under
# `private/earlier/`, each in a directory of its own, and each verifies from there. (The second
# proof is the shipped one of another example, put into `public/` as its run would leave it.)
if [[ two-proofs-then-a-refusal =~ $ONLY ]]; then
  out=$W/two-proofs-then-a-refusal/out; released "$out" "$Q"; log=$W/two-proofs-then-a-refusal/log
  (cd "$Q" && "$PL" prove "${PROVE[@]}" --out "$out" --execute-only) >"$log.1" 2>&1
  rm -f "$out"/public/*; cp "$S"/proof/public/* "$out/public/"
  (cd "$Q" && "$PL" prove MyProof.lean --theorem Quick.eq_chian --challenge Challenge.lean --out "$out") >"$log" 2>&1; rc=$?
  at=LOST
  [[ $(kept "$out" | grep -c .) == 2 && -z $(ls -A "$out/public") && $(grep -c '^earlier proof: ' "$log") == 2 ]] &&
    verifies "$(kept "$out" | head -1)" "$Q" "$QT" && verifies "$(kept "$out" | tail -1)" "$S" "$ST" && at=both-kept
  row two-proofs-then-a-refusal "rc=1 both-kept" "rc=$rc $at"
fi

# `statement.json` is for the reader, and `verify` does not read it: a proof whose
# `statement.json` was taken away is a finished proof all the same. It is moved like one, with
# the three files it has, and verifies from where it was moved.
if [[ without-statement-json =~ $ONLY ]]; then
  out=$W/without-statement-json/out; released "$out" "$Q"; log=$W/without-statement-json/log
  rm "$out/public/statement.json"
  (cd "$Q" && "$PL" prove "${PROVE[@]}" --out "$out" --execute-only) >"$log" 2>&1; rc=$?
  at=LOST; slot=$(kept "$out")
  [[ $(kept "$out" | grep -c .) == 1 && $(grep -c '^earlier proof: ' "$log") == 1 &&
    $(LC_ALL=C ls -A1 "$slot") == $'bundle.bin\ncommitted.bin\nproof.bin' ]] &&
    verifies "$slot" "$Q" "$QT" && at=moved-and-verifies
  row without-statement-json "rc=0 moved-and-verifies" "rc=$rc $at"
fi

# Files in `public/` that are no whole proof, here an empty `proof.bin` beside a dry run's
# files, as a copy that broke off leaves it: removed as a dry run's files are, and the proof
# under `private/earlier/` is as it was.
if [[ not-a-whole-proof =~ $ONLY ]]; then
  out=$W/not-a-whole-proof/out; released "$out" "$Q"; log=$W/not-a-whole-proof/log
  (cd "$Q" && "$PL" prove "${PROVE[@]}" --out "$out" --execute-only) >"$log.1" 2>&1
  : >"$out/public/proof.bin"
  (cd "$Q" && "$PL" prove "${PROVE[@]}" --out "$out" --execute-only) >"$log" 2>&1
  row not-a-whole-proof "rc=0 earlier+dry" "rc=$? $(observed "$out" "$log")"
fi

# `aggregate` over a stored split: without the leaf proofs, with something under
# `private/release` that is no kept proof, and with a wrap whose keys are not there, it is
# refused before it changes anything.
if [[ aggregate =~ $ONLY ]]; then
  out=$W/aggregate/out; rm -rf "$out"; mkdir -p "$W/aggregate"
  (cd "$Q" && "$PL" prove "${PROVE[@]}" --out "$out" --split always --split-cycles 100000 \
    --execute-only) >"$W/aggregate/plan.log" 2>&1
  if [[ -f $out/private/split/plan.json ]]; then
    rm -f "$out"/public/*; cp "$Q"/proof/public/* "$out/public/"
    "$PL" aggregate "$out" >"$W/aggregate/log" 2>&1; rc=$?
    why=$(grep -q 'has no proof yet' "$W/aggregate/log" && echo " no-leaf-proof")
    row aggregate-no-leaf-proof "rc=1 public:not-changed no-leaf-proof" "rc=$rc $(observed "$out" "$W/aggregate/log")$why"
    "$PL" aggregate "$out" --groth16 --keys "$W/no-such-keys" >"$W/aggregate/log2" 2>&1
    row aggregate-without-keys "rc=1 public:not-changed" "rc=$? $(observed "$out" "$W/aggregate/log2")"
    mkdir -p "$out/private/release"; echo "not a proof" >"$out/private/release/proof.bin"
    "$PL" aggregate "$out" >"$W/aggregate/log3" 2>&1; rc=$?
    why=$(grep -q 'has no proof yet' "$W/aggregate/log3" && [[ -e $out/private/release/proof.bin ]] && echo " no-leaf-proof kept-left")
    row aggregate-nothing-kept-serves "rc=1 public:not-changed no-leaf-proof kept-left" \
      "rc=$rc $(observed "$out" "$W/aggregate/log3")$why"
  else
    row aggregate-no-leaf-proof "rc=1 public:not-changed no-leaf-proof" "ERROR (no split was stored)"
  fi
fi

if [[ $rows == 0 ]]; then echo "no case matches '$ONLY'" >&2; exit 1; fi
exit $((fails > 0))
