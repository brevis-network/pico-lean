#!/usr/bin/env bash
# Hold `pico-lean` to the files it is given: the Challenge and the proof file are built and
# exported as those files, whatever else in the Lake workspace carries their names, and a file
# that is no module of the project is refused. The projects are those of
# tests/fixtures/lean/NamedFiles; each case runs in a fresh copy of them, so nothing an earlier
# build left decides a case. No proof is made.
#
#   <case> <ok|DIFFERS> expected=<...> observed=<...>
#
# The project `alone` has `Challenge.lean`, `MyProof.lean` and `Extra.lean` and no dependency.
# `with-lib` and `with-exe` are the same project with a path dependency: `dep-lib` has libraries
# named `Challenge`, `MyProof` and `Extra`, `dep-exe` an executable named `Challenge`, and both
# state another theorem under the same name. `no-lib` has files that are modules of no library
# of the project, next to a dependency with a module named `Stray.lean`.
#
# Observed is `own` when the statement (or the root of the public environment) is the one the
# same files give in `alone`, `dependency` when it is the one `dep-lib` gives by itself, `other`
# for any other, `listed` when the public environment has the module asked for, `refuse:<why>`
# when the run ended with the refusal named, and `ERROR` for anything else. Exit status 1 if any
# row differs from its expectation or no row ran.
#
# Two cases turn Lake's artifact cache on (`LAKE_ARTIFACT_CACHE=true`), with the cache in the
# scratch directory (`LAKE_CACHE_DIR`): Lake then keeps what it builds in the cache, and
# `pico-lean` has to have it put into the build directory all the same.
#
# Environment:
#   PL  pico-lean binary                      (default: pico-lean on PATH)
#   W   scratch directory for the project copies and the outputs (default: a temporary directory,
#       removed at the end unless a row differs: then it is kept, for the logs of the cases)
# Usage: run_named_files.sh [case-regex]
set -uo pipefail
PL=${PL:-pico-lean}
ONLY=${1:-.}
HERE=$(cd "$(dirname "$0")" && pwd)
# Both are used from inside the project copies: absolute from here on.
[[ $PL == */* ]] && PL=$(cd "$(dirname "$PL")" && pwd)/$(basename "$PL")
KEEP=1
if [[ -z ${W:-} ]]; then
  W=$(mktemp -d "${TMPDIR:-/tmp}/pico-lean-named-files.XXXXXXXX")
  KEEP=0
  trap 'if [[ $KEEP == 0 ]]; then rm -rf "$W"; else echo "the logs of this run are kept in $W" >&2; fi' EXIT
fi
mkdir -p "$W"
W=$(cd "$W" && pwd)

# A fresh copy of the projects for one case; prints the copy's directory.
fresh() {
  rm -rf "${W:?}/$1"
  cp -r "$HERE/fixtures/lean/NamedFiles" "$W/$1"
  echo "$W/$1"
}
digest() { grep -oE '"statement_digest": "0x[0-9a-f]{64}"' | grep -oE '0x[0-9a-f]{64}'; }
# statement_digest_in <case> <project>: what `statement` gives for the project's Challenge.
statement_digest_in() {
  local d
  d=$(fresh "$1") || return
  (cd "$d/$2" && "$PL" statement Challenge.lean --theorem agreed 2>"$W/$1.log") | digest
}
# env_root_in <case> <project> <module>: the root with the module as a `--public-module`.
env_root_in() {
  local d
  d=$(fresh "$1") || return
  (cd "$d/$2" && "$PL" env-root --public-module "$3" Challenge.lean 2>"$W/$1.log") |
    grep -oE '^0x[0-9a-f]{64}$'
}
# whose <observed> <own> <dependency's>
whose() {
  if [[ -z $1 ]]; then echo ERROR
  elif [[ $1 == "$2" ]]; then echo own
  elif [[ $1 == "$3" ]]; then echo dependency
  else echo other; fi
}

fails=0; rows=0
row() { # case expected observed
  local verdict=ok
  [[ $2 == "$3" ]] || { verdict=DIFFERS; fails=$((fails + 1)); KEEP=1; }
  rows=$((rows + 1))
  printf '%-28s %-7s expected=%-22s observed=%s\n' "$1" "$verdict" "$2" "$3"
}
want() { [[ $1 =~ $ONLY ]]; }

# What the cases are compared with: the project by itself, and the dependency by itself.
OWN=$(statement_digest_in ref-own alone)
DEP=$(statement_digest_in ref-dep dep-lib)
if [[ -z $OWN || -z $DEP || $OWN == "$DEP" ]]; then
  KEEP=1
  echo "no reference statements: see $W/ref-own.log and $W/ref-dep.log" >&2
  exit 1
fi

# A dependency's library, and a dependency's executable, named like the Challenge's module.
want challenge-vs-lib && row challenge-vs-lib own "$(whose "$(statement_digest_in challenge-vs-lib with-lib)" "$OWN" "$DEP")"
want challenge-vs-exe && row challenge-vs-exe own "$(whose "$(statement_digest_in challenge-vs-exe with-exe)" "$OWN" "$DEP")"

# A dependency's library named like the proof file's module: the dry run accepts the project's
# proof, for the project's statement.
if want proof-vs-lib; then
  d=$(fresh proof-vs-lib)
  (cd "$d/with-lib" && "$PL" prove MyProof.lean --theorem agreed --challenge Challenge.lean \
    --out "$d/out" --execute-only) >"$W/proof-vs-lib.log" 2>&1
  got=ERROR
  if grep -q "matches the challenge's: true" "$W/proof-vs-lib.log"; then
    got=$(whose "$("$PL" decode "$d/out/public/committed.bin" | digest)" "$OWN" "$DEP")
  elif grep -q 'for a different statement than the challenge' "$W/proof-vs-lib.log"; then
    got=refuse:statement
  fi
  row proof-vs-lib own "$got"
fi

# `--public-module Extra`, with a dependency's library named `Extra`: the module, which is
# the project's.
if want public-module-vs-lib; then
  own=$(env_root_in ref-extra alone Extra)
  got=$(env_root_in public-module-vs-lib with-lib Extra)
  if [[ -z $own ]]; then got=ERROR; else got=$(whose "$got" "$own" ""); fi
  row public-module-vs-lib own "$got"
fi

# `--public-module DepOnly`: a module that only the dependency has.
if want public-module-of-dep; then
  d=$(fresh public-module-of-dep)
  got=ERROR
  (cd "$d/with-lib" && "$PL" env-root --json --public-module DepOnly Challenge.lean \
    2>"$W/public-module-of-dep.log") | grep -q '"DepOnly"' && got=listed
  row public-module-of-dep listed "$got"
fi

# Lake's artifact cache on: a fresh project with the cache empty, then the same project from a
# clean build directory, which Lake fills from the cache. Both times the statement is the one
# of the project without the cache.
if want artifact-cache; then
  d=$(fresh artifact-cache)
  cache=$W/lake-cache
  rm -rf "$cache"
  with_cache() {
    (cd "$d/alone" && LAKE_ARTIFACT_CACHE=true LAKE_CACHE_DIR="$cache" \
      "$PL" statement Challenge.lean --theorem agreed 2>>"$W/artifact-cache.log") | digest
  }
  row artifact-cache-cold own "$(whose "$(with_cache)" "$OWN" "$DEP")"
  got=ERROR
  # Without a cached file the second run would be a first one.
  if [[ -n $(find "$cache" -name '*.olean' -print -quit 2>/dev/null) ]]; then
    rm -rf "$d/alone/.lake"
    got=$(whose "$(with_cache)" "$OWN" "$DEP")
  fi
  row artifact-cache-warm own "$got"
fi

# refused <case> <kind> <words of the refusal> <pico-lean arguments...>: run in a fresh
# `no-lib`. A refusal ends the run with a non-zero status, these words and no statement.
refused() {
  local name=$1 kind=$2 words=$3 d rc; shift 3
  d=$(fresh "$name")
  (cd "$d/no-lib" && "$PL" "$@") >"$W/$name.log" 2>&1
  rc=$?
  if [[ $rc != 0 ]] && grep -qF -- "$words" "$W/$name.log" &&
      ! grep -q 'statement_digest' "$W/$name.log"; then
    echo "refuse:$kind"
  else
    echo ERROR
  fi
}

# A Challenge that is a module of no library: at the project's root, where a dependency has a
# module named `Stray.lean`, and in a directory.
want challenge-in-no-library && row challenge-in-no-library refuse:no-library \
  "$(refused challenge-in-no-library no-library \
      '`Stray.lean` is a module of no library of this project' \
      statement Stray.lean --theorem stray)"
want nested-in-no-library && row nested-in-no-library refuse:no-library \
  "$(refused nested-in-no-library no-library \
      '`Sub/Stray.lean` is a module of no library of this project' \
      statement Sub/Stray.lean --theorem stray)"
# A Challenge that Lake builds as another module than the one its path names.
want challenge-as-another-module && row challenge-as-another-module refuse:another-module \
  "$(refused challenge-as-another-module another-module \
      'Lake does not build `src/Moved.lean` as the module `src.Moved` of this project' \
      statement src/Moved.lean --theorem moved)"
# A proof file that is a module of no library: `prove` says what to do.
want proof-in-no-library && row proof-in-no-library refuse:no-library \
  "$(refused proof-in-no-library no-library \
      'what to do: make the file a module of a library of this project' \
      prove Stray.lean --theorem stray --challenge Lib.lean --out out --execute-only)"

if [[ $rows == 0 ]]; then echo "no case matches '$ONLY'" >&2; exit 1; fi
exit $((fails > 0))
