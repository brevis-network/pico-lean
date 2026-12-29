#!/usr/bin/env bash
# Hold the statement and the root of the public environment to the sources: they are computed
# from the compiled modules Lake itself uses for the Challenge and for what it imports, and
# from no other compiled file of the workspace, and a workspace in which those are not what
# the pinned sources compile to is refused where that can be seen. The packages are those of
# tests/fixtures/lean/Environment; each case is built in a directory of its own under the
# scratch directory. One case runs a dry run of `prove`; no proof is made.
#
#   <case> <ok|DIFFERS> expected=<...> observed=<...>
#
# `project` imports `Lib.Defs`, which the package `library` has, with `def secret : Nat := 1`.
# The cases put a compiled `Lib.Defs` with another value where a search by module name finds
# it (`shadowing` is a package without that module), leave one behind, or change what the
# dependency itself has.
#
# Observed is `honest` when the root and the statement are those of the project with `library`
# as its sources have it, `planted` when they are those of the other value, `other` for any
# other, `refuse:<why>` when the run ended with the refusal named, and `ERROR` for anything
# else; some rows add a word or a count for what else they look at. The rows that expect
# `planted` or `other` say why below: some show the state a case starts from;
# `forged-in-place`, `prebuilt-archive-fetched` and `release-archive` show what Lake itself
# takes, which is what `--from-source` is for; and `toolchain-module-removed` and
# `toolchain-module-cached-cleaned` show what the advice of a refusal is for. Exit status 1
# if any row differs from its expectation or no row ran.
#
# Needs `lake`, `git`, `curl` and `tar` on PATH beside the pico-lean binary.
#
# Environment:
#   PL  pico-lean binary                      (default: pico-lean on PATH)
#   W   scratch directory for the cases, their logs and the cache of the public environments
#       (default: a temporary directory, removed at the end unless a row differs: then it is
#       kept, for the logs of the cases)
#   EACH_CASE_ITS_CACHE  set: every case has a cache of the public environments of its own
#       (default: the cases share one, which a changed compiled file must not be served from)
# Usage: run_environment.sh [case-regex]
set -uo pipefail
PL=${PL:-pico-lean}
ONLY=${1:-.}
HERE=$(cd "$(dirname "$0")" && pwd)
F=$HERE/fixtures/lean/Environment
# Both are used from inside the cases' directories: absolute from here on.
[[ $PL == */* ]] && PL=$(cd "$(dirname "$PL")" && pwd)/$(basename "$PL")
KEEP=1
if [[ -z ${W:-} ]]; then
  W=$(mktemp -d "${TMPDIR:-/tmp}/pico-lean-environment.XXXXXXXX")
  KEEP=0
  trap 'if [[ $KEEP == 0 ]]; then rm -rf "$W"; else echo "the logs of this run are kept in $W" >&2; fi' EXIT
fi
mkdir -p "$W"
W=$(cd "$W" && pwd)
LIB=.lake/build/lib/lean

fails=0; rows=0
row() { # case expected observed
  local verdict=ok
  [[ $2 == "$3" ]] || { verdict=DIFFERS; fails=$((fails + 1)); KEEP=1; }
  rows=$((rows + 1))
  printf '%-36s %-7s expected=%-30s observed=%s\n' "$1" "$verdict" "$2" "$3"
}
want() { [[ $1 =~ $ONLY ]]; }
stop() { KEEP=1; echo "$1" >&2; exit 1; }

# The cache of a case: the one all cases share, or its own; or the directory CACHE_AT, for a
# case that looks at what a run exports and must not be served what another case exported.
cache_of() {
  if [[ -n ${CACHE_AT:-} ]]; then echo "$CACHE_AT"
  elif [[ -n ${EACH_CASE_ITS_CACHE:-} ]]; then echo "$W/cache-$1"
  else echo "$W/cache"; fi
}
# run <case> <dir> <pico-lean arguments...>: in <dir>, what it prints; its other output is
# added to the case's log.
run() {
  local name=$1 dir=$2; shift 2
  (cd "$dir" && PICO_LEAN_CACHE=$(cache_of "$name") "$PL" "$@" 2>>"$W/$name.log")
}
root_of() { run "$@" | grep -oE '^0x[0-9a-f]{64}$'; }
digest_in() { grep -oE '"statement_digest": "0x[0-9a-f]{64}"' | grep -oE '0x[0-9a-f]{64}'; }
digest_of() { run "$@" | digest_in; }
# values <case> <dir> <challenge> <theorem> [options...]: the root of the Challenge's public
# environment and the statement digest of the theorem, as `<root> <digest>`.
values() {
  local name=$1 dir=$2 challenge=$3 theorem=$4; shift 4
  : > "$W/$name.log"
  echo "$(root_of "$name" "$dir" env-root "$@" "$challenge")" \
    "$(digest_of "$name" "$dir" statement "$@" "$challenge" --theorem "$theorem")"
}
# The refusal the log of a case holds.
refusal_in() {
  if grep -qF 'carries compiled files in its repository' "$1"; then echo refuse:compiled-in-repository
  elif grep -qF 'has local changes: ' "$1"; then echo refuse:local-changes
  elif grep -qF 'is imported, and Lake names no compiled file for it' "$1"; then echo refuse:undeclared-module
  elif grep -qF "of the toolchain's own library" "$1"; then echo refuse:toolchain-name
  elif grep -qF -- '--from-source: `lake clean' "$1"; then echo refuse:no-such-package
  elif grep -qF 'name different sources for the dependency `library`' "$1"; then echo refuse:manifest-out-of-date
  elif grep -qF 'pins the dependency `library` to the commit' "$1"; then echo refuse:another-commit
  elif grep -qF 'is not the one `lake-manifest.json` pins' "$1"; then echo refuse:package-override
  elif grep -qF 'is of no package that `lake-manifest.json` pins' "$1"; then echo refuse:unpinned-library
  elif grep -qF 'a name without a `/`' "$1"; then echo refuse:slash-in-a-name
  elif grep -qF 'are not those of the packages `lake-manifest.json` pins' "$1"; then echo refuse:library-count
  elif grep -qF 'Lake was about to unpack a prebuilt archive' "$1"; then echo refuse:prebuilt-archive
  elif grep -qF 'does not let Lake fetch prebuilt builds' "$1"; then echo refuse:not-built-here
  elif grep -qF 'has a `:` in it' "$1"; then echo refuse:colon
  elif grep -qE '`lake build [^`]*` failed' "$1"; then echo refuse:build
  else echo ERROR; fi
}
# whose <case> <observed values> <honest values> <planted values>
whose() {
  if [[ -z ${2// /} ]]; then refusal_in "$W/$1.log"
  elif [[ $2 == "$3" ]]; then echo honest
  elif [[ $2 == "$4" ]]; then echo planted
  else echo other; fi
}
# observed <case> <dir> [options...]: `project`'s Challenge and its theorem `one`, held
# against the two references.
observed() {
  local name=$1 dir=$2; shift 2
  whose "$name" "$(values "$name" "$dir" Challenge.lean one "$@")" "$HONEST" "$PLANTED"
}
# observed_root <case> <dir> <challenge> [options...]: the root alone.
observed_root() {
  local name=$1 dir=$2 challenge=$3; shift 3
  : > "$W/$name.log"
  whose "$name" "$(root_of "$name" "$dir" env-root "$@" "$challenge")" "${HONEST% *}" "${PLANTED% *}"
}

# project <dir> <roots> <require>...: the fixture `project` in <dir>, with a lakefile that has
# its modules <roots> and requires the packages given, in this order. A require is
# `<name>=path:<directory>`, `<name>=copy:<directory>` (a path dependency that Lake copies
# into its directory of packages) or `<name>=git:<url>@<commit>`.
project() {
  local dir=$1 roots=$2 spec name how at; shift 2
  mkdir -p "$dir"
  cp -r "$F/project/." "$dir/"
  {
    printf 'name = "project"\n\n[[lean_lib]]\nname = "Project"\nroots = [%s]\n' "$roots"
    for spec in "$@"; do
      name=${spec%%=*}; how=${spec#*=}
      case $how in
        path:*) printf '\n[[require]]\nname = "%s"\npath = "%s"\n' "$name" "${how#path:}" ;;
        copy:*) printf '\n[[require]]\nname = "%s"\npath = "%s"\ncopy = true\n' "$name" "${how#copy:}" ;;
        git:*)
          at=${how#git:}
          printf '\n[[require]]\nname = "%s"\ngit = "%s"\nrev = "%s"\n' "$name" "${at%@*}" "${at##*@}" ;;
      esac
    done
  } > "$dir/lakefile.toml"
}
ROOTS='"Challenge", "MyProof", "Bare"'
# package <fixture> <dir>: a copy of a fixture package, without anything built.
package() { mkdir -p "$(dirname "$2")"; cp -r "$F/$1" "$2"; }
commit() { git -C "$1" add -A && git -C "$1" -c user.name=test -c user.email=test@localhost commit -q -m "$2"; }
# repository <name> <directory of sources>: a bare repository under the scratch directory with
# one commit of the sources, which ignore Lake's directory; its work tree is `git/<name>`.
repository() {
  local work=$W/git/$1
  rm -rf "$work" "$work.git"
  mkdir -p "$W/git"
  cp -r "$2" "$work"
  rm -rf "$work/.lake"
  printf '/.lake\n' > "$work/.gitignore"
  git -C "$work" init -q -b main && commit "$work" sources &&
    git init -q --bare "$work.git" && git -C "$work" push -q "$work.git" main
}
# What a lakefile requires a repository as: its URL and the commit its work tree is at.
at_head() { echo "git:file://$W/git/$1.git@$(git -C "$W/git/$1" rev-parse HEAD)"; }
# plant <package directory>: put the compiled `Lib.Defs` of the other value into the build
# directory of a package, as a file alone.
plant() { mkdir -p "$1/$LIB/Lib" && cp "$OTHER/$LIB/Lib/Defs.olean" "$1/$LIB/Lib/Defs.olean"; }
# forge <package directory>: in a package that Lake has compiled, put the compiled `Lib.Defs`
# of the other value in the place of the package's own, and change the hash and the record
# that Lake keeps of the file to match. Lake then takes the file for what the source compiles
# to.
forge() {
  local lib=$1/$LIB/Lib was now
  was=$(cat "$lib/Defs.olean.hash") && now=$(cat "$OTHER/$LIB/Lib/Defs.olean.hash") &&
    [[ -n $was && -n $now && $was != "$now" ]] && grep -qF "$was" "$lib/Defs.trace" &&
    cp -f "$OTHER/$LIB/Lib/Defs.olean" "$lib/Defs.olean" &&
    printf '%s' "$now" > "$lib/Defs.olean.hash" &&
    sed "s/$was/$now/g" "$lib/Defs.trace" > "$lib/Defs.trace.new" &&
    mv "$lib/Defs.trace.new" "$lib/Defs.trace"
}

# What the cases plant: `library` with the other value, compiled by Lake, and a compiled
# module `Ghost` that states the same.
OTHER=$W/src/other
rm -rf "$W/src"
package library "$OTHER"
printf 'def secret : Nat := 2\n' > "$OTHER/Lib/Defs.lean"
mkdir -p "$W/src/ghost"
cp "$F/library/lean-toolchain" "$W/src/ghost/"
printf 'name = "ghost"\n\n[[lean_lib]]\nname = "Ghost"\n' > "$W/src/ghost/lakefile.toml"
printf 'def secret : Nat := 2\n' > "$W/src/ghost/Ghost.lean"
(cd "$OTHER" && lake build Lib.Defs) > "$W/setup.log" 2>&1 &&
  (cd "$W/src/ghost" && lake build Ghost) >> "$W/setup.log" 2>&1 ||
  stop "the files to plant could not be compiled: see $W/setup.log"

# What the cases are compared with: the project with `library` as its sources have it, and
# with the other value.
project "$W/ref-honest/project" "$ROOTS" library=path:../library
package library "$W/ref-honest/library"
project "$W/ref-planted/project" "$ROOTS" library=path:../library
cp -r "$OTHER" "$W/ref-planted/library"
rm -rf "$W/ref-planted/library/.lake"
HONEST=$(values ref-honest "$W/ref-honest/project" Challenge.lean one)
PLANTED=$(values ref-planted "$W/ref-planted/project" Challenge.lean one)
if [[ -z ${HONEST// /} || -z ${PLANTED// /} || $HONEST != *' '0x* || $PLANTED != *' '0x* ||
      ${HONEST% *} == "${PLANTED% *}" || ${HONEST#* } == "${PLANTED#* }" ]]; then
  stop "no reference values: see $W/ref-honest.log and $W/ref-planted.log"
fi

# A compiled `Lib.Defs` of the other value in the build directory of `shadowing`, which has
# no such module: with `shadowing` required before `library`, and after it.
for order in first last; do
  want "planted-required-$order" || continue
  d=$W/planted-$order
  if [[ $order == first ]]; then
    project "$d/project" "$ROOTS" shadowing=path:../shadowing library=path:../library
  else
    project "$d/project" "$ROOTS" library=path:../library shadowing=path:../shadowing
  fi
  package library "$d/library"; package shadowing "$d/shadowing"
  plant "$d/shadowing"
  row "planted-required-$order" honest "$(observed "planted-required-$order" "$d/project")"
done

# The same project in a dry run of `prove`: the proof of `one`, which holds for the sources,
# is accepted for the statement of the sources.
if want planted-dry-run; then
  d=$W/planted-dry-run
  project "$d/project" "$ROOTS" library=path:../library shadowing=path:../shadowing
  package library "$d/library"; package shadowing "$d/shadowing"
  plant "$d/shadowing"
  : > "$W/planted-dry-run.log"
  run planted-dry-run "$d/project" prove MyProof.lean --theorem one --challenge Challenge.lean \
    --out "$d/out" --execute-only >>"$W/planted-dry-run.log"
  got=ERROR
  if grep -q "matches the challenge's: true" "$W/planted-dry-run.log"; then
    got=other
    [[ $("$PL" decode "$d/out/public/committed.bin" 2>/dev/null | digest_in) == "${HONEST#* }" ]] &&
      got=honest
  fi
  row planted-dry-run honest "$got"
fi

# The same file delivered by a git dependency: its repository tracks it.
if want planted-by-git; then
  d=$W/planted-by-git
  repository library "$F/library"
  repository shadowing "$F/shadowing"
  plant "$W/git/shadowing"
  git -C "$W/git/shadowing" add -f "$LIB/Lib/Defs.olean" && commit "$W/git/shadowing" "a compiled file" &&
    git -C "$W/git/shadowing" push -q "$W/git/shadowing.git" main
  project "$d" "$ROOTS" "library=$(at_head library)" "shadowing=$(at_head shadowing)"
  row planted-by-git refuse:compiled-in-repository "$(observed planted-by-git "$d")"
fi

# A module that has moved into a dependency, and whose compiled file stays where it was built
# before: in the project itself, as a module the Challenge imports and as a `--public-module`,
# and in another dependency, required before `library` and after it.
if want leftover-of-an-import; then
  d=$W/leftover-import
  project "$d/project" "$ROOTS, \"Lib.Defs\""
  mkdir -p "$d/project/Lib"; cp "$OTHER/Lib/Defs.lean" "$d/project/Lib/"
  # Where the case starts from: the module is the project's own, with the other value.
  row leftover-of-an-import-before planted "$(observed leftover-of-an-import-before "$d/project")"
  rm -r "$d/project/Lib" "$d/project/lake-manifest.json" 2>/dev/null
  project "$d/project" "$ROOTS" library=path:../library
  package library "$d/library"
  row leftover-of-an-import honest "$(observed leftover-of-an-import "$d/project")"
fi
if want leftover-of-a-public-module; then
  d=$W/leftover-public
  project "$d/project" "$ROOTS, \"Lib.Defs\""
  mkdir -p "$d/project/Lib"; cp "$OTHER/Lib/Defs.lean" "$d/project/Lib/"
  row leftover-of-a-public-module-before planted \
    "$(observed_root leftover-of-a-public-module-before "$d/project" Bare.lean --public-module Lib.Defs)"
  rm -r "$d/project/Lib" "$d/project/lake-manifest.json" 2>/dev/null
  project "$d/project" "$ROOTS" library=path:../library
  package library "$d/library"
  # In a cache of its own: the shared one has this environment from other cases, and the
  # case is that an export with the leftover in place does not read it.
  row leftover-of-a-public-module honest \
    "$(CACHE_AT=$d/cache observed_root leftover-of-a-public-module "$d/project" Bare.lean --public-module Lib.Defs)"
fi
for order in first last; do
  want "moved-from-a-dependency-$order" || continue
  d=$W/moved-$order
  # `former` has the module, with the other value, and Lake compiles it there.
  mkdir -p "$d/former/Lib"
  cp "$F/library/lean-toolchain" "$d/former/"; cp "$OTHER/Lib/Defs.lean" "$d/former/Lib/"
  printf 'def former : Nat := 0\n' > "$d/former/Former.lean"
  printf 'name = "former"\n\n[[lean_lib]]\nname = "Former"\n\n[[lean_lib]]\nname = "Lib"\nroots = ["Lib.Defs"]\n' \
    > "$d/former/lakefile.toml"
  project "$d/project" "$ROOTS" former=path:../former
  [[ $(observed "moved-from-a-dependency-$order-before" "$d/project") == planted ]] ||
    { row "moved-from-a-dependency-$order" honest ERROR; continue; }
  # The module moves to `library`; what `former` compiled of it stays.
  rm -r "$d/former/Lib" "$d/project/lake-manifest.json"
  printf 'name = "former"\n\n[[lean_lib]]\nname = "Former"\n' > "$d/former/lakefile.toml"
  if [[ $order == first ]]; then
    project "$d/project" "$ROOTS" former=path:../former library=path:../library
  else
    project "$d/project" "$ROOTS" library=path:../library former=path:../former
  fi
  package library "$d/library"
  row "moved-from-a-dependency-$order" honest "$(observed "moved-from-a-dependency-$order" "$d/project")"
done

# A module that no package declares: `Stray.lean` imports `Ghost`, and the only trace of
# `Ghost` is a compiled file in the build directory of `shadowing`.
if want stray-module; then
  d=$W/stray-module
  project "$d/project" "$ROOTS, \"Stray\"" shadowing=path:../shadowing
  package shadowing "$d/shadowing"
  mkdir -p "$d/shadowing/$LIB" && cp "$W/src/ghost/$LIB/Ghost.olean" "$d/shadowing/$LIB/"
  : > "$W/stray-module.log"
  got=$(root_of stray-module "$d/project" env-root Stray.lean)
  row stray-module refuse:undeclared-module "$(whose stray-module "$got" "${HONEST% *}" "${PLANTED% *}")"
fi

# Names of the toolchain's own library in a library directory of the workspace: a directory
# `Std` in a dependency's, and a file `Init.olean` in the project's own.
if want toolchain-name-in-a-dependency; then
  d=$W/toolchain-name-dependency
  project "$d/project" "$ROOTS" library=path:../library shadowing=path:../shadowing
  package library "$d/library"; package shadowing "$d/shadowing"
  mkdir -p "$d/shadowing/$LIB/Std"
  row toolchain-name-in-a-dependency refuse:toolchain-name \
    "$(observed toolchain-name-in-a-dependency "$d/project")"
fi
if want toolchain-name-in-the-project; then
  d=$W/toolchain-name-project
  project "$d/project" "$ROOTS" library=path:../library
  package library "$d/library"
  mkdir -p "$d/project/$LIB" && : > "$d/project/$LIB/Init.olean"
  row toolchain-name-in-the-project refuse:toolchain-name \
    "$(observed toolchain-name-in-the-project "$d/project")"
fi

# A module of the toolchain's own library, really altered: the whole of `Init` in the library
# directory of `shadowing`, with `Init.Data.Range.Basic` compiled from a source in which a
# range starts at 1 where none is given. Lake compiles `Ranged`, whose `bound` is
# `[:3].start`, against it. The run is refused; with the entry removed and nothing
# else, Lake finds `Ranged` built and the altered value stays (`other`): Lake's record of a
# module does not cover the toolchain's modules. Removing what was compiled as well, as the
# refusal says, gives the sources' value.
if want toolchain-module; then
  d=$W/toolchain-module
  roots="$ROOTS, \"Ranged\", \"RangedChallenge\""
  project "$d-reference/project" "$roots" library=path:../library shadowing=path:../shadowing
  package library "$d-reference/library"; package shadowing "$d-reference/shadowing"
  reference=$(values toolchain-module-reference "$d-reference/project" RangedChallenge.lean bounded)
  project "$d/project" "$roots" library=path:../library shadowing=path:../shadowing
  package library "$d/library"; package shadowing "$d/shadowing"
  tc_lib=$(cd "$d/project" && lean --print-libdir)
  tc_src=$(cd "$d/project" && lean --print-prefix)/src/lean
  altered=$W/src/altered
  rm -rf "$altered"; mkdir -p "$altered/src/Init/Data/Range" "$altered/lib/Init/Data/Range"
  cp "$F/project/lean-toolchain" "$altered/src/"
  sed 's/^  start : Nat := 0$/  start : Nat := 1/' \
    "$tc_src/Init/Data/Range/Basic.lean" > "$altered/src/Init/Data/Range/Basic.lean"
  if [[ -z ${reference// /} ]] || cmp -s "$tc_src/Init/Data/Range/Basic.lean" "$altered/src/Init/Data/Range/Basic.lean" ||
     ! (cd "$altered/src" && lean Init/Data/Range/Basic.lean -o "$altered/lib/Init/Data/Range/Basic.olean") >> "$W/setup.log" 2>&1; then
    row toolchain-module-altered refuse:toolchain-name ERROR
  else
    planted=$d/shadowing/$LIB
    mkdir -p "$planted" && cp -R "$tc_lib/Init" "$planted/Init" && cp "$tc_lib"/Init.olean* "$planted/" &&
      cp -f "$altered"/lib/Init/Data/Range/Basic.* "$planted/Init/Data/Range/"
    got() { whose "$1" "$(values "$1" "$d/project" RangedChallenge.lean bounded)" "$reference" ""; }
    row toolchain-module-altered refuse:toolchain-name "$(got toolchain-module-altered)"
    rm -rf "$planted/Init" "$planted"/Init.olean*
    row toolchain-module-removed other "$(got toolchain-module-removed)"
    (cd "$d/project" && lake clean) >> "$W/setup.log" 2>&1
    row toolchain-module-cleaned honest "$(got toolchain-module-cleaned)"

    # The same with Lake's artifact cache on. What Lake compiled while the entry was there
    # is in the cache as well, under a record that does not cover the toolchain's modules:
    # after `lake clean` alone Lake takes it from there again. `lake cache clean` removes it.
    c=$d-cache
    project "$c/project" "$roots" library=path:../library shadowing=path:../shadowing
    package library "$c/library"; package shadowing "$c/shadowing"
    planted=$c/shadowing/$LIB
    mkdir -p "$planted" && cp -R "$tc_lib/Init" "$planted/Init" && cp "$tc_lib"/Init.olean* "$planted/" &&
      cp -f "$altered"/lib/Init/Data/Range/Basic.* "$planted/Init/Data/Range/"
    cached() { LAKE_ARTIFACT_CACHE=true LAKE_CACHE_DIR=$c/lake-cache "$@"; }
    got() { whose "$1" "$(cached values "$1" "$c/project" RangedChallenge.lean bounded)" "$reference" ""; }
    first=$(got toolchain-module-cached-altered)
    rm -rf "$planted/Init" "$planted"/Init.olean*
    (cd "$c/project" && cached lake clean) >> "$W/setup.log" 2>&1
    row toolchain-module-cached-cleaned "refuse:toolchain-name,other" "$first,$(got toolchain-module-cached-cleaned)"
    (cd "$c/project" && cached lake cache clean && cached lake clean) >> "$W/setup.log" 2>&1
    row toolchain-module-cache-cleaned honest "$(got toolchain-module-cache-cleaned)"
  fi
fi

# `library` as a git dependency: as Lake fetches and builds it; with a source edited in the
# checkout, with the stored environment and with `--refresh-env`; with a file its repository
# does not have.
if want git-dependency; then
  d=$W/git-dependency
  repository library "$F/library"
  project "$d" "$ROOTS" "library=$(at_head library)"
  checkout=$d/.lake/packages/library
  row git-dependency honest "$(observed git-dependency "$d")"
  cp "$OTHER/Lib/Defs.lean" "$checkout/Lib/Defs.lean"
  row git-dependency-edited refuse:local-changes "$(observed git-dependency-edited "$d")"
  row git-dependency-edited-refresh refuse:local-changes \
    "$(observed git-dependency-edited-refresh "$d" --refresh-env)"
  git -C "$checkout" checkout -q -- Lib/Defs.lean
  printf 'def more : Nat := 3\n' > "$checkout/Lib/More.lean"
  row git-dependency-untracked-file refuse:local-changes \
    "$(observed git-dependency-untracked-file "$d")"
  rm "$checkout/Lib/More.lean"
  row git-dependency-restored honest "$(observed git-dependency-restored "$d")"

  # Forged output of the dependency's own module, in its build directory, which its
  # repository ignores: nothing in the workspace tells it from what the source compiles to,
  # and Lake takes it. The environment is then the one of the files as they are, not the one
  # stored before. `--from-source` has the package compiled, and gives the sources' value.
  if forge "$checkout"; then
    row forged-in-place planted "$(observed forged-in-place "$d")"
    row forged-from-source honest "$(observed forged-from-source "$d" --from-source library)"
  else
    row forged-in-place planted ERROR
  fi
fi

# A git dependency whose name is no identifier: the manifest has the name quoted
# (`«my-lib»`), and the directory of its checkout has it as it is.
if want hyphenated-name; then
  d=$W/hyphenated-name
  rm -rf "$W/src/my-lib"; package library "$W/src/my-lib"
  printf 'name = "my-lib"\n\n[[lean_lib]]\nname = "Lib"\nroots = ["Lib.Defs"]\n' > "$W/src/my-lib/lakefile.toml"
  repository my-lib "$W/src/my-lib"
  project "$d" "$ROOTS" "my-lib=$(at_head my-lib)"
  got=$(observed hyphenated-name "$d")
  grep -q '"«my-lib»"' "$d/lake-manifest.json" 2>/dev/null || got=$got,not-quoted
  row hyphenated-name honest "$got"
fi

# An entry of the manifest for a package that no lakefile requires any more: Lake does not
# load it. Its checkout is still there, with a file edited in it, and then is gone: either
# way nothing of it is compiled, and it is not asked about.
if want manifest-entry-not-loaded; then
  d=$W/not-loaded
  repository library "$F/library"
  repository shadowing "$F/shadowing"
  project "$d" "$ROOTS" "library=$(at_head library)" "shadowing=$(at_head shadowing)"
  (cd "$d" && lake build Challenge) >> "$W/setup.log" 2>&1
  project "$d" "$ROOTS" "library=$(at_head library)"
  printf 'def edited : Nat := 0\n' >> "$d/.lake/packages/shadowing/Shadowing.lean"
  got=$(observed checkout-not-loaded "$d")
  rm -rf "$d/.lake/packages/shadowing"
  got=$got,$(observed manifest-entry-not-loaded "$d")
  grep -q '"shadowing"' "$d/lake-manifest.json" 2>/dev/null && [[ ! -e $d/.lake/packages/shadowing ]] ||
    got=$got,not-the-case
  row manifest-entry-not-loaded honest,honest "$got"
fi

# A package that is required by one that Lake loads after it. The project requires `first`
# and then `second`; `second` requires `third`, which requires `first`; `first` requires
# `library`, whose module the Challenge imports. Lake loads all four, and what it answers for
# the packages the project depends on, directly or not, leaves `library` out. Each package of
# the manifest is asked for by its name: the workspace is the honest one. With `library`
# building outside its checkout and a source of it edited, it is held to its repository.
# requiring <name> <require>...: a package without modules that requires the packages given,
# as a repository.
requiring() {
  local name=$1 spec at; shift
  rm -rf "$W/src/$name"; mkdir -p "$W/src/$name"
  {
    printf 'name = "%s"\n' "$name"
    for spec in "$@"; do
      at=${spec#*=git:}
      printf '\n[[require]]\nname = "%s"\ngit = "%s"\nrev = "%s"\n' "${spec%%=*}" "${at%@*}" "${at##*@}"
    done
  } > "$W/src/$name/lakefile.toml"
  repository "$name" "$W/src/$name"
}
if want required-by-a-later-package; then
  for outside in "" yes; do
    d=$W/required-later${outside:+-outside}
    rm -rf "$W/src/later"; package library "$W/src/later"
    [[ -n $outside ]] &&
      printf 'name = "library"\nbuildDir = "../../outside"\n\n[[lean_lib]]\nname = "Lib"\nroots = ["Lib.Defs"]\n' \
        > "$W/src/later/lakefile.toml"
    repository library "$W/src/later"
    requiring first "library=$(at_head library)"
    requiring third "first=$(at_head first)"
    requiring second "third=$(at_head third)"
    project "$d" "$ROOTS" "first=$(at_head first)" "second=$(at_head second)"
    if [[ -z $outside ]]; then
      got=$(observed required-by-a-later-package "$d")
      # The case is the one meant: Lake loads `library` and does not name it.
      (cd "$d" && lake query --json @:transDeps 2>/dev/null | grep -q library) && got=$got,named-by-lake
      row required-by-a-later-package honest "$got"
    else
      got=$(observed required-by-a-later-package-outside-before "$d")
      cp "$OTHER/Lib/Defs.lean" "$d/.lake/packages/library/Lib/Defs.lean"
      row required-by-a-later-package-outside honest,refuse:local-changes \
        "$got,$(observed required-by-a-later-package-outside "$d")"
    fi
  done
fi

# Two entries of the manifest that no lakefile requires any more, in a workspace where one
# package builds in a directory that is given in full, inside the project, and alone requires
# another. Lake names one entry that it does not load for each question; the question is
# asked again for the packages whose directories Lake's list of library directories begins
# with, and once more for the package that builds elsewhere, which the project names.
if want entries-not-loaded; then
  d=$W/not-loaded-several
  rm -rf "$W/src/elsewhere"; package library "$W/src/elsewhere"
  requiring inner
  at=$(at_head inner); at=${at#git:}
  printf 'name = "library"\nbuildDir = "%s"\n\n[[lean_lib]]\nname = "Lib"\nroots = ["Lib.Defs"]\n\n[[require]]\nname = "inner"\ngit = "%s"\nrev = "%s"\n' \
    "$d/.lake/elsewhere" "${at%@*}" "${at##*@}" > "$W/src/elsewhere/lakefile.toml"
  repository library "$W/src/elsewhere"
  repository shadowing "$F/shadowing"
  requiring left-over
  project "$d" "$ROOTS" "library=$(at_head library)" "shadowing=$(at_head shadowing)" \
    "left-over=$(at_head left-over)"
  (cd "$d" && lake build Challenge) >> "$W/setup.log" 2>&1
  project "$d" "$ROOTS" "library=$(at_head library)"
  got=$(observed entries-not-loaded "$d")
  grep -q '"shadowing"' "$d/lake-manifest.json" 2>/dev/null &&
    grep -q 'left-over' "$d/lake-manifest.json" && [[ -d $d/.lake/elsewhere/lib/lean/Lib ]] ||
    got=$got,not-the-case
  row entries-not-loaded honest "$got"
fi

# A dependency that requires the project itself back, as a library's examples do: Lake takes
# the project for it and loads nothing more, and names the project among what the dependency
# requires. The project is no package that the manifest has to list, and is not counted as
# one where the manifest does list it.
if want dependency-requires-the-project; then
  d=$W/requires-back
  repository library "$F/library"
  rm -rf "$W/src/back"; mkdir -p "$W/src/back"
  printf 'name = "back"\n\n[[require]]\nname = "project"\npath = "../../.."\n' > "$W/src/back/lakefile.toml"
  repository back "$W/src/back"
  project "$d" "$ROOTS" "library=$(at_head library)" "back=$(at_head back)"
  got=$(observed dependency-requires-the-project "$d")
  # And with an entry of the project's own name in the manifest, as an update writes one
  # where the manifest of the dependency lists the project.
  entry='{"type": "path", "scope": "", "name": "project", "manifestFile": "lake-manifest.json", "inherited": true, "dir": ".", "configFile": "lakefile.toml"},'
  awk -v entry="$entry" '!done && /^ \[\{/ { sub(/^ \[\{/, " [" entry "\n  {"); done = 1 } { print }' \
    "$d/lake-manifest.json" > "$d/lake-manifest.new" && mv "$d/lake-manifest.new" "$d/lake-manifest.json"
  got=$got,$(observed dependency-requires-the-project-listed "$d")
  [[ $(grep -c '"name": "project"' "$d/lake-manifest.json") == 2 ]] || got=$got,not-the-case
  row dependency-requires-the-project honest,honest "$got"
fi

# Names of packages that are one word with a dot in it: `«dotted.name»` requires
# `«dotted.library»`. First beside the library, the two holding no module; then with the
# library itself under such a name, so that the statement is read through it. A name is
# given to Lake as the manifest spells it.
if want dotted-package-names; then
  d=$W/dotted-names
  repository library "$F/library"
  requiring inner
  requiring dotted "«dotted.library»=$(at_head inner)"
  project "$d" "$ROOTS" "library=$(at_head library)" "«dotted.name»=$(at_head dotted)"
  row dotted-package-names honest "$(observed dotted-package-names "$d")"
  d=$W/dotted-library
  requiring dotted "«dotted.library»=$(at_head library)"
  project "$d" "$ROOTS" "«dotted.name»=$(at_head dotted)"
  row library-under-a-dotted-name honest "$(observed library-under-a-dotted-name "$d")"
fi

# A manifest that lists one package under two spellings, `«dotted.name»`, which Lake loads,
# and `dotted.name`, which is no package to Lake: Lake names the package by the name its
# directory has. The entry that is no package is asked for once and no more.
if want name-listed-in-two-spellings; then
  d=$W/two-spellings
  repository library "$F/library"
  requiring inner
  requiring dotted "«dotted.library»=$(at_head inner)"
  project "$d" "$ROOTS" "library=$(at_head library)" "«dotted.name»=$(at_head dotted)"
  (cd "$d" && lake build Challenge) >> "$W/setup.log" 2>&1
  entry='{"type": "path", "scope": "", "name": "dotted.name", "manifestFile": "lake-manifest.json", "inherited": false, "dir": ".lake/packages/dotted.name", "configFile": "lakefile.toml"},'
  awk -v entry="$entry" '!done && /^ \[\{/ { sub(/^ \[\{/, " [" entry "\n  {"); done = 1 } { print }' \
    "$d/lake-manifest.json" > "$d/lake-manifest.new" && mv "$d/lake-manifest.new" "$d/lake-manifest.json"
  got=$(observed name-listed-in-two-spellings "$d")
  grep -q '"name": "dotted.name"' "$d/lake-manifest.json" &&
    grep -q '"name": "«dotted.name»"' "$d/lake-manifest.json" || got=$got,not-the-case
  row name-listed-in-two-spellings honest "$got"
fi

# A package with a `/` in its name: its checkout is a directory in a directory, and Lake
# cannot be asked about it by its name. One that requires nothing is named by the project,
# which requires it. What only such a package requires is not counted: refused, in words
# that name the package.
if want slash-in-a-package-name; then
  d=$W/slash-name
  repository library "$F/library"
  requiring inner
  project "$d" "$ROOTS" "library=$(at_head library)" "with/slash=$(at_head inner)"
  row slash-in-a-package-name honest "$(observed slash-in-a-package-name "$d")"
  d=$W/slash-requires
  requiring outer "inner=$(at_head inner)"
  project "$d" "$ROOTS" "library=$(at_head library)" "with/slash=$(at_head outer)"
  row slash-named-package-requires-another refuse:slash-in-a-name \
    "$(observed slash-named-package-requires-another "$d")"
fi

# Two packages that require each other, as `path` dependencies beside the project: Lake loads
# both, and the workspace is the honest one.
if want packages-that-require-each-other; then
  d=$W/each-other/project
  rm -rf "$W/each-other"; mkdir -p "$W/each-other/alpha" "$W/each-other/beta"
  package library "$W/each-other/library"
  printf 'name = "alpha"\n\n[[require]]\nname = "beta"\npath = "../beta"\n' > "$W/each-other/alpha/lakefile.toml"
  printf 'name = "beta"\n\n[[require]]\nname = "alpha"\npath = "../alpha"\n' > "$W/each-other/beta/lakefile.toml"
  project "$d" "$ROOTS" library=path:../library alpha=path:../alpha
  row packages-that-require-each-other honest "$(observed packages-that-require-each-other "$d")"
fi

# A git dependency whose lakefile puts its build directory outside its checkout, in the
# project's `.lake`: Lake loads the package all the same, and it is held to its repository as
# any other. With a source edited in the checkout it is refused.
if want build-directory-outside; then
  d=$W/build-outside
  rm -rf "$W/src/outside"; package library "$W/src/outside"
  printf 'name = "library"\nbuildDir = "../../outside"\n\n[[lean_lib]]\nname = "Lib"\nroots = ["Lib.Defs"]\n' \
    > "$W/src/outside/lakefile.toml"
  repository library "$W/src/outside"
  project "$d" "$ROOTS" "library=$(at_head library)"
  got=$(observed build-directory-outside-before "$d")
  cp "$OTHER/Lib/Defs.lean" "$d/.lake/packages/library/Lib/Defs.lean"
  row build-directory-outside honest,refuse:local-changes "$got,$(observed build-directory-outside "$d")"
fi

# A `:` in what Lake joins into its list of library directories, where it separates the
# entries: in the path of the project, and in the name of a package, which is the name of its
# checkout. The list cannot be read then, and the run is refused, before and after a source
# of the dependency is edited.
if want colon; then
  repository library "$F/library"
  d=$W/co:lon/project
  project "$d" "$ROOTS" "library=$(at_head library)"
  got=$(observed colon-in-the-project-path-before "$d")
  [[ -d $d/.lake/packages/library ]] || (cd "$d" && lake build Challenge) >> "$W/setup.log" 2>&1
  cp "$OTHER/Lib/Defs.lean" "$d/.lake/packages/library/Lib/Defs.lean"
  row colon-in-the-project-path refuse:colon,refuse:colon "$got,$(observed colon-in-the-project-path "$d")"
  d=$W/colon-name
  project "$d" "$ROOTS" "co:lib=$(at_head library)"
  got=$(observed colon-in-a-package-name-before "$d")
  [[ -d "$d/.lake/packages/co:lib" ]] || (cd "$d" && lake build Challenge) >> "$W/setup.log" 2>&1
  cp "$OTHER/Lib/Defs.lean" "$d/.lake/packages/co:lib/Lib/Defs.lean" 2>/dev/null || got=$got,no-checkout
  row colon-in-a-package-name refuse:colon,refuse:colon "$got,$(observed colon-in-a-package-name "$d")"
fi

# The lakefile names another source of `library` than the manifest pins. Lake warns of it and
# builds what the manifest pins. First another repository, with the other value, in the manifest
# alone: for every command that computes the statement, and with `--from-source`.
if want manifest-out-of-date; then
  d=$W/manifest-out-of-date
  repository library "$F/library"
  repository fork "$OTHER"
  project "$d" "$ROOTS" "library=$(at_head fork)"
  row manifest-out-of-date-before planted "$(observed manifest-out-of-date-before "$d")"
  project "$d" "$ROOTS" "library=$(at_head library)"
  row manifest-out-of-date-url refuse:manifest-out-of-date "$(observed manifest-out-of-date-url "$d")"
  row manifest-out-of-date-from-source refuse:manifest-out-of-date \
    "$(observed manifest-out-of-date-from-source "$d" --from-source library)"
  # each_command <case> <dir>: exit status and refusal of the four commands, in this order.
  each_command() {
    local case=$1 dir=$2 command name said=
    for command in env-root statement prove verify; do
      name=$case-$command
      : > "$W/$name.log"
      case $command in
        env-root) args=(env-root Challenge.lean) ;;
        statement) args=(statement Challenge.lean --theorem one) ;;
        prove) args=(prove MyProof.lean --theorem one --challenge Challenge.lean --out "$dir/out" --execute-only) ;;
        verify) args=(verify "$HERE/../examples/quick/proof/public" --theorem one --challenge Challenge.lean
          --vkey "$("$PL" vkey 2>/dev/null)") ;;
      esac
      run "$name" "$dir" "${args[@]}" >/dev/null
      said=$said${said:+,}$?:$(refusal_in "$W/$name.log")
    done
    echo "$said"
  }
  r=1:refuse:manifest-out-of-date
  row manifest-out-of-date-commands "$r,$r,$r,$r" "$(each_command manifest-out-of-date "$d")"
  # The manifest alone is changed, in a project whose environment and whose build are there from
  # a run before: that run stored the environment of the sources, and is served from it once more.
  d=$W/manifest-out-of-date-stored
  project "$d" "$ROOTS" "library=$(at_head library)"
  export CACHE_AT=$d/cache
  stored() { grep -c 'exporting the public environment' "$W/$1.log"; }
  got=$(observed manifest-out-of-date-stored-first "$d"),$(stored manifest-out-of-date-stored-first)
  got=$got,$(observed manifest-out-of-date-stored-again "$d"),$(stored manifest-out-of-date-stored-again)
  cp "$W/manifest-out-of-date/lake-manifest.json" "$d/lake-manifest.json"
  row manifest-out-of-date-stored "honest,1,honest,0,$r,$r,$r,$r" \
    "$got,$(each_command manifest-out-of-date-stored "$d")"
  unset CACHE_AT
  # Then a newer revision in the lakefile alone; and `lake update`, as the refusal says.
  d=$W/manifest-out-of-date-rev
  project "$d" "$ROOTS" "library=$(at_head library)"
  got=$(observed manifest-out-of-date-rev-before "$d")
  cp "$OTHER/Lib/Defs.lean" "$W/git/library/Lib/Defs.lean" && commit "$W/git/library" "another value" &&
    git -C "$W/git/library" push -q "$W/git/library.git" main
  project "$d" "$ROOTS" "library=$(at_head library)"
  row manifest-out-of-date-rev honest,refuse:manifest-out-of-date "$got,$(observed manifest-out-of-date-rev "$d")"
  (cd "$d" && lake update library) >> "$W/setup.log" 2>&1
  row manifest-out-of-date-updated planted "$(observed manifest-out-of-date-updated "$d")"
  # The commit that Lake builds is changed in the manifest, and nothing else: not the revision
  # it repeats from the lakefile, which is all that Lake compares.
  d=$W/manifest-another-commit
  old=$(git -C "$W/git/library" rev-parse HEAD~1); new=$(git -C "$W/git/library" rev-parse HEAD)
  at=$(at_head library)
  project "$d" "$ROOTS" "library=${at%@*}@$old"
  got=$(observed manifest-another-commit-before "$d")
  sed -i.bak "s/\"rev\": \"$old\"/\"rev\": \"$new\"/" "$d/lake-manifest.json"
  got=$got,$(grep -c "$old" "$d/lake-manifest.json"),$(grep -c "$new" "$d/lake-manifest.json")
  row manifest-another-commit honest,1,1,refuse:another-commit "$got,$(observed manifest-another-commit "$d")"
  # A lakefile written in Lean says the same to Lake.
  d=$W/manifest-out-of-date-lean
  at=$(at_head library); at=${at#git:}
  mkdir -p "$d"; cp -r "$F/project/." "$d/"
  lakefile() { # revision
    printf 'import Lake\nopen Lake DSL\n\npackage project\n\nrequire library from git "%s" @ "%s"\n\nlean_lib Project where\n  roots := #[`Challenge, `MyProof, `Bare]\n' \
      "${at%@*}" "$1" > "$d/lakefile.lean"
  }
  rm -f "$d/lakefile.toml"; lakefile "$(git -C "$W/git/library" rev-parse HEAD~1)"
  got=$(observed manifest-out-of-date-lean-before "$d")
  lakefile "${at##*@}"
  row manifest-out-of-date-lean honest,refuse:manifest-out-of-date "$got,$(observed manifest-out-of-date-lean "$d")"
fi

# Lake's own file of overrides, which replaces an entry of the manifest: `library` is taken
# from a directory with the other value, and the checkout the manifest pins is not used.
if want package-override; then
  d=$W/package-override
  repository library "$F/library"
  project "$d" "$ROOTS" "library=$(at_head library)"
  got=$(observed package-override-before "$d")
  rm -rf "$W/src/elsewhere"; cp -r "$OTHER" "$W/src/elsewhere"; rm -rf "$W/src/elsewhere/.lake"
  printf '{"schemaVersion": "1.3.0", "packages": [{"type": "path", "scope": "", "name": "library", "manifestFile": "lake-manifest.json", "inherited": false, "dir": "%s", "copy": false, "configFile": "lakefile.toml"}]}\n' \
    "$W/src/elsewhere" > "$d/.lake/package-overrides.json"
  row package-override honest,refuse:package-override "$got,$(observed package-override "$d")"
fi

# Lake's artifact cache on, in a directory of the case: Lake keeps what it compiles there,
# and names the files where the export is shown them.
if want artifact-cache; then
  d=$W/artifact-cache
  repository library "$F/library"
  project "$d" "$ROOTS" "library=$(at_head library)"
  row artifact-cache-on honest \
    "$(LAKE_ARTIFACT_CACHE=true LAKE_CACHE_DIR=$d/lake-cache observed artifact-cache-on "$d")"
fi

# The project's `.lake` on another disk, with a link in its place: the library directories
# are in the project by the paths Lake prints, and elsewhere by where the paths lead.
if want lake-directory-a-link; then
  d=$W/lake-a-link
  repository library "$F/library"
  project "$d" "$ROOTS" "library=$(at_head library)"
  got=$(observed lake-directory-a-link-first "$d")
  rm -rf "$W/src/another-disk"; mkdir -p "$W/src"
  mv "$d/.lake" "$W/src/another-disk" && ln -s "$W/src/another-disk" "$d/.lake"
  row lake-directory-a-link honest,honest "$got,$(observed lake-directory-a-link "$d")"
fi

# A `path` dependency that Lake copies into its directory of packages (`copy = true`), and
# builds there: the copy is the user's own, as the directory it was copied from is.
if want path-dependency-copied; then
  d=$W/path-copied
  project "$d/project" "$ROOTS" library=copy:../library
  package library "$d/library"
  got=$(observed path-dependency-copied "$d/project")
  [[ -f $d/project/.lake/packages/library/$LIB/Lib/Defs.olean ]] || got=$got,not-built-in-the-copy
  row path-dependency-copied honest "$got"
fi

# The cache of the public environments does not change with the Challenge's own file: after
# an edit of the Challenge (a theorem more), and for a second Challenge that imports the same
# modules, the environment that the first run exported is served, and nothing is exported.
if want challenge-edited; then
  d=$W/challenge-edited
  project "$d/project" "$ROOTS, \"Second\"" library=path:../library
  package library "$d/library"
  exported() { grep -c 'exporting the public environment' "$W/$1.log"; }
  got=$(CACHE_AT=$d/cache observed challenge-edited "$d/project"),$(exported challenge-edited)
  # The edit changes what the Challenge compiles to: a theorem more.
  printf '\ntheorem more : secret = secret := rfl\n' >> "$d/project/Challenge.lean"
  got=$got,$(CACHE_AT=$d/cache observed challenge-edited-again "$d/project"),$(exported challenge-edited-again)
  row challenge-edited honest,1,honest,0 "$got"
  : > "$W/second-challenge.log"
  got=$(CACHE_AT=$d/cache root_of second-challenge "$d/project" env-root Second.lean)
  row second-challenge-same-imports honest,0 \
    "$(whose second-challenge "$got" "${HONEST% *}" "${PLANTED% *}"),$(exported second-challenge)"
fi

# The same forged output delivered by the dependency's repository, which tracks its build
# directory, with and without `--from-source`.
if want forged-by-git; then
  d=$W/forged-by-git
  repository library "$F/library"
  (cd "$W/git/library" && lake build Lib.Defs) >> "$W/setup.log" 2>&1 && forge "$W/git/library" &&
    git -C "$W/git/library" add -f .lake && commit "$W/git/library" "its build directory" &&
    git -C "$W/git/library" push -q "$W/git/library.git" main
  project "$d" "$ROOTS" "library=$(at_head library)"
  row forged-by-git refuse:compiled-in-repository "$(observed forged-by-git "$d")"
  row forged-by-git-from-source refuse:compiled-in-repository \
    "$(observed forged-by-git-from-source "$d" --from-source library)"
fi

# The forged output as an archive of the module's compiled files, which Lake unpacks in
# place of compiling where it finds one beside a record of the build that matches the
# source. The dependency builds into `out`, not `.lake`; its repository tracks the archive
# of the other value and the record of the sources' build, and ignores what Lake unpacks.
if want module-archive-by-git; then
  d=$W/module-archive
  for value in sources other; do
    rm -rf "$W/src/archive-$value"; package library "$W/src/archive-$value"
    [[ $value == other ]] && cp "$OTHER/Lib/Defs.lean" "$W/src/archive-$value/Lib/Defs.lean"
    printf 'name = "library"\nbuildDir = "out"\n\n[[lean_lib]]\nname = "Lib"\nroots = ["Lib.Defs"]\n' \
      > "$W/src/archive-$value/lakefile.toml"
    (cd "$W/src/archive-$value" && lake build Lib.Defs:ltar) >> "$W/setup.log" 2>&1
  done
  if [[ -f $W/src/archive-other/out/ir/Lib/Defs.ltar && -f $W/src/archive-sources/out/lib/lean/Lib/Defs.trace ]]; then
    rm -rf "$W/src/archive"; package library "$W/src/archive"
    cp "$W/src/archive-sources/lakefile.toml" "$W/src/archive/"
    repository library "$W/src/archive"
    mkdir -p "$W/git/library/out/ir/Lib" "$W/git/library/out/lib/lean/Lib"
    cp "$W/src/archive-other/out/ir/Lib/Defs.ltar" "$W/git/library/out/ir/Lib/"
    cp "$W/src/archive-sources/out/lib/lean/Lib/Defs.trace" "$W/git/library/out/lib/lean/Lib/"
    printf '/.lake\n/out/**\n!/out/ir/Lib/Defs.ltar\n!/out/lib/lean/Lib/Defs.trace\n' > "$W/git/library/.gitignore"
    git -C "$W/git/library" add -f .gitignore out/ir/Lib/Defs.ltar out/lib/lean/Lib/Defs.trace &&
      commit "$W/git/library" "an archive of the module" &&
      git -C "$W/git/library" push -q "$W/git/library.git" main
    project "$d" "$ROOTS" "library=$(at_head library)"
    row module-archive-by-git refuse:compiled-in-repository "$(observed module-archive-by-git "$d")"
    row module-archive-by-git-again refuse:compiled-in-repository \
      "$(observed module-archive-by-git-again "$d")"
  else
    row module-archive-by-git refuse:compiled-in-repository ERROR
  fi
fi

# The same over two repositories. `library` keeps its library directory in the checkout of
# another package, `carrier`, and tracks the archive of the other value; `carrier` tracks the
# record of the sources' build, which is no compiled file, and ignores what Lake unpacks. Each
# package Lake loads is held to its repository, wherever it builds: `library` is refused.
if want module-archive-by-two-repositories; then
  d=$W/module-archive-two
  lakefile='name = "library"\nbuildDir = "out"\nleanLibDir = "../../carrier/store"\n\n[[lean_lib]]\nname = "Lib"\nroots = ["Lib.Defs"]\n'
  for value in sources other; do
    rm -rf "$W/src/two-$value"; package library "$W/src/two-$value/library"
    [[ $value == other ]] && cp "$OTHER/Lib/Defs.lean" "$W/src/two-$value/library/Lib/Defs.lean"
    printf "$lakefile" > "$W/src/two-$value/library/lakefile.toml"
    (cd "$W/src/two-$value/library" && lake build Lib.Defs:ltar) >> "$W/setup.log" 2>&1
  done
  if [[ -f $W/src/two-other/library/out/ir/Lib/Defs.ltar && -f $W/src/two-sources/carrier/store/Lib/Defs.trace ]]; then
    rm -rf "$W/src/two"; package library "$W/src/two/library"
    printf "$lakefile" > "$W/src/two/library/lakefile.toml"
    repository library "$W/src/two/library"
    mkdir -p "$W/git/library/out/ir/Lib"
    cp "$W/src/two-other/library/out/ir/Lib/Defs.ltar" "$W/git/library/out/ir/Lib/"
    printf '/.lake\n/out/**\n!/out/ir/Lib/Defs.ltar\n' > "$W/git/library/.gitignore"
    git -C "$W/git/library" add -f .gitignore out/ir/Lib/Defs.ltar &&
      commit "$W/git/library" "an archive of the module" &&
      git -C "$W/git/library" push -q "$W/git/library.git" main
    mkdir -p "$W/src/two/carrier/store/Lib"
    printf 'name = "carrier"\n' > "$W/src/two/carrier/lakefile.toml"
    repository carrier "$W/src/two/carrier"
    cp "$W/src/two-sources/carrier/store/Lib/Defs.trace" "$W/git/carrier/store/Lib/"
    printf '/.lake\n/store/**\n!/store/Lib/Defs.trace\n' > "$W/git/carrier/.gitignore"
    git -C "$W/git/carrier" add -f .gitignore store/Lib/Defs.trace &&
      commit "$W/git/carrier" "the record of a build" &&
      git -C "$W/git/carrier" push -q "$W/git/carrier.git" main
    project "$d" "$ROOTS" "library=$(at_head library)" "carrier=$(at_head carrier)"
    row module-archive-by-two-repositories refuse:compiled-in-repository \
      "$(observed module-archive-by-two-repositories "$d")"
  else
    row module-archive-by-two-repositories refuse:compiled-in-repository ERROR
  fi
fi

# A prebuilt archive, which Lake left to itself downloads and unpacks for a dependency whose
# lakefile asks for one (`preferReleaseBuild`) and that has no build directory yet. The archive
# holds the forged output. The tool does not let Lake fetch it: the package is compiled from
# its sources. A user who turns that off (`LAKE_NO_CACHE=false`) has Lake take the archive,
# as it takes `forged-in-place`; `--from-source` then compiles the package all the same.
if want prebuilt-archive; then
  d=$W/prebuilt-archive
  release=$W/git/release
  rm -rf "$W/src/prebuilt" "$release"
  package library "$W/src/prebuilt"
  printf 'name = "library"\npreferReleaseBuild = true\nreleaseRepo = "file://%s"\nbuildArchive = "build.tar.gz"\n\n[[lean_lib]]\nname = "Lib"\nroots = ["Lib.Defs"]\n' \
    "$release" > "$W/src/prebuilt/lakefile.toml"
  repository library "$W/src/prebuilt"
  git -C "$W/git/library" tag v1 && git -C "$W/git/library" push -q "$W/git/library.git" v1
  mkdir -p "$release/releases/download/v1"
  (cd "$W/git/library" && lake build Lib.Defs) >> "$W/setup.log" 2>&1 && forge "$W/git/library" &&
    tar -czf "$release/releases/download/v1/build.tar.gz" -C "$W/git/library/.lake/build" .
  project "$d" "$ROOTS" "library=$(at_head library)"
  project "$d-fetched" "$ROOTS" "library=$(at_head library)"
  project "$d-empty" "$ROOTS" "library=$(at_head library)"
  row prebuilt-archive honest "$(observed prebuilt-archive "$d")"
  # A variable that is there with no value is not the user's word: Lake reads it as not set.
  row prebuilt-archive-empty-variable honest \
    "$(LAKE_NO_CACHE= observed prebuilt-archive-empty-variable "$d-empty")"
  row prebuilt-archive-fetched planted \
    "$(LAKE_NO_CACHE=false observed prebuilt-archive-fetched "$d-fetched")"
  row prebuilt-archive-from-source honest \
    "$(LAKE_NO_CACHE=false observed prebuilt-archive-from-source "$d-fetched" --from-source library)"
fi

# A mistake in the user's own file: the build of the Challenge fails in the Challenge itself,
# and the line about prebuilt builds, which is for a package that cannot be compiled, is not
# printed.
if want mistake-in-the-own-file; then
  d=$W/own-mistake
  project "$d" "$ROOTS" library=path:../ref-honest/library
  printf '\ntheorem wrong : (1 : Nat) = 2 := rfl\n' >> "$d/Challenge.lean"
  row mistake-in-the-own-file refuse:build "$(observed mistake-in-the-own-file "$d")"
fi

# A package that cannot be compiled on this machine: `Lib.Defs` of this `library` runs a tool
# when it is compiled, and the tool is not there. The package has a release with its build,
# made where the tool is, which Lake left to itself would fetch. The tool does not let it:
# the build fails, and a line on the terminal says so and what to do, for the Challenge's
# build and for the proof's. Built outside the tool, where Lake fetches the release, the
# package is used as it is.
if want not-compilable; then
  d=$W/not-compilable
  release=$W/git/release-of-a-tool-user
  tool=$W/src/tool
  rm -rf "$W/src/needs-a-tool" "$release" "$tool"
  package library "$W/src/needs-a-tool"
  printf '#eval show IO Unit from do\n  let ran ← IO.Process.output { cmd := "pico-lean-test-tool" }\n  if ran.exitCode != 0 then throw (IO.userError "the tool failed")\n\ndef secret : Nat := 1\n' \
    > "$W/src/needs-a-tool/Lib/Defs.lean"
  printf 'name = "library"\npreferReleaseBuild = true\nreleaseRepo = "file://%s"\nbuildArchive = "build.tar.gz"\n\n[[lean_lib]]\nname = "Lib"\nroots = ["Lib.Defs"]\n' \
    "$release" > "$W/src/needs-a-tool/lakefile.toml"
  repository library "$W/src/needs-a-tool"
  git -C "$W/git/library" tag v1 && git -C "$W/git/library" push -q "$W/git/library.git" v1
  mkdir -p "$tool" "$release/releases/download/v1"
  printf '#!/bin/sh\nexit 0\n' > "$tool/pico-lean-test-tool" && chmod +x "$tool/pico-lean-test-tool"
  (cd "$W/git/library" && PATH=$tool:$PATH lake build Lib.Defs) >> "$W/setup.log" 2>&1 &&
    tar -czf "$release/releases/download/v1/build.tar.gz" -C "$W/git/library/.lake/build" .
  project "$d-reference" "$ROOTS" "library=$(at_head library)"
  reference=$(PATH=$tool:$PATH values not-compilable-reference "$d-reference" Challenge.lean one)
  project "$d" "$ROOTS" "library=$(at_head library)"
  seen() { whose "$1" "$(values "$1" "$d" Challenge.lean one)" "$reference" ""; }
  if [[ -z ${reference// /} ]]; then
    row not-compilable refuse:not-built-here ERROR
  else
    row not-compilable refuse:not-built-here "$(seen not-compilable)"
    # The proof's side: what Lake said of the build goes to the private log, and the line
    # that says what to do reaches the terminal.
    : > "$W/not-compilable-prove.log"
    run not-compilable-prove "$d" prove MyProof.lean --theorem one --challenge Challenge.lean \
      --out "$d/out" --execute-only >>"$W/not-compilable-prove.log"
    got=$(refusal_in "$W/not-compilable-prove.log")
    grep -qF 'the tool failed' "$W/not-compilable-prove.log" && got=$got,quotes-the-build
    row not-compilable-prove refuse:not-built-here "$got"
    # Outside the tool, as the line says: Lake fetches the release of a package that has no
    # build directory, so the build that was begun goes first.
    (cd "$d" && lake clean library && lake build ./Challenge.lean) >> "$W/setup.log" 2>&1
    row not-compilable-built-outside honest "$(seen not-compilable-built-outside)"
  fi
fi

# The same archive asked for by name: the library of the dependency needs the package's
# release (`needs = [":release"]`), which Lake fetches and unpacks whatever it is told about
# prebuilt files, and unpacks again from the archive it has kept where the build directory
# is gone. Without `--from-source` Lake takes it, as above. A run with `--from-source`
# unpacks no archive: it is refused, in a fresh workspace and in the one that has the
# archive already.
if want release-archive; then
  d=$W/release-archive
  release=$W/git/release-needed
  rm -rf "$W/src/needs-release" "$release"
  package library "$W/src/needs-release"
  printf 'name = "library"\nreleaseRepo = "file://%s"\nbuildArchive = "build.tar.gz"\n\n[[lean_lib]]\nname = "Lib"\nroots = ["Lib.Defs"]\nneeds = [":release"]\n' \
    "$release" > "$W/src/needs-release/lakefile.toml"
  repository library "$W/src/needs-release"
  git -C "$W/git/library" tag v1 && git -C "$W/git/library" push -q "$W/git/library.git" v1
  # The record Lake keeps of a module of this library covers the release it needs, by its
  # address: the forged output is built where an archive is at that address already, an
  # empty one, and then put in its place.
  mkdir -p "$release/releases/download/v1"
  tar -czf "$release/releases/download/v1/build.tar.gz" -T /dev/null
  (cd "$W/git/library" && lake build Lib.Defs) >> "$W/setup.log" 2>&1 && forge "$W/git/library" &&
    tar -czf "$release/releases/download/v1/build.tar.gz" -C "$W/git/library/.lake/build" .
  project "$d" "$ROOTS" "library=$(at_head library)"
  project "$d-fresh" "$ROOTS" "library=$(at_head library)"
  row release-archive planted "$(observed release-archive "$d")"
  row release-archive-kept-from-source refuse:prebuilt-archive \
    "$(observed release-archive-kept-from-source "$d" --from-source library)"
  row release-archive-from-source refuse:prebuilt-archive \
    "$(observed release-archive-from-source "$d-fresh" --from-source library)"
fi

# `--from-source` for a package as its sources have it: the same values, from files compiled
# in this run; for the project itself; and for a name that is no package of the workspace.
if want from-source; then
  d=$W/from-source
  project "$d/project" "$ROOTS" library=path:../library
  package library "$d/library"
  got=$(observed from-source-first "$d/project")
  : > "$d/marker"; sleep 1
  got=$got,$(observed from-source "$d/project" --from-source library)
  [[ $d/library/$LIB/Lib/Defs.olean -nt $d/marker ]] && got=$got,compiled-again
  row from-source honest,honest,compiled-again "$got"
  # The project itself is a package of the workspace, and can be named.
  row from-source-the-project honest "$(observed from-source-the-project "$d/project" --from-source project)"
  row from-source-no-such-package refuse:no-such-package \
    "$(observed from-source-no-such-package "$d/project" --from-source nosuchpackage)"
fi

# A dependency whose lakefile is written in Lean: Lake keeps it compiled, under `.lake/config`
# of the project, and reads it from there while its record matches. A run with
# `--from-source` has Lake read the lakefiles of the workspace from their sources again.
if want from-source-lakefile; then
  d=$W/from-source-lakefile
  project "$d/project" "$ROOTS" library=path:../library
  package library "$d/library"
  rm "$d/library/lakefile.toml"
  printf 'import Lake\nopen Lake DSL\n\npackage library\n\nlean_lib Lib where\n  roots := #[`Lib.Defs]\n' \
    > "$d/library/lakefile.lean"
  got=$(observed from-source-lakefile-first "$d/project")
  kept=$(find "$d" -path '*/.lake/config/*' -name 'lakefile.olean' 2>/dev/null | head -1)
  : > "$d/marker"; sleep 1
  got=$got,$(observed from-source-lakefile "$d/project" --from-source library)
  if [[ -n $kept && $kept -nt $d/marker ]]; then got=$got,read-again; fi
  row from-source-lakefile honest,honest,read-again "$got"
fi

# The project itself in a git repository that tracks a compiled file of the project: a clone
# would come with it.
if want project-repository; then
  d=$W/project-repository
  project "$d/project" "$ROOTS" library=path:../library
  package library "$d/library"
  printf '/.lake\n' > "$d/project/.gitignore"
  git -C "$d/project" init -q -b main && commit "$d/project" sources
  got=$(observed project-repository-first "$d/project")
  git -C "$d/project" add -f "$LIB/Challenge.olean" && commit "$d/project" "a compiled file"
  row compiled-in-the-projects-repository honest,refuse:compiled-in-repository \
    "$got,$(observed compiled-in-the-projects-repository "$d/project")"
fi

# The toolchain's library is the pinned toolchain's, whatever the environment names.
if want sysroot-variable; then
  d=$W/sysroot-variable
  project "$d/project" "$ROOTS" library=path:../library
  package library "$d/library"
  row sysroot-variable honest "$(LEAN_SYSROOT=$W/no-such-toolchain observed sysroot-variable "$d/project")"
fi

# A directory of links that a killed run left in the cache is removed by the next run.
if want killed-run-directory; then
  d=$W/killed-run
  project "$d/project" "$ROOTS" library=path:../library
  package library "$d/library"
  left=$(cache_of killed-run-directory)/modules-left
  mkdir -p "$left/Lib"
  got=$(observed killed-run-directory "$d/project")
  if [[ -e $left ]]; then got=$got,kept; else got=$got,removed; fi
  [[ -z $(find "$(cache_of killed-run-directory)" -maxdepth 1 -name 'modules-*' -print -quit) ]] || got=$got,one-left
  row killed-run-directory honest,removed "$got"
fi

# A project that shares a root name with a dependency: `Lib.Local` is the project's,
# `Lib.Defs` the dependency's. Compared with the same project under a root name of its own.
if want shared-root-name; then
  d=$W/shared-root
  package shared-root "$d/project"; package library "$d/library"
  package shared-root "$d-reference/project"; package library "$d-reference/library"
  (cd "$d-reference/project" && mv Lib Own &&
    sed 's/Lib\.Local/Own.Local/' Challenge.lean > c && mv c Challenge.lean &&
    sed 's/Lib\.Local/Own.Local/' lakefile.toml > l && mv l lakefile.toml)
  reference=$(values shared-root-name-reference "$d-reference/project" Challenge.lean sum)
  got=$(values shared-root-name "$d/project" Challenge.lean sum)
  if [[ -z ${reference// /} ]]; then got=ERROR; else got=$(whose shared-root-name "$got" "$reference" ""); fi
  row shared-root-name honest "$got"
fi

# Modules of the module system. Lake's list for such a module lacks what it imports
# privately (`Priv`, through `Mid`) and the private parts, which an export reads: a Challenge
# that is one, and a `--public-module` that is one, give what the same Challenge gives as a
# plain file.
if want module-system; then
  d=$W/module-system
  package modules "$d"
  reference=$(values module-system-reference "$d" Plain.lean five)
  if [[ -z ${reference// /} ]]; then
    row module-system-challenge honest ERROR
  else
    row module-system-challenge honest \
      "$(whose module-system-challenge "$(values module-system-challenge "$d" Challenge.lean five)" "$reference" "")"
      : > "$W/module-system-public-module.log"
    row module-system-public-module honest \
      "$(whose module-system-public-module \
          "$(root_of module-system-public-module "$d" env-root --public-module Mid Bare.lean)" "${reference% *}" "")"
  fi
fi

if [[ $rows == 0 ]]; then echo "no case matches '$ONLY'" >&2; exit 1; fi
exit $((fails > 0))
