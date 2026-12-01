#!/usr/bin/env bash
# File: scripts/test-check-barrels.sh
#
# The cases of scripts/check-barrels.sh.  Each writes a few modules into a
# fresh directory, as this library's tree (lib/) and the Agda Universal
# Algebra Library's (alg/), and says what the check must make of them:
# `pass` (exit 0), or the failure it must report (exit 1, and a line naming
# the file with that message), so that a case cannot pass by failing for
# some other reason.  The last case runs the check on src/ and the pinned
# agda-algebras, at $ALGEBRAS/src, and fails when ALGEBRAS is not set: both
# nix develop shells set it, and `make barrels-test` runs in them.
#
# The cases are of what a barrel is (a module whose code, once comments and
# pragmas are set aside, is module headers whose telescopes only bind,
# import statements and open statements, with at least one import), which
# lines are code, how a statement continues over lines, and which imports
# the rule forbids.  Set FIXTURES to a directory to keep the modules there.
#
#   bash scripts/test-check-barrels.sh
set -u
CHECK=${CHECK:-scripts/check-barrels.sh}
PRAGMA='{-# OPTIONS --without-K --exact-split --safe #-}'
F='```'
work=${FIXTURES:-$(mktemp -d)}
[ -n "${FIXTURES:-}" ] || trap 'rm -rf "$work"' EXIT
failures=0

# module DIR NAME LINE...: write the literate module NAME (A.B is A/B.lagda.md)
# under DIR, its code block made of the lines, after a heading line and a
# blank line, so that the block's first line is the file's line 4.
module() {
  local dir=$1 name=$2 path
  path="$dir/$(printf '%s' "$name" | tr . /).lagda.md"
  mkdir -p "$(dirname "$path")"
  printf '%s\n' "# $name" "" "${F}agda" "${@:3}" "$F" > "$path"
}

# The modules most cases share: in lib/, N defines a name and B re-exports
# N; in alg/, P defines a name and Q re-exports P.
common() {
  module "$1/lib" N "$PRAGMA" "module N where" "x : Set₁" "x = Set"
  module "$1/lib" B "$PRAGMA" "module B where" "open import N public"
  module "$1/alg" P "$PRAGMA" "module P where" "y : Set₁" "y = Set"
  module "$1/alg" Q "$PRAGMA" "module Q where" "open import P public"
}

# judge NAME WANT DIR FILE: run the check on DIR/lib and DIR/alg and compare
# with WANT, which is `pass` or the message the check must print for FILE.
judge() {
  local name=$1 want=$2 dir=$3 file=$4 got ok=0
  bash "$CHECK" "${LIB:-$dir/lib}" "${ALG:-$dir/alg}" < /dev/null > "$dir/out" 2>&1
  got=$?
  if [ "$want" = pass ]; then
    [ "$got" -eq 0 ] && ok=1
  else
    [ "$got" -eq 1 ] && grep -qxF -- "$dir/lib/$file: $want" "$dir/out" && ok=1
  fi
  if [ "$ok" -eq 1 ]; then
    echo "ok    $name"
  else
    echo "FAIL  $name: exit $got, expected $( [ "$want" = pass ] && echo 0 || echo "1 with \"$file: $want\"" )"
    sed 's/^/      /' "$dir/out"
    failures=$((failures + 1))
  fi
}

# expect NAME WANT LINE...: with the common modules, the module M of lib/
# made of the lines must give WANT.  Its code begins at line 4.
expect() {
  local name=$1 want=$2 dir="$work/$1"
  common "$dir"
  module "$dir/lib" M "${@:3}"
  judge "$name" "$want" "$dir" M.lagda.md
}

# expect_barrel NAME WANT LINE...: with the common modules, the module C of
# lib/ made of the lines, and M importing it on its line 6, must give WANT:
# `pass` when C is no barrel, and the failure at M's import when it is one.
expect_barrel() {
  local name=$1 want=$2 dir="$work/$1"
  common "$dir"
  module "$dir/lib" C "${@:3}"
  module "$dir/lib" M "$PRAGMA" "module M where" "open import C" "${DEF[@]}"
  judge "$name" "$want" "$dir" M.lagda.md
}

IMPORTS_B="line 6: imports the barrel B; import the module that declares each name instead"
IMPORTS_C="line 6: imports the barrel C; import the module that declares each name instead"
IMPORTS_Q="line 6: imports the barrel Q; import the module that declares each name instead"
STRAY="an import this check does not read as a statement (begin a line with it)"
HEAD=("$PRAGMA" "module M where")
DEF=("z : Set₁" "z = Set")

# Which imports the rule forbids.
expect clean                pass "${HEAD[@]}" "open import N using ( x )" "${DEF[@]}"
expect own-barrel           "$IMPORTS_B" "${HEAD[@]}" "open import B using ( x )" "${DEF[@]}"
expect algebras-barrel      "$IMPORTS_Q" "${HEAD[@]}" "open import Q using ( y )" "${DEF[@]}"
expect qualified-import     "$IMPORTS_Q" "${HEAD[@]}" "import Q as Q′" "${DEF[@]}"
expect import-then-open     "$IMPORTS_B" "${HEAD[@]}" "import B" "open B using ( x )" "${DEF[@]}"
expect barrel-then-defines  "$IMPORTS_B" "${HEAD[@]}" "open import B using ( x )" "z : Set₁" "z = x"
expect two-lines            "$IMPORTS_B" "${HEAD[@]}" "open import B" "  using ( x )" "${DEF[@]}"
expect clause-same-column   "$IMPORTS_B" "${HEAD[@]}" "open import B" "using ( x )" "${DEF[@]}"
expect after-a-gap          "line 8: imports the barrel B; import the module that declares each name instead" "${HEAD[@]}" "open import N using ( x )" "" "open import B using ( x )" "${DEF[@]}"
expect indented-import      "line 7: imports the barrel B; import the module that declares each name instead" "${HEAD[@]}" "module _ where" "  open import B using ( x )" "${DEF[@]}"
expect barrel-imports-barrel pass "${HEAD[@]}" "open import B public" "open import Q public"
expect stray-import         "line 6: $STRAY" "${HEAD[@]}" "private open import B" "${DEF[@]}"
expect stray-in-statement   "line 6: $STRAY" "${HEAD[@]}" "open import N using ( x ) ; private import B" "${DEF[@]}"

# Which lines are code.
expect import-in-comment    pass "${HEAD[@]}" "-- open import B" "{- open import Q -}" "z : Set₁" "z = Set"
expect import-in-nested     pass "${HEAD[@]}" "{- {- -} open import B -}" "z : Set₁" "z = Set"
expect import-in-pragma     pass "${HEAD[@]}" "{-# FOREIGN GHC import B #-}" "z : Set₁" "z = Set"
expect comment-in-pragma    "line 7: imports the barrel B; import the module that declares each name instead" "${HEAD[@]}" "{-# FOREIGN GHC {- #-}" "open import B using ( x )" "${DEF[@]}"
expect import-in-string     pass "${HEAD[@]}" "open import Agda.Builtin.String using ( String )" "s : String" "s = \"open import B\""
expect comment-in-string    "line 9: imports the barrel B; import the module that declares each name instead" "${HEAD[@]}" "open import Agda.Builtin.String using ( String )" "s : String" "s = \"{-\"" "open import B using ( x )"
dir="$work/import-in-prose"; common "$dir"
printf '%s\n' "# M" "" "${F}agda" "${HEAD[@]}" "${DEF[@]}" "$F" "" "Prose: open import B" "" "${F}haskell" "import B" "$F" > "$dir/lib/M.lagda.md"
judge import-in-prose pass "$dir" M.lagda.md
dir="$work/import-in-hidden-block"; common "$dir"
printf '%s\n' "# M" "" "<!--" "${F}agda" "${HEAD[@]}" "open import B using ( x )" "${DEF[@]}" "$F" "-->" > "$dir/lib/M.lagda.md"
judge import-in-hidden-block "line 7: imports the barrel B; import the module that declares each name instead" "$dir" M.lagda.md
dir="$work/plain-agda"; common "$dir"
printf '%s\n' "${HEAD[@]}" "open import Q using ( y )" "${DEF[@]}" > "$dir/lib/M.agda"
judge plain-agda "line 3: imports the barrel Q; import the module that declares each name instead" "$dir" M.agda

# What a barrel is: the shape of its code.
expect_barrel barrel-public      "$IMPORTS_C" "$PRAGMA" "module C where" "open import N public"
expect_barrel barrel-plain-open  "$IMPORTS_C" "$PRAGMA" "module C where" "open import N"
expect_barrel barrel-import-open "$IMPORTS_C" "$PRAGMA" "module C where" "import N" "open N public"
expect_barrel barrel-comments    "$IMPORTS_C" "$PRAGMA" "-- re-exports N" "module C where" "{- N, as follows -}" "open import N public  -- all of it"
expect_barrel barrel-parameter   "$IMPORTS_C" "$PRAGMA" "module C where" "open import Agda.Primitive using ( Level )" "module _ {α : Level} where" "  open import N public"
expect_barrel barrel-telescope   "$IMPORTS_C" "$PRAGMA" "open import Agda.Primitive using ( Level )" "module C ℓ {A : Set ℓ} where" "open import N public"
expect_barrel barrel-two-lines   "$IMPORTS_C" "$PRAGMA" "module C where" "open import N" "  public"
expect_barrel barrel-past-a-gap  "$IMPORTS_C" "$PRAGMA" "module C where" "open import N" "" "  public"
expect_barrel barrel-same-column "$IMPORTS_C" "$PRAGMA" "module C where" "open import N" "public"
expect_barrel barrel-open-list   "$IMPORTS_C" "$PRAGMA" "module C where" "open import N using (" "x )"
expect_barrel gap-ends-open-list pass "$PRAGMA" "module C where" "open import N using (" "" "x )"
expect_barrel defines-something  pass "$PRAGMA" "module C where" "open import N public" "z : Set₁" "z = Set"
expect_barrel nested-definition  pass "$PRAGMA" "module C where" "open import N public" "module D where" "  z : Set₁" "  z = Set"
expect_barrel header-defines     pass "$PRAGMA" "module C where" "open import N public" "module D (A : Set) where" "  w = A"
expect_barrel no-binding         pass "$PRAGMA" "module C where" "open import N public" "module D = N"
expect_barrel telescope-defines  pass "$PRAGMA" "module C where" "open import N public" "module D A = N where"
expect_barrel shares-a-line      pass "$PRAGMA" "module C where" "open import N public ; z : Set₁ ; z = Set"
expect_barrel header-only        pass "$PRAGMA" "module C where"
expect_barrel opens-only         pass "$PRAGMA" "module C where" "open Agda.Primitive using ( Level )"
dir="$work/barrel-hidden-block"; common "$dir"
printf '%s\n' "# C" "" "<!--" "${F}agda" "$PRAGMA" "module C where" "open import N public" "$F" "-->" > "$dir/lib/C.lagda.md"
module "$dir/lib" M "$PRAGMA" "module M where" "open import C" "${DEF[@]}"
judge barrel-hidden-block "$IMPORTS_C" "$dir" M.lagda.md
dir="$work/definition-in-hidden-block"; common "$dir"
printf '%s\n' "# C" "" "${F}agda" "$PRAGMA" "module C where" "open import N public" "$F" "<!--" "${F}agda" "z : Set₁" "z = Set" "$F" "-->" > "$dir/lib/C.lagda.md"
module "$dir/lib" M "$PRAGMA" "module M where" "open import C" "${DEF[@]}"
judge definition-in-hidden-block pass "$dir" M.lagda.md
dir="$work/barrel-in-subdirectory"; common "$dir"
module "$dir/alg" Sub.R "$PRAGMA" "module Sub.R where" "open import P public"
module "$dir/lib" M "$PRAGMA" "module M where" "open import Sub.R using ( y )" "${DEF[@]}"
judge barrel-in-subdirectory "line 6: imports the barrel Sub.R; import the module that declares each name instead" "$dir" M.lagda.md

# Agda names an anonymous top-level module, `module _ where`, by its path.
dir="$work/anonymous-top"; common "$dir"
printf '%s\n' "$PRAGMA" "open import N using ( x )" "module _ where" "z : Set₁" "z = x" > "$dir/lib/M.agda"
judge anonymous-top pass "$dir" M.agda

# The aggregator at the top is exempt, though it defines something here.
dir="$work/aggregator-exempt"; common "$dir"
printf '%s\n' "{-# OPTIONS --without-K --safe #-}" "module EverythingGroups where" "import B" "z : Set₁" "z = Set" > "$dir/lib/EverythingGroups.agda"
judge aggregator-exempt pass "$dir" EverythingGroups.agda
dir="$work/aggregator-elsewhere"; common "$dir"; mkdir -p "$dir/lib/Sub"
printf '%s\n' "{-# OPTIONS --without-K --safe #-}" "module Sub.EverythingGroups where" "import B" "z : Set₁" "z = Set" > "$dir/lib/Sub/EverythingGroups.agda"
judge aggregator-elsewhere "line 3: imports the barrel B; import the module that declares each name instead" "$dir" Sub/EverythingGroups.agda

# A trailing slash on either directory changes nothing.
dir="$work/lib-slash"; common "$dir"
module "$dir/lib" M "${HEAD[@]}" "open import B using ( x )" "${DEF[@]}"
LIB="$dir/lib/" judge lib-slash "$IMPORTS_B" "$dir" M.lagda.md
dir="$work/algebras-slash"; common "$dir"
module "$dir/lib" M "${HEAD[@]}" "open import Q using ( y )" "${DEF[@]}"
ALG="$dir/alg//" judge algebras-slash "$IMPORTS_Q" "$dir" M.lagda.md

# The summary counts in words.
dir="$work/summary"; mkdir -p "$dir/alg"
module "$dir/lib" N "$PRAGMA" "module N where" "x : Set₁" "x = Set"
module "$dir/alg" P "$PRAGMA" "module P where" "y : Set₁" "y = Set"
bash "$CHECK" "$dir/lib" "$dir/alg" < /dev/null > "$dir/out" 2>&1; got=$?
if [ "$got" -eq 0 ] && grep -qxF "barrels: 1 module, 0 of them barrels; no other module imports a barrel" "$dir/out"; then
  echo "ok    summary"
else
  echo "FAIL  summary: exit $got"; sed 's/^/      /' "$dir/out"; failures=$((failures + 1))
fi
if grep -qxF "barrels: 1 problem in 3 modules" "$work/own-barrel/out"; then
  echo "ok    summary-of-failures"
else
  echo "FAIL  summary-of-failures"; sed 's/^/      /' "$work/own-barrel/out"; failures=$((failures + 1))
fi

# exit2 NAME MESSAGE LIB ALG: the check on LIB and ALG must exit 2 and print
# a line containing MESSAGE.
exit2() {
  local name=$1 want=$2 got
  bash "$CHECK" "$3" "$4" < /dev/null > "$work/$name.out" 2>&1; got=$?
  if [ "$got" -eq 2 ] && grep -qF -- "$want" "$work/$name.out"; then
    echo "ok    $name"
  else
    echo "FAIL  $name: exit $got, expected 2 with \"$want\""; sed 's/^/      /' "$work/$name.out"; failures=$((failures + 1))
  fi
}

# A directory given one level too high names every module by its path, so
# that no import would match: the headers say so.
common "$work/algebras-too-high"
exit2 algebras-too-high "barrels: $work/algebras-too-high/alg/P.lagda.md declares the module P, but its path under $work/algebras-too-high names alg.P" "$work/algebras-too-high/lib" "$work/algebras-too-high"
common "$work/lib-too-high"
exit2 lib-too-high "barrels: $work/lib-too-high/lib/B.lagda.md declares the module B, but its path under $work/lib-too-high names lib.B" "$work/lib-too-high" "$work/lib-too-high/alg"
common "$work/empty-algebras"; mkdir -p "$work/empty-algebras/none"
exit2 empty-algebras "barrels: no modules under $work/empty-algebras/none" "$work/empty-algebras/lib" "$work/empty-algebras/none"

# What exits 2: no modules, and no agda-algebras sources.
mkdir -p "$work/empty/lib" "$work/empty/alg"
bash "$CHECK" "$work/empty/lib" "$work/empty/alg" < /dev/null > "$work/empty.out" 2>&1; got=$?
if [ "$got" -eq 2 ]; then echo "ok    empty"; else echo "FAIL  empty: exit $got, expected 2"; failures=$((failures + 1)); fi
common "$work/no-algebras"
bash "$CHECK" "$work/no-algebras/lib" "$work/no-algebras/missing" < /dev/null > "$work/no-algebras.out" 2>&1; got=$?
if [ "$got" -eq 2 ]; then echo "ok    no-algebras"; else echo "FAIL  no-algebras: exit $got, expected 2"; failures=$((failures + 1)); fi

# The library itself, against the pinned agda-algebras.
if [ -n "${ALGEBRAS:-}" ]; then
  if bash "$CHECK" src "$ALGEBRAS/src" < /dev/null > "$work/src.out" 2>&1; then
    echo "ok    src"
  else
    echo "FAIL  src"; sed 's/^/      /' "$work/src.out"; failures=$((failures + 1))
  fi
else
  echo "FAIL  src: ALGEBRAS is not set (run under nix develop)"; failures=$((failures + 1))
fi

[ "$failures" -eq 0 ] || { echo "test-check-barrels: $failures failures"; exit 1; }
echo "test-check-barrels: all cases pass"
