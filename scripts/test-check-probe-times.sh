#!/usr/bin/env bash
# File: scripts/test-check-probe-times.sh
#
# The cases of scripts/check-probe-times.sh.  Each writes one probe module
# and the profile that Agda is to print for it into a fresh directory, runs
# the guard with a stand-in for Agda that prints that profile, and says
# what the guard must make of it: `pass` (exit 0), or the failure it must
# report (exit 1, and a line naming the file with that message), so that a
# case cannot pass by failing for some other reason.  The stand-in needs no
# Agda, so the cases run in the shell without it.  The last cases run the
# guard on probes/ itself: its bounds, read with no Agda; and, where an
# `agda` is on the PATH, the profile of one real probe module, with every
# bound scaled to zero, which must fail on a probe the profile lists.
#
# A profile is Agda's own text: the line `Checking NAME (FILE).`, then
# `Total` and one row for each definition that took about 10 ms or more.
# Set FIXTURES to a directory to keep the modules there.
#
#   bash scripts/test-check-probe-times.sh
set -u
CHECK=${CHECK:-scripts/check-probe-times.sh}
PRAGMA='{-# OPTIONS --without-K --exact-split --safe #-}'
work=${FIXTURES:-$(mktemp -d)}
[ -n "${FIXTURES:-}" ] || trap 'rm -rf "$work"' EXIT
failures=0

# The stand-in for Agda: it prints the profile of the case and exits with
# the status the case names.
stub="$work/agda-stand-in"
mkdir -p "$work"
printf '%s\n' '#!/usr/bin/env bash' 'cat "$STUB_PROFILE"' 'exit "${STUB_STATUS:-0}"' > "$stub"
chmod +x "$stub"

# The head of every profile: the module is checked, and took some time.
CHECKING=" Checking Scratch.M (/somewhere/Scratch/M.agda)."
TOTAL=("Total                 2,300ms " "Miscellaneous         2,100ms ")

# judge NAME WANT [ARG...]: run the guard on the case's directory, with ARGs
# before it, and compare with WANT, which is `pass` or the message the guard
# must print for the module.
judge() {
  local name=$1 want=$2 dir="$work/$1" got ok=0
  AGDA="$stub" STUB_PROFILE="$dir/profile" STUB_STATUS=${STATUS:-0} \
    PROBE_BUILD="$dir/_build" PROBE_SCALE=${SCALE:-1} PROBE_PRINT=${PRINT:-0} \
    bash "$CHECK" "${@:3}" "$dir" > "$dir/out" 2>&1
  got=$?
  if [ "$want" = pass ]; then
    [ "$got" -eq 0 ] && ok=1
  else
    [ "$got" -eq 1 ] && grep -qxF -- "$dir/Scratch/M.agda: $want" "$dir/out" && ok=1
  fi
  if [ "$ok" -eq 1 ]; then
    echo "ok    $name"
  else
    echo "FAIL  $name: exit $got, expected $( [ "$want" = pass ] && echo 0 || echo "1 with \"Scratch/M.agda: $want\"" )"
    sed 's/^/      /' "$dir/out"
    failures=$((failures + 1))
  fi
}

# module NAME LINE...: the case's probe module.
module() {
  local dir="$work/$1"
  mkdir -p "$dir/Scratch"
  printf '%s\n' "${@:2}" > "$dir/Scratch/M.agda"
}

# profile NAME ROW...: the profile Agda prints for it, checked and timed.
profile() {
  printf '%s\n' "$CHECKING" "${TOTAL[@]}" "${@:2}" > "$work/$1/profile"
}

# A module of two groups, each with its probes; the first group has a bound
# of its own, and its `five` a larger one.  Its own lines start at 9.
HEAD=("$PRAGMA" "" "-- bound: 300 ms" "module Scratch.M where" ""
      "postulate-free : Set₁" "postulate-free = Set" "")
BODY=("-- A group." "-- bound: 100 ms" "module A (X : Set)" "  (K : X → Set) where"
      "  module O₁ = Wrap X" "  private C = X" ""
      "  two : C → C" "  two a = a" ""
      "  -- Five factors." "  -- bound: 500 ms" "  five : C → C" "  five a = a" ""
      "module B (X : Set) where" "  three : X → X" "  three a = a")

# Within the bounds, and above them.
module within "${HEAD[@]}" "${BODY[@]}"
profile within "Scratch.M.A.five  420ms " "Scratch.M.A.two  35ms " "Scratch.M.B.three  210ms "
judge within pass

module over "${HEAD[@]}" "${BODY[@]}"
profile over "Scratch.M.A.five  1,234ms " "Scratch.M.A.two  35ms "
judge over "Scratch.M.A.five: 1,234 ms, over its bound of 500 ms"

module over-thousands "${HEAD[@]}" "${BODY[@]}"
profile over-thousands "Scratch.M.A.five  48,200ms "
judge over-thousands "Scratch.M.A.five: 48,200 ms, over its bound of 500 ms"

# A bound above a module is the bound of its definitions; the nearest wins.
module over-module-bound "${HEAD[@]}" "${BODY[@]}"
profile over-module-bound "Scratch.M.A.two  135ms "
judge over-module-bound "Scratch.M.A.two: 135 ms, over its bound of 100 ms"

module over-file-bound "${HEAD[@]}" "${BODY[@]}"
profile over-file-bound "Scratch.M.B.three  310ms "
judge over-file-bound "Scratch.M.B.three: 310 ms, over its bound of 300 ms"

module at-the-bound "${HEAD[@]}" "${BODY[@]}"
profile at-the-bound "Scratch.M.A.two  100ms " "Scratch.M.A.five  500ms "
judge at-the-bound pass

# A probe the profile does not list took under 10 ms: it is not missing.
module unlisted "${HEAD[@]}" "${BODY[@]}"
profile unlisted
judge unlisted pass

# The rows of other modules are not this module's.
module other-modules "${HEAD[@]}" "${BODY[@]}"
profile other-modules "Groups.Permutations.Symmetric.rank  9,412ms " "Scratch.Mother.A.two  900ms "
judge other-modules pass

# A probe that the guard cannot find: the profile lists a name that no
# bound reaches, a bound has nothing after it, or a bound is not a number.
NOFILE=("$PRAGMA" "" "module Scratch.M where" "")
module no-bound "${NOFILE[@]}" "module A (X : Set) where" "  two : X → X" "  two a = a"
profile no-bound "Scratch.M.A.two  34ms "
judge no-bound "Scratch.M.A.two: 34 ms, with no bound"

module no-bound-unlisted "${NOFILE[@]}" "module A (X : Set) where" "  two : X → X" "  two a = a"
profile no-bound-unlisted
judge no-bound-unlisted pass

module renamed "${NOFILE[@]}" "module A (X : Set) where" "  -- bound: 100 ms" "  deux : X → X" "  deux a = a"
profile renamed "Scratch.M.A.two  34ms "
judge renamed "Scratch.M.A.two: 34 ms, with no bound"

module dangling "${NOFILE[@]}" "module A (X : Set) where" "  -- bound: 100 ms" "" "  two : X → X" "  two a = a"
profile dangling
judge dangling "line 6: a bound with no declaration after it"

module dangling-at-clause "${NOFILE[@]}" "module A (X : Set) where" "  two : X → X" "  -- bound: 100 ms" "  two a = a"
profile dangling-at-clause
judge dangling-at-clause "line 7: a bound with no declaration after it"

module dangling-at-end "${NOFILE[@]}" "module A (X : Set) where" "  two : X → X" "  two a = a" "  -- bound: 100 ms"
profile dangling-at-end
judge dangling-at-end "line 8: a bound with no declaration after it"

module doubled "${NOFILE[@]}" "module A (X : Set) where" "  -- bound: 100 ms" "  -- bound: 200 ms" "  two : X → X" "  two a = a"
profile doubled
judge doubled "line 6: a bound with no declaration after it"

module not-a-number "${NOFILE[@]}" "module A (X : Set) where" "  -- bound: fast" "  two : X → X" "  two a = a"
profile not-a-number
judge not-a-number "line 6: a bound that is not a number of ms"

module no-unit "${NOFILE[@]}" "module A (X : Set) where" "  -- bound: 100" "  two : X → X" "  two a = a"
profile no-unit
judge no-unit "line 6: a bound that is not a number of ms"

module comment-between "${NOFILE[@]}" "module A (X : Set) where" "  -- bound: 100 ms" "  -- Two factors." "  two : X → X" "  two a = a"
profile comment-between "Scratch.M.A.two  134ms "
judge comment-between "Scratch.M.A.two: 134 ms, over its bound of 100 ms"

module thousands-bound "${NOFILE[@]}" "module A (X : Set) where" "  -- bound: 2,500 ms" "  two : X → X" "  two a = a"
profile thousands-bound "Scratch.M.A.two  2,600ms "
judge thousands-bound "Scratch.M.A.two: 2,600 ms, over its bound of 2,500 ms"

# How a name is derived: an anonymous module is `_`; a module nested in
# another adds its name; `private` and `opaque` blocks add nothing; the
# lines of a module's telescope and a module that names an application are
# not declarations a bound could fall on; a definition after a module, at
# the module's own indentation, is outside it.
module anonymous "${NOFILE[@]}" "module _ (X : Set) where" "  -- bound: 100 ms" "  two : X → X" "  two a = a"
profile anonymous "Scratch.M._.two  134ms "
judge anonymous "Scratch.M._.two: 134 ms, over its bound of 100 ms"

module nested "${NOFILE[@]}" "module A (X : Set) where" "  module _ (Y : Set) where" "    -- bound: 100 ms" "    two : X → X" "    two a = a"
profile nested "Scratch.M.A._.two  134ms "
judge nested "Scratch.M.A._.two: 134 ms, over its bound of 100 ms"

module opaque-block "${NOFILE[@]}" "module A (X : Set) where" "  opaque" "    unfolding f" "    -- bound: 100 ms" "    two : X → X" "    two a = a"
profile opaque-block "Scratch.M.A.two  134ms "
judge opaque-block "Scratch.M.A.two: 134 ms, over its bound of 100 ms"

module private-block "${NOFILE[@]}" "module A (X : Set) where" "  private" "    -- bound: 100 ms" "    two : X → X" "    two a = a"
profile private-block "Scratch.M.A.two  134ms "
judge private-block "Scratch.M.A.two: 134 ms, over its bound of 100 ms"

module telescope "${NOFILE[@]}" "-- bound: 100 ms" "module A (X : Set)" "  (K : X → Set)" "  (isK : K ≡ K) where" "  module O₁ = Wrap X" "  two : X → X" "  two a = a"
profile telescope "Scratch.M.A.two  134ms "
judge telescope "Scratch.M.A.two: 134 ms, over its bound of 100 ms"

module after-module "${NOFILE[@]}" "-- bound: 100 ms" "module A (X : Set) where" "  two : X → X" "  two a = a" "" "-- bound: 400 ms" "top : Set₁" "top = Set"
profile after-module "Scratch.M.top  334ms " "Scratch.M.A.two  34ms "
judge after-module pass

module sibling-bound "${NOFILE[@]}" "-- bound: 100 ms" "module A (X : Set) where" "  two : X → X" "  two a = a" "" "module B (X : Set) where" "  three : X → X" "  three a = a"
profile sibling-bound "Scratch.M.B.three  34ms "
judge sibling-bound "Scratch.M.B.three: 34 ms, with no bound"

# A bound falls on a module or on a definition's signature, and on nothing
# else: above a module that names an application, or above a line of a
# module's telescope, it has no declaration after it.
module bound-on-application "${NOFILE[@]}" "module A (X : Set) where" "  -- bound: 100 ms" "  module O₁ = Wrap X" "  two : X → X" "  two a = a"
profile bound-on-application
judge bound-on-application "line 6: a bound with no declaration after it"

module bound-in-telescope "${NOFILE[@]}" "module A (X : Set)" "  -- bound: 100 ms" "  (K : X → Set) where" "  two : X → X" "  two a = a"
profile bound-in-telescope
judge bound-in-telescope "line 6: a bound with no declaration after it"

# A name may begin with any character: one whose first byte is the first
# byte of an arrow is a definition all the same.
module name-of-several-bytes "${NOFILE[@]}" "module A (X : Set) where" "  -- bound: 250 ms" "  ∙ˢ-cong : X → X" "  ∙ˢ-cong a = a" "  f : X" "    → X" "  f a = a"
profile name-of-several-bytes "Scratch.M.A.∙ˢ-cong  134ms "
judge name-of-several-bytes pass

module name-of-several-bytes-over "${NOFILE[@]}" "module A (X : Set) where" "  -- bound: 100 ms" "  ⁻¹ˢ-cong : X → X" "  ⁻¹ˢ-cong a = a"
profile name-of-several-bytes-over "Scratch.M.A.⁻¹ˢ-cong  134ms "
judge name-of-several-bytes-over "Scratch.M.A.⁻¹ˢ-cong: 134 ms, over its bound of 100 ms"

# A module ends where a line begins at its indentation or to its left: the
# module after it is its sibling, and a block after a nested module is the
# outer module's.
module sibling-own-bound "${NOFILE[@]}" "-- bound: 100 ms" "module A (X : Set) where" "  two : X → X" "  two a = a" "" "module B (X : Set) where" "  -- bound: 400 ms" "  three : X → X" "  three a = a"
profile sibling-own-bound "Scratch.M.B.three  334ms "
judge sibling-own-bound pass

module block-after-nested "${NOFILE[@]}" "module A (X : Set) where" "  module C (Y : Set) where" "    x : X → X" "    x a = a" "  private" "    -- bound: 100 ms" "    w : X → X" "    w a = a"
profile block-after-nested "Scratch.M.A.w  134ms "
judge block-after-nested "Scratch.M.A.w: 134 ms, over its bound of 100 ms"

# A definition with no type signature takes the bound of its module, the
# innermost that has one; with no bound around it, it has none.  Written
# on one line with `private`, it may have a bound of its own above it.
module unsigned "${NOFILE[@]}" "-- bound: 100 ms" "module A (X : Set) where" "  private" "    𝒢 = X" "  two : X → X" "  two a = a"
profile unsigned "Scratch.M.A.𝒢  134ms "
judge unsigned "Scratch.M.A.𝒢: 134 ms, over its bound of 100 ms"

module unsigned-own-bound "${NOFILE[@]}" "-- bound: 100 ms" "module A (X : Set) where" "  -- bound: 250 ms" "  private 𝒢 = X" "  two : X → X" "  two a = a"
profile unsigned-own-bound "Scratch.M.A.𝒢  134ms " "Scratch.M.A.two  134ms "
judge unsigned-own-bound "Scratch.M.A.two: 134 ms, over its bound of 100 ms"
if grep -q 'Scratch\.M\.A\.𝒢' "$work/unsigned-own-bound/out"; then
  echo "FAIL  unsigned-own-bound: 𝒢 is held to the module's bound, not its own"; failures=$((failures + 1))
fi

module unsigned-over-own-bound "${NOFILE[@]}" "-- bound: 400 ms" "module A (X : Set) where" "  -- bound: 250 ms" "  private 𝒢 = X"
profile unsigned-over-own-bound "Scratch.M.A.𝒢  334ms "
judge unsigned-over-own-bound "Scratch.M.A.𝒢: 334 ms, over its bound of 250 ms"

module unsigned-within "${NOFILE[@]}" "-- bound: 100 ms" "module A (X : Set) where" "  private" "    𝒢 = X"
profile unsigned-within "Scratch.M.A.𝒢  54ms "
judge unsigned-within pass

module unsigned-file-bound "${HEAD[@]}" "module B (X : Set) where" "  private" "    𝒢 = X"
profile unsigned-file-bound "Scratch.M.B.𝒢  354ms "
judge unsigned-file-bound "Scratch.M.B.𝒢: 354 ms, over its bound of 300 ms"

module unsigned-no-bound "${NOFILE[@]}" "module A (X : Set) where" "  private" "    𝒢 = X"
profile unsigned-no-bound "Scratch.M.A.𝒢  54ms "
judge unsigned-no-bound "Scratch.M.A.𝒢: 54 ms, with no bound"

module unsigned-other-module "${NOFILE[@]}" "-- bound: 100 ms" "module A (X : Set) where" "  two : X → X" "  two a = a" "" "module AB (X : Set) where" "  private" "    𝒢 = X"
profile unsigned-other-module "Scratch.M.AB.𝒢  54ms "
judge unsigned-other-module "Scratch.M.AB.𝒢: 54 ms, with no bound"

module unsigned-name-alike "${NOFILE[@]}" "Ab = Set" "" "-- bound: 100 ms" "module A (X : Set) where" "  two : X → X" "  two a = a"
profile unsigned-name-alike "Scratch.M.Ab  54ms "
judge unsigned-name-alike "Scratch.M.Ab: 54 ms, with no bound"

# Agda fails, runs out of time, or checks nothing.
module agda-fails "${HEAD[@]}" "${BODY[@]}"
profile agda-fails "Scratch.M.A.two  35ms "
STATUS=42 judge agda-fails "Agda exited with status 42"

module agda-times-out "${HEAD[@]}" "${BODY[@]}"
printf '%s\n' "$CHECKING" > "$work/agda-times-out/profile"
STATUS=124 judge agda-times-out "Agda exited with status 124"

module heap-exhausted "${HEAD[@]}" "${BODY[@]}"
printf '%s\n' "$CHECKING" "agda: Heap exhausted;" > "$work/heap-exhausted/profile"
STATUS=251 judge heap-exhausted "Agda exited with status 251"

module not-checked "${HEAD[@]}" "${BODY[@]}"
printf '%s\n' "${TOTAL[@]}" > "$work/not-checked/profile"
judge not-checked "no profile: Agda did not check the module"

module no-total "${HEAD[@]}" "${BODY[@]}"
printf '%s\n' "$CHECKING" > "$work/no-total/profile"
judge no-total "no profile: Agda did not check the module"

# The scale multiplies every bound; zero fails whatever the profile lists.
module scaled "${HEAD[@]}" "${BODY[@]}"
profile scaled "Scratch.M.A.five  900ms "
SCALE=2 judge scaled pass

module scaled-over "${HEAD[@]}" "${BODY[@]}"
profile scaled-over "Scratch.M.A.five  1,100ms "
SCALE=2 judge scaled-over "Scratch.M.A.five: 1,100 ms, over its bound of 500 ms times 2"

module scaled-to-zero "${HEAD[@]}" "${BODY[@]}"
profile scaled-to-zero "Scratch.M.A.two  12ms "
SCALE=0 judge scaled-to-zero "Scratch.M.A.two: 12 ms, over its bound of 100 ms times 0"

# --report fails only where Agda does; --bounds runs no Agda.
module report-over "${HEAD[@]}" "${BODY[@]}"
profile report-over "Scratch.M.A.five  1,234ms "
judge report-over pass --report

module report-agda-fails "${HEAD[@]}" "${BODY[@]}"
profile report-agda-fails
STATUS=42 judge report-agda-fails "Agda exited with status 42" --report

module bounds-only "${HEAD[@]}" "${BODY[@]}"
printf '%s\n' "no profile at all" > "$work/bounds-only/profile"
STATUS=42 judge bounds-only pass --bounds

module bounds-only-dangling "${NOFILE[@]}" "module A (X : Set) where" "  -- bound: 100 ms" "" "  two : X → X"
printf '%s\n' "no profile at all" > "$work/bounds-only-dangling/profile"
judge bounds-only-dangling "line 6: a bound with no declaration after it" --bounds

# With PROBE_PRINT=1 the guard prints the listed times and still fails.
module print-over "${HEAD[@]}" "${BODY[@]}"
profile print-over "Scratch.M.A.five  1,234ms " "Scratch.M.A.two  35ms "
PRINT=1 judge print-over "Scratch.M.A.five: 1,234 ms, over its bound of 500 ms"
if ! grep -qE '^Scratch\.M\.A\.two +35 ms +bound 100 ms$' "$work/print-over/out"; then
  echo "FAIL  print-over: the time of Scratch.M.A.two is not printed"; failures=$((failures + 1))
fi

module print-within "${HEAD[@]}" "${BODY[@]}"
profile print-within "Scratch.M.A.two  35ms "
PRINT=1 judge print-within pass

module quiet-within "${HEAD[@]}" "${BODY[@]}"
profile quiet-within "Scratch.M.A.two  35ms "
judge quiet-within pass
if grep -q '^Scratch\.M\.A\.two' "$work/quiet-within/out"; then
  echo "FAIL  quiet-within: a time is printed without PROBE_PRINT"; failures=$((failures + 1))
fi

# The interface of the module is removed first, so that Agda checks it.
module interface-removed "${HEAD[@]}" "${BODY[@]}"
profile interface-removed
mkdir -p "$work/interface-removed/_build/2.9.0/agda/Scratch"
: > "$work/interface-removed/_build/2.9.0/agda/Scratch/M.agdai"
judge interface-removed pass
if [ -e "$work/interface-removed/_build/2.9.0/agda/Scratch/M.agdai" ]; then
  echo "FAIL  interface-removed: the interface file is still there"; failures=$((failures + 1))
fi

# A directory with no probe modules.
mkdir -p "$work/empty"
if bash "$CHECK" "$work/empty" > "$work/empty.out" 2>&1; then got=0; else got=$?; fi
if [ "$got" -eq 2 ]; then echo "ok    empty"; else echo "FAIL  empty: exit $got, expected 2"; failures=$((failures + 1)); fi

# The bounds of the probes themselves, read with no Agda.
if bash "$CHECK" --bounds probes > "$work/probes.out" 2>&1; then
  echo "ok    probes-bounds"
else
  echo "FAIL  probes-bounds"; sed 's/^/      /' "$work/probes.out"; failures=$((failures + 1))
fi

# A real profile: with every bound scaled to zero, the control module's
# slowest probe, which the profile lists on any machine, is over its bound.
REAL=${REAL:-probes/Scratch/Copies.agda}
WANT_REAL='^probes/Scratch/Copies\.agda: Scratch\.Copies\.Probes\.opened-opened₈: [0-9][0-9,]* ms, over its bound of [0-9][0-9,]* ms times 0$'
if command -v "${AGDA:-agda}" > /dev/null 2>&1; then
  PROBE_SCALE=0 bash "$CHECK" probes "$REAL" > "$work/real.out" 2>&1
  got=$?
  if [ "$got" -eq 1 ] && grep -qE -- "$WANT_REAL" "$work/real.out"; then
    echo "ok    real-profile"
  else
    echo "FAIL  real-profile: exit $got, expected 1 with a line matching $WANT_REAL"
    sed 's/^/      /' "$work/real.out"; failures=$((failures + 1))
  fi
else
  echo "skip  real-profile: no ${AGDA:-agda} on the PATH"
fi

[ "$failures" -eq 0 ] || { echo "test-check-probe-times: $failures failures"; exit 1; }
echo "test-check-probe-times: all cases pass"
