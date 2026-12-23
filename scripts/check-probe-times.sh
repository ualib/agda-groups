#!/usr/bin/env bash
# File: scripts/check-probe-times.sh
#
# The guard on the probes' times (issue 59).  A probe module of probes/
# times comparisons at one construction of the library; this script checks
# each module with Agda's --profile=definitions, reads the time of each
# definition, and fails when one exceeds the bound written beside it, so
# that a change that makes a lemma slow to apply at a concrete group fails
# the check instead of showing only in a module's time.
#
#   bash scripts/check-probe-times.sh [--report | --bounds] \
#     [probes [module.agda ...]]
#
# A bound is a line comment of the following form, directly above the
# declaration it bounds, with only other line comments between them:
#
#   -- bound: 100 ms
#
# Above a definition's type signature it bounds that definition; above a
# `module` it is the bound of every definition in the module that has none
# nearer (so above the file's own `module ... where` line it is the
# file's).  The nearest bound wins.  A definition with no type signature
# takes the bound of the module it is in, unless it is written on one
# line with `private` (`private 𝒢 = ...`), which a bound may sit above.
# The time read is the one Agda's profile prints for the definition's
# qualified name, which the script derives from the source: the file's
# module name, the modules around the definition by their indentation (an
# anonymous one is `_`, as Agda prints it), and the definition's name.
# `private`, `opaque`, `abstract` and `instance` blocks add nothing to a
# name.
#
# The rules, each of which prints the file it concerns, as follows:
#
#   +  a definition whose time exceeds its bound fails
#      (`NAME: 1,234 ms, over its bound of 200 ms`);
#   +  the profile lists a definition only if it took about 10 ms or more,
#      so a definition it does not list took less, is within any bound,
#      and is not missing;
#   +  a definition of the module that the profile lists and that has no
#      bound fails (`NAME: 34 ms, with no bound`), so a new probe cannot
#      go unguarded, and a name this script derived wrongly cannot pass
#      for a fast probe;
#   +  a bound with no declaration after it fails (`line N: a bound with
#      no declaration after it`), and so does one that is not a number of
#      milliseconds (`line N: a bound that is not a number of ms`);
#   +  a module that Agda does not check fails (`Agda exited with status
#      N`), and so does a run that printed no profile (`no profile: Agda
#      did not check the module`): the script removes the module's
#      interface file first, since Agda prints no times for a module it
#      only loads.
#
# Every bound is multiplied by PROBE_SCALE (default 1; a decimal), so a
# slower machine can loosen all of them at once, and 0 makes every listed
# definition fail, which is how the cases prove that a real profile is
# read.  --report prints every listed time beside its bound and fails only
# where Agda does; --bounds reads the bounds and runs no Agda, so the
# check without Agda can refuse a malformed or dangling one.  With
# PROBE_PRINT=1 the guard prints the listed times as a report does and
# still holds each to its bound, so that a run's log keeps them.
# Variables: AGDA (default agda), PROBE_TIME (the timeout of one module in
# seconds, default 900), PROBE_HEAP (default 4G), PROBE_BUILD (the
# directory of the interface files, default _build).
#
# scripts/test-check-probe-times.sh holds the cases.  It prints each
# failure and exits 1, or prints a one-line summary and exits 0; a
# directory with no probe modules exits 2.
set -u
report=0
only_bounds=0
case "${1:-}" in
  --report) report=1; shift ;;
  --bounds) only_bounds=1; shift ;;
esac
DIR=${1:-probes}
[ "$#" -gt 0 ] && shift
AGDA=${AGDA:-agda}
PROBE_TIME=${PROBE_TIME:-900}
PROBE_HEAP=${PROBE_HEAP:-4G}
PROBE_SCALE=${PROBE_SCALE:-1}
PROBE_BUILD=${PROBE_BUILD:-_build}
# Whether to print each listed time: in a report, or when asked.
show=$report
[ "${PROBE_PRINT:-0}" = 1 ] && show=1

# The bounds of a module, one line per definition: "B NAME MS LINE", MS
# being `none` where no bound reaches the definition; "M NAME MS" for the
# file's module and each module in it, with the bound that reaches its
# definitions; and "E LINE MESSAGE" for a bound that is malformed or
# dangling.  The program reads bytes (LC_ALL=C), so that every awk reads a
# module alike, whatever the locale: a bracket expression that held a
# character of several bytes would match its first byte under some.
bounds() {
  LC_ALL=C awk '
    function indent(s) { match(s, /^ */); return RLENGTH }
    function flush_pending(    ) {
      if (pending != "") { print "E", pline, "a bound with no declaration after it"; pending = "" }
    }
    # The bound of the innermost module around a declaration at indent k.
    function inherited(k,    i, b) {
      b = filebound
      for (i = 1; i <= depth; i++) if (mind[i] < k && mbound[i] != "") b = mbound[i]
      return b
    }
    function qualified(k, name,    i, q) {
      q = filemod
      for (i = 1; i <= depth; i++) if (mind[i] < k) q = q "." mname[i]
      return q "." name
    }
    BEGIN { filebound = ""; pending = ""; depth = 0 }
    /^[[:space:]]*$/ { flush_pending(); next }
    /^ *-- bound:/ {
      flush_pending()
      s = $0; sub(/^ *-- bound: */, "", s)
      if (s ~ /^[0-9][0-9,]* ms *$/) { sub(/ ms *$/, "", s); gsub(/,/, "", s); pending = s; pline = NR }
      else print "E", NR, "a bound that is not a number of ms"
      next
    }
    /^ *--/ { next }
    {
      k = indent($0); line = substr($0, k + 1)
      if (line ~ /^(module|record) +[^ ]+/ && line !~ /^module +[^ ]+ +=/) {
        split(line, w, / +/); name = w[2]
        if (filemod == "" && w[1] == "module" && k == 0) {
          filemod = name; filebound = pending; pending = ""
          print "M", filemod, (filebound == "" ? "none" : filebound)
          next
        }
        while (depth > 0 && mind[depth] >= k) depth--
        b = pending != "" ? pending : inherited(k)
        depth++; mind[depth] = k; mname[depth] = name; mbound[depth] = pending; pending = ""
        print "M", qualified(k, name), (b == "" ? "none" : b)
        next
      }
      while (depth > 0 && mind[depth] >= k) depth--
      if (line ~ /^private +[^ ]+ += /) {
        split(line, w, / +/)
        b = pending != "" ? pending : inherited(k)
        print "B", qualified(k, w[2]), (b == "" ? "none" : b), NR
        pending = ""
        next
      }
      if (line ~ /^[^ ]+ +: / || line ~ /^[^ ]+ +:$/) {
        split(line, w, / +/); name = w[1]
        if (name !~ /^(open|import|field|private|opaque|abstract|instance|infix|infixl|infixr|variable|unfolding|constructor|syntax|data|pattern)$/ && name !~ /^[({.]/ && name != "→") {
          b = pending != "" ? pending : inherited(k)
          print "B", qualified(k, name), (b == "" ? "none" : b), NR
          pending = ""
          next
        }
      }
      flush_pending()
    }
    END { flush_pending() }' "$1"
}

failures=0
fail() { echo "$1: $2"; failures=$((failures + 1)); }

# A number of milliseconds with its thousands separated, as Agda prints it.
commas() {
  awk -v n="$1" 'BEGIN { s = sprintf("%d", n); while (s ~ /[0-9][0-9][0-9][0-9]/) sub(/[0-9][0-9][0-9]($|,)/, ",&", s); print s }'
}

modules=()
if [ "$#" -gt 0 ]; then
  modules=("$@")
else
  while IFS= read -r m; do modules+=("$m"); done \
    < <(find "$DIR" -name '*.agda' | LC_ALL=C sort)
fi
[ "${#modules[@]}" -gt 0 ] || { echo "probe-times: no probe modules under $DIR" >&2; exit 2; }

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
listed=0
bounded=0

for m in "${modules[@]}"; do
  table=$(bounds "$m")
  while read -r _ line message; do
    [ -n "$line" ] && fail "$m" "line $line: $message"
  done < <(printf '%s\n' "$table" | awk '$1 == "E"')
  bounded=$((bounded + $(printf '%s\n' "$table" | awk '$1 == "B" && $3 != "none"' | grep -c .)))
  [ "$only_bounds" -eq 1 ] && continue

  # Agda prints no times for a module whose interface it loads.
  find "$PROBE_BUILD" -name "$(basename "${m%.agda}").agdai" -delete 2>/dev/null
  out="$work/out"
  timeout "$PROBE_TIME" "$AGDA" +RTS "-M$PROBE_HEAP" -RTS --profile=definitions \
    -i "$DIR" "$m" > "$out" 2>&1
  status=$?
  if [ "$status" -ne 0 ]; then
    fail "$m" "Agda exited with status $status"
    grep -v '^ *Checking ' "$out" | head -20 | sed 's/^/      /'
    continue
  fi
  # Agda says `Checking NAME (FILE).` of a module it checks, and prints
  # `Total` at the head of a profile.
  modname=$(awk '/^module +[^ ]+ +where/ { print $2; exit }' "$m")
  if ! grep -qE "^ *Checking $modname " "$out" \
     || ! grep -qE '^Total +[0-9][0-9,]*ms' "$out"; then
    fail "$m" "no profile: Agda did not check the module"
    continue
  fi

  # The profile's rows for this module, "NAME MS", then each against its bound.
  rows=$(awk -v p="$modname." 'index($1, p) == 1 && $NF ~ /^[0-9][0-9,]*ms$/ {
           t = $NF; sub(/ms$/, "", t); gsub(/,/, "", t); print $1, t }' "$out")
  while read -r name ms; do
    [ -n "$name" ] || continue
    listed=$((listed + 1))
    bound=$(printf '%s\n' "$table" | awk -v n="$name" '$1 == "B" && $2 == n { print $3; exit }')
    # A definition with no signature takes the bound of the module it is in.
    [ -n "$bound" ] || bound=$(printf '%s\n' "$table" | awk -v n="$name" '
      $1 == "M" && index(n, $2 ".") == 1 && length($2) > best { best = length($2); b = $3 }
      END { print b }')
    shown=$(commas "$ms")
    if [ -z "$bound" ] || [ "$bound" = none ]; then
      [ "$show" -eq 1 ] && printf '%-60s %8s ms   no bound\n' "$name" "$shown"
      [ "$report" -eq 1 ] || fail "$m" "$name: $shown ms, with no bound"
      continue
    fi
    over=$(awk -v t="$ms" -v b="$bound" -v s="$PROBE_SCALE" 'BEGIN { print (t > b * s) ? 1 : 0 }')
    [ "$show" -eq 1 ] && printf '%-60s %8s ms   bound %s ms%s\n' "$name" "$shown" \
      "$(commas "$bound")" "$( [ "$over" -eq 1 ] && echo '   OVER' )"
    if [ "$report" -eq 0 ] && [ "$over" -eq 1 ]; then
      fail "$m" "$name: $shown ms, over its bound of $(commas "$bound") ms$(
        [ "$PROBE_SCALE" = 1 ] || echo " times $PROBE_SCALE")"
    fi
  done <<< "$rows"
  [ "$show" -eq 1 ] && printf '%-60s %8s ms   total\n' "$modname" \
    "$(awk '$1 == "Total" { t = $2; sub(/ms$/, "", t); print t; exit }' "$out")"
done

if [ "$failures" -gt 0 ]; then
  echo "probe-times: $failures problems in ${#modules[@]} probe modules"
  exit 1
fi
if [ "$only_bounds" -eq 1 ]; then
  echo "probe-times: ${#modules[@]} probe modules, $bounded definitions with a bound, each bound well formed"
  exit 0
fi
if [ "$report" -eq 1 ]; then
  echo "probe-times: ${#modules[@]} probe modules, $listed definitions listed (a report: no time was held to its bound)"
  exit 0
fi
echo "probe-times: ${#modules[@]} probe modules, $bounded definitions with a bound, $listed listed by the profile, each within its bound"
