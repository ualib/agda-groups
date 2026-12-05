#!/usr/bin/env bash
# File: scripts/check-barrels.sh
#
# The barrel rule (CONTRIBUTING.md, "Name and place"): a module of this
# library that is not a barrel imports no barrel, of this library or of the
# Agda Universal Algebra Library, and imports each name from the module that
# declares it instead.  A barrel may import barrels, since that is
# organization, and the generated aggregator, EverythingGroups.agda at the
# top of the directory, is exempt.
#
#   bash scripts/check-barrels.sh [src [ALGEBRAS_SRC]]
#
# ALGEBRAS_SRC is the source directory of the pinned Agda Universal Algebra
# Library: `make barrels` passes $(ALGEBRAS)/src, which is agda-algebras'
# package (or the checkout AGDA_ALGEBRAS_DIR names) in the default shell and
# the flake input's store path in the lean one.  The check needs no Agda.
#
# A barrel is what that library's style guide ("Barrels and slow modules")
# and its gate (scripts/python/barrels.py) call one: a module that defines
# nothing.  Once its comments and pragmas are set aside, its code is module
# headers (its own, and perhaps `module _ {α : Level} where` around an
# import that needs a parameter) whose telescopes only bind, import
# statements and `open` statements, with at least one import; no other code
# shares a statement's line.  So a barrel is found by the shape of its code,
# not by `public`: a module that imports others with a plain `open import`
# and re-exports nothing is a barrel too, and costs its importers the same.
# A module with no import is not a barrel, whatever it opens.
#
# A statement begins a line with `open import`, `import` or `open`, and
# continues, as Agda's layout rule and barrels.py have it, over every later
# line indented past its first column, blank lines between included, and,
# with no blank line between, over a line inside a clause list still open
# or one that begins with `using`, `renaming`, `hiding`, `public` or `as`.
# Its `;`-separated pieces at bracket depth 0 are read one by one.  An
# `import` that begins no statement (`private open import M`, say) would
# be an import the check cannot see, so it fails.
#
# It reads a module as scripts/check-safety.sh does, which reads it as the
# pinned Agda 2.9.0 does: in a literate Markdown module, the code is what
# lies in the code blocks, those inside HTML comments included; in the code
# it skips block and line comments and pragmas, and reads string and
# character literals whole.  A plain .agda module is code throughout.
#
# Each failure prints the file and the line of the import, and the check
# exits 1; a clean run prints a one-line summary and exits 0.  It exits 2,
# checking nothing, when either directory holds no modules, or when a
# module's header names another module than its path under the directory
# does, so that a directory given one level too high cannot pass vacuously.
# A trailing slash on either directory is ignored.
# scripts/test-check-barrels.sh holds the cases.
#
# The lexer below is check-safety.sh's, emitting blanks where that one
# emits pragma records: a change to how either reads a comment, a pragma
# or a string belongs in both.
set -u
# strip DIR: DIR without trailing slashes.
strip() { local d=$1; while [ "${#d}" -gt 1 ] && [ "${d%/}" != "$d" ]; do d=${d%/}; done; printf '%s' "$d"; }
DIR=$(strip "${1:-src}")
ALGEBRAS_SRC=$(strip "${2:-}")
AGGREGATOR="$DIR/EverythingGroups.agda"

[ -n "$ALGEBRAS_SRC" ] && [ -d "$ALGEBRAS_SRC" ] || {
  echo "barrels: no agda-algebras sources at '${ALGEBRAS_SRC}' (run under nix develop, or pass the directory)" >&2
  exit 2
}

# scan ROOT TAG FILE...: one record per line for each module, as follows:
#   S TAG NAME SHAPE FILE   its shape: barrel, header-only or module;
#   I TAG NAME LINE TARGET  an import statement (import or open import);
#   X TAG NAME LINE FILE    an `import` that begins no statement;
#   E TAG NAME HEADER FILE  a module whose header names HEADER, not NAME.
scan() {
  local root=$1 tag=$2
  shift 2
  awk -v root="$root/" -v tag="$tag" -v q="'" '
    function tokstart(s, i) { return i == 1 || substr(s, i - 1, 1) ~ /[[:space:].;{}()@"]/ }
    function foreign(    t) {
      t = substr(ptext, 5)
      return match(t, /^[[:space:]]*(COMPILE|FOREIGN)([[:space:]]|$)/)
    }
    function closes(s, i, len) {
      if (!foreign()) return 1
      return (i == 1 || substr(s, i - 1, 1) ~ /[[:space:]]/) && (i + 3 > len || substr(s, i + 3, 1) ~ /[[:space:]]/)
    }
    # The line with its comments, pragmas and the contents of its string
    # and character literals replaced by spaces.
    function lex(s,    i, len, c, c2, c3, step, out) {
      len = length(s); i = 1; out = ""
      while (i <= len) {
        c = substr(s, i, 1); c2 = substr(s, i, 2); c3 = substr(s, i, 3)
        if (instr) {
          step = 1
          if (ingap) { if (c == "\\") ingap = 0 }
          else if (c == "\\") { step = 2; if (i == len || substr(s, i + 1, 1) ~ /[[:space:]]/) ingap = 1 }
          else if (c == del) instr = 0
          if (strpragma) { ptext = ptext substr(s, i, step); out = out sprintf("%" step "s", "") }
          else out = out (instr ? sprintf("%" step "s", "") : c)
          i += step; continue
        }
        if (depth > 0) {
          if (c2 == "{-") { depth++; i += 2; out = out "  " } else if (c2 == "-}") { depth--; i += 2; out = out "  " } else { i++; out = out " " }
          continue
        }
        if (inpragma) {
          if (c3 == "#-}" && closes(s, i, len)) { inpragma = 0; i += 3; out = out "   " }
          else {
            if (c == "\"" && !foreign()) { instr = 1; del = c; ingap = 0; strpragma = 1 }
            ptext = ptext c; i++; out = out " "
          }
          continue
        }
        if (c3 == "{-#") { inpragma = 1; ptext = "{-# "; i += 3; out = out "   "; continue }
        if (c2 == "{-")  { depth = 1; i += 2; out = out "  "; continue }
        if (c2 == "--" && tokstart(s, i)) break
        if (c == "\"" || (c == q && tokstart(s, i))) {
          instr = 1; del = c; ingap = 0; strpragma = 0; i++; out = out c; continue
        }
        out = out c; i++
      }
      if (inpragma) ptext = ptext " "
      gsub(/⦃/, "{", out); gsub(/⦄/, "}", out)
      return out
    }
    function trim(s) { sub(/^[[:space:]]+/, "", s); sub(/[[:space:]]+$/, "", s); return s }
    function indent(s) { match(s, /^[ \t]*/); return RLENGTH }
    function blank(s) { return s ~ /^[[:space:]]*$/ }
    # Does s begin with the word w, followed by a delimiter or the end?
    function word(s, w) {
      return substr(s, 1, length(w)) == w && (length(s) == length(w) || substr(s, length(w) + 1, 1) ~ /[[:space:](){};]/)
    }
    function hasimport(s,    n, t, k) {
      n = split(s, t, /[[:space:](){};]+/)
      for (k = 1; k <= n; k++) if (t[k] == "import") return 1
      return 0
    }
    function stmtstart(s) {
      s = trim(s)
      if (match(s, /^open[[:space:]]+import/) && word(substr(s, RSTART + RLENGTH - 6), "import")) return 1
      return word(s, "import") || word(s, "open")
    }
    function clausecont(s) {
      s = trim(s)
      return word(s, "using") || word(s, "renaming") || word(s, "hiding") || word(s, "public") || word(s, "as")
    }
    function parendepth(s,    a, b) { a = gsub(/\(/, "(", s); b = gsub(/\)/, ")", s); return a - b }
    function continues(text, col, gap, nxt) {
      if (indent(nxt) > col) return 1
      return !gap && (parendepth(text) > 0 || clausecont(nxt))
    }
    # One piece of a statement: an import (recorded), an open, or other code.
    function piece(p, line,    kw, rest) {
      p = trim(p); gsub(/[[:space:]]+/, " ", p)
      if (!stmtstart(p)) {
        others++
        if (hasimport(p)) print "X", tag, name, line, file
        return
      }
      if (match(p, /^open import/)) kw = "import"
      else if (word(p, "import")) kw = "import"
      else kw = "open"
      rest = p; sub(/^open /, "", rest); if (kw == "import") sub(/^import/, "", rest)
      rest = trim(rest)
      if (!match(rest, /^[^[:space:](){};]+/)) { print "X", tag, name, line, file; return }
      if (kw == "import") { nimports++; print "I", tag, name, line, substr(rest, 1, RLENGTH) }
    }
    # Split a statement at the semicolons at bracket depth 0.
    function pieces(text, line,    i, c, d, cur) {
      d = 0; cur = ""
      for (i = 1; i <= length(text); i++) {
        c = substr(text, i, 1)
        if (c ~ /[\(\[{]/) d++
        else if (c ~ /[\)\]}]/) d--
        if (c == ";" && d == 0) { if (trim(cur) != "") piece(cur, line); cur = "" }
        else cur = cur c
      }
      if (trim(cur) != "") piece(cur, line)
    }
    # The index just past the bracket group opening s, or 0.
    function balanced(s,    i, c, d) {
      d = 0
      for (i = 1; i <= length(s); i++) {
        c = substr(s, i, 1)
        if (c ~ /[\(\[{]/) d++
        else if (c ~ /[\)\]}]/) { d--; if (d == 0) return i + 1 }
      }
      return 0
    }
    function bindsonly(t,    k) {
      t = trim(t)
      while (t != "") {
        if (substr(t, 1, 1) ~ /[\({]/) {
          k = balanced(t); if (!k) return 0
          t = trim(substr(t, k)); continue
        }
        if (!match(t, /^[^[:space:](){};]+/)) return 0
        if (substr(t, 1, RLENGTH) ~ /:|=|→|->/) return 0
        t = trim(substr(t, RLENGTH + 1))
      }
      return 1
    }
    # Is r nothing but module headers whose telescopes only bind?
    function headersonly(r,    i, at) {
      r = trim(r)
      while (r != "") {
        if (!word(r, "module")) return 0
        r = trim(substr(r, 7))
        if (!match(r, /^[^[:space:](){};]+/)) return 0
        r = substr(r, RLENGTH + 1)
        at = 0
        for (i = 1; i <= length(r) - 4; i++)
          if (substr(r, i, 5) == "where" && (i == 1 || substr(r, i - 1, 1) ~ /[[:space:](){};]/) && (i + 5 > length(r) || substr(r, i + 5, 1) ~ /[[:space:](){};]/)) { at = i; break }
        if (!at || !bindsonly(substr(r, 1, at - 1))) return 0
        r = trim(substr(r, at + 5))
      }
      return 1
    }
    function start(f) {
      file = f; name = f
      if (substr(name, 1, length(root)) == root) name = substr(name, length(root) + 1)
      literate = name ~ /\.lagda\.md$/
      sub(/\.lagda\.md$/, "", name); sub(/\.agda$/, "", name); gsub(/\//, ".", name)
      state = ""; depth = 0; instr = 0; inpragma = 0; n = 0
      split("", code); split("", used)
    }
    function finish(    i, j, k, m, col, text, residual, shape, h) {
      others = 0; nimports = 0
      # The first module header is the top-level one, which Agda requires
      # to name the module as its path does.
      for (i = 1; i <= n; i++) {
        h = trim(code[i])
        if (!word(h, "module")) continue
        h = trim(substr(h, 7))
        if (match(h, /^[^[:space:](){};]+/) && substr(h, 1, RLENGTH) != name && substr(h, 1, RLENGTH) != "_")
          print "E", tag, name, substr(h, 1, RLENGTH), file
        break
      }
      for (i = 1; i <= n; i++) {
        if (!stmtstart(code[i])) continue
        text = code[i]; col = indent(code[i]); j = i
        while (1) {
          k = j + 1
          while (k <= n && blank(code[k])) k++
          if (k <= n && continues(text, col, k > j + 1, code[k])) {
            for (m = j + 1; m <= k; m++) text = text "\n" code[m]
            j = k
          } else break
        }
        for (m = i; m <= j; m++) used[m] = 1
        pieces(text, i)
        i = j
      }
      residual = ""
      for (i = 1; i <= n; i++) {
        if (used[i] || blank(code[i])) continue
        residual = residual "\n" code[i]
        if (hasimport(code[i])) print "X", tag, name, i, file
      }
      shape = (headersonly(residual) && others == 0) ? (nimports ? "barrel" : "header-only") : "module"
      print "S", tag, name, shape, file
    }
    FNR == 1 { if (NR > 1) finish(); start(FILENAME) }
    {
      n = FNR
      if (literate) {
        if (state == "" && /```(agda)?[[:space:]]*$/) { state = "code"; code[n] = ""; next }
        if (state == "" && /^[[:space:]]*```[a-zA-Z0-9-]*[[:space:]]*$/) { state = "other"; code[n] = ""; next }
        if (state != "" && /^[[:space:]]*```[[:space:]]*$/) { state = ""; code[n] = ""; next }
        if (state != "code") { code[n] = ""; next }
      }
      code[n] = lex($0)
    }
    END { if (NR > 0) finish() }' "$@"
}

modules() { find "$1" \( -name '*.lagda.md' -o -name '*.agda' \) | LC_ALL=C sort; }

ours=()
while IFS= read -r m; do
  [ "$m" = "$AGGREGATOR" ] || ours+=("$m")
done < <(modules "$DIR")
[ "${#ours[@]}" -gt 0 ] || { echo "barrels: no modules under $DIR" >&2; exit 2; }
theirs=()
while IFS= read -r m; do theirs+=("$m"); done < <(modules "$ALGEBRAS_SRC")
[ "${#theirs[@]}" -gt 0 ] || { echo "barrels: no modules under $ALGEBRAS_SRC" >&2; exit 2; }

records=$( { scan "$DIR" ours "${ours[@]}"; scan "$ALGEBRAS_SRC" algebras "${theirs[@]}"; } )

printf '%s\n' "$records" | awk -v dir="$DIR" -v alg="$ALGEBRAS_SRC" '
  function plural(k, w) { return k " " w (k == 1 ? "" : "s") }
  $1 == "E" {
    print "barrels: " $5 " declares the module " $4 ", but its path under " ($2 == "ours" ? dir : alg) " names " $3 "; is that the source directory?" > "/dev/stderr"
    wrong++
  }
  $1 == "S" { shape[$3] = $4; file[$3] = $5; if ($2 == "ours") { n++; if ($4 == "barrel") b++ } }
  $1 == "I" && $2 == "ours" { imp[++k] = $3 SUBSEP $4 SUBSEP $5 }
  $1 == "X" && $2 == "ours" { print $5 ": line " $4 ": an import this check does not read as a statement (begin a line with it)"; failures++ }
  END {
    if (wrong) exit 2
    for (i = 1; i <= k; i++) {
      split(imp[i], f, SUBSEP)
      if (shape[f[1]] != "barrel" && shape[f[3]] == "barrel") {
        print file[f[1]] ": line " f[2] ": imports the barrel " f[3] "; import the module that declares each name instead"
        failures++
      }
    }
    if (failures) { print "barrels: " plural(failures, "problem") " in " plural(n, "module"); exit 1 }
    print "barrels: " plural(n, "module") ", " (b + 0) " of them barrels; no other module imports a barrel"
  }'
