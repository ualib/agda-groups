<!-- File: scripts/README.md -->

# scripts/

The repository's scripts, as follows:

+  `check-safety.sh`, the options check (`make safety`): every module
   under `src/` carries `--without-K --exact-split --safe` as its one
   OPTIONS pragma, and its code holds no postulate and no pragma that
   switches a check off; the library file adds no flags.  Its header
   states the rules and how it reads a module.
+  `test-check-safety.sh`, the cases of that check (`make safety-test`):
   modules that it must pass, and modules that it must fail with a named
   message.
+  `check-barrels.sh`, the barrel check (`make barrels`): no module under
   `src/` but a barrel imports a barrel, of this library or of the pinned
   Agda Universal Algebra Library, whose sources it reads from
   `$ALGEBRAS/src`.  Its header states what a barrel is and how it reads
   a module.
+  `test-check-barrels.sh`, the cases of that check (`make
   barrels-test`), in the same form.
+  `check-probe-times.sh`, the guard on the probes' times (`make
   probe-times`; `make probe-report` prints the times and fails only
   where Agda does): each probe module of `probes/` under Agda's
   `--profile=definitions`, and each definition's time against the
   bound written beside it (`-- bound: N ms`).  Its header states the
   rules and how it derives a definition's name.
+  `test-check-probe-times.sh`, the cases of that guard (`make
   probe-times-test`), in the same form, with a stand-in for Agda, so
   that they run in the shell without it.
