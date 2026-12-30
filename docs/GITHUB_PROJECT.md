<!-- File: docs/GITHUB_PROJECT.md -->
<!--
The plan of agda-groups, a library of finite group theory in Agda, in the
github-project plan format.  Prose outside the marked regions is
hand-edited.  The issue listings between the BEGIN GENERATED and END
GENERATED markers hold the proposed issue bodies until `make populate`
creates the issues; after that, `make update` regenerates them from GitHub,
and an issue's body is edited on GitHub.  The engine reads
`### Milestone N: Title` headings, `- ` bullets in the Labels section, and
`**Labels**:` lines; everything else is prose.  The per-milestone graphs
and the order of work are hand-written, and `make update` never touches
them.
-->

# agda-groups: finite group theory in Agda

**Project Title**: agda-groups, a library of finite group theory on the
Agda Universal Algebra Library

**Repository**: `ualib/agda-groups`

---

## Summary

agda-groups is a library of finite group theory in Agda, on the group
theory of the Agda Universal Algebra Library (`ualib/agda-algebras`), as
`ualib/agda-lattices` is a library of lattice theory on it.  agda-algebras
develops groups as algebras of a signature: subgroups and their lattice,
cosets, conjugation, normal subgroups as congruences, minimal normal
subgroups, complements and permuting subgroups, Dedekind's rule,
centralizers, commutators, G-sets and the regular and coset actions,
products, wreath products, simple groups, and groups given by their tables.
It has no Lagrange's theorem, no class equation, and neither Cauchy's
theorem nor Sylow's (a search of its `master` of 2026-11-25).  This library
imports those modules and adds the counting of finite group theory and the
theorems that rest on it: finite groups and the orders of their subgroups;
Lagrange's theorem, the orbit-stabilizer theorem, the product formula and
the class equation; Cauchy's theorem, the center of a p-group and Sylow's
three theorems in full; and a first set of further textbook results.
Every module is checked under `--without-K --exact-split --safe`, with no
postulate.

Six milestones: the repository and its toolchain (M1); finite groups and
counting, beginning with the decision on how a finite group and its
subgroups are represented (M2); cosets, actions and quotients (M3);
p-groups and Sylow's theorems (M4); further textbook results (M5); and the
release (M6).

---

## Scope and decisions

+  **On agda-algebras' group theory, not beside it**.  The library imports
   agda-algebras' group modules (`Classical.Structures.Group` and its
   submodules, `Classical.Bundles.Group`, `Setoid.Algebras.Finite` and the
   examples of `Examples.Classical.Groups`) and adds what they lack; it
   neither copies nor moves them, since other libraries import them too.
   Whether some of them move here later is a decision for an ADR after the
   first release.
+  **The toolchain** (William, 2026-11-25).  Agda 2.9.0 and agda-stdlib
   2.4.1, both from agda-algebras' own flake, at a commit of its `master`
   at or after `66c324f8`, the merge that moved it to those releases;
   pinned by agda-algebras' release once one exists on them.  Every module
   carries `--without-K --exact-split --safe` and no module has a
   postulate; an options check enforces both (M1-1).  The library does not
   depend on agda-lattices.
+  **One notion of finite group**.  The representation of a finite group
   and of its subgroups is decided once, in ADR 0001 (M2-1): groups whose
   elements can be enumerated and compared, and subgroups that are
   decidable, so that their orders can be counted.  Every later issue
   states its types over it, which is why it comes first.
+  **Two rules for the types of subgroups**.  Under `--without-K --safe`,
   two subgroups with the same elements are not propositionally equal, so
   an equality of subgroups is stated as a pair of inclusions (`≐`), which
   a finite group decides.  A premise that ends in a disjunction about
   every subgroup that is a predicate proves excluded middle, since such a
   subgroup can be built from an arbitrary proposition, so such a premise
   carries a witness instead: "a subgroup between H and K that holds an
   element outside H contains K".  The library's subgroups are decidable
   (ADR 0001), and a disjunction about every decidable subgroup proves no
   excluded middle, so a statement over them may end in one.  Every issue
   that states a type respects both rules.
+  **Results named as textbooks name them**.  Each issue states what it
   proves as a textbook states it and cites the result by its number in
   the books of the next section.  The main reference is Aschbacher's
   *Finite Group Theory* (William, 2026-11-26, replacing the deferral to
   M6-1 of 2026-11-25; recorded in ADR 0001), and a statements module
   names the results by it (as agda-lattices names those of Freese, Ježek
   and Nation).  A module cites first the book that states a result most
   clearly, and gives Aschbacher's number beside it (William,
   2026-12-04; `CONTRIBUTING.md` since 2026-12-28).
+  **Outside this plan**: Clifford's theorem, which is about modules over
   a field (Gorenstein 3.4.1), something neither library has yet
   (William, 2026-11-25).
+  **CI** (William, 2026-11-25).  The full check, `make check`, runs on
   GitHub's runners for every push to a pull request and to `main`, and a
   lean check without Agda runs beside it.  Both read the public Cachix
   cache `formalverification` and push nothing (M1-2).
+  **The rest** (William, 2026-11-25): the license is Apache-2.0, as
   ualib's other libraries have it; the modules are named `Groups.*`; and
   a documentation site like agda-lattices' comes with the release (M6-2).
+  **The plan is William's**: `make populate` and `make update` are his to
   run, or a session's at his word.

---

## Sources

Each issue cites a result by its number in the following books, read from
the books on 2026-11-25; a book that does not state a result is not cited
for it.

+  **Gorenstein**: D. Gorenstein, *Finite Groups*, 2nd ed., Chelsea, 1980.
   The book numbers a result inside a chapter as 2.1 and cites it from
   another chapter as 1.2.1, the form used here.
+  **Isaacs**: I. M. Isaacs, *Finite Group Theory*, Graduate Studies in
   Mathematics 92, American Mathematical Society, 2008.  The results of
   its appendix, The Basics, are numbered X.1, X.2, and so on.
+  **Aschbacher**: M. Aschbacher, *Finite Group Theory*, 2nd ed.,
   Cambridge Studies in Advanced Mathematics 10, Cambridge University
   Press, 2000.
+  **Kurzweil and Stellmacher**: H. Kurzweil and B. Stellmacher, *The
   Theory of Finite Groups: An Introduction*, Universitext, Springer, 2004.
+  **Rotman**: J. J. Rotman, *An Introduction to the Theory of Groups*, 4th
   ed., Graduate Texts in Mathematics 148, Springer, 1995.
+  **Cameron**: P. J. Cameron, *Permutation Groups*, London Mathematical
   Society Student Texts 45, Cambridge University Press, 1999.  Added for
   M5-5 (primitive groups, blocks and 2-homogeneity), whose numbers were
   read from the book on 2026-12-04; it leads that issue's citations,
   with Aschbacher's numbers beside them.
+  **Dixon**: J. D. Dixon, *Problems in Group Theory*, Blaisdell, 1967.
   Each chapter opens with the results it assumes, numbered 1.T.1, 1.T.2,
   and so on, and its problems are numbered 1.1, 1.2, and so on.  Added
   for M5-6 (factorizations of a finite group), whose numbers were read
   from the book on 2026-12-19; it leads that issue's citations where it
   states a result, with Aschbacher's numbers beside them.
+  **Kleidman and Liebeck**: P. Kleidman and M. Liebeck, *The Subgroup
   Structure of the Finite Classical Groups*, London Mathematical Society
   Lecture Note Series 129, Cambridge University Press, 1990.  Added for
   M5-7 (primitive prime divisors and Zsigmondy's theorem), whose numbers
   were read from the book on 2026-12-18; it leads that issue's
   citations.
+  **Huppert and Blackburn**: B. Huppert and N. Blackburn, *Finite Groups
   II*, Grundlehren der mathematischen Wissenschaften 242, Springer, 1982.
   A result is cited by chapter, section and number, as IX.8.3.  Added for
   M5-7, whose numbers were read from the book on 2026-12-18.
+  **Hungerford**: T. W. Hungerford, *Algebra*, Graduate Texts in
   Mathematics 73, Springer, 1974.  Added for M5-8 (the general linear
   groups), whose numbers were read from the book on 2026-12-19; it leads
   that issue's citations of the field and the determinant, as Rotman
   leads those of the groups.
+  **Wilson**: R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in
   Mathematics 251, Springer, 2009.  Added for M5-8, read on 2026-12-19.
+  **Rose**: J. S. Rose, *A Course on Group Theory*, Cambridge University
   Press, 1978.  Added for M5-8, read on 2026-12-19.
+  **Dixon and Mortimer**: J. D. Dixon and B. Mortimer, *Permutation
   Groups*, Graduate Texts in Mathematics 163, Springer, 1996.  Added for
   M5-8, read on 2026-12-19.

---

## Labels

- `milestone-1-toolchain` (0e8a16): Milestone 1: The repository and its toolchain.
- `milestone-2-finite-groups` (1d76db): Milestone 2: Finite groups and counting.
- `milestone-3-cosets-actions` (b60205): Milestone 3: Cosets and actions.
- `milestone-4-sylow` (d93f0b): Milestone 4: p-groups and Sylow's theorems.
- `milestone-5-further` (e99695): Milestone 5: Further textbook results.
- `milestone-6-release` (c5def5): Milestone 6: The release.
- `formalization` (6f42c1): Agda: statements and proofs checked under the library's flags.
- `design` (5319e7): A design decision, recorded in an ADR under docs/adr/.
- `documentation` (0075ca): Improvements or additions to documentation

---

## Milestones

### Milestone 1: The repository and its toolchain

**Description**:

The repository made an Agda library: a Nix dev shell with Agda 2.9.0,
agda-stdlib 2.4.1 and agda-algebras from agda-algebras' own flake, the
library file, an options check for the flags and against postulates,
`make check` and `make check-lean` (M1-1); CI, with the full check on every
pull request and on `main` and a lean check beside it (M1-2); and the
conventions file, `CITATION.cff` and agda-mcp (M1-3).

**Exit criterion**:

`nix develop --command make check` passes from a clean clone, and both
workflows pass on GitHub for a pull request and for `main`.

#### Dependencies among the issues

An arrow from A to B, here and in every graph below, means that B needs A.
M1-1 can start at once: agda-algebras moved to the released Agda 2.9.0 and
agda-stdlib 2.4.1 in its pull request 642, merged on 2026-11-24.

```mermaid
graph LR
  M1_1["M1-1 the dev shell, the options check and make check"]
  M1_2["M1-2 CI, full and lean"]
  M1_3["M1-3 the conventions file, CITATION.cff and agda-mcp"]
  M1_1 --> M1_2
  M1_1 --> M1_3
```

---

### Milestone 2: Finite groups and counting

**Description**:

The representation of a finite group and of its subgroups, decided in ADR
0001 after a full search of prior formalizations and a spike in Agda
(M2-1); counting on finite setoids: sizes, decidable subsets, bijections,
sums over a decidable partition, and that a one-to-one map from a finite
setoid to itself is onto (M2-2); finite groups, their decidable subgroups
and their orders, with agda-algebras' notions on them (M2-3); and the
groups given by tables, the cyclic and symmetric groups on `Fin n`, and
Cayley's theorem (M2-4).

**Exit criterion**:

ADR 0001 is accepted, and the orders of agda-algebras' worked examples and
of their subgroups are computed by Agda, under the flags with no postulate.

#### Dependencies among the issues

M2-1 needs the toolchain (M1-1).

```mermaid
graph LR
  M2_1["M2-1 ADR 0001, the representation"]
  M2_2["M2-2 finite setoids and counting"]
  M2_3["M2-3 finite groups, subgroups and orders"]
  M2_4["M2-4 table groups, Sym(n) and Cayley's theorem"]
  M2_1 --> M2_2
  M2_2 --> M2_3
  M2_3 --> M2_4
```

---

### Milestone 3: Cosets and actions

**Description**:

Cosets, the index and Lagrange's theorem (M3-1); actions of a finite group
on a finite setoid, orbits, stabilizers and the orbit-stabilizer theorem
(M3-2); the product formula and internal direct products (M3-3);
conjugation, normalizers, centralizers, the center, the subgroup generated
by a subset and the order of an element (M3-4); conjugacy classes and the
class equation (M3-5); and quotient groups with the correspondence theorem
(M3-6).

**Exit criterion**:

Each result is proved for every finite group under the flags with no
postulate, and cites its textbook source.

#### Dependencies among the issues

M3-1 needs the finite groups and their subgroups (M2-3).

```mermaid
graph LR
  M3_1["M3-1 cosets, the index and Lagrange's theorem"]
  M3_2["M3-2 actions, orbits and stabilizers"]
  M3_3["M3-3 products of subgroups"]
  M3_4["M3-4 normalizers, centralizers and generated subgroups"]
  M3_5["M3-5 the class equation"]
  M3_6["M3-6 quotient groups"]
  M3_1 --> M3_2
  M3_1 --> M3_3
  M3_1 --> M3_6
  M3_2 --> M3_4
  M3_4 --> M3_5
```

---

### Milestone 4: p-groups and Sylow's theorems

**Description**:

The fixed points of a p-group acting on a finite setoid, counted modulo p,
and the center of a nontrivial p-group (M4-1); Cauchy's theorem (M4-2);
Sylow's three theorems in full: existence, with every p-subgroup in a
Sylow p-subgroup (M4-3), conjugacy (M4-4), and the number of Sylow
p-subgroups (M4-5); and worked examples (M4-6).

**Exit criterion**:

Sylow's three theorems are proved for every finite group and every prime
under the flags with no postulate, and the numbers of Sylow subgroups of
the worked examples are computed by Agda.

#### Dependencies among the issues

M4-1 needs the actions, the center and the quotient groups (M3-2, M3-4,
M3-6); M4-2 needs the cyclic groups (M2-4); M4-3 needs the quotient groups
(M3-6); and M4-5 needs the product formula (M3-3).

```mermaid
graph LR
  M4_1["M4-1 fixed points modulo p and the center"]
  M4_2["M4-2 Cauchy's theorem"]
  M4_3["M4-3 Sylow's first theorem"]
  M4_4["M4-4 Sylow's second theorem"]
  M4_5["M4-5 Sylow's third theorem"]
  M4_6["M4-6 worked examples"]
  M4_1 --> M4_2
  M4_2 --> M4_3
  M4_3 --> M4_4
  M4_4 --> M4_5
  M4_5 --> M4_6
```

---

### Milestone 5: Further textbook results

**Description**:

Fixed-point-free automorphisms, Gorenstein's Theorem 10.1.2 (M5-1);
characteristic subgroups, and that an abelian minimal normal subgroup is
elementary abelian (M5-2); the commutator subgroup, perfect groups, and
that a nonabelian minimal normal subgroup is perfect (M5-3); and the
complements of an abelian normal subgroup and their 1-cocycles (M5-4).

**Exit criterion**:

Each result is proved for every finite group under the flags with no
postulate, and cites its textbook source.

#### Dependencies among the issues

M5-1 needs Sylow's second theorem (M4-4); M5-2 needs Cauchy's theorem
(M4-2); M5-3 needs the quotient groups (M3-6); and M5-4 needs only the
products of subgroups (M3-3), so it can start beside Milestone 4.

```mermaid
graph LR
  M5_1["M5-1 fixed-point-free automorphisms"]
  M5_2["M5-2 abelian minimal normal subgroups"]
  M5_3["M5-3 perfect groups"]
  M5_4["M5-4 complements and 1-cocycles"]
  M5_2 --> M5_3
```

---

### Milestone 6: The release

**Description**:

The README's account of the results with their sources, a module that
states each textbook result once, and the changelog (M6-1); the
documentation site (M6-2); and the first release, tagged and archived by
Zenodo with a DOI (M6-3).

**Exit criterion**:

`v0.1.0` is tagged on `main`, checks from a fresh clone and from its
archived copy, and its DOI is in `CITATION.cff` and the README.

#### Dependencies among the issues

M6-1 needs the results (M4-6, M5-1, M5-3, M5-4).

```mermaid
graph LR
  M6_1["M6-1 the README, the statements module and the changelog"]
  M6_2["M6-2 the documentation site"]
  M6_3["M6-3 the first release"]
  M6_1 --> M6_2
  M6_2 --> M6_3
```

---

### Milestone dependencies

Hand-written, as are the graphs above.  The toolchain (M1) comes first.
The finite groups (M2) come before everything that counts.  Cosets and
actions (M3) come before Sylow's theorems (M4), and the further results
(M5) need Cauchy's theorem and Sylow's second theorem, except M5-4, which
needs only the products of subgroups.  The release (M6) needs everything.

```mermaid
graph TD
  M1["M1: The repository and its toolchain"]
  M2["M2: Finite groups and counting"]
  M3["M3: Cosets and actions"]
  M4["M4: p-groups and Sylow's theorems"]
  M5["M5: Further textbook results"]
  M6["M6: The release"]
  M1 --> M2
  M2 --> M3
  M3 --> M4
  M4 --> M5
  M5 --> M6
```

### Order of work

+  **First**: `M1-1`, which can start now.
+  **Then the finite groups**, over which every later issue states its
   types: `M2-1` (ADR 0001), then `M2-2` and `M2-3`, in order, with `M1-2`
   and `M1-3` beside them.
+  **Then Lagrange's theorem and the orbit-stabilizer theorem**: `M3-1`,
   then `M3-2`, with `M3-3`, `M3-6` and `M2-4` beside `M3-2`.
+  **Then Sylow's theorems and fixed-point-free automorphisms**: `M3-4`,
   `M4-1`, `M4-2`, `M4-3`, `M4-4` and `M5-1`, in that order, with `M3-5`
   beside `M4-1` and `M4-5` after `M4-4`.
+  **Then the rest of Milestone 5 and the examples**: `M5-4` whenever
   `M3-3` is in; `M5-2` and then `M5-3` after `M4-2`; and `M4-6` after
   `M4-5`.
+  **Last, the release**: `M6-1`, `M6-2` and `M6-3`, in order.

---

## Issues

## Milestone 1: The repository and its toolchain

<!-- BEGIN GENERATED: milestone-1 -->

### Issue M1-1: The dev shell, the library file, the options check and make check (#2, closed)

**Labels**: `milestone-1-toolchain`

## Description

The repository holds its plan, its README and the roadmap engine.  This issue makes it an Agda library, as follows:

+  **The flake**.  Agda 2.9.0 and agda-stdlib 2.4.1 from the Agda environment that agda-algebras' flake exports (`packages.<system>.default`), with agda-algebras itself a flake input, pinned by `flake.lock` at a commit of its `master` at or after `66c324f8`, the merge of [agda-algebras#642], which moved it to the released Agda 2.9.0 and agda-stdlib 2.4.1 ([agda-algebras#597]); `nixpkgs` follows agda-algebras' pin.  The roadmap engine stays an input, as now.  As in the flake of [ualib/agda-deans-problem], which takes the same Agda environment, the shell copies the pinned agda-algebras sources to `.deps/` (Agda writes interface files beside a library, and the Nix store is read-only), writes a project-local `AGDA_DIR`, and puts on `PATH` an `agda` wrapper that sees the pinned libraries and nothing else.  That flake gets agda-algebras through agda-lattices; this one takes it directly, and the library does not depend on agda-lattices.  The flake's header says how it pins, as agda-algebras' header does.
+  **The library file**.  `agda-groups.agda-lib`, with `name: agda-groups`, `include: src` and `depend: standard-library-2.4 agda-algebras`, and a first module, `Groups`, with nothing in it but its header, so that the check has a module to check.  The `.gitignore` gains Agda's build products, `.agda/`, `.deps/` and the generated aggregator.
+  **The options check**.  Every `.agda` and `.lagda.md` module under `src/` opens with the options `--without-K --exact-split --safe`, and none has a `postulate` or a pragma that switches a check off; a module that breaks either rule fails the check, which names it.  The check has cases that must fail (a flag missing, an unsafe flag added, a postulate, a postulate in a code block of a literate module, a `TERMINATING` pragma) and cases that must pass (the word in prose or in a comment).  agda-lattices' `scripts/check-safety.sh` and `scripts/test-check-safety.sh` are the model: adapt them, or write the check in Python in the functional style of the github-project engine, with its tests, and say which and why.  agda-lattices lets a worked example add `--lossy-unification`, which `--safe` accepts; decide here whether this library does.
+  **The make targets**.  `make check`: the options check, then Agda on an aggregator that imports every module under `src/` (generated and gitignored), with a heap limit, then the plan's lint.  `make check-lean`: the options check, its cases and the plan's lint, with no Agda.  `make help` lists them beside the plan's targets.
+  **The README's section on checking the library**: the commands, and the lines that let Nix fetch the Agda from the public Cachix cache `formalverification` instead of building it, as agda-lattices' README gives them.

**Dependencies**: none in this plan (it starts from [agda-algebras#642], merged on 2026-11-24).

## Tasks

+  [ ] The flake and the library file, with Agda, agda-stdlib and agda-algebras from agda-algebras' flake
+  [ ] The options check and its cases
+  [ ] `make check` and `make check-lean`, and the README's section on checking

## Acceptance criteria

+  [ ] `nix develop --command make check` passes from a clean clone, and the options check fails on each of its failing cases
+  [ ] In the shell, `agda --version` reports 2.9.0, and the library file names agda-stdlib 2.4.1 and the pinned agda-algebras

[agda-algebras#597]: https://github.com/ualib/agda-algebras/issues/597

[agda-algebras#642]: https://github.com/ualib/agda-algebras/pull/642

[ualib/agda-deans-problem]: https://github.com/ualib/agda-deans-problem

---

### Issue M1-2: CI, with the full check on every pull request and on main, and a lean check (#3, closed)

**Labels**: `milestone-1-toolchain`

## Description

Two workflows replace the template's `ci.yml`, as follows (William's decision of 2026-11-25):

+  **The full check**.  `nix develop --command make check` on GitHub's runners for every push to a pull request and every push to `main`, in one job, as agda-lattices' `check.yml` runs it.  It reads the public Cachix cache `formalverification`, which holds the Agda that agda-algebras' CI built, and pushes nothing (`skipPush`, and no Cachix token in this repository).  An `actions/cache` entry keeps `_build/` and `.deps/` (the interface files of this library and of the agda-algebras modules it imports), keyed by `flake.lock` and the sources, so that a run after the first checks only what changed.
+  **The lean check**.  `make check-lean` (the options check, its cases and the plan's lint) on the same events, with no Agda, so that a missing pragma or a broken plan is reported in a minute.
+  **For both**.  A newer push cancels the run it supersedes.  A change that touches only Markdown, other than the plan file and literate Agda (`.lagda.md`), skips the full check; if the full check becomes a required status check, the skip is a condition on its job rather than a paths filter on the workflow, since a filtered workflow leaves a required check waiting.
+  **The template's scheduled `project-plan-update.yml`**, which reports when the plan has drifted from GitHub: kept or removed, and the issue says which.
+  Record on this issue each workflow's time, for a first run on a new `flake.lock` and for a run with the cache warm.

**Dependencies**: M1-1.

## Tasks

+  [ ] The full workflow, reading the cache, with the cache of interface files
+  [ ] The lean workflow, and the template's `ci.yml` removed
+  [ ] The scheduled plan check kept or removed, and the times recorded

## Acceptance criteria

+  [ ] Both workflows pass on GitHub for a pull request and for `main`
+  [ ] A module broken on purpose fails the full check on a pull request (a throwaway branch, closed after)
+  [ ] No store path of this repository is pushed to any cache

---

### Issue M1-3: The conventions file, CITATION.cff and agda-mcp (#4, closed)

**Labels**: `documentation`, `milestone-1-toolchain`

## Description

What a contributor reads before writing a module, and what a citation of the library needs, as follows:

+  **`CONTRIBUTING.md`**, after agda-lattices': how a contribution is checked; the layout (modules under `src/Groups/`, literate Agda in `.lagda.md` with front matter as agda-algebras' modules carry it); the flags and the options check; how a result is stated and cited (as a textbook states it, with its number in the books of the plan's [sources]); the representation of ADR 0001 (subgroups as decidable predicates, given by generators, with every certificate held in a record) and its two rules for the types of subgroups (an equality of subgroups as `≐`, a pair of inclusions; a disjunction about every subgroup only over decidable subgroups, and a witness in its place over predicates), each with its reason; that agda-algebras' modules are imported, never copied; and what happens to a pull request.
+  **`CITATION.cff`**, validated, with the license, the repository, an abstract and keywords, as agda-lattices' has them; the DOI waits for the release (M6-3).
+  **agda-mcp**, the Agda server for coding sessions, registered for this repository; its registration lives outside the repository.

**Dependencies**: M1-1.

## Tasks

+  [ ] `CONTRIBUTING.md`, with the two rules for the types of subgroups
+  [ ] `CITATION.cff`, validated
+  [x] agda-mcp registered

## Acceptance criteria

+  [ ] `CONTRIBUTING.md` and `CITATION.cff` on `main`, `CITATION.cff` passing its validator, and agda-mcp checking a module of the library

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M1-4: One module per small group, a lighter Groups.Tables.Basic, and the barrel rule (#37, closed)

**Labels**: `enhancement`, `milestone-1-toolchain`

## Description

agda-algebras is to have every module import each name from the module that defines it, never from a barrel, and to keep its barrels for organization and documentation ([agda-algebras#643]).  This library already does so: none of its 32 modules imports a barrel, its own or agda-algebras'.  But two of its modules define together things that their importers rarely need together, which costs the importers in the same way, and the rule is not yet checked here.  The changes are as follows:

+  **`Groups.Examples.Small`** defines V₄, ℤ₂, ℤ₃, ℤ₆, S₃ and A₅ from agda-algebras' examples, so a module that needs S₃ checks A₅ and its tables too, which agda-algebras marks heavy (`check-cost: heavy`).  Importing it checks 166 modules in an empty build today, and would still check 92 once agda-algebras' imports are precise, against 33 for agda-algebras' S₃ example alone.  In a downstream development that used only S₃, it accounted for 47 modules and 12.7 s of 33.9 s of module time, and a module of S₃'s own would save about 8.3 s of it, before agda-algebras' change and after.  The proposal: `Groups.Examples.Small` becomes a barrel over one module per group, keeping its prose and its place, and each importer imports the module of the group it uses.
+  **`Groups.Tables.Basic`** builds a group from its table (`FinGroup`, `onFin`, `fromEqs`), and also holds the module `Retabulation` (a finite group's table on `Fin |G|`, with its isomorphism onto G) and the module `TableGroup` (a table group from a faithful action, on agda-algebras' builder).  Only those two need agda-algebras' isomorphisms and table builder and this library's homomorphisms, among others: 6 modules and 1.3 s in that development, which used only the table construction.  The proposal: they move to modules of their own.
+  **The barrel rule in this library's checks**, stated as agda-algebras' gate states it, so that the library stays as it is.  The check needs no Agda, so it can run in the lean tier.

Once the interface files are prebuilt (M1-5), a downstream check loads these modules instead of checking them.  So the two splits matter most to whoever checks from source: this library's own sessions, a downstream pointed at a checkout, an agda-mcp load.  They are small changes, and they apply the same rule.

The figures were measured on 2026-11-30 at `70789b8` (agda-algebras at `66c324f8`): CPU seconds of `--profile=modules` runs of empty builds on one laptop, from the fastest of four runs (the others took 1.8 to 1.9 times as long throughout, with the same shares), with which modules each module uses read from `agda --html`.

**Dependencies**: none in this plan.

## Tasks

+  [ ] `Groups.Examples.Small` a barrel over one module per group, its prose kept, and its importers moved to the modules they use.
+  [ ] `Retabulation` and `TableGroup` moved out of `Groups.Tables.Basic`, and their importers moved.
+  [ ] The barrel rule in the checks, with cases, in the lean tier.
+  [ ] The costs measured before and after.

## Acceptance criteria

+  [ ] `make check` passes from an empty build.
+  [ ] A module that imports S₃'s module checks no A₅ module, and one that imports `Groups.Tables.Basic` no longer reaches `Retabulation` or `TableGroup`.
+  [ ] The barrel check fails on a module that imports a barrel.

[agda-algebras#643]: https://github.com/ualib/agda-algebras/issues/643

---

### Issue M1-5: Take agda-algebras prebuilt, and export this library with its interface files (#38, closed)

**Labels**: `enhancement`, `milestone-1-toolchain`

## Description

A fresh checkout of this library checks 161 agda-algebras modules before its own 33: 40.6 of the 56.4 s of `make check` (at `70789b8`, on 2026-11-30; two runs agreed).  agda-algebras is to export its library with its interface files, built in Nix and served from the Cachix cache `formalverification` ([agda-algebras#644]).  Then the dev shell can register that package in place of the `.deps/` copy of its sources, and a fresh checkout checks only this library's modules.  The same holds one level down, so this library exports its own package, built on agda-algebras', and CI pushes it to the same cache.

**William's decision of 2026-11-30**: the libraries' interface files are built in Nix and served from the Cachix cache.  For this repository, that changes [#3]'s "push nothing" for this one package.  CI pushes it on pushes to `main` only, with a Cachix token of this repository's own, which William adds as a repository secret; no session handles the token.

The points to settle are those of [agda-algebras#644], as follows:

+  **The dev shell** takes agda-algebras' package (the pin moved to a commit whose CI pushed it) and keeps `AGDA_ALGEBRAS_DIR` for a local checkout.  `check.yml` asks the cache for the package as it asks for the Agda, failing fast on a miss, and its `actions/cache` entry then keeps `_build/` alone.
+  **The package**: every module has its interface in it, built with no Agda option that a downstream check would not use, from a source filter of `src/` and the library file.
+  **CI**: the package built on every run, pushed on `main` only, and nothing else of this repository pushed.
+  **Pins downstream**: a downstream gets the cached package only if its derivation is the one CI built.  A downstream whose flake makes this flake's `agda-algebras` follow its own gets it only while the two pins agree, and the README says so.

**Dependencies**: none in this plan; it starts once [agda-algebras#644] has merged.

## Tasks

+  [ ] The dev shell on agda-algebras' package, with `check.yml`'s cache check and cache entry.
+  [ ] This library's package, and a test that a downstream module loads it and writes nothing.
+  [ ] CI: the package built, and pushed on `main` once William has added the token.
+  [ ] The README: how a downstream flake uses the package, with its build time and size recorded here.

## Acceptance criteria

+  [ ] A fresh checkout's `make check` checks no agda-algebras module.
+  [ ] After a push to `main`, this library's package is in `formalverification`, and nothing else of this repository is.
+  [ ] A scratch downstream module that imports `Groups.Finite.Group` checks against both packages with no library module checked.

[#3]: https://github.com/ualib/agda-groups/issues/3
[agda-algebras#644]: https://github.com/ualib/agda-algebras/issues/644

---

### Issue M1-6: Every concrete group under the probes of M2-6, and a guard on their times in the check (#59, closed)

**Labels**: `enhancement`, `milestone-1-toolchain`

## Description

[#58] measures what a lemma costs when it is applied in Sym(n) or in a subgroup of it taken as a group: two spellings of one product, compared by unfolding, at up to 18.6 s for a product of five factors.  Only those two constructions were measured.  This library builds other groups whose elements or operations a comparison may read at length, and a slow comparison shows nowhere: the module checks, and only its time says so.  This issue runs the same probes over every construction, and puts their times under the check.

**The constructions**, at `cf8c969`, are as follows:

+  Sym(n) (`Groups.Permutations.Symmetric`) and a subgroup as a group (`Groups.Subgroups.Group`), measured in [#58];
+  a quotient group (`Groups.Homomorphisms.Quotients`);
+  the groups on `Fin n` of `Groups.Tables` (`Basic`, `TableGroup`, `Cyclic`, `Retabulation`), and the small groups of `Groups.Examples.Small`;
+  a subgroup as a group over each of these, since the constructions stack;
+  and, when they come, direct products and powers ([#41]), the units of ℤ/p (`Groups.Tables.Units`, [#52]), the general linear groups ([#53]) and the group of permutations of an action ([#55]).

**One observation that the audit should explain**.  A copy of this library's `asGroup` (in `Groups.Subgroups.Group`) whose module takes a `Group`, a predicate and a proof that it is a subgroup, where `AsGroup` takes a `FiniteGroup` and a `DecSubgroup`, has the same carrier, operations and laws.  At a subgroup of Sym(m), `three` takes 33.9 s and 7.7 GB in the copy, where the original, this library's own `asGroup`, takes 1.8 s; `two` takes 1.0 s in both (`Scratch.Copy` below, with `+RTS -M8G -RTS`; measured on 2026-12-18 with Agda 2.9.0, the standard library 2.4.1 and agda-algebras 3.0.0).  The cause was not found.  So the time of a construction depends on more than its carrier and its operations, and measuring each one is the only way to know it.

**The guard**.  A script that checks the probe modules with `--profile=definitions`, reads the time of each named probe, and fails when one exceeds its bound; and a `make` target for it, run by CI where the full check runs.  Each bound is the measured time with a margin, written beside its probe.

<details>
<summary><code>Scratch.Copy</code>: a copy of <code>asGroup</code> over a group and a predicate, with two of the probes</summary>

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

-- A copy of agda-groups' `asGroup` whose module takes a group, a predicate
-- and a proof that it is a subgroup, where `AsGroup` takes a finite group
-- and a decidable subgroup: the same carrier, operations and laws.

module Scratch.Copy where

open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( Σ ; _,_ ; proj₁ )
open import Function.Base                using  ( _∘_ )
open import Level                        using  ( 0ℓ )
open import Relation.Unary               using  ( Pred ; _∈_ )
import Relation.Binary.Construct.On as On

open import Classical.Structures.Group.Basic      using  ( Group ; module Group-Op ; setoidEqsToGroup )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] ; 𝔻[_] )

open import Groups.Permutations.Symmetric  using  ( symGroup ; Sym )
open import Groups.Subgroups.Basic         using  ( module Subgroups )

module Sub (𝒢 : Group 0ℓ 0ℓ) (H : Pred 𝕌[ proj₁ 𝒢 ] 0ℓ) (isH : IsSubgroup 𝒢 H) where
  open Group-Op 𝒢      using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; ⁻¹-cong ; assoc-law ; idˡ-law
                              ; idʳ-law ; invˡ-law ; invʳ-law )
  open IsSubgroup isH  using  ( ∙-closed ; ε-closed ; ⁻¹-closed )

  sub : Group 0ℓ 0ℓ
  sub = setoidEqsToGroup (On.setoid {B = Σ 𝕌[ proj₁ 𝒢 ] H} 𝔻[ proj₁ 𝒢 ] proj₁)
          (λ (x , p) (y , q) → x ∙ y , ∙-closed p q)
          (ε , ε-closed)
          (λ (x , p) → x ⁻¹ , ⁻¹-closed p)
          ∙-cong ⁻¹-cong
          (λ (a , _) (b , _) (c , _) → assoc-law a b c)
          (idˡ-law ∘ proj₁) (idʳ-law ∘ proj₁) (invˡ-law ∘ proj₁) (invʳ-law ∘ proj₁)

module _ {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
         (K : Pred 𝕌[ proj₁ (Sub.sub (symGroup m) (Subgroups.set (Sym m) G)
                                     (Subgroups.isSubgroup (Sym m) G)) ] 0ℓ) where
  private
    𝒢 = Sub.sub (symGroup m) (Subgroups.set (Sym m) G) (Subgroups.isSubgroup (Sym m) G)
    C = 𝕌[ proj₁ 𝒢 ]
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢

  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p
```

</details>

**Dependencies**: M1-2, M2-6.

## Tasks

+  [ ] The probes of [#58] for each construction above, one module per construction, with the table of times in the pull request
+  [ ] The cause of the copy's 33.9 s, or the two modules reduced to the smallest pair that still differs
+  [ ] The script and its `make` target, with cases that show it failing on a probe over its bound and on a probe that it cannot find
+  [ ] The target in CI
+  [ ] The rule in CONTRIBUTING: a new concrete group comes with its probes and their times, and a lemma is stated and proved for an arbitrary group

## Acceptance criteria

+  [ ] A table of every construction against every probe, from one machine, in the documentation
+  [ ] The guard fails on a regression, as its cases show
+  [ ] Every construction with a probe over 200 ms has an issue of its own, or a stated reason

[#41]: https://github.com/ualib/agda-groups/issues/41
[#52]: https://github.com/ualib/agda-groups/issues/52
[#53]: https://github.com/ualib/agda-groups/issues/53
[#55]: https://github.com/ualib/agda-groups/issues/55
[#58]: https://github.com/ualib/agda-groups/issues/58

---

### Issue M1-7: Pin agda-algebras at its release v3.1.0 (#71, closed)

**Labels**: `enhancement`, `milestone-1-toolchain`

## Description

agda-algebras released [v3.1.0][release] on 2026-12-23 ([ualib/agda-algebras#660]), on its commit `642a3d99`, with the version DOI [10.5281/zenodo.25576196](https://doi.org/10.5281/zenodo.25576196).  It adds sealed views of algebras, groups and rings (`Setoid.Algebras.Sealed` and `Classical.Sealed.*`) and the identities of an arbitrary group that the coset lemmas are proved from (`Classical.Structures.Group.Arithmetic`), and it renames, changes and removes no public name.  Its `flake.lock` is that of v3.0.0, so nixpkgs, Agda 2.9.0 and standard-library 2.4.1 stay where they are and only agda-algebras' sources move; the `formalverification` cache serves its package, `agda-algebras-3.1.0`.

The new names reach a module only through an import of one of the six new modules, or of the barrels `Classical`, `Classical.Structures.Group` and `Setoid.Algebras`, which now re-export them.  A module that opens one of those barrels without a `using` list, and defines or imports a name that the new modules export, would meet an ambiguity; that is the one way this release can break a dependent.

This library pins agda-algebras at `v3.0.0` (`a986958a`) in `flake.nix`.  [#66] adopts the sealed views and lists this move among its tasks; this issue makes the move alone, so that [#66] starts from it.  What is known already, as follows:

+  On this library's `main` at `f3088d8`, before the release, `make check` passed unedited against agda-algebras at `f61361a1`, whose `src/` is the release's: exit 0, this library's 113 modules.
+  No module here imports one of the three barrels.

## Tasks

+  [ ] In `flake.nix`, `agda-algebras.url = "github:ualib/agda-algebras/v3.1.0"`; then `nix flake update agda-algebras`, so that `flake.lock` records `642a3d99`.  nixpkgs follows agda-algebras, whose pin did not move, so nothing else in the lock moves.
+  [ ] The flake's header comment, the README's toolchain section, and any other file that names v3.0.0 as the pinned release (dated records excepted).

## Acceptance criteria

+  [ ] `nix flake check` passes, with `agda-algebras-3.1.0` copied from the cache, not built.
+  [ ] `nix develop --command make check` passes from an empty `_build/`, and so do `make probes` and `make probe-times`.
+  [ ] The shell's banner line `agda-algebras :` names the store path of `agda-algebras-3.1.0`; run the checks under `env -u AGDA_ALGEBRAS_DIR`, since that variable overrides the pin.
+  [ ] No file names v3.0.0 as the pinned release, dated records excepted.

[#66]: https://github.com/ualib/agda-groups/issues/66
[release]: https://github.com/ualib/agda-algebras/releases/tag/v3.1.0
[ualib/agda-algebras#660]: https://github.com/ualib/agda-algebras/issues/660

---

### Issue M1-8: Prose symbols in code spans: the rule in CONTRIBUTING.md, and one pass over every module (#84)

**Labels**: `documentation`, `milestone-1-toolchain`

## Description

GitHub renders a code span in the font of the code blocks, and so will the documentation site (M6-2).  A formula in a code span lines up its Unicode subscripts and superscripts as the code beneath it does, and a variable there cannot be read as a word.  The two modules of Cauchy's theorem ([#68]) were written that way on 2026-12-27: every variable and every mathematical expression of their prose is in a code span, as in `` `p` ``, `` `ℤ/p` `` and `` `|Ω| = |G|ᵖ⁻¹` ``.

The rest of the library is not.  On `main` at `62939ef`, the 123 modules under `src/` have 6,518 lines of prose, and about 1,840 of them hold a symbol of a formula outside a code span (a script's count over subscripts, superscripts and operators; a bare letter such as G is not counted, so the lines to change are more).  Three files are mixed, since [#68] ticked only its own passages in them: `Groups.Subgroups.Notions` and the barrels `Groups.Sylow` and `Groups.Sylow.Examples`.

This issue writes the rule down and applies it to every module.  The rule is as follows:

+  **In a code span**: a variable (`p`, `G`, `H`); a group, a set or an order as mathematics writes it (`S₃`, `ℤ/p`, `|G|`); and a whole expression or equation, as one span (`|Ω| = |G|ᵖ⁻¹`, `(x₀, ..., xₚ₋₁)`).  This holds in paragraphs, list items and table cells.
+  **Plain**: headings; bare numerals ("of order 3"); the numbers of theorems, sections and pages; a compound in which the letter is part of a word (p-group, p-subgroup, p-tuples, i-th); and a comment inside a code block, which is in the code font already.
+  **Notation, not code**: the prose keeps the notation of mathematics (`|H| = p`), which stays distinct from the Agda name beside it (`∣ H ∣ ≡ p`).  Agda names were in code spans before and stay so.
+  **Scope**: the prose of the literate modules under `src/`.  The README, `CONTRIBUTING.md`, the ADRs and the notes under `docs/` are left as they are.

**Dependencies**: M1-3 (the conventions file), M4-2 (where the convention began).

## Tasks

+  [ ] The rule in `CONTRIBUTING.md`, with its examples and its scope.  This can merge at once, so that new modules are written with it.
+  [ ] One pass over the prose of every module under `src/`, by a script, with a check that the pass changed nothing else: the code blocks of each file are what they were, and its prose is what it was once the ticks are removed and white space is collapsed.
+  [ ] The places the script gets wrong, mended by hand and listed in the pull request by kind: a variable that is also a word (the article "a"), an initial in a name, a possessive, a letter that ends a sentence, a unit after a number, and a run that stops at an operator the script does not know.
+  [ ] Each paragraph that gained a span refilled at 80 columns, with no break inside a span.

## Acceptance criteria

+  [ ] `CONTRIBUTING.md` states the rule, what stays plain, and the scope.
+  [ ] By the script's own report, no prose line of a module under `src/` holds a symbol of a formula outside a code span, each exception listed with its reason.
+  [ ] The code of every module is unchanged, by the check's report in the pull request, and `make check` and `make probes` pass.
+  [ ] No line that the pass changed is over 80 characters.

## When the pass runs

The pass touches the prose of every module, so it conflicts with any open pull request that edits a module's prose.  It runs when none is open: after [#81] and [#82] merge, and before the next branches are cut.  A pull request opened after the rule is in `CONTRIBUTING.md` writes its own modules with it.

[#68]: https://github.com/ualib/agda-groups/pull/68
[#81]: https://github.com/ualib/agda-groups/pull/81
[#82]: https://github.com/ualib/agda-groups/pull/82

---

### Issue M1-9: The guard reads a garbage collection as a probe's time (#90)

**Labels**: `enhancement`, `milestone-1-toolchain`

## Description

The guard of [#59] reads each probe's time from Agda's `--profile=definitions` and holds it to a bound.  That time includes any garbage collection that runs while the definition is checked, so a probe that takes under 10 ms can read 100 ms or more, and the reading moves from one definition to another with the size of the module and with the runtime's settings.  [#87] met it when it added seven groups to `Scratch.Views`, and went around it by giving them a module of their own (`Scratch.ViewsProducts`).  This issue is to make the guard read a probe's own time, or to say how much of a reading may be a collection.

**What was measured** (2026-12-29 and 30, an i9-12900H on mains power, Agda 2.9.0, a heap of 4 GB, the guard's script on one module, `bash scripts/check-probe-times.sh --report probes probes/Scratch/Views.agda`), as follows:

| The module | The runtime | What the profile listed at a view |
| --- | --- | --- |
| `Scratch.Views` with 42 sections | the default | one probe at the view of SL₂(2) in each of six runs, at 95 to 99 ms, against the module's bound of 100 ms; `five`, `two`, `three`, `four`, `three`, `three` in turn |
| the same | `GHCRTS=-A2m` | one probe at a subgroup of ℤ/6, 64 ms |
| the same | `GHCRTS=-A8m` | one probe at ℤ/2, 39 ms |
| the same | `GHCRTS=-A64m` | one probe at V₄, 16 ms; the module took 7.5 s against 9.5 s |
| `Scratch.Views` with 35 sections, as it is | the default | none in six runs |
| `Scratch.ViewsProducts`, 7 sections | the default | none of 56 in six runs |

With `+RTS -s`, Agda run directly on the module of 42 sections, pinned to one core, spent 5.7 s of 10.9 s in the collector: 4,242 minor collections and 21 major ones, the major ones 43 ms on average and 240 ms at most.

Two definitions of `Scratch.Views` that are over 100 ms read one of two values, about 120 ms apart, and which one goes with how a run is set up, not with the module's text, as follows:

+  `CyclicOrderS3.restated` read 362 and 363 ms in the two passes of 2026-12-28, from which its bound of 1,500 ms was taken.  In 31 runs since it read 206 to 269 ms in 22, and 333 to 381 ms in nine.  Six runs one after another of the committed module, from a copy in another directory, read 343 to 381 ms, where the passes of `make probe-report` over the same text read 234 to 266 ms; and with the allocation area at 2, 8 and 64 MB it read 259, 227 and 363 ms.
+  `A5SubOfView.five` read 240 to 318 ms in the six passes of `make probe-report` over the module of 35 sections since [#81] merged, and 102 to 137 ms in 19 other runs at the default allocation area (the two passes over 42 sections, and the module alone); 134 ms on 2026-12-28.

That a collection is what these readings hold is an inference from the allocation area moving them; it was not read from the collector's own log.  `probes/README.md` and ADR 0001 say of `restated` that about 125 ms of its first reading was a collection, and give fewer of these readings than are here.

So a figure in `probes/README.md` may be about 130 ms more than the definition took, and the module's bound of 100 ms, which covers every probe the profile does not list, is within the reach of one collection in a module the size of `Scratch.Views`.  The local guard would have failed now and then with 42 sections; CI doubles every bound (`PROBE_SCALE=2`).

**What this issue is to do**.  The candidates, each to be measured over all the probe modules before one is chosen, are the following:

+  **A larger allocation area for the guard's Agda** (`+RTS -A64m`, say; `make check` already runs Agda under `-A128M`): fewer collections, and a smaller charge where one lands.  It changes every time the guard reads, so the figures of the README's tables would no longer be the guard's, and the bounds, which are four times those figures, would be looser than the rule says until they are measured again.
+  **A second reading before a failure**: a definition over its bound is read again, and fails only if it is over twice.  A probe that is slow is slow both times, and a collection moves.  It costs a second check of a module only when something is over.
+  **Smaller modules**, which [#87] did by hand for one family, as a rule with a size.
+  **Nothing in the guard, and the reach of a collection said beside the bounds**, if the first three cost more than they save.

**Dependencies**: M1-6.

## Tasks

+  [ ] The collector's share and the largest pause of each probe module (`+RTS -s`), and how many of two passes' listed times differ by more than 50 ms between the passes
+  [ ] The two readings of `CyclicOrderS3.restated` and of `A5SubOfView.five` set against the collector's log (`+RTS -S`), and the account of them in `probes/README.md` and ADR 0001 confirmed or corrected
+  [ ] Each candidate measured on `Scratch.Views` with the seven sections of `Scratch.ViewsProducts` put back, which is the case that failed
+  [ ] The one chosen, in `scripts/check-probe-times.sh` with its cases in `scripts/test-check-probe-times.sh`, or in `CONTRIBUTING.md` and `probes/README.md` if the guard stays as it is
+  [ ] If the guard's times change, the bounds and the README's tables measured again in one sitting

## Acceptance criteria

+  [ ] `make check`, `make probes`, `make probe-times` and `make probe-times-test` pass
+  [ ] `Scratch.Views` with all 42 sections passes the guard in ten runs of ten, or the README says why the views are two modules and what size a module of probes may reach
+  [ ] `probes/README.md` says what a listed time includes

[#59]: https://github.com/ualib/agda-groups/issues/59
[#81]: https://github.com/ualib/agda-groups/pull/81
[#87]: https://github.com/ualib/agda-groups/pull/87

<!-- END GENERATED: milestone-1 -->

## Milestone 2: Finite groups and counting

<!-- BEGIN GENERATED: milestone-2 -->

### Issue M2-1: ADR 0001: the representation of a finite group and of its subgroups (#5, closed)

**Labels**: `milestone-2-finite-groups`, `design`

## Description

Every later issue states its types over one notion of finite group and one of subgroup, so this issue decides them first, in `docs/adr/0001-finite-groups.md`, with the explanation in a companion note, `docs/notes/finite-groups.md`, after a full search of prior formalizations and a spike in Agda.  The notion must serve the following:

+  **Counting**.  The order of a group and of a subgroup, the index, the sizes of orbits and of conjugacy classes, and the number of Sylow p-subgroups, each a natural number that Agda computes, with the lemmas that relate them (M2-2, M3-1, M3-2, M3-5, M4-5).
+  **agda-algebras' group theory**.  A finite group must be, or give, a `Group` of `Classical.Structures.Group.Basic`, so that agda-algebras' modules apply to it unchanged: subgroups (`IsSubgroup`, `Subgroup`, `DecSubgroup`), cosets (`Coset`), conjugation and normality (`Conjugate`, `IsNormal`), centralizers, commutators, complements and permuting subgroups (`Complements`), Dedekind's rule (`dedekindˡ`), minimal normal subgroups, and the decidable normal closure over a finite group (`NormalClosureᵈ`).
+  **Computation**.  Small groups given by their tables (agda-algebras' `TableGroup` and the examples of `Examples.Classical.Groups`, up to the alternating group A₅ of order 60) have their orders and the orders of their subgroups computed by Agda, and decisions about them (is this a subgroup, is it normal) evaluated, as agda-algebras' examples evaluate them.
+  **Quotients**.  The coset space G/H and the quotient G/N by a decidable normal subgroup are finite in the same sense, without choosing representatives where the notion allows it; agda-algebras' `docs/adr/008-two-layer-congruence-discipline.md` prefers a surjective enumeration for this reason.
+  **The two rules for the types of subgroups**.  Two subgroups with the same elements are not propositionally equal under `--without-K --safe`, and a premise that ends in a disjunction about every subgroup proves excluded middle, since a subgroup can be built from an arbitrary proposition.  The ADR says how its notion meets each: where statements keep inclusions and witnesses, and whether a form of subgroup whose equality is decidable is offered beside them.

The candidates are at least the following:

+  **agda-algebras' `Group` with a finiteness witness**.  `FiniteAlgebra` of `Setoid.Algebras.Finite` gives decidable setoid equality and a surjective enumeration `enum : Fin card → G`, in which `card` bounds the order and need not be it; the order is then the number of first occurrences in the enumeration, which decidable equality computes.  agda-algebras' finite group theory uses this already (`NormalClosureᵈ`, `MinimalNormalDescent`, and `cosetAlgebra-FiniteAlgebra` for the coset space).
+  **Groups whose carrier is `Fin n`**, with propositional equality and operations given by tables, as agda-algebras' `TableGroup` builds them: the order is `n` by definition, and `eqsToGroup` makes each an agda-algebras `Group`.
+  **Groups of permutations of `Fin n`**, as subgroups of the symmetric group, with permutations stored as vectors of images so that their equality is decidable.
+  **Subgroups**, for each of these: decidable predicates (agda-algebras' `DecSubgroup`); characteristic vectors over the enumeration with a Boolean closure check, as agda-algebras' `TableGroup` makes its Boolean subgroups and as agda-stdlib's `Data.Fin.Subset` would carry them (`Subset n`, with its size `∣_∣`, its decidable `_≟_` and `⊆-antisym`), so that two subgroups with the same elements are equal and the subgroups of a group form a finite set; or lists of their elements, which have no canonical form and so suit only as input.

A first look at prior formalizations (2026-11-25), which the full search checks and extends, found the following:

+  **MathComp** (`finite_group/fingroup.v`).  A subgroup of a `finGroupType` is a finite set with a Boolean closure proof (`{group gT}`), and a finite set is a tuple over the enumeration of the type, so two subgroups with the same elements are equal with no axiom (`setP`, `group_inj`), and the Sylow subgroups form a set that can be counted.  Sylow's theorems (`solvable/sylow.v`, `Sylow's_theorem`) come in one proof, from the conjugation action on the maximal p-subgroups, the count of fixed points modulo p (`pgroup_fix_mod`), and Cauchy's theorem in N(P)/P; Cauchy's theorem (`solvable/pgroup.v`) is by induction through the class equation.
+  **Mathlib** (`Mathlib/GroupTheory/Sylow.lean`).  A subgroup is a structure on a set, and two with the same elements are equal by extensionality, which rests on function and propositional extensionality.  Sylow's first theorem grows a subgroup of order pⁿ to one of order pⁿ⁺¹ through N(H)/H and Cauchy's theorem, which is McKay's proof (`exists_prime_orderOf_dvd_card`, the rotation of the p-tuples whose product is 1).
+  **agda-unimath**.  Finite groups and decidable subgroups, whose extensionality rests on univalence; no Lagrange's theorem, Cauchy or Sylow.
+  **agda-stdlib 2.4.1**.  `Data.Fin.Subset` and its properties, `Data.Fin.Properties` (`pigeonhole`, `*↔×`, `+↔⊎`), `Data.Fin.Permutation`, sums over `Fin n` (`Algebra.Properties.CommutativeMonoid.Sum`), `Decidable⇒UIP` and the binomial coefficient `_C_`; no sum over a partition and no p-adic valuation.
+  **Isabelle's HOL-Algebra** (`Sylow.thy`).  Wielandt's count of the subsets of size pᵃ, for existence only.
+  **Agda**.  [formalverification/lean2agda]'s `corpus/subgroup-card-dvd/agda/SubgroupCardDvdFinite.agda` proves, under `--safe`, that the order of a subgroup divides the order of the group, from enumerations `A ↔ Fin n` and decidable membership, with a transversal of first elements.  No Agda proof of Cauchy's or Sylow's theorems was found.

The spike, in scratch modules on this issue's branch: for the leading candidate, the order of a group and of a subgroup computed for agda-algebras' Klein four-group, S₃ and A₅; a decidable subgroup as a finite group; the quotient by a normal subgroup as a finite group; and the statement of Sylow's third theorem typed, with the number of Sylow p-subgroups a natural number; each checked under the flags, with the time A₅ takes.  The spike is not merged as library code; what it shows is the ADR's evidence.

The ADR decides at least the following: the type of finite groups and its relation to agda-algebras' `Group`; the type of subgroups, their order and their universe level; how a statement says that two subgroups are equal, or that a subgroup lies between two others; how the conjugates of a subgroup and the Sylow p-subgroups are counted (as a finite setoid of subgroups, or as the conjugates of one subgroup indexed by the group); and the modules under `Groups` that M2-2 to M2-4 fill.  It records each decision with its evidence and its status, then a numbered decision log and its references.

**Dependencies**: M1-1.

## Tasks

+  [ ] The full search of prior formalizations, recorded in the companion note with the revisions read
+  [ ] The spike, with its timings
+  [ ] ADR 0001 and its companion note

## Acceptance criteria

+  [ ] ADR 0001 accepted by William, with every decision backed by the search or the spike
+  [ ] The types that M2-2 to M2-4 implement named in it

[formalverification/lean2agda]: https://github.com/formalverification/lean2agda

---

### Issue M2-2: Finite setoids and counting (#6, closed)

**Labels**: `milestone-2-finite-groups`, `formalization`

## Description

The counting that every later issue uses, stated for finite setoids rather than for groups, since coset spaces, orbits, conjugacy classes, sets of tuples and sets of subgroups are all counted the same way.  A setoid of subgroups lies a universe above its group (ADR 0001, § 2), so the finite setoids are taken at any universe level.  On the notion of finiteness of ADR 0001, the following:

+  **The size of a finite setoid**, a natural number, with a bijection between the setoid and `Fin` of its size.  Two setoids in bijection have the same size, and a one-to-one map from a finite setoid to one of the same size is onto (the pigeonhole principle; agda-stdlib's `Data.Fin.Properties.pigeonhole` states it for `Fin`).
+  **Decidable subsets**: the size of a decidable subset and of its complement; a subset of a subset is no larger; and a subset of a subset with the same size contains it (equal, stated as inclusions).
+  **Sums and products**: the size of a disjoint union, of a product (the size of A × B is the size of A times that of B), and of the functions from `Fin k` to a finite setoid (the p-tuples of Cauchy's theorem, M4-2).
+  **Sums over a partition**.  For a decidable equivalence relation on a finite setoid, its classes form a finite setoid (by first occurrences, or as ADR 0001 says), and the size of the setoid is the sum of the sizes of its classes; if every class has k elements, the size is k times the number of classes.  This is the step that Lagrange's theorem, the orbit-stabilizer theorem and the class equation share.
+  **Sums modulo p**: a sum whose terms outside a decidable set of indices are each divisible by p is congruent modulo p to the sum of the terms in it (the step of the count of fixed points, M4-1).

agda-stdlib has the cases on `Fin` (`pigeonhole`, `*↔×`, `+↔⊎`, the sums of `Algebra.Properties.CommutativeMonoid.Sum`); reuse them.

**Dependencies**: M2-1.

## Tasks

+  [ ] Sizes and bijections, and the pigeonhole principle
+  [ ] Decidable subsets, sums and products
+  [ ] Sums over a partition, and sums modulo p

## Acceptance criteria

+  [ ] The lemmas proved under the flags with no postulate, and each one evaluated on a small finite setoid

---

### Issue M2-3: Finite groups, their subgroups and their orders (#7, closed)

**Labels**: `milestone-2-finite-groups`, `formalization`

## Description

On the representation of ADR 0001 and the counting of M2-2, the following:

+  **Finite groups**: the type, the order of a group, and the passage to agda-algebras' `Group` (or none, if ADR 0001 makes a finite group an agda-algebras `Group` with a finiteness witness), so that every module of `Classical.Structures.Group` applies.
+  **Subgroups and their orders**, as ADR 0001 (§ 2) decides: agda-algebras' decidable subgroups, with inclusion and equality (`≐`, a pair of inclusions) decided over the enumeration, a witness of a failed inclusion, and the order of each; the trivial subgroup has order 1 and the whole group its own order; conjugates and normalizers with their textbook deciders; `memo`, which remembers a decider as a table over the enumeration; and a decidable subgroup of a finite group is a finite group in its own right, enumerated by the indices its decider accepts, so that a theorem about finite groups applies to a subgroup (a Sylow subgroup of a subgroup, a p-subgroup as a p-group).
+  **Subgroups given by generators**, as GAP gives them (ADR 0001, § 2): ⟨A⟩ for a list A, with membership as a word in A and its inverses, and the universal property (a subgroup that holds A holds ⟨A⟩); its decider read from a Schreier vector, which a breadth-first search computes and three checks certify, discharged by evaluation for a concrete group; inclusion, the normalizer and the equality of conjugates decided by the generators alone; and the records `Generators` and `Adjoined`, which hold the certificates, since a certificate in a type at a call is evaluated again (under a bound variable symbolically, which exhausted the spike's 6 GB heap).  The decider for every finite group, by closing A in at most |G| steps, is M3-4's.  The spike's `Spike.Setoid` and `Spike.Generated` (commit 1996be2) are the first drafts.
+  **The subgroups agda-algebras builds, decidable over a finite group**: the trivial and whole subgroups, intersections, the centralizer of a decidable subset, the normal closure of an element (`NormalClosureᵈ`), and the set HK of products of two decidable subgroups as a decidable subset; inclusion of one decidable subgroup in another, decided.
+  **The notions later issues state**, each decidable over a finite group: normal subgroups; abelian groups; powers xⁿ, and elementary abelian p-groups (abelian groups in which xᵖ = 1 for every x, for a prime p); the subgroups between H and K (agda-algebras' `SubInterval`); complements (N ∩ K is trivial and NK is the whole group); and minimal normal subgroups in the witnessed form of agda-algebras' `MinimalNormalDescent`, with its descent theorem (every nontrivial normal subgroup of a finite group contains a minimal normal one) stated for the library's finite groups.
+  **The two rules for the types of subgroups, applied** (ADR 0001, § 3).  Every equality of subgroups is `≐`, a pair of inclusions, decided.  A premise about all decidable subgroups between two may end in a disjunction, which proves no excluded middle, since a subgroup built from a proposition is decidable only when the proposition is; the generator condition (each element of K outside H = ⟨B⟩ generates K together with B), which a search decides, proves the disjunction, and conversely.  A premise about all subgroups that are predicates (agda-algebras' `MinimalNormal`, `MinimalNormalDescent`) carries a witness instead (a normal subgroup inside N that holds an element other than 1 contains N; a subgroup between H and K that holds an element outside H contains K).  The modules say so where they define the notions, with the reason.

**Dependencies**: M2-2.

## Tasks

+  [ ] Finite groups, and the passage to agda-algebras' `Group`
+  [ ] Decidable subgroups, their orders, and a subgroup as a finite group
+  [ ] Subgroups given by generators: words, Schreier vectors and their certificates, and the decisions by generators
+  [ ] agda-algebras' subgroups and notions, decidable over a finite group, and the descent theorem

## Acceptance criteria

+  [ ] The modules check under the flags with no postulate
+  [ ] The orders of agda-algebras' Klein four-group and S₃, and of their trivial and whole subgroups, computed by evaluation
+  [ ] The orders of ⟨s⟩, ⟨t⟩, V and A₄ in agda-algebras' A₅, given by generators, computed by evaluation, with the time each takes

---

### Issue M2-4: Table groups, the symmetric groups and Cayley's theorem (#8, closed)

**Labels**: `milestone-2-finite-groups`, `formalization`

## Description

The concrete finite groups that the examples and Cayley's theorem need, as follows:

+  **Groups from tables**.  agda-algebras' `TableGroup` (a group on `Fin n` whose elements are given as permutations of `Fin d`, with associativity from the faithful action) gives a finite group of this library, and its Boolean subgroups give subgroups; agda-algebras' examples (`KleinFourGroup`, `CyclicGroup3`, `CyclicGroup6`, `SymmetricGroup3`, `AlternatingGroup5`) as finite groups, with their orders computed.
+  **The cyclic group ℤ/n** on `Fin n`, with addition modulo n, for every n ≥ 1 (Cauchy's theorem acts with ℤ/p, M4-2).
+  **The symmetric group Sym(n)** of the permutations of `Fin n`, as a finite group of order n!, with permutations stored so that their equality is decidable (as vectors of images, related to agda-stdlib's `Data.Fin.Permutation`); a group of permutations of `Fin n` as a subgroup of it, given by generators (ADR 0001, § 2).
+  **Cayley's theorem** (Gorenstein 1.2.16; Rotman 3.12; Isaacs, p. 2).  Every finite group G is isomorphic to a group of permutations of `Fin` of the order of G: the left regular action, through the bijection of G with `Fin` of its order (M2-2), is a one-to-one homomorphism into the symmetric group and an isomorphism onto its image.  agda-algebras' `RegularAction` (the regular action as a coset algebra) is used where it serves.

The books are those of the plan's [sources].

**Dependencies**: M2-3.

## Tasks

+  [ ] Table groups and agda-algebras' examples as finite groups
+  [ ] The cyclic groups and the symmetric groups
+  [ ] Cayley's theorem

## Acceptance criteria

+  [ ] The modules check under the flags with no postulate
+  [ ] The orders of Sym(3), Sym(4) and the examples computed by evaluation, A₅'s with the time it takes

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M2-5: Direct products and powers of finite groups (#41, closed)

**Labels**: `milestone-2-finite-groups`, `formalization`

## Description

The external direct product of finite groups, and the power of a finite group, as finite groups of this library (`FiniteGroup`), with their orders.  agda-algebras has the groups: the product G × K (`GroupProduct`, in `Classical.Structures.Group.Product`), and the product of a family (`⨅ᵍ`) and the power G^I (`GroupPower`, with `_^ᵍ_` for I = `Fin n`), in `Classical.Structures.Group.Power`.  None of them carries an enumeration, so none is a finite group here yet, and nothing can count in a group of tuples: an elementary abelian p-group as a power of ℤ/p, or the group of families of elements of G indexed by a finite set.  This issue adds the enumerations, as follows:

+  **The product** G × K: agda-algebras' group with the enumeration of the product of the two finite setoids (`Groups.Finite.Sum`, by `Fin (m * n)`), so that |G × K| = |G| |K| by definition.
+  **The power** G^k: the families x : `Fin k` → G, with the pointwise operations and the pointwise equality, that is, agda-algebras' `GroupPower (Fin k) 𝒢`, with an enumeration by `Fin (|G| ^ k)` built from the product (G^(k+1) is G × G^k), so that |G^k| = |G|^k.  A power indexed by any finite set comes from this one through the set's enumeration.
+  **The product of a family** Gᵢ, i ∈ `Fin k`, of finite groups, of order the product of the |Gᵢ|, of which the power is the constant case, if it costs no more than the power alone; otherwise the power first, and the family in a later issue.
+  **Coordinates**: the projections and the inclusion of each factor, as homomorphisms (agda-algebras' `proj-hom` for the power); the image of each factor as a decidable subgroup; and a product or power of abelian groups is abelian (`IsAbelian` of `Groups.Subgroups.Notions`).  With [#11], G × K is then the internal direct product of the images of its factors.
+  **The enumeration is data** (ADR 0001, § 1): the index map of a product or a power is computed from those of the factors, never through agda-algebras' deduplication, so that a power of a small group can be computed in.

Each definition is cited by Aschbacher's number first, and by the other books of the plan's [sources], each number read from the book.

**Dependencies**: M2-2, M2-3.

## Tasks

+  [ ] The product G × K as a finite group, of order |G| |K|
+  [ ] The power G^k as a finite group, of order |G|^k, and the product of a family if it comes at no extra cost
+  [ ] The projections, the inclusions, the factors as subgroups, and abelian factors giving an abelian product
+  [ ] Examples: (ℤ/2)², (ℤ/3)² and ℤ/2 × S₃, with their orders and whether each is abelian decided by evaluation

## Acceptance criteria

+  [ ] The modules check under the flags with no postulate
+  [ ] The examples computed by evaluation, each with the time it takes, and the time of a lookup of the index map in (ℤ/3)²

[#11]: https://github.com/ualib/agda-groups/issues/11

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M2-6: What a lemma costs in Sym(n) and its subgroups: the proofs a permutation carries, and two measured remedies (#58, closed)

**Labels**: `enhancement`, `milestone-2-finite-groups`, `design`

## Description

A lemma about groups costs nothing to apply in an arbitrary group, and seconds in Sym(n) or in a subgroup of it taken as a group (`AsGroup.asFiniteGroup`).  Nothing fails: the module checks, slowly, and the time roughly doubles with each factor of the product that the lemma mentions.  This issue records the measurement, where the time goes, and two prototypes that each remove it, and asks for the decision between them.

**The measurement**.  Each module that opens `Group-Op 𝒢` gets its own copies of `_∙_`, `ε` and `_⁻¹`, and Agda sees that two copies are one operation only by unfolding both.  So whenever a lemma stated in one module is applied to a membership stated in another, two spellings of one product are compared.  The probe does only that: for a variable predicate K, it takes a proof of `… ∈ K` written with one opening's operations and returns it where the same membership with another opening's is expected (`two a b p = p`).  Its last four rows apply agda-algebras' `Coset.∼-sym`, `∼-trans` and `∼-congˡ` between such memberships.  The times are as follows:

| Probe | An arbitrary group | Sym(m) | A subgroup of Sym(m), as a group |
| --- | --- | --- | --- |
| a⁻¹b (`two`) | under 10 ms | 176 ms | 993 ms |
| (ab)c (`three`) | under 10 ms | 261 ms | 1,766 ms |
| ((ab)c)d (`four`) | under 10 ms | 606 ms | 7,438 ms |
| (((ab)c)d)e (`five`) | under 10 ms | 1,063 ms | 18,623 ms |
| `∼-sym {a} {b}` | under 10 ms | 322 ms | 2,050 ms |
| `∼-sym`, its elements implicit | under 10 ms | does not check | 3,349 ms |
| `∼-trans`, its elements implicit | under 10 ms | does not check | 5,810 ms |
| `∼-congˡ g`, its elements implicit | under 10 ms | does not check | 12,966 ms |

Measured on 2026-12-18 at `cf8c969`, with Agda 2.9.0, the standard library 2.4.1 and agda-algebras 3.0.0, by `agda --profile=definitions` on the module `Scratch.Baseline` at the end (57 s in all, 2.5 GB at its peak).  One run; earlier runs of the same probes agreed within 20%.  "Under 10 ms" means that the profile did not list the definition.  "Does not check" means that Agda leaves constraints on the lemma's implicit elements unsolved, each lemma tried alone.  With one opening on both sides, `two` is under 10 ms in every column, since the two sides are then one term.

**Where the time goes**.  Three things multiply, as follows:

+  **The copies**.  Two openings are two names, so the comparison unfolds both products down to the elements.  In an arbitrary group that stops at once, since nothing computes.  This is how parameterized modules work, and no module can avoid it: every lemma it applies was stated with some other module's copies.
+  **The record `Perm`**.  A permutation is two vectors and two proofs (`images-preimages`, `preimages-images`), and the record has η, so two products of permutations are compared field by field, the proofs included.  The proofs of a product are built from both factors' vectors and proofs (`trans (⨁-cancel …) …` in `_∘ₚ_`), so a comparison that reads them unfolds each factor again for every place it occurs.  The equality of the group never reads these proofs, since `_≈_` compares the vectors of images; the comparison of terms does.  Taking the proofs out of the comparison removes the cost (below), which is the evidence that it is theirs.
+  **agda-algebras' operations**.  With the carrier and the operations of Sym(n) unchanged, the same comparison through two openings of a standard-library bundle takes about a thirtieth of the time ([agda-algebras#654]).

**Two prototypes**.  Each is one module that imports this library unchanged, builds a variant of Sym(n) beside it, and runs the same probes in the variant and in a subgroup of it, through this library's own `AsGroup.asFiniteGroup`.  In the variant itself every probe is under 10 ms, in both.  In a subgroup as a group, the times are as follows:

| Probe | As it is | Operations opaque | Proofs irrelevant |
| --- | --- | --- | --- |
| `two` | 993 ms | under 10 ms | under 10 ms |
| `three` | 1,766 ms | 11 ms | 28 ms |
| `four` | 7,438 ms | 22 ms | 74 ms |
| `five` | 18,623 ms | 36 ms | 146 ms |
| `∼-sym {a} {b}` | 2,050 ms | 10 ms | 17 ms |
| `∼-sym`, its elements implicit | 3,349 ms | under 10 ms | 26 ms |
| `∼-trans`, its elements implicit | 5,810 ms | 16 ms | 41 ms |
| `∼-congˡ g`, its elements implicit | 12,966 ms | 26 ms | 78 ms |

+  **Operations opaque** (`Scratch.Opaque`).  `mul`, `one` and `inv` are `_∘ₚ_`, `idₚ` and `_⁻¹` behind `opaque`, and the group is built from them, with the same setoid and the same laws.  `Perm` and `_∘ₚ_` do not change.  A product in the group then stops at `mul x y`, so a comparison never reaches the vectors: the times grow in proportion to the number of factors, and the three lemmas check with their elements implicit in Sym(m) too, since Agda reads the elements off `mul (inv a) b`.  What it costs is not measured here: nothing stated with the group's operations evaluates without `opaque unfolding`, and this library evaluates much (an order by `refl`, a decision by `from-yes`, the enumeration of a subgroup, the examples).
+  **Proofs irrelevant** (`Scratch.Irrelevant`).  The two proofs are irrelevant fields, and where a proof is needed (the two inverse laws, the congruence of the inverse) it comes back by `recompute` from the decidable equality of vectors.  Everything evaluates as before, under the same flags.  A comparison still reaches the vectors, so the times still double with each factor (28, 74, 146 ms), which is agda-algebras' part; and in Sym(m) itself the three lemmas still do not check with their elements implicit.  The record's interface changes: the two proofs become functions of the same types, and `perm` takes them as irrelevant arguments.

The two are independent, and this library can have both.  A third candidate was not measured: the proofs as they are, stated by opaque lemmas.

**In the meantime**, a module that works at a concrete group proves the group identities it needs in an arbitrary group and applies them to named elements, which costs nothing measurable ([agda-algebras#653] asks agda-algebras to export the ones its coset lemmas use).  The other concrete groups of this library are [#59].

The three modules follow.  They import nothing but the standard library, agda-algebras and this library, and they were checked from a project that depends on the three; under `src/Scratch/` here they should check the same way (`agda +RTS -M4G -RTS --profile=definitions src/Scratch/Baseline.agda`).

<details>
<summary><code>Scratch.Baseline</code>: the probes, in an arbitrary group, in Sym(m) and in a subgroup of it</summary>

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

-- A product written through one opening of a group's operations, given
-- where the same product through another opening is expected; and
-- agda-algebras' lemmas on cosets, applied between such memberships.

module Scratch.Baseline where

open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( proj₁ )
open import Level                        using  ( 0ℓ )
open import Relation.Unary               using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic      using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )

open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Subgroups.Group         using  ( module AsGroup )
open import Groups.Permutations.Symmetric  using  ( symGroup ; Sym )

-- In an arbitrary group.
module Arbitrary (𝒢 : Group 0ℓ 0ℓ) (K : Pred 𝕌[ proj₁ 𝒢 ] 0ℓ) (isK : IsSubgroup 𝒢 K) where
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ c ∈ K
    → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g

-- In the symmetric group.
module InSym {m : ℕ} (K : Pred 𝕌[ proj₁ (symGroup m) ] 0ℓ)
             (isK : IsSubgroup (symGroup m) K) where
  private 𝒢 = symGroup m
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- With their elements implicit, ∼-sym, ∼-trans and ∼-congˡ do not check
  -- here: Agda leaves constraints on the elements unsolved.
  -- sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  -- sym-implicit a b = ∼-sym

-- In a subgroup of it, as a group.
module InSubgroup {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
                  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G)) ] 0ℓ)
                  (isK : IsSubgroup (FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ c ∈ K
    → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g
```

</details>

<details>
<summary><code>Scratch.Opaque</code>: Sym(n) with opaque operations, and the same probes</summary>

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

-- The probes of Scratch.Baseline at a symmetric group whose operations are
-- opaque: the same carrier, setoid, operations and laws.

module Scratch.Opaque where

open import Relation.Binary.PropositionalEquality  using  ( cong₂ )

open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( proj₁ )
open import Level                        using  ( 0ℓ )
open import Relation.Unary               using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic      using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )

open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Subgroups.Group         using  ( module AsGroup )
open import Classical.Structures.Group.Basic       using  ( setoidEqsToGroup )
open import Classical.Structures.Group.TableGroup  using  ( _⨁_ ; ⨁-assoc )
open import Setoid.Algebras.Finite.Irredundant     using  ( IrredundantEnumeration )
open import Groups.Permutations.Symmetric  using  ( Sym ; Perm ; images ; images-preimages
                                                  ; preimages-images ; _∘ₚ_ ; idₚ ; _⁻¹ ; ⁻¹-cong
                                                  ; setoid ; _≈_ ; ⨁-identityˡ ; ⨁-identityʳ )

module _ {n : ℕ} where
  opaque
    mul : Perm n → Perm n → Perm n
    mul = _∘ₚ_

    one : Perm n
    one = idₚ

    inv : Perm n → Perm n
    inv = _⁻¹

    mul-cong : {x y u v : Perm n} → x ≈ y → u ≈ v → mul x u ≈ mul y v
    mul-cong = cong₂ _⨁_

    inv-cong : {x y : Perm n} → x ≈ y → inv x ≈ inv y
    inv-cong {x} {y} = ⁻¹-cong x y

    assoc : (a b c : Perm n) → mul (mul a b) c ≈ mul a (mul b c)
    assoc a b c = ⨁-assoc (images a) (images b) (images c)

    idˡ : (a : Perm n) → mul one a ≈ a
    idˡ a = ⨁-identityˡ (images a)

    idʳ : (a : Perm n) → mul a one ≈ a
    idʳ a = ⨁-identityʳ (images a)

    invˡ : (a : Perm n) → mul (inv a) a ≈ one
    invˡ = preimages-images

    invʳ : (a : Perm n) → mul a (inv a) ≈ one
    invʳ = images-preimages

-- Sym(n) with opaque operations ...
symGroupᵒ : (n : ℕ) → Group 0ℓ 0ℓ
symGroupᵒ n = setoidEqsToGroup (setoid {n}) mul one inv mul-cong inv-cong assoc idˡ idʳ invˡ invʳ

-- ... as a finite group, with Sym n's enumeration.
Symᵒ : (n : ℕ) → FiniteGroup 0ℓ 0ℓ
Symᵒ n = record
  { group        = symGroupᵒ n
  ; irredundant  = record  { icard = I.icard ; ienum[_] = I.ienum[_]
                           ; ienum-sur = I.ienum-sur ; ienum-inj = I.ienum-inj }
  }
  where module I = IrredundantEnumeration (FiniteGroup.irredundant (Sym n))

-- In the symmetric group.
module InSym {m : ℕ} (K : Pred 𝕌[ proj₁ (symGroupᵒ m) ] 0ℓ)
             (isK : IsSubgroup (symGroupᵒ m) K) where
  private 𝒢 = symGroupᵒ m
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ c ∈ K
    → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g

-- In a subgroup of it, as a group.
module InSubgroup {m : ℕ} (G : DecSubgroup (symGroupᵒ m) 0ℓ)
                  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (AsGroup.asFiniteGroup (Symᵒ m) G)) ] 0ℓ)
                  (isK : IsSubgroup (FiniteGroup.group (AsGroup.asFiniteGroup (Symᵒ m) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (Symᵒ m) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ c ∈ K
    → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g
```

</details>

<details>
<summary><code>Scratch.Irrelevant</code>: Sym(n) on permutations with irrelevant proofs, and the same probes</summary>

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

-- The probes of Scratch.Baseline at a symmetric group whose permutations
-- carry their two proofs as irrelevant fields: the same vectors,
-- operations and equality.

module Scratch.Irrelevant where

open import Data.Fin.Base                using  ( Fin )
open import Data.Fin.Properties          using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.Vec.Base                using  ( Vec )
open import Data.Vec.Properties          using  ( ≡-dec )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; sym ; trans ; cong ; cong₂ )
                                         renaming ( setoid to ≡-setoid )
open import Relation.Nullary.Decidable.Core  using  ( recompute )
import Relation.Binary.Construct.On as On

open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( proj₁ )
open import Level                        using  ( 0ℓ )
open import Relation.Unary               using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic      using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )

open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Subgroups.Group         using  ( module AsGroup )
open import Classical.Structures.Group.Basic       using  ( setoidEqsToGroup )
open import Classical.Structures.Group.TableGroup  using  ( _⨁_ ; ⨁-assoc )
open import Setoid.Algebras.Finite.Irredundant     using  ( IrredundantEnumeration )
open import Groups.Permutations.Symmetric  using  ( Sym ; Perm ; perm ; images ; preimages
                                                  ; images-preimages ; preimages-images ; ι
                                                  ; ⨁-identityˡ ; ⨁-identityʳ ; ⨁-cancel )

-- A permutation whose two proofs are irrelevant.
record Permⁱ (n : ℕ) : Set where
  constructor permⁱ
  field
    imagesⁱ     : Vec (Fin n) n
    preimagesⁱ  : Vec (Fin n) n
    .inverse₁   : imagesⁱ ⨁ preimagesⁱ ≡ ι
    .inverse₂   : preimagesⁱ ⨁ imagesⁱ ≡ ι

open Permⁱ using ( imagesⁱ ; preimagesⁱ )

module _ {n : ℕ} where
  setoidⁱ : Setoid 0ℓ 0ℓ
  setoidⁱ = On.setoid (≡-setoid (Vec (Fin n) n)) (imagesⁱ {n})

  mulⁱ : Permⁱ n → Permⁱ n → Permⁱ n
  mulⁱ (permⁱ s s′ p q) (permⁱ t t′ p′ q′) =
    permⁱ (s ⨁ t) (t′ ⨁ s′) (trans (⨁-cancel t t′ s s′ p′) p) (trans (⨁-cancel s′ s t′ t q) q′)

  oneⁱ : Permⁱ n
  oneⁱ = permⁱ ι ι (⨁-identityˡ ι) (⨁-identityˡ ι)

  invⁱ : Permⁱ n → Permⁱ n
  invⁱ (permⁱ s s′ p q) = permⁱ s′ s q p

  -- The two proofs again, from the decidable equality of vectors.
  law₁ : (σ : Permⁱ n) → imagesⁱ σ ⨁ preimagesⁱ σ ≡ ι
  law₁ (permⁱ s s′ p q) = recompute (≡-dec _≟ᶠ_ (s ⨁ s′) ι) p

  law₂ : (σ : Permⁱ n) → preimagesⁱ σ ⨁ imagesⁱ σ ≡ ι
  law₂ (permⁱ s s′ p q) = recompute (≡-dec _≟ᶠ_ (s′ ⨁ s) ι) q

  inv-congⁱ : (σ τ : Permⁱ n) → imagesⁱ σ ≡ imagesⁱ τ → preimagesⁱ σ ≡ preimagesⁱ τ
  inv-congⁱ σ τ e =
    trans (sym (⨁-identityʳ s′))
    (trans (cong (s′ ⨁_) (sym (law₁ τ)))
    (trans (sym (⨁-assoc s′ t t′))
    (trans (cong (λ u → (s′ ⨁ u) ⨁ t′) (sym e))
    (trans (cong (_⨁ t′) (law₂ σ))
           (⨁-identityˡ t′)))))
    where
    s′ = preimagesⁱ σ
    t  = imagesⁱ τ
    t′ = preimagesⁱ τ

-- Sym(n) on these permutations ...
symGroupⁱ : (n : ℕ) → Group 0ℓ 0ℓ
symGroupⁱ n = setoidEqsToGroup (setoidⁱ {n}) mulⁱ oneⁱ invⁱ (cong₂ _⨁_)
  (λ {x} {y} → inv-congⁱ x y)
  (λ a b c → ⨁-assoc (imagesⁱ a) (imagesⁱ b) (imagesⁱ c))
  (λ a → ⨁-identityˡ (imagesⁱ a))
  (λ a → ⨁-identityʳ (imagesⁱ a))
  law₂ law₁

-- ... as a finite group, with Sym n's enumeration carried over.
Symⁱ : (n : ℕ) → FiniteGroup 0ℓ 0ℓ
Symⁱ n = record
  { group        = symGroupⁱ n
  ; irredundant  = record  { icard = I.icard ; ienum[_] = λ i → to (I.ienum[ i ])
                           ; ienum-sur = λ x → I.ienum-sur (from x)
                           ; ienum-inj = I.ienum-inj }
  }
  where
  module I = IrredundantEnumeration (FiniteGroup.irredundant (Sym n))

  to : Perm n → Permⁱ n
  to σ = permⁱ (images σ) (preimages σ) (images-preimages σ) (preimages-images σ)

  from : Permⁱ n → Perm n
  from σ = perm (imagesⁱ σ) (preimagesⁱ σ) (law₁ σ) (law₂ σ)

-- In the symmetric group.
module InSym {m : ℕ} (K : Pred 𝕌[ proj₁ (symGroupⁱ m) ] 0ℓ)
             (isK : IsSubgroup (symGroupⁱ m) K) where
  private 𝒢 = symGroupⁱ m
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- With their elements implicit, ∼-sym, ∼-trans and ∼-congˡ do not check
  -- here: Agda leaves constraints on the elements unsolved.
  -- sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  -- sym-implicit a b = ∼-sym

-- In a subgroup of it, as a group.
module InSubgroup {m : ℕ} (G : DecSubgroup (symGroupⁱ m) 0ℓ)
                  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (AsGroup.asFiniteGroup (Symⁱ m) G)) ] 0ℓ)
                  (isK : IsSubgroup (FiniteGroup.group (AsGroup.asFiniteGroup (Symⁱ m) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (Symⁱ m) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ c ∈ K
    → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g
```

</details>

**Dependencies**: M2-4.

## Tasks

+  [ ] The probes kept where this library keeps its measurements, and its own check timed before any change (`make check` from an empty build, and its slowest modules)
+  [ ] The proofs of `Perm` made irrelevant, or the reason against, with the probes and this library's check timed again
+  [ ] A census for opaque operations: which definitions of this library and of its examples stop checking, and what each takes with `opaque unfolding`
+  [ ] The decision, for Sym(n) and for the concrete groups of [#59], as a numbered decision of ADR 0001 with these measurements
+  [ ] The proof of membership that an element of a subgroup as a group carries (`Σ[ x ∈ G ] x ∈ H`): timed after `Perm`, and made irrelevant if it still shows

## Acceptance criteria

+  [ ] In `Scratch.Baseline`, at this library's Sym(m) and at a subgroup of it as a group, no probe takes more than 200 ms
+  [ ] `make check` from an empty build takes no longer than before, with both figures in the pull request
+  [ ] Every example checks as before, by evaluation where it did
+  [ ] ADR 0001 records the decision and what was measured

[#59]: https://github.com/ualib/agda-groups/issues/59
[agda-algebras#653]: https://github.com/ualib/agda-algebras/issues/653
[agda-algebras#654]: https://github.com/ualib/agda-algebras/issues/654

---

### Issue M2-7: A subgroup element's proof of membership: irrelevant, opaque, or several interfaces (#63)

**Labels**: `enhancement`, `milestone-2-finite-groups`, `design`

## Description

Issue [#58] made the group Sym(n) cheap to reason in: its operations are opaque and the two proofs that a permutation carries are irrelevant fields (ADR 0001, § 10).  An element of a subgroup taken as a group (`AsGroup.asGroup`, ADR 0001's decision 10) is still a pair `Σ[ x ∈ G ] x ∈ H` whose proof of membership is an ordinary, relevant term, and Agda compares it whenever it compares two spellings of a product in the subgroup.  William decided on 2026-12-20 to keep that proof relevant for now and to weigh the alternatives here: the proof irrelevant, the subgroup's operations opaque, or several interfaces that a user chooses from.

**What was measured**, on one machine (an i9-12900H, mains power, pinned to one core, `agda --profile=definitions`), with `Scratch.Membership` in `probes/`: two copies of `asGroup`, over the same parameters, that differ only in whether an element's proof of membership is relevant.  For a product of five factors compared through two openings of the group's operations, in a subgroup of Sym(m), the times are as follows:

| Sym(n) | The library's `asGroup` | The copy, membership relevant | The copy, membership irrelevant |
| --- | --- | --- | --- |
| As it was (`cf8c969`) | 28.6 s | 27.1 s | 7.2 s |
| Proofs irrelevant, operations transparent (`0352c59`) | 142 ms | 119 ms | 21 ms |
| Proofs irrelevant, operations opaque (`1114fc5`) | 44 ms | 35 ms | under 10 ms |

The first row is one sitting of 2026-12-20 on a loaded machine, the second a quiet sitting the same night, and the third the next morning; compare within a row.  Inside an `opaque` block that unfolds Sym(n)'s operations, where every definition that computes in the group sits, the same five-factor product takes 137 ms (`Scratch.Inside`); how much of that is the membership proof is not yet measured.

**What the proof carries**.  For a subgroup given by generators, membership is a word in the generators that evaluates to the element, which this library's design keeps (ADR 0001, § 2); for other decidable subgroups it is whatever the predicate is.  Making it irrelevant forgets that word in the element, though the decider can give a word back.

**The options** are as follows:

+  **Irrelevant membership**: the carrier a record with the element and its proof as an irrelevant field, as `Scratch.Membership`'s second copy has it, with the proof recomputed from the subgroup's decider where one is needed.  It changes decision 10's carrier and the 18 modules that mention `asGroup` or `asFiniteGroup`, each match on `(x , p)` among them, and the subgroup's enumeration.
+  **Opaque operations for the subgroup**: the product, identity and inverse of `asGroup` behind opaque names, as Sym(n)'s now are, the membership left relevant.
+  **Several interfaces**: a direct definition, one behind `opaque`, and one with irrelevant proofs, for the user to choose from, with the maps between them.  A subgroup is a subgroup of one group, so a cost/benefit analysis must count what moving a subgroup, an element or a theorem from one interface to another costs, against what each saves.

**Dependencies**: M2-6.

## Tasks

+  [ ] The membership's share inside an `opaque` block that unfolds the operations, with `Scratch.Membership`'s copies under `Scratch.Inside`'s probes
+  [ ] A prototype of each option beside the library, measured with the probes of `probes/` before and after, in one sitting
+  [ ] What each option changes for an importer: the modules that match on `(x , p)`, the enumeration of a subgroup, and the word that membership in a generated subgroup carries
+  [ ] The cost/benefit analysis of several interfaces (direct, opaque, irrelevant), with the maps between them
+  [ ] The decision, as a numbered decision of ADR 0001 with these measurements

## Acceptance criteria

+  [ ] A table of the probes under each option, from one machine and one sitting, in the pull request
+  [ ] ADR 0001 records the decision and what was measured

[#58]: https://github.com/ualib/agda-groups/issues/58

---

### Issue M2-8: Lemmas at a concrete group through agda-algebras' sealed views (#66, closed)

**Labels**: `enhancement`, `milestone-2-finite-groups`, `design`

## Description

Issue [#59] ran the probes of [#58] over every concrete group this library builds, and found that a lemma about groups is slow to apply, or does not apply, at every group whose operations compute.  William decided on 2026-12-21 to change none of those constructions, and to apply lemmas at a concrete group through agda-algebras' sealed view of it once that is released and pinned here (ADR 0001, § 10, decision 19).  This issue adopts the view.

**What was measured** ([`probes/README.md`], one pass on an i9-12900H on mains power, 2026-12-21): a product of five factors, written through one opening of the group's operations and given where the same product through another opening is expected, takes the following:

| Group | (((ab)c)d)e | `∼-sym` and `∼-trans`, elements implicit |
| --- | --- | --- |
| An arbitrary group, Sym(m), a quotient of either | under 10 ms | under 10 ms |
| V₄, S₃, ℤ/2, ℤ/3, ℤ/6 by their tables, and ℤ/n | under 10 ms | do not check |
| a subgroup of each of those | 0.3 to 2.2 s | 25 ms or less |
| A₅ by its table | 1.4 s | no answer in 60 s |
| a subgroup of A₅ | a 4 GB heap exhausted, at three factors | 0.7 s |
| Sym(m), re-tabulated | no answer in 60 s, at four factors | 5.5 and 7.7 s |
| a subgroup of the units of ℤ/p | 12 s | 26 and 59 ms |
| SL_n(F) | no answer in 60 s, at four factors | 1.2 s, and does not check |

**What a sealed view is**.  The group on the same setoid, with its three operations as `opaque` names, isomorphic to the group by the identity map.  A comparison in the view stops at the names, as it does in an arbitrary group, and Agda reads a lemma's implicit elements off them.  A prototype in `probes/` (`Scratch.Sealed`) takes every probe under 10 ms, the implicit lemmas included, at the view of A₅, of a subgroup of A₅, of S₃ and of ℤ/6, and of Sym(3) re-tabulated.  agda-algebras' pull request [agda-algebras#658] gives every structure such a view (`Classical.Sealed.Group`'s `Sealedᵍᵖ`), with lemmas that each sealed operation agrees with the group's and that a subgroup or decidable subgroup of the group is one of the view and back; it was open on 2026-12-21 and is not at this library's pin.

**What it leaves as it is**.  The group itself, where the examples compute by `refl` and by decision; so a module computes in the group and applies lemmas in the view, moving subgroups and memberships across.  Issue [#63] weighs the view among the interfaces of a subgroup taken as a group.

**Dependencies**: M1-6.

## Tasks

+  [ ] The pin moved to the release of agda-algebras that has the sealed views, with `make check`, `make probes` and `make probe-times` passing
+  [ ] The probes at agda-algebras' own view, in place of `Scratch.Sealed`'s prototype, at every group of the table with a probe over 200 ms, and their bounds
+  [ ] What this library needs to move across: a finite group's enumeration, a decidable subgroup, a membership, and a subgroup taken as a group, between a group and its view
+  [ ] An example in the library that applies a lemma with implicit elements through the view, at a subgroup of a group given by its table
+  [ ] The rule in `CONTRIBUTING.md` (compute in the group, apply lemmas in its view), and ADR 0001's decision 19 with what was measured

## Acceptance criteria

+  [ ] A table of the probes at the view of every group whose own row has a probe over 200 ms, from one machine and one sitting, with each under its bound in `make probe-times`
+  [ ] An example in the library applies a lemma through the view
+  [ ] ADR 0001 records the adoption

[#58]: https://github.com/ualib/agda-groups/issues/58
[#59]: https://github.com/ualib/agda-groups/issues/59
[#63]: https://github.com/ualib/agda-groups/issues/63
[agda-algebras#658]: https://github.com/ualib/agda-algebras/pull/658
[`probes/README.md`]: https://github.com/ualib/agda-groups/blob/main/probes/README.md

---

### Issue M2-9: A decidable subgroup at another universe level, and the notions that take a level (#77)

**Labels**: `enhancement`, `milestone-2-finite-groups`

## Description

Several notions of the library quantify over every decidable subgroup at one universe level, which they take as an argument: `OnlyEnds ℓ′` and `Maximal ℓ′` of `Groups.Subgroups.Notions`, and the statement that two subgroups generate G in the form [#56] uses (every decidable subgroup that holds K and L is G).  A use then meets a subgroup at another level (the product of two permuting subgroups, a normalizer, an intersection), and has to bring it to the level of the statement by hand.  The two steps exist in `Groups.Subgroups.Basic`: `memo` remembers a subgroup's decider as a table, at the level 0ℓ, with `memo-≐`, and `liftᵈ` lifts a subgroup, with `liftᵈ-≐`.  Nothing composes them, and no notion is carried from one level to another.  `Groups.Permutations.Primitivity` has both for congruences (`relevel`, `relevel-⇔`, `primitive-relevel`).  A development that uses the library wrote the composition out twice before naming it, and another of its modules states a result for subgroups at the level 0ℓ alone, where the level of such a statement and the level of a product agree; this issue takes the composition as a candidate.  For a finite group G, the following:

+  **A subgroup at any level**: for a decidable subgroup H and a level ℓ′, the subgroup `liftᵈ ℓ′ (memo H)`, which is at the level ℓ′ and has the elements of H, under one name, with its `≐`.
+  **The notions at every level**: `OnlyEnds ℓ′ H K` gives `OnlyEnds ℓ″ H K`, and `Maximal ℓ′ H` gives `Maximal ℓ″ H`, as `primitive-relevel` does for primitivity; and the same for every other notion of the library that takes the level of the subgroups it quantifies over, found by a sweep.
+  **Whether the argument is needed**: with these lemmas a notion at the level 0ℓ is equivalent to the same notion at every level.  Say whether each notion should then fix its level and offer the general form as a lemma, or keep the argument.

**Dependencies**: M2-3.

## Tasks

+  [ ] The subgroup at another level, with its `≐`
+  [ ] `OnlyEnds` and `Maximal` from one level to another, and the other notions that a sweep of the library finds
+  [ ] The decision on the level argument, recorded in the modules it touches
+  [ ] An example: a maximal subgroup shown maximal at the level 0ℓ and used at another level

## Acceptance criteria

+  [ ] Proved for every finite group under the flags with no postulate
+  [ ] No module composes `memo` and `liftᵈ` by hand

[#56]: https://github.com/ualib/agda-groups/issues/56

---

### Issue M2-10: Two idioms written out in several modules: agda-stdlib's decider along a projection, and the positive size of a finite setoid with an element (#80)

**Labels**: `enhancement`, `milestone-2-finite-groups`, `formalization`

## Description

The review of pull request [#68] ([#16]) found two small idioms that several modules each write out.  They are the following:

+  **The equality of a subsetoid, decided through the first projection**: `u ≟ v = proj₁ u ≟ proj₁ v`.  This is agda-stdlib's `Relation.Binary.Construct.On.decidable` at `proj₁`: `Groups.Finite.Subset` builds `subsetoid` with that module's `setoid`, and `On.decidable proj₁ _≈_ _≟_` has the type `Decidable (Setoid._≈_ (subsetoid P))` and equals the idiom by `refl` (checked on 2026-12-23).  Pull request [#68] defines its `_≟Ω_` so.  Three modules still write it out: `_≟ᴺ_` (private) in `Groups.Sylow.PGroups`; `_≟ⁿᶻ_` in `Groups.Linear.GL`, and the inline `λ b c → proj₁ b ≟ᴹ proj₁ c` there for the equality of `frameSetoid`; and `_≟ᵒ_` in `Groups.Permutations.Pairs`, which decides the equality of `subsetoid distinct` componentwise on the pair under the first projection.
+  **A finite setoid with an element has positive size**, by agda-stdlib's `nonZeroIndex` at the index of the element.  `Groups.Sylow.Cauchy` uses it privately for |G| ≥ 1 (`0<order`, at the index of ε), and `Groups.Subgroups.Cosets` and `Groups.Homomorphisms.Quotients` each write it inline for the index of a subgroup, at the coset of ε (`nonZeroIndex (idx (cosets K) ε)` in the first).  Nothing in agda-stdlib 2.4.1 or agda-algebras 3.0.0 states it for this library's finite setoids; `FiniteGroup` has no public `0 < order`, and `Groups.Finite.Subset`'s `∈⇒0<∣P∣` is the same fact for a decidable subset.

William decided on 2026-12-23 to leave the sites outside [#68]'s own modules as they are there, and to lift them here.

**Dependencies**: M2-2, M2-3, M4-2.

## Tasks

+  [ ] `_≟ᴺ_`, `_≟ⁿᶻ_`, the inline decider of `frameSetoid`'s equality and `_≟ᵒ_` defined by `On.decidable`, each named one with its name and type kept
+  [ ] The positive size of a finite setoid with an element, in `Groups.Finite.Setoid`, and `0 < order` public for a finite group, with the three sites using them
+  [ ] `make check`, `make probes` and `make probe-times` passing, with no statement's type changed

## Acceptance criteria

+  [ ] Neither idiom is written out in a module: the first is agda-stdlib's everywhere, and the second has one definition in the library

[#16]: https://github.com/ualib/agda-groups/issues/16
[#68]: https://github.com/ualib/agda-groups/pull/68

---

### Issue M2-11: What a with over an order proved by a bijection costs at an arbitrary finite group (#88)

**Labels**: `enhancement`, `milestone-2-finite-groups`, `formalization`

## Description

A `with` over an equation of orders that the library proves through a bijection, by `Groups.Finite.Setoid`'s `inverse⇒≡` or the counting behind it, is slow or exhausts the heap at an arbitrary finite group, and costs under 10 ms at the groups given by tables.  The review of pull request [#82] ([#41]) measured it, and [#82] reproduced four rows at its head.  Nothing is blocked: `rewrite`, a `let` or `proj₁` avoid the `with`, as for Cauchy's pair ([#79]).  This issue is to find what costs, remove it where it can be removed, and pin what is left with a probe.

**What was measured** (2026-12-28 and 29, one core of an i9-12900H on mains power, a heap of 4 GB, a timeout of 75 s, `--profile=definitions`, load averages of 2.7 to 3.6 while other sessions ran; each module has one clause, `w with L … | _ = 0`, with L the lemma applied to the module's parameters), as follows:

| The lemma | Its arguments | Result |
| --- | --- | --- |
| `DirectProduct.∣G×1∣≡∣G∣` | G and K arbitrary finite groups | 5.7 s; 5.6 s at [#82]'s head after its review |
| `Family.∣factor∣≡∣G∣` | an arbitrary family on `Fin k` | heap exhausted, 55 s |
| `Power.∣factor∣≡∣G∣` | G, k and i arbitrary | heap exhausted, 55 s; no answer in 75 s after the review, where it is the family's lemma |
| `Cosets.lagrange` | G and H arbitrary | heap exhausted, 41 s; reproduced |
| `AsGroup.∣image∣≡∣K∣` | arbitrary | no answer in 75 s |
| `Subgroups.∣trivial∣≡1` | G arbitrary | 94 ms |
| the first three | at ℤ/2 × S₃, the family ℤ/2, ℤ/3, and (ℤ/3)², by their tables | under 10 ms each |
| `Cosets.lagrange` | S₃ by its table, at its trivial subgroup | 341 ms |

So the cost is at an arbitrary group, where the count of a subgroup's members is a term over an enumeration that does not compute, and not at a group given by its table, where it computes.  What Agda does with that term during the `with` has not been measured.

**What this issue is to do**.  The candidates, each to be measured on the rows above before one is chosen, are the following:

+  **What costs**: whether it is the type of the `with`'s expression, which names `∣ H ∣`, as [#79] found for `ord g`.  A `with` over a variable of the same type, and one over the lemma with its proof behind `opaque`, tell the type from the proof.
+  **The size of a decidable subset behind `opaque`**, with the lemmas of `Groups.Finite.Subset`'s `Counting` proved inside the block, so that a type naming `∣ H ∣` does not unfold it, and `∣ H ∣` still computing at a closed group in a block that unfolds it.
+  **`inverse⇒≡`'s proof behind `opaque`**, the sizes left to compute.

**Dependencies**: M2-2, M2-3, M2-5, M3-1.

## Tasks

+  [ ] The rows above measured again at `main`, with the two controls that tell the type from the proof
+  [ ] The remedy chosen from the measurements, or the finding that none removes the cost, recorded in the module whose lemma it concerns
+  [ ] A probe per row, with a bound, in `probes/`, and a row in `probes/README.md`; a row over the README's four seconds left out as a comment, with its time

## Acceptance criteria

+  [ ] Each row's time is in `probes/README.md`, and either a `with` over each lemma at an arbitrary group takes under a second, or the module states what to write instead and why

[#41]: https://github.com/ualib/agda-groups/issues/41
[#79]: https://github.com/ualib/agda-groups/issues/79
[#82]: https://github.com/ualib/agda-groups/pull/82

<!-- END GENERATED: milestone-2 -->

## Milestone 3: Cosets and actions

<!-- BEGIN GENERATED: milestone-3 -->

### Issue M3-1: Cosets, the index and Lagrange's theorem (#9, closed)

**Labels**: `milestone-3-cosets-actions`, `formalization`

## Description

For a finite group G and a subgroup H, the following:

+  **Cosets**.  The left cosets gH, as the classes of agda-algebras' `Coset` relation (x ∼ y when x⁻¹y ∈ H, decidable when H is); the coset space G/H as a finite setoid (agda-algebras' `cosetSetoid`, with `cosetAlgebra-FiniteAlgebra`); each coset in bijection with H, by h ↦ gh; and the right cosets, with the bijection gH ↦ Hg⁻¹ between the two coset spaces.
+  **The index** |G : H|, the number of left cosets, equal to the number of right cosets.
+  **Lagrange's theorem** (Gorenstein 1.2.1; Isaacs X.8; Aschbacher (1.5); Kurzweil and Stellmacher 1.1.7; Rotman 2.11): |G| = |G : H| |H|, so the order of H divides the order of G.
+  **The tower law** (Isaacs X.10; Rotman, Exercise 2.10): |G : K| = |G : H| |H : K| for K ≤ H ≤ G, with |H : K| the index of K in H as a finite group in its own right.
+  **Orders force inclusions**: a subgroup of H with the order of H contains H, so that an equality of subgroups can be proved from one inclusion and the orders.

The books are those of the plan's [sources].

**Dependencies**: M2-3.

## Tasks

+  [ ] Cosets, the coset space and the bijections
+  [ ] The index, Lagrange's theorem and the tower law

## Acceptance criteria

+  [ ] Proved for every finite group under the flags with no postulate
+  [ ] The index of a subgroup of order 2 in S₃ computed as 3 by evaluation

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M3-2: Group actions, orbits and stabilizers (#10, closed)

**Labels**: `milestone-3-cosets-actions`, `formalization`

## Description

For a finite group G acting on a finite setoid X, the following:

+  **Actions**.  The library's notion of an action of a finite group on a finite setoid, and how it relates to agda-algebras' `RightAction` (`Classical.Structures.Group.IndexAction`) and to its G-sets (`Classical.Structures.Group.GSet`); and the actions later issues use: left multiplication on G/H (agda-algebras' `CosetAction`), conjugation on G, and conjugation on the conjugates of one subgroup H, which ADR 0001 (§ 4) takes as the finite setoid of G's elements with g and h the same when gHg⁻¹ ≐ hHh⁻¹, that is, G/N_G(H), so that G acts on them by left multiplication on cosets.
+  **Orbits, stabilizers and fixed points**.  The orbit of x, decidable by a search over G, so that the orbits partition X (M2-2); the stabilizer Gₓ, a decidable subgroup; the fixed points, a decidable subset; transitive actions, regular actions (transitive, with every stabilizer trivial), and the conjugate stabilizer of gx (the stabilizer of gx is gGₓg⁻¹, stated as inclusions).
+  **The orbit-stabilizer theorem** (Isaacs 1.4; Aschbacher (5.11); Kurzweil and Stellmacher 3.1.5; Rotman 3.19): the orbit of x is in bijection with G/Gₓ, so |Gx| = |G : Gₓ|, which divides |G|.
+  **The orbit equation**: |X| is the sum of the sizes of the orbits, that is, the sum of |G : Gₓ| over a set of representatives of the orbits.
+  **Transitive actions as coset actions** (Gorenstein 2.7.1): a transitive action of G on X is equivalent to the action on G/Gₓ, which agda-algebras' `IsCosetAction` describes; stated for finite actions where agda-algebras lacks it.

The books are those of the plan's [sources].

**Dependencies**: M3-1.

## Tasks

+  [ ] Actions, and their relation to agda-algebras' actions and G-sets
+  [ ] Orbits, stabilizers and fixed points, decidable
+  [ ] The orbit-stabilizer theorem and the orbit equation

## Acceptance criteria

+  [ ] Proved for every finite group and every finite action under the flags with no postulate
+  [ ] The orbits and stabilizers of S₃ acting on `Fin 3` computed by evaluation

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M3-3: Products of subgroups and internal direct products (#11, closed)

**Labels**: `milestone-3-cosets-actions`, `formalization`

## Description

For subgroups H and K of a finite group G, with HK the set of products hk (agda-algebras' complex product `_∙ᶜ_`), the following:

+  **The product formula** (Gorenstein 1.2.2; Isaacs X.2; Aschbacher (1.7)(3); Kurzweil and Stellmacher 1.1.6; Rotman 2.20): |HK| |H ∩ K| = |H| |K|, by the map from H × K onto HK, each of whose fibers has |H ∩ K| elements.
+  **HK is a subgroup exactly when HK = KH** (Gorenstein 1.2.2; Isaacs X.1; Aschbacher (1.7)(1); Kurzweil and Stellmacher 1.1.5; Rotman, Exercise 2.47).  agda-algebras' `Complements` has the direction from permuting (`permuting-∙ᶜ-isSubgroup`) and that a normal subgroup permutes with every subgroup (`normal-permutes`); this issue adds the converse, with HK = KH stated as inclusions.
+  **Complements**: if N ∩ K is trivial and NK = G, then |K| = |G : N|; so of two complements of N, one inside the other, each contains the other.
+  **Internal direct products** (Gorenstein 1.2.12; Isaacs X.22 and X.23; Aschbacher (1.9); Kurzweil and Stellmacher 1.6.1; Rotman 2.29): if M and N are normal and M ∩ N is trivial, then every element of M commutes with every element of N, MN is a normal subgroup of order |M| |N|, and MN is isomorphic to the product M × N of agda-algebras' `Classical.Structures.Group.Product`.
+  **Dedekind's law** (Isaacs X.3; Aschbacher (1.14)) is agda-algebras' `dedekindˡ` and `dedekindʳ` (`Classical.Structures.Group.Dedekind`); restate it here for decidable subgroups only if a statement of this library needs that form.

The books are those of the plan's [sources].

**Dependencies**: M3-1.

## Tasks

+  [ ] The product formula
+  [ ] HK a subgroup exactly when HK = KH, and the orders of complements
+  [ ] Internal direct products

## Acceptance criteria

+  [ ] Proved for every finite group under the flags with no postulate

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M3-4: Conjugation, normalizers, centralizers and generated subgroups (#12, closed)

**Labels**: `milestone-3-cosets-actions`, `formalization`

## Description

For a finite group G, the following:

+  **Normalizers**.  The normalizer of a subgroup H, the g with gHg⁻¹ ⊆ H and g⁻¹Hg ⊆ H (in a finite group one inclusion gives the other, by orders), as a decidable subgroup with the conjugates of agda-algebras' `Conjugate`, by M2-3's textbook decider, and by the generators when H is given by them (ADR 0001, § 2: gag⁻¹ and g⁻¹ag in H for each generator a); H is normal in its normalizer, and H is normal in G exactly when its normalizer contains G.
+  **The number of conjugates of a subgroup** is the index of its normalizer (Gorenstein 1.2.3(iii); Isaacs 1.6; Aschbacher (5.12); Rotman 3.21(ii)), from M3-2 with G acting by conjugation on the conjugates of H.
+  **Centralizers and the center**.  The centralizer of an element and of a decidable subset (agda-algebras' `Centralizer`), decidable; the center Z(G), decidable and normal, and the set of fixed points of the conjugation action.
+  **The number of conjugates of an element** x is the index of its centralizer (Gorenstein 1.2.3(i); Isaacs 1.5; Rotman 3.21(i)).
+  **The subgroup generated by a decidable subset** S, ⟨S⟩: the least subgroup that holds S, as M2-3's generated subgroup of the list of S's elements (membership a word, leastness its universal property, stated as "every subgroup that holds S holds ⟨S⟩"), with decidable membership in every finite group, by closing S under products and inverses in at most |G| steps, which the pigeonhole principle bounds (M2-2).  This is the decider a theorem about every finite group needs; M2-3's certified Schreier vector decides the same predicate faster for a concrete group.
+  **The order of an element** (Isaacs X.9; Kurzweil and Stellmacher 1.1.8; Rotman 2.12): the cyclic subgroup ⟨g⟩; the order of g, the least n ≥ 1 with gⁿ = 1, which exists by the pigeonhole principle and is found by search; it is the order of ⟨g⟩, so it divides the order of G, and g raised to the order of G is 1.

The books are those of the plan's [sources].

**Dependencies**: M3-2.

## Tasks

+  [ ] Normalizers, and the number of conjugates of a subgroup
+  [ ] Centralizers, the center, and the number of conjugates of an element
+  [ ] Generated subgroups and the order of an element

## Acceptance criteria

+  [ ] Proved for every finite group under the flags with no postulate
+  [ ] The center of S₃ and the orders of its elements computed by evaluation

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M3-5: Conjugacy classes and the class equation (#13, closed)

**Labels**: `milestone-3-cosets-actions`, `formalization`

## Description

For a finite group G, the following:

+  **Conjugacy classes**: x and y conjugate when y = gxg⁻¹ for some g, decidable by a search over G; the classes are the orbits of the conjugation action (M3-2), and the class of x has as many elements as the index of the centralizer of x (M3-4), so its size divides |G|; a class has one element exactly when its element is central.
+  **The class equation** (Gorenstein 1.2.3(ii); Kurzweil and Stellmacher 3.1.8; Isaacs, p. 5): |G| = |Z(G)| + Σᵢ |G : C_G(xᵢ)|, the sum over representatives xᵢ of the classes of more than one element.

The books are those of the plan's [sources].

**Dependencies**: M3-4.

## Tasks

+  [ ] Conjugacy classes and their sizes
+  [ ] The class equation

## Acceptance criteria

+  [ ] Proved for every finite group under the flags with no postulate
+  [ ] The class equation of S₃, 6 = 1 + 2 + 3, computed by evaluation

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M3-6: Quotient groups and the correspondence theorem (#14, closed)

**Labels**: `milestone-3-cosets-actions`, `formalization`

## Description

For a finite group G and a decidable normal subgroup N, the following:

+  **The quotient group G/N**: the quotient of G's underlying algebra by agda-algebras' congruence of a normal subgroup (`Classical.Structures.Group.Congruences`, with `_╱_` of `Setoid.Congruences.Basic`), as a group that satisfies the group equations, and as a finite group, finite as ADR 0001 says (by the enumeration of G, or otherwise), with |G/N| = |G : N|; and the projection from G onto G/N, a homomorphism whose kernel is N.  agda-algebras has the quotient algebra but not the quotient group.
+  **The correspondence theorem** (Gorenstein 1.2.4(ii); Isaacs X.21; Aschbacher (1.6); Rotman 2.28): the subgroups of G/N correspond to the subgroups of G that contain N, by image and preimage, preserving inclusion, normality and index, each stated with inclusions; in particular the preimage of a subgroup of G/N of order m has order m |N|.
+  **The second isomorphism theorem** (Gorenstein 1.2.6; Isaacs X.20; Aschbacher (1.7)(2); Kurzweil and Stellmacher 1.2.6; Rotman 2.26): for a subgroup H, HN/N is isomorphic to H/(H ∩ N), so |HN : N| = |H : H ∩ N|.

The books are those of the plan's [sources].

**Dependencies**: M3-1.

## Tasks

+  [ ] The quotient group, finite, with its order and the projection
+  [ ] The correspondence theorem
+  [ ] The second isomorphism theorem

## Acceptance criteria

+  [ ] Proved for every finite group under the flags with no postulate
+  [ ] The quotient of S₃ by its normal subgroup of order 3 computed as a group of order 2 by evaluation

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

<!-- END GENERATED: milestone-3 -->

## Milestone 4: p-groups and Sylow's theorems

<!-- BEGIN GENERATED: milestone-4 -->

### Issue M4-1: p-groups acting on finite setoids, and the center of a p-group (#15, closed)

**Labels**: `milestone-4-sylow`, `formalization`

## Description

For a prime p, the following:

+  **p-groups**: a finite group whose order is a power of p; a p-subgroup of G, a subgroup whose order is a power of p; and subgroups and quotients of p-groups are p-groups (by Lagrange's theorem, M3-1 and M3-6).
+  **The fixed points of a p-group action** (Aschbacher (5.14); Kurzweil and Stellmacher 3.1.7): if a p-group P acts on a finite setoid X, then |X| ≡ |X^P| (mod p), where X^P is the set of fixed points.  Every orbit outside X^P has a power of p greater than 1 as its size (the orbit-stabilizer theorem, M3-2), so the orbit equation reduces modulo p to the fixed points (M2-2).
+  **A nontrivial p-group has a nontrivial center** (Gorenstein 1.2.11(i); Isaacs 1.19; Aschbacher (5.16); Kurzweil and Stellmacher 3.1.11; Rotman 4.4): P acting on itself by conjugation fixes exactly Z(P), so |Z(P)| ≡ |P| ≡ 0 (mod p); stated with a witness, an element of Z(P) other than 1.

The books are those of the plan's [sources].  M3-6 was added to the dependencies on 2026-12-08, since the clause on quotients uses it; the issue was first written with M3-2 and M3-4 alone.

**Dependencies**: M3-2, M3-4, M3-6.

## Tasks

+  [ ] p-groups and p-subgroups
+  [ ] The count of fixed points modulo p
+  [ ] The center of a nontrivial p-group

## Acceptance criteria

+  [ ] Proved for every prime and every finite p-group under the flags with no postulate

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M4-2: Cauchy's theorem (#16, closed)

**Labels**: `milestone-4-sylow`, `formalization`

## Description

+  **Cauchy's theorem** (Isaacs 1.9; Kurzweil and Stellmacher 3.2.1; Rotman 4.2; Aschbacher, Exercise 2.3): if a prime p divides the order of a finite group G, then G has an element of order p.
+  **The proof**: McKay's, as Kurzweil and Stellmacher give it (p. 63) and as Mathlib formalizes it (`exists_prime_orderOf_dvd_card`).  The cyclic group ℤ/p (M2-4) acts by rotation on the set X of p-tuples (x₁, ..., xₚ) of elements of G with x₁ ⋯ xₚ = 1, which is in bijection with the (p − 1)-tuples (M2-2) and so has |G|ᵖ⁻¹ elements, a multiple of p.  The fixed points are the constant tuples (x, ..., x) with xᵖ = 1, of which (1, ..., 1) is one, so by M4-1 there is another, and its entry has order p.  The proof needs neither quotients nor the class equation; take another route only if this one proves costlier, and say why.
+  **A corollary**: a finite group is a p-group exactly when every element has a power of p as its order.

The books are those of the plan's [sources].

**Dependencies**: M4-1, M2-4.

## Tasks

+  [ ] The action of ℤ/p on the p-tuples whose product is 1, and its fixed points
+  [ ] Cauchy's theorem, and the corollary

## Acceptance criteria

+  [ ] Proved for every finite group and every prime under the flags with no postulate

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M4-3: Sylow's first theorem (#17)

**Labels**: `milestone-4-sylow`, `formalization`

## Description

For a finite group G and a prime p, with pᵃ the largest power of p that divides |G| (computed), the following:

+  **Sylow p-subgroups**: subgroups of order pᵃ.
+  **Sylow's first theorem** (Gorenstein 1.2.9(i); Isaacs 1.7; Aschbacher, Sylow's Theorem (1), p. 19; Kurzweil and Stellmacher 3.2.3(a); Rotman 4.14): G has a Sylow p-subgroup.
+  **Every p-subgroup lies in a Sylow p-subgroup** (Gorenstein 1.2.9(i); Isaacs 1.14; Aschbacher, Sylow's Theorem (4)), from the step that a p-subgroup H with p dividing |G : H| lies in a subgroup H′ with |H′ : H| = p.
+  **The route** is this issue's to choose on Milestone 3's counting, and the module states it.  The default: H acts on G/H, its fixed points are the cosets gH with g in the normalizer of H, so p divides the index of H in its normalizer (M4-1); Cauchy's theorem in the quotient of the normalizer by H (M3-6, M4-2) and the correspondence theorem give H′.  This is Mathlib's route (`Sylow.exists_subgroup_card_pow_succ`), and the same counting is the core of Aschbacher's and Kurzweil and Stellmacher's proofs from maximal p-subgroups; it gives the containment as well.  The alternative is Wielandt's count of the subsets of G of size pᵃ (Isaacs' proof of 1.7, Rotman 4.17, and Isabelle's `Sylow.thy`), which avoids quotients but needs the p-adic valuation of a binomial coefficient, absent from agda-stdlib, and the finite setoid of those subsets.

The books are those of the plan's [sources].

**Dependencies**: M4-2, M3-6.

## Tasks

+  [ ] Sylow p-subgroups, and the step from H to H′
+  [ ] Sylow's first theorem, and every p-subgroup in a Sylow p-subgroup

## Acceptance criteria

+  [ ] Proved for every finite group and every prime under the flags with no postulate, with the route stated

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M4-4: Sylow's second theorem (#18)

**Labels**: `milestone-4-sylow`, `formalization`

## Description

For a finite group G and a prime p, the following:

+  **Sylow's second theorem** (Gorenstein 1.2.9(ii); Isaacs 1.12; Aschbacher, Sylow's Theorem (2); Kurzweil and Stellmacher 3.2.3(b); Rotman 4.12(i)): any two Sylow p-subgroups P and Q of G are conjugate.  Q acts on G/P by left multiplication, and |G : P| is prime to p, so by M4-1 some coset gP is fixed; then g⁻¹Qg ⊆ P, and the orders give the other inclusion.
+  **With M4-3**: every p-subgroup of G lies in a conjugate of any given Sylow p-subgroup.
+  **Corollaries**: a Sylow p-subgroup is normal exactly when it contains every Sylow p-subgroup; and the Frattini argument (Gorenstein 1.3.7; Isaacs 1.13; Aschbacher (6.2); Kurzweil and Stellmacher 3.2.7; Rotman 4.18): if N is normal in G and P is a Sylow p-subgroup of N, then G is the product of N and the normalizer of P in G.

The books are those of the plan's [sources].

**Dependencies**: M4-3.

## Tasks

+  [ ] Sylow's second theorem
+  [ ] The corollaries, and the Frattini argument

## Acceptance criteria

+  [ ] Proved for every finite group and every prime under the flags with no postulate

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M4-5: Sylow's third theorem (#19)

**Labels**: `milestone-4-sylow`, `formalization`

## Description

For a finite group G, a prime p and a Sylow p-subgroup P, the following:

+  **Sylow's third theorem** (Gorenstein 1.2.9(iii); Isaacs 1.15 and 1.17; Aschbacher, Sylow's Theorem (3); Kurzweil and Stellmacher 3.2.3(b) and (c); Rotman 4.12(ii)): the number nₚ of Sylow p-subgroups is the index of the normalizer of P, so it divides |G : P| (the tower law, M3-1), and nₚ ≡ 1 (mod p).
+  **The count**, in the two forms of ADR 0001 (§ 4), the textbook's first: the size of the finite setoid Syl_p(G) of the decidable subgroups of order pᵃ under `≐`, enumerated by the conjugates of P, which the second theorem shows to be all of them; and the number of distinct conjugates of P, the size of the finite setoid G/N_G(P).  State both so that Agda computes them for a concrete group, the second by the generators of P.
+  **The proof**: P acts by conjugation on the Sylow p-subgroups.  A Sylow subgroup Q that P fixes is normalized by P, so PQ is a p-subgroup (the product formula, M3-3), hence P ⊆ Q, and P and Q contain each other by their orders.  So P is the only fixed point, and M4-1 gives nₚ ≡ 1 (mod p).

The books are those of the plan's [sources].

**Dependencies**: M4-4, M3-3.

## Tasks

+  [ ] The number of Sylow p-subgroups as a computed natural number
+  [ ] nₚ is the index of a normalizer, divides |G : P|, and is 1 modulo p

## Acceptance criteria

+  [ ] Proved for every finite group and every prime under the flags with no postulate

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M4-6: Worked examples: the Sylow subgroups of small groups (#20)

**Labels**: `milestone-4-sylow`, `formalization`

## Description

Sylow's theorems on concrete groups, checked by evaluation, as follows:

+  **S₃** (agda-algebras' `SymmetricGroup3`): n₂ = 3 and n₃ = 1, with the Sylow subgroups exhibited.
+  **Sym(4)** (M2-4): n₂ = 3 and n₃ = 4.
+  **A₅** (agda-algebras' `AlternatingGroup5`): n₂ = 5, n₃ = 10 and n₅ = 6.
+  **The Klein four-group and ℤ/6**, whose Sylow subgroups are normal.

Record the time each example takes to check, for both forms of nₚ where Agda can compute them (ADR 0001, § 4): the number of conjugates, decided by the generators (the spike of ADR 0001 computed A₅'s three in about 0.2 s each), and the size of Syl_p(G), by a search through generated subgroups (cyclic subgroups for a prime order: the spike counted |Syl₅(A₅)| = 6 and |Syl₃(A₅)| = 10 that way; the Klein four-groups of A₅ and Sym(4) need a second generator).  Where an evaluation costs too much, say so in the module and check what can be checked.

**Dependencies**: M4-5, M2-4.

## Tasks

+  [ ] The examples, with their timings

## Acceptance criteria

+  [ ] Each number above computed by Agda under the flags with no postulate, or the cost that prevents it recorded

---

### Issue M4-7: What a with over the pair of Cauchy's theorem costs: the search behind ord, and the theorem's proof at a closed prime (#79)

**Labels**: `enhancement`, `milestone-4-sylow`, `formalization`

## Description

Cauchy's theorem ([#16], pull request [#68]) returns a pair, `∃[ g ] ord g ≡ p`: an element and a proof about its order.  A `with` over that pair exhausts the heap at S₃, and for an arbitrary finite group at a closed prime.  The module and its examples say what to write instead (`proj₁`, a `let` or a function that matches the pair, each about 10 ms or less), so nothing is blocked; this issue is to remove the cost where it can be removed, and to pin what is left with a probe.

**What was measured** (2026-12-23, one performance core of an i9-12900H on mains power, a heap of 4 GB, `--profile=definitions`, at pull request [#68]; each check has one clause, which matches the pair and returns its element; several of the later runs shared the machine with another job, so their times run high), as follows:

| The group | The check | Result |
| --- | --- | --- |
| S₃ by its table | a `with` over `cauchy prime[3] (divides 2 refl)` | heap exhausted, 22 to 42 s in four runs |
| S₃ | a `with` over a function's argument of type `∃[ g ] ord g ≡ 3` | heap exhausted, 33 s |
| the sealed view of S₃ | the same `with` over an argument | heap exhausted, 79 s |
| S₃ | the same `with` over `∃[ g ] ord₁ g ≡ 3` | heap exhausted, 126 and 145 s |
| S₃ | the same `with` over `∃[ g ] ord′ g ≡ 3` | 32 ms |
| an arbitrary finite group | a `with` over `cauchy prime[3] 3∣` | heap exhausted, 110 s |
| an arbitrary finite group | a `with` over `cauchy pr p∣`, the prime a variable | 2 to 2.6 s |
| an arbitrary finite group | a `with` over an argument of type `∃[ g ] ord g ≡ 3` | 1.6 s |
| an arbitrary finite group | a `with` at the prime 3 over the pair with its proof behind `opaque` | 2 to 2.6 s |
| S₃, and an arbitrary finite group | the element by `proj₁`, by a `let`, by a function that matches the pair | about 10 ms or less |

The rows for an arbitrary finite group were run over `FiniteGroup 0ℓ 0ℓ` and again over `FiniteGroup α ρ`, with the same outcomes; the prime 2 exhausts the heap there as the prime 3 does.  Among groups given by tables, S₃ at the prime 2 and ℤ/6 at the prime 3 exhaust the heap too, and V₄ at the prime 2 gave no answer in 200 s.

The two searches of the table are the following, each equal to `ord` at each of the six elements of S₃ by `refl`:

+  **`ord₁`** is the search as `Groups.Subgroups.Cyclic` writes `ord`'s, agda-stdlib's `search-least⟨_⟩` over the decisions `g ^ⁿ suc (toℕ k) ≟ ε`, with its empty case answered by 6 in place of the proof that some power of g is 1 (`∃power≈ε`);
+  **`ord′`** is a plain recursion that tries n = 1 to 5 by `does (g ^ⁿ n ≟ ε)` and answers 6 otherwise.

So two costs are at work, as follows:

+  **At a group given by its table, the type**: it names `ord g` for a g not yet chosen, and what costs is the search as `ord` writes it, not the proof of existence it carries (`ord₁` has none and exhausts the heap; with the decider `T? (does …)` in the same search the `with` took about 30 s).  `Groups.Subgroups.Cyclic` says of its own theorems that Agda would unfold the search each time it compared or abstracted a type that names `ord g`, and proves each for a variable in the place of `ord g` (its module `Order`).  The sealed view is the prototype of `probes/Scratch/Sealed.agda` with S₃'s enumeration, and it does not remove this cost.
+  **For an arbitrary finite group, the theorem's proof at a closed prime**: `cauchy` matches on the prime, so with the prime a variable it is stuck and the `with` takes about 2 s; at the prime 3 its proof unfolds, and sealing that proof alone brings the `with` back to about 2 s.

Pull request [#68] met a cost of this kind in its own proof: a `with` in the proof of `pGroup⇔ord-powerOf`, in a context whose types name `ord g`, exhausted a 4 GB heap, and `decidable-stable` with a `let` took its place (its description records this).  Which of the two costs that was has not been measured: three nested `with`s of that shape, rebuilt for an arbitrary group by a reader on 2026-12-23, checked in 4 s.

**What this issue is to do**.  The candidates, each to be measured on the rows above before one is chosen, are the following:

+  **`ord` by a search that asks the decider only for yes or no**: a recursion on `does`, as `ord′` is, with every theorem of `Groups.Subgroups.Cyclic` about `ord` kept with its type and `ord g` still computing at a closed element (the examples read orders by `refl`).  Measured for the fifth row only.
+  **The proof part of `cauchy`'s pair behind `opaque`**, the element left to compute.  Measured for the ninth row; at S₃, where the type costs, the `with` still exhausts the heap with the proof sealed.
+  **An opaque predicate "g has order n" in the types of results**: in a scratch module it took the `with` at S₃ from an exhausted heap to 4 to 5 s, and for an arbitrary finite group at the prime 3 it still exhausted the heap.  It changes the statement of Cauchy's theorem, so it is weighed last.

Removing `∃power≈ε` alone is not a candidate: that is `ord₁`.

Sylow's first theorem ([#17]) applies Cauchy's theorem in a quotient, and the worked examples of [#20] run at groups given by their tables; until this lands they take the element by a `let`.  The corollary `cauchy-subgroup` returns a subgroup, and a `with` over its pair took about half a minute at S₃; it could be a row of the probe as well.

**Dependencies**: M3-4, M4-2.

## Tasks

+  [ ] The candidates measured on the rows above, and what is chosen
+  [ ] What is chosen, done, with no statement of `Groups.Subgroups.Cyclic` or of a module that uses `ord` changed in type, unless the third candidate is chosen and William approves the new statements
+  [ ] A probe module in `probes/` with the rows that exhaust the heap today (a `with` over the theorem's pair at S₃, over an argument of its type at S₃, and over the theorem's pair for an arbitrary finite group at a closed prime), each with its bound
+  [ ] The sentences on `with` in `Groups.Sylow.Cauchy` and `Groups.Sylow.Examples.Cauchy` replaced by what then holds

## Acceptance criteria

+  [ ] Each row that exhausts the heap today checks within its bound in `make probe-times`, or the issue records why it cannot
+  [ ] The examples still read each order by `refl`

[#16]: https://github.com/ualib/agda-groups/issues/16
[#17]: https://github.com/ualib/agda-groups/issues/17
[#20]: https://github.com/ualib/agda-groups/issues/20
[#68]: https://github.com/ualib/agda-groups/pull/68

<!-- END GENERATED: milestone-4 -->

## Milestone 5: Further textbook results

<!-- BEGIN GENERATED: milestone-5 -->

### Issue M5-1: Fixed-point-free automorphisms (Gorenstein, Theorem 10.1.2) (#21)

**Labels**: `milestone-5-further`, `formalization`

## Description

For a finite group G and an automorphism α of G that fixes only 1 (α(x) = x implies x = 1), the following:

+  **Automorphisms**: an automorphism of a finite group as a bijective homomorphism (through agda-algebras' homomorphisms of setoid algebras), its fixed points, and α-invariant subgroups (α(H) ⊆ H).
+  **Gorenstein, Lemma 10.1.1(i)**: the map x ↦ x⁻¹α(x) is one-to-one, hence onto (M2-2), so every element of G is x⁻¹α(x) for some x; and the same holds in every α-invariant subgroup, on which α restricts to an automorphism that fixes only 1.
+  **Gorenstein, Theorem 10.1.2**: for each prime p that divides |G|, α leaves exactly one Sylow p-subgroup P of G invariant, and P contains every α-invariant p-subgroup of G.  "Exactly one" is stated as existence and inclusions: two α-invariant Sylow p-subgroups contain each other.  The proof uses Lemma 10.1.1 and Sylow's second theorem (M4-4).

The books are those of the plan's [sources].

**Dependencies**: M4-4.

## Tasks

+  [ ] Automorphisms, fixed points and invariant subgroups
+  [ ] Lemma 10.1.1(i)
+  [ ] Theorem 10.1.2

## Acceptance criteria

+  [ ] Proved for every finite group under the flags with no postulate

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-2: Characteristic subgroups and abelian minimal normal subgroups (#22)

**Labels**: `milestone-5-further`, `formalization`

## Description

For a finite group G, the following:

+  **Characteristic subgroups**: subgroups invariant under every automorphism; a characteristic subgroup of a normal subgroup is normal (Gorenstein 2.1.2(ii); Isaacs 1.10; Aschbacher (8.1)(2); Kurzweil and Stellmacher 1.3.2(a); Rotman 5.20(ii)).
+  **Elements of order dividing p**: in an abelian finite group, the elements x with xᵖ = 1 form a characteristic subgroup.
+  **An abelian minimal normal subgroup of a finite group is an elementary abelian p-group for some prime p** (Gorenstein 2.1.5; Kurzweil and Stellmacher 1.7.4; Aschbacher (8.3) and (8.4)(2)).  For a prime p that divides |N|, the elements of N of order dividing p form a characteristic subgroup of N, hence a normal subgroup of G, nontrivial by Cauchy's theorem (M4-2), so it contains N by minimality in its witnessed form (M2-3).

The books are those of the plan's [sources].

**Dependencies**: M4-2.

## Tasks

+  [ ] Characteristic subgroups, and their normality inside a normal subgroup
+  [ ] Abelian minimal normal subgroups are elementary abelian

## Acceptance criteria

+  [ ] Proved for every finite group under the flags with no postulate

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-3: The commutator subgroup and perfect groups (#23)

**Labels**: `milestone-5-further`, `formalization`

## Description

For a finite group G, the following:

+  **The commutator subgroup** G′, generated by the commutators [x, y] of agda-algebras' `Commutator`, as a decidable subgroup (M3-4) (Gorenstein 2.2.1(vi); Kurzweil and Stellmacher 1.5.1 and 1.5.2; Aschbacher (8.8)(3) and (4); Rotman 2.23): G′ is characteristic, hence normal; G/G′ is abelian; and for a normal subgroup N, G/N is abelian exactly when G′ ⊆ N.
+  **Perfect groups**: G is perfect when G ⊆ G′.
+  **A nonabelian minimal normal subgroup is perfect**.  For N minimal normal in G and nonabelian, with a witness (elements a and b of N with ab ≠ ba), N′ is characteristic in N, hence normal in G (M5-2), and holds the commutator of a and b, which is not 1; so N′ contains N by minimality.  It is a case of the theorem that a minimal normal subgroup is a direct product of isomorphic simple groups (Gorenstein 2.1.5; Aschbacher (8.2) and (8.3)), which this issue proves only if it comes cheap.

The books are those of the plan's [sources].

**Dependencies**: M5-2, M3-6.

## Tasks

+  [ ] The commutator subgroup, and the abelian quotients
+  [ ] Perfect groups, and nonabelian minimal normal subgroups

## Acceptance criteria

+  [ ] Proved for every finite group under the flags with no postulate

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-4: Complements of an abelian normal subgroup and 1-cocycles (#24)

**Labels**: `milestone-5-further`, `formalization`

## Description

For a finite group G, an abelian normal subgroup N, and a complement K of N (N ∩ K is trivial and NK = G), the following:

+  **1-cocycles**: functions φ from K to N with φ(xy) = y⁻¹φ(x)y · φ(y) for all x and y in K (K acting on N by conjugation, written on the right).  The 1-cocycles of a finite K in a finite N form a finite setoid, so they can be counted.
+  **Complements and cocycles** (Aschbacher (17.1); Rotman, Exercise 7.54): the complements of N in G are exactly the sets K_φ = {x φ(x) : x ∈ K} for the 1-cocycles φ, and φ ↦ K_φ is a bijection from the cocycles onto the complements; K_φ contains a subgroup H of K exactly when φ is 1 on H.  Complements are decidable subgroups, and their equalities are inclusions.
+  **Conjugacy classes of complements** (Aschbacher (17.7)): the first cohomology group acts regularly on the conjugacy classes of complements.  This part is optional; the issue says whether it lands.

The books are those of the plan's [sources].

**Dependencies**: M3-3.

## Tasks

+  [ ] 1-cocycles, as a finite setoid
+  [ ] The bijection from the cocycles onto the complements, and the complements that hold a subgroup of K
+  [ ] The conjugacy classes of complements, or why not

## Acceptance criteria

+  [ ] The bijection proved for every finite group under the flags with no postulate

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-5: Primitive groups, blocks and 2-homogeneity (#46, closed)

**Labels**: `milestone-5-further`, `formalization`

## Description

Blocks and primitivity for actions of a finite group on a finite setoid, the action on 2-element subsets, and one lemma about primitive groups that rests on the definitions alone.  For a finite group G acting transitively on a finite setoid X, the following:

+  **Blocks and congruences** (Cameron, *Permutation Groups*, 1999, § 1.9; Aschbacher, § 5, p. 18, has them as G-invariant partitions and systems of imprimitivity): a congruence is a G-invariant equivalence relation on X; a block is a subset B of X with gB = B or gB ∩ B = ∅ for every g in G; every congruence class is a block, and every nonempty block is a congruence class.  G is primitive if its only congruences are equality and the universal relation.  Over the library's finite setoids a congruence is a decidable G-invariant equivalence relation.
+  **Primitivity and point stabilizers** (Cameron, Theorem 1.7(c); Aschbacher (5.19)): a transitive group is primitive if and only if the stabilizer of a point is a maximal subgroup, through the correspondence between the blocks that hold a point y and the subgroups between Gᵧ and G (Aschbacher (5.18)).  Also Cameron's Theorem 1.7(a), that a 2-transitive group is primitive, and his 1.7(b), that a nontrivial normal subgroup of a primitive group is transitive, if it comes cheaply.
+  **Transitive subgroups** (Aschbacher (5.20)), optional, since it needs M3-3's products of subgroups: for G transitive on X, a point x and a subgroup H, H is transitive on X if and only if G = GₓH.
+  **The action on 2-element subsets**: G acts on the unordered pairs of distinct points of X, and the setwise stabilizer of a pair is a decidable subgroup.  G is 2-homogeneous when this action is transitive (Cameron, § 5.2, says 2-set-transitive).
+  **The lemma**: let G act primitively on X, with at least 3 points, and let a and b be distinct points of X.  If some subgroup H of G maps {a, b} to itself and is transitive on X ∖ {a, b}, then G is 2-homogeneous.

## The lemma's proof (on paper, from the definitions)

Let Γ be the graph on X whose edges are the images under G of the pair {a, b}.  G acts on Γ, transitively on its vertices and on its edges, so every vertex has the same degree d.  Since H maps {a, b} to itself, preserves Γ and is transitive on X ∖ {a, b}, every point of X ∖ {a, b} has the same number t of neighbors in {a, b}.  The three cases are as follows:

1.  t = 0: a and b have no neighbor but each other, so d = 1 and Γ is a perfect matching.  The relation "x = y, or x and y are adjacent" is a G-invariant equivalence relation with classes of two points, neither equality nor universal since X has at least 3 points; so G is not primitive.
2.  t = 1: no point is adjacent to both a and b, so the edge {a, b} lies in no triangle, and since G is transitive on the edges, no edge does.  So the neighborhoods N(a) and N(b) are disjoint and hold no edge, and they cover X, since b is in N(a), a is in N(b), and every other point is adjacent to exactly one of a and b.  Each has d points, so X has 2d points and d ≥ 2.  A point of N(b) has its d neighbors in N(a), which has d points, so Γ is the complete bipartite graph with parts N(a) and N(b).  The relation "x = y, or x and y are not adjacent" is then a G-invariant equivalence relation with classes N(a) and N(b), neither equality nor universal; so G is not primitive.
3.  t = 2: a is adjacent to every other point, so d is one less than the number of points, Γ is complete, every pair is an image of {a, b}, and G is 2-homogeneous.

So in a primitive G only t = 2 can occur.  The relations of cases 1 and 2 give the congruences explicitly, which suits congruences that are decided rather than merely asserted.  The session checks this proof before formalizing it.

The books are those of the plan's [sources], with Cameron's *Permutation Groups* (London Mathematical Society Student Texts 45, 1999) added for this issue; Aschbacher's numbers were read from the book on 2026-12-04 (p. 18), Cameron's from his text the same day.

**Dependencies**: M3-2.

## Tasks

+  [ ] Congruences, blocks and primitivity for a transitive action on a finite setoid
+  [ ] Cameron's Theorem 1.7(a) and (c) (with Aschbacher (5.18)), and 1.7(b) or why not
+  [ ] Aschbacher (5.20), or why not
+  [ ] The action on 2-element subsets, its stabilizers, and 2-homogeneity
+  [ ] The lemma, with each of its three cases a named lemma
+  [ ] Examples: S₄ on 4 points is primitive and 2-homogeneous; the dihedral group of order 8 on the vertices of a square is not primitive, and the stabilizer of a diagonal and the stabilizer of a side are each transitive on the other two vertices, giving cases 1 and 2 (Γ the two diagonals, and the square itself)

## Acceptance criteria

+  [ ] The lemma proved for every finite group and every finite action under the flags with no postulate

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-6: Factorizations of a finite group (#51)

**Labels**: `milestone-5-further`, `formalization`

## Description

A finite group G is *factorized* by two subgroups A and B when G = AB.  Factorizations are how one group acts transitively inside another, and the elementary facts about them are used throughout the theory of permutation groups and of maximal subgroups.  For a finite group G and decidable subgroups A and B, the following:

+  **The order criterion**: G = AB exactly when |A||B| = |G||A ∩ B|, from the product formula of `Groups.Subgroups.Products` (M3-3).
+  **Factorizations and actions**: G = AB exactly when A is transitive on the cosets of B, and exactly when B is transitive on the cosets of A; then A ∩ B is the stabilizer in A of the coset B, and |A : A ∩ B| = |G : B|.
+  **Conjugates of the factors**: if G = AB, then G = AᵍBʰ for all g and h in G, and Aᵍ ∩ Bʰ is conjugate to A ∩ B.
+  **No factorization by two conjugates**: if A is a proper subgroup of G, then G ≠ AAᵍ for every g in G.
+  **Overgroups of a factor**: if G = AB and A ⊆ C, then G = CB and C = A(B ∩ C), the second from agda-algebras' `dedekindˡ`.
+  **The Frattini argument**, after Aschbacher (6.3): for subgroups X and H, G = N_G(X)H exactly when every conjugate of X is a conjugate by an element of H.  This item first read "a factorization that Sylow's second theorem gives: if N is normal in G and P is a Sylow p-subgroup of N, then G = N_G(P)N"; by William's decision of 2026-12-19 that form is [#18]'s, where it follows from this one with Sylow's second theorem in N.
+  **Maximal subgroups of a perfect group**: a maximal subgroup of a perfect group contains its center.

Each statement's number in the plan's [sources] was read from the books on 2026-12-19, as the conventions file asks, as follows: the order criterion, Dixon 9.T.1, with Aschbacher (1.7)(3) for the product formula; the transitivity criteria and the stabilizer, Isaacs 8.5 in its proof and Aschbacher (5.20); |A : A ∩ B| = |G : B|, Dixon 1.T.2; G = AᵍBʰ, Dixon 9.7; no factorization by two conjugates, Kurzweil and Stellmacher, Exercise 1.1.5, and Dixon 9.8; the overgroups of a factor, Kurzweil and Stellmacher 1.1.11 and Aschbacher (1.14); and the Frattini argument, Aschbacher (6.3).  No book in the Sources states that Aᵍ ∩ Bʰ is conjugate to A ∩ B, nor that a maximal subgroup of a perfect group contains its center; the first is named for what it says.

**Dependencies**: M3-2, M3-3, M3-4, M5-5 (the transitivity criterion applies its (5.20)), M5-3 (the last item).  M4-4 was listed for the Sylow form of the Frattini argument, now [#18]'s.

## Tasks

+  [ ] The order criterion, the two transitivity criteria, and the stabilizer
+  [ ] Conjugates of the factors, no factorization by two conjugates, and overgroups of a factor
+  [ ] The Frattini argument after Aschbacher (6.3)
+  [ ] Maximal subgroups of a perfect group, once perfect groups are in
+  [ ] Evaluations on S₄ = Sym(4), from `Groups.Permutations.Symmetric`: five factorizations by two proper subgroups and three pairs that do not factorize it, with each theorem applied in both directions.  This task first read "Evaluations in the small groups of `Groups.Examples`: the factorizations of S₄ by two proper subgroups"; William narrowed it on 2026-12-20 to the set that [#61] evaluates.

## Acceptance criteria

+  [ ] Proved for every finite group under the flags with no postulate
+  [ ] Each statement cites its number in the sources

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources
[#18]: https://github.com/ualib/agda-groups/issues/18
[#61]: https://github.com/ualib/agda-groups/pull/61

---

### Issue M5-7: Primitive prime divisors and Zsigmondy's theorem (#52)

**Labels**: `milestone-5-further`, `formalization`

## Description

The orders of the finite groups of Lie type are products of a power of q and of factors qⁱ ± 1, and many arguments of finite group theory are arguments about which primes divide such an order: which subgroups can hold an element of a given prime order, and which pairs of subgroups can factorize a group.  They run on primitive prime divisors.

For integers a ≥ 2 and n ≥ 1, a *primitive prime divisor* of aⁿ − 1 is a prime that divides aⁿ − 1 and divides no aⁱ − 1 with 1 ≤ i < n.  This issue proves the following:

+  **The properties**: if r is a primitive prime divisor of aⁿ − 1, then a has order n modulo r; so r divides aʲ − 1 exactly when n divides j, and r ≡ 1 (mod n).
+  **Zsigmondy's theorem**: aⁿ − 1 has a primitive prime divisor unless (a, n) = (2, 6), or n = 2 and a + 1 is a power of 2, or (a, n) = (2, 1).
+  **The small exponents first**, by the factors themselves and with no cyclotomic polynomial: n = 3 (a prime other than 3 dividing a² + a + 1), n = 4 (an odd prime dividing a² + 1), and n = 6 (a prime other than 3 dividing a² − a + 1, for a ≠ 2).
+  **With Cauchy's theorem** (M4-2): a finite group whose order is divisible by a primitive prime divisor r of aⁿ − 1 has an element of order r.

Kleidman and Liebeck state the theorem and the properties as Theorem 5.2.14 and Proposition 5.2.15 of *The Subgroup Structure of the Finite Classical Groups* (1990); the numbers in the plan's [sources] are to be read from the books before a module cites them.  The general case goes through the values Φₙ(a) of the cyclotomic polynomials, which can be defined over the integers by the recursion aⁿ − 1 = ∏ Φ_d(a) over the divisors d of n, with exact division, so that no complex number is needed.

Before starting, search the other proof assistants' libraries (Lean's Mathlib, the Archive of Formal Proofs, Rocq's libraries, Mizar) for the theorem, and record what was found, so that the README says exactly what this library adds.

**Dependencies**: none in this library for the arithmetic, which is on agda-stdlib; M4-2 for the last item.

## Tasks

+  [ ] The search of the other libraries, recorded
+  [ ] The definition, the order of a modulo r, and the two properties
+  [ ] The exponents 3, 4 and 6
+  [ ] The values Φₙ(a) by integer recursion, and Zsigmondy's theorem
+  [ ] An element of order r, with Cauchy's theorem
+  [ ] Evaluations: the primitive prime divisors of 2ⁿ − 1 and 3ⁿ − 1 for small n, and the exception 2⁶ − 1 = 63

## Acceptance criteria

+  [ ] Proved under the flags with no postulate, the theorem for all a and n
+  [ ] The statements cite their numbers in the sources

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-8: The general linear groups over a prime field, and their orders (#53, closed)

**Labels**: `milestone-5-further`, `formalization`

## Description

The library has groups given by tables and the symmetric groups, and no group of matrices.  The general linear groups over a prime field are the first of the classical groups, and their orders are the first of the order formulas on which the theory of the finite simple groups runs.  For a prime p and n ≥ 1, the following:

+  **GL_n(p)**: the invertible n × n matrices over ℤ/p as a finite group in the sense of ADR 0001, with matrix multiplication, invertibility decided by the determinant, and the determinant a homomorphism onto the units of ℤ/p.
+  **Its order**: |GL_n(p)| = (pⁿ − 1)(pⁿ − p) ⋯ (pⁿ − pⁿ⁻¹), by counting the ordered bases of (ℤ/p)ⁿ, on which the group acts regularly.
+  **SL_n(p)**, the kernel of the determinant, a normal subgroup of index p − 1 (M3-6), and the center of GL_n(p), the scalar matrices.
+  **Its actions**: GL_n(p) is transitive on the nonzero vectors and on the 1-dimensional subspaces of (ℤ/p)ⁿ, with the orders of the stabilizers from the orbit-stabilizer theorem (M3-2).
+  **Small cases, evaluated**: GL₂(2) has order 6 and is isomorphic to S₃; GL₂(3) has order 48; GL₃(2) has order 168.

The finite fields of prime power order, and the symplectic, unitary and orthogonal groups with their forms, are later issues: this one fixes how a group of matrices is represented, which they will follow.  The group GL_n(p) is listed, as ADR 0001 asks, only in the small cases; the order formula is proved for every n and p without listing.

Each statement's number in the plan's [sources] is to be read from the books before a module cites it.

**Dependencies**: M2-2, M2-3, M3-2, M3-6.

## Tasks

+  [ ] ℤ/p as a field for a prime p, vectors and matrices over it, the determinant
+  [ ] GL_n(p) and SL_n(p) as finite groups, and the determinant homomorphism
+  [ ] The count of the ordered bases, and the order formula
+  [ ] The actions on vectors and on points
+  [ ] The small cases

## Acceptance criteria

+  [ ] The order formula proved for every prime p and every n under the flags with no postulate
+  [ ] The small cases evaluated by Agda

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-9: ADR 0002: groups given by generators that are too large to list (#54)

**Labels**: `milestone-5-further`, `formalization`, `design`

## Description

ADR 0001's finite groups are listed: their elements can be enumerated and compared, and a subgroup's order is counted.  That is right for the theorems of Milestones 2 to 5 and for groups of a few thousand elements.  It cannot hold a group such as a Mathieu group or a classical group of small dimension, whose elements are too many to list, though such a group is given by two or three generators acting on a few points or on a small vector space, and the facts one wants about it are found by small computations: an orbit, a stabilizer, the order.

This issue is a design record, ADR 0002, on how the library states and checks such facts, with a first implementation.  The classical method is that of Schreier and Sims, as follows:

+  **Orbits**: for permutations g₁, …, g_k of a finite set X and a point x, the orbit of x under the group they generate is the closure of {x} under the gᵢ, a computation of the size of the orbit; with it, transitivity, and the orbits on pairs, on k-subsets or on the vectors of a small module.
+  **Schreier vectors**: for each point y of the orbit, a word in the generators that takes x to y, so that the orbit comes with a transversal of the stabilizer.
+  **Schreier's lemma**: the stabilizer of x is generated by the Schreier generators, which the transversal and the generators give.
+  **Stabilizer chains**: a base and a strong generating set, whose orbit lengths multiply to the order of the group; given as data, they are a certificate that a checker verifies.

The ADR decides the following: what a certificate is (data that a session or a computer algebra system finds, checked by a function proved sound in Agda, so that nothing is trusted but the checker); how a group given by generators relates to ADR 0001's finite groups when it is small enough to be both; and what Agda can evaluate in reasonable time under the flags, measured on examples.

Worked examples, in order of size: S_n generated by a transposition and an n-cycle, with its order n! from a stabilizer chain; the action of GL₃(2) on the 7 points of the Fano plane; and the Mathieu group M₁₂ on 12 points from two generators, with its order 95040 = 12 · 11 · 10 · 9 · 8 and its transitivity on the 495 four-element subsets.

Each statement's number in the plan's [sources] is to be read from the books before a module cites it.

**Dependencies**: M2-4 (the symmetric groups), M3-2 (orbits and stabilizers), M5-5 (homogeneity, for the four-element subsets).

## Tasks

+  [ ] ADR 0002: certificates, the checker, the relation to ADR 0001, and the measurements
+  [ ] Orbits and Schreier vectors for permutations given by generators, with a sound checker
+  [ ] Schreier's lemma, and the order from a stabilizer chain
+  [ ] The worked examples, evaluated by Agda, with their times

## Acceptance criteria

+  [ ] ADR 0002 accepted
+  [ ] The order of M₁₂ and its transitivity on four-element subsets checked by Agda under the flags with no postulate, from two generators and a certificate

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-10: The group of permutations of an action on a finite setoid (#55, closed)

**Labels**: `milestone-5-further`, `formalization`

## Description

Every action of a finite group on a finite setoid gives a group of permutations of `Fin n`, n the number of points: the image of the group in Sym(n).  The library has the two ends of this and not the middle.  `Groups.Permutations.Actions` turns an action on a finite setoid into a right action on the positions `Fin n` (`toRightAction`, with `toRightAction-≃`), and `Groups.Permutations.Cayley` builds the image for one action, the regular one (`leftRegular`, `regularHom`, `image`).  Nothing gives the image of an arbitrary action as a decidable subgroup of Sym(n).  So a statement about a transitive group of permutations (a decidable subgroup of Sym(n), acting by `natural n`) cannot be applied to G acting on the cosets of a subgroup, the form in which most transitive groups are given.  For a finite group G acting on a finite setoid X with n points, the following:

+  **The permutation of an element**: for g in G, the permutation of `Fin n` that g gives on the positions, with the one that g⁻¹ gives as its inverse; and the map from G to Sym(n) as a homomorphism.  The library's actions are right actions and `natural n` is i · σ = σ⁻¹(i), so say which of g and g⁻¹ the homomorphism uses, and why.
+  **The image**: the permutations so obtained, as a decidable subgroup of Sym(n), with its membership decided, and its order, |G| divided by the order of the kernel.
+  **The kernel**: the elements that fix every point, a normal decidable subgroup, the intersection of the point stabilizers.  The action is faithful when the kernel is trivial, and then G is isomorphic to the image.
+  **The same action**: G acts on `Fin n` through the homomorphism and the natural action of the image, and that action is the one `toRightAction-≃` already compares with the action on X.  The image is another group than G, and `Equivalent` compares two actions of one group; so say with what notion an action of G and the natural action of its image are the same, and carry transitivity, the stabilizer of a point (the image of Gₓ) and primitivity from one to the other.
+  **The action on cosets**: for a decidable subgroup H and `cosetAction H`, the kernel is the core of H (agda-algebras' normal core), and the stabilizer of the coset H is H.  So a subgroup that contains no normal subgroup of G but 1 gives a faithful transitive group of permutations of `Fin |G : H|`, isomorphic to G, whose point stabilizer is the image of H.  Much of this is stated already: the action is transitive and the stabilizer of the coset H is H (`Groups.Permutations.Orbits`' `cosetAction-transitive`, `stabilizer-coset`), every transitive action is equivalent to one of these (its `transitive⇒≃coset`), and a coset action is faithful exactly when the subgroup is core-free (agda-algebras' `Classical.Structures.Group.IndexAction`, `coreFree→faithful` and `faithful→coreFree`, for the form of coset action that `isCosetAction` gives).  New here are the kernel as a decidable subgroup with the elements of the core, the image, and the isomorphism.
+  **Cayley's theorem again**: the regular actions are the case H = 1.  `Cayley.image` is the group of the left translations, which is the image for `leftCosetAction` at H = 1; the image for `cosetAction` at H = 1 is the group of the right translations, another subgroup of Sym(|G|) when G is not abelian, and the conjugate of the first by the permutation x ↦ x⁻¹ of the points.  State both.

Each statement's number in the plan's [sources] is to be read from the books before a module cites it, as the conventions file asks; none is given here.

**Dependencies**: M2-4, M3-2, M3-4.

## Tasks

+  [ ] The permutation of an element, and the homomorphism into Sym(n)
+  [ ] The image as a decidable subgroup, the kernel, and the isomorphism for a faithful action
+  [ ] The equivalence of the two actions, with transitivity and the stabilizers carried across
+  [ ] The action on cosets: the kernel is the core, and a core-free subgroup gives a faithful transitive group
+  [ ] Examples: S₃ on the cosets of a subgroup of order 2, faithful, with image Sym(3); the dihedral group of order 8 on the cosets of a subgroup of order 2 that is not its center, faithful on 4 points, and on the cosets of its center, not faithful

## Acceptance criteria

+  [ ] Proved for every finite group and every action on a finite setoid, under the flags with no postulate
+  [ ] The examples computed by evaluation, each with the time it takes

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-11: Indices of permuting subgroups above a common subgroup (#56)

**Labels**: `milestone-5-further`, `formalization`

## Description

Counting in an interval of subgroups: the orders and the indices of two, and of three, subgroups above a common subgroup H whose products are the whole group.  The pieces are in the library (the index and Lagrange's theorem in `Groups.Subgroups.Cosets`, the index of one subgroup in another and the tower law in `Groups.Subgroups.Tower`, the product formula and the product of two permuting subgroups in `Groups.Subgroups.Products`); these statements put them together.  For a finite group G and decidable subgroups H, K, L and M, the following:

+  **Lagrange's theorem in a subgroup**: |K| = |K : H| |H| for H ⊆ K, with |K : H| the `indexIn` of `Groups.Subgroups.Tower`.  That module proves it as a local step of the tower law and does not export it.
+  **Two subgroups with product G**: if H ⊆ K, H ⊆ L, KL = G (agda-algebras' `Factors`) and K ∩ L ⊆ H, then |G| |H| = |K| |L|, from the product formula; and in indices, |G : K| = |L : H| and |G : L| = |K : H|.  This is one direction of the order criterion of [#51], with the intersection named, and the index form is that issue's |A : A ∩ B| = |G : B|: whichever is done first states them, and the other uses them.  The case H = 1 is in `Groups.Subgroups.Products` (`∣N∣*∣K∣≡∣G∣`, `∣K∣≡index`).
+  **Permuting and generating**: if K and L permute, KL is a subgroup (`product`) that holds both, so it is the subgroup they generate; if moreover every decidable subgroup that holds K and L is G, then KL = G.  Conversely, KL = G makes K and L permute, since then LK = G too (agda-algebras' `Factors-sym`), and a subgroup that holds K and L then holds everything (its `Factors-least`).
+  **Three subgroups**: if K, L and M contain H, and two by two they permute, generate G and meet in H, then |K| = |L| = |M|, |G| |H| = |K|², and |G : K| = |K : H|, and the same for L and M.

The proof of the last item, on paper: the second and third items give |G| |H| = |K| |L| = |K| |M| = |L| |M|.  The first two products give |L| = |M|, cancelling |K|, and the last two give |K| = |L|, cancelling |M|; so each product is |K|².  Then Lagrange's theorem in G and in K turns |G| |H| = |K|² into |G : K| |K| |H| = |K : H| |H| |K|, and |K| and |H| cancel.  Everything is stated without division, as products of orders.

Each statement's number in the plan's [sources] is to be read from the books before a module cites it, as the conventions file asks; none is given here.  If the last item is in none of them, the module proves it from the argument above and says so.

**Dependencies**: M3-1, M3-3.

## Tasks

+  [ ] Lagrange's theorem in a subgroup, exported
+  [ ] The orders and the indices for two subgroups with KL = G and K ∩ L = H
+  [ ] Permuting subgroups that generate G have product G, and the converse
+  [ ] The three subgroups: one order, |G| |H| = |K|², and |G : K| = |K : H|
+  [ ] Examples: the three subgroups of order 2 of the four-group, over H = 1, where the statement reads 4 · 1 = 2 · 2; and the two subgroups ⟨s⟩ and ⟨rs⟩ of S₃ of `Groups.Subgroups.Examples.Products`, which do not permute (shown there): they generate S₃ and meet in 1, and 6 · 1 ≠ 2 · 2, so the statement for two subgroups needs that they permute

## Acceptance criteria

+  [ ] Proved for every finite group under the flags with no postulate
+  [ ] The examples computed by evaluation, each with the time it takes

[#51]: https://github.com/ualib/agda-groups/issues/51

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-12: The correspondence of Aschbacher (5.18): its order, its counts, and permuting congruences (#57)

**Labels**: `milestone-5-further`, `formalization`

## Description

`Groups.Permutations.Primitivity` has the correspondence of Aschbacher (5.18) for a group G transitive on a finite setoid X and a point x₀: a congruence θ goes to its class stabilizer, the g with x₀ · g θ x₀ (`classStabilizerᵈ`), a subgroup K between the stabilizer of x₀ and G goes to its congruence (`overgroupCongruence`), and the two round trips hold (`classStabilizer-overgroup`, `overgroup-classStabilizer`).  It has neither the order of the correspondence, nor a count of classes, nor a statement about permuting congruences.  agda-algebras has the case of the regular action, where the stabilizer is trivial, with the order in both directions (`Classical.Structures.Group.RegularAction`: `cosetCon-Kθ`, `Kθ-cosetCon`, `cosetCon-mono`, `cosetCon-reflect`), for congruences of a unary algebra; cite it, and use it where it serves.  For G transitive on X and a point x₀, the following:

+  **The order**: θ lies below ψ exactly when the class stabilizer of θ lies in that of ψ, and K ⊆ L exactly when the congruence of K lies below that of L.  With the round trips, the correspondence is then an isomorphism of ordered sets, so of lattices: the class stabilizer of a meet is the intersection, and that of a join is the least subgroup that holds the two.
+  **The bounds**: equality goes to the stabilizer of x₀, and the universal relation to G.
+  **The counts**: the classes of a congruence θ all have the same number of points; the class of x₀ is the orbit of x₀ under the class stabilizer K of θ (the module has this for the congruence of an overgroup, `class≐orbit`, and as a private step for a class stabilizer); so each class has |K : G_x₀| points, and θ has |G : K| classes, with |X| the product of the two.  Stated without division, as products of orders, beside the index forms.
+  **Permuting congruences**: two congruences θ and ψ permute (θ ∘ ψ = ψ ∘ θ, as relations) exactly when their class stabilizers K and L do (KL = LK, agda-algebras' `_permutes_`).
+  **A congruence for every subgroup, if it costs little**: the congruence of K is defined today for K above the stabilizer, and it is decided, for each pair of points, by a search of G.  With one element t_x chosen for each point x, carrying x₀ to x (transitivity gives them), the relation "t_x t_y⁻¹ lies in K" is defined for every decidable K, is decided by K's own decider, and is the congruence of K when K contains the stabilizer; agda-algebras' `cosetConᵈ` is this for the regular action.  Say whether the round trips and the order are cheaper to state and to compute with on this form.

The proof of the fourth item, on paper, for the library's right action: for a congruence θ with class stabilizer K, x₀ · g θ x₀ · h exactly when g h⁻¹ lies in K, since h⁻¹ preserves θ.  So x₀ · g is related to x₀ · h by θ ∘ ψ exactly when some j has g j⁻¹ in K and j h⁻¹ in L, that is, exactly when g h⁻¹ lies in KL: one way, g h⁻¹ = (g j⁻¹)(j h⁻¹); the other, if g h⁻¹ = k l, take j = l h.  Every point is x₀ · g for some g, so θ ∘ ψ lies in ψ ∘ θ exactly when KL lies in LK, and the same with the two exchanged.

The first three items are parts of Aschbacher (5.18) and of the orbit-stabilizer theorem; each statement's number in the plan's [sources] is to be read from the books before a module cites it, as the conventions file asks, and none is given here for the fourth, which the module proves from the argument above if no book of the plan has it.

**Dependencies**: M3-1, M3-2, M3-3, M5-5.

## Tasks

+  [ ] The order in both directions, on both sides, and the bounds
+  [ ] Meets and joins, from the order
+  [ ] The classes of a congruence: one size, the orbit of the class stabilizer, and the two counts
+  [ ] Permuting congruences and permuting class stabilizers
+  [ ] The congruence of an arbitrary decidable subgroup through chosen elements, or why not
+  [ ] Examples: S₃ acting on itself by `rightRegular`, with a subgroup K of order 2 that is not normal: the classes of its congruence are the right cosets Kg, the orbits of K are the left cosets xK, and the partition into those orbits is not a congruence; two such congruences that do not permute; and the four-group acting on itself, where every two congruences permute

## Acceptance criteria

+  [ ] Proved for every finite group and every transitive action on a finite setoid, under the flags with no postulate
+  [ ] The examples computed by evaluation, each with the time it takes

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-13: One group of units of ℤ/p: the product modulo n shared, and the two models isomorphic (#65, closed)

**Labels**: `milestone-5-further`, `formalization`

## Description

Once [#62] merges, the library has two models of the group of units of ℤ/p, with nothing relating them. `Groups.Tables.Units` ([#52], merged in [#60]) builds U(ℤ/p) on `Fin (p ∸ 1)`, the element i standing for the residue i + 1, with the inverse from Bézout's identity, for Fermat's little theorem. `Fields.PrimeField` ([#53], in [#62]) builds ℤ/p as a field, with its own product modulo n and the inverse found by a search, and the field's multiplicative group `FinField.units (primeField p pr)` is U(ℤ/p) again, on the nonzero elements of `Fin p`. The two modules prove the same two lemmas about remainders, `%-*ˡ` and `%-*ʳ` (private in `Groups.Tables.Units`, public in `Fields.PrimeField`). The review of [#62] found this (its finding 6); William decided on 2026-12-20 that [#62] says in each module which group is which and why both exist, and that this issue does the rest, as follows:

+ **One product modulo n**: `_*ₘ_` and its laws move from `Fields.PrimeField` to `Groups.Tables.Cyclic`, beside `_+ₘ_`, which `Fields.PrimeField` already imports, and `Groups.Tables.Units` takes `%-*ˡ` and `%-*ʳ` from there.
+ **The isomorphism** of `FinField.units (primeField p pr)` with `Units.U pr`, the residue x ↦ x − 1 one way and i ↦ i + 1 the other, as a group isomorphism (`Groups.Homomorphisms.Basic`'s `groupIso`), so that Fermat's little theorem and the theorems of `Groups.Linear` speak of one group.

William intends `Fields` and `LinearAlgebra` to become libraries of their own (ualib/agda-fields and ualib/agda-linear-algebra). If `Fields` moves first, the product modulo n belongs with it, upstream of this library, and `Groups.Tables.Units` imports it from there; this issue then follows the move.

**Dependencies**: M5-7, M5-8.

## Tasks

+ [ ] `_*ₘ_`, `%-*ˡ`, `%-*ʳ` and the laws of the product modulo n in `Groups.Tables.Cyclic`, used by `Fields.PrimeField` and `Groups.Tables.Units`, with no copy left in either
+ [ ] The isomorphism of `FinField.units (primeField p pr)` with `Units.U pr`, for every prime p
+ [ ] Its evaluation at p = 7, beside `Groups.Arithmetic.Examples.Fermat`'s U(ℤ/7)
+ [ ] The sentences [#62] put in `Fields.PrimeField` and `Groups.Tables.Units` replaced by the isomorphism's name

## Acceptance criteria

+ [ ] One definition of the product modulo n in the library
+ [ ] The two models of U(ℤ/p) related by a group isomorphism for every prime p, checked under the library's flags

[#52]: https://github.com/ualib/agda-groups/issues/52
[#53]: https://github.com/ualib/agda-groups/issues/53
[#60]: https://github.com/ualib/agda-groups/pull/60
[#62]: https://github.com/ualib/agda-groups/pull/62

---

### Issue M5-14: Divisibility by a prime and by a primitive prime divisor: four helpers exported, and the lemmas that a use of them needs (#70)

**Labels**: `milestone-5-further`, `formalization`

## Description

`Groups.Arithmetic.PrimitiveDivisors` and `Groups.Arithmetic.SmallExponents` ([#52], merged in [#60]) give primitive prime divisors, their two properties and their existence at small exponents.  A use of them has one shape: a primitive prime divisor r of aⁿ − 1 does not divide a product of powers of a, of numbers aʲ ± 1 and of small numbers, so it does not divide a given order.  A development that uses the library for two such arguments had to prove again what the library has only as private helpers, as follows:

+  `∤1 : Prime r → r ∤ 1`, `prime[3] : Prime 3` and `+1≡∸1+2 : 0 < x → x + 1 ≡ (x ∸ 1) + 2`, private in `Groups.Arithmetic.SmallExponents`;
+  `∤* : p ∤ x → p ∤ y → p ∤ x * y` for a prime p, private in `Groups.Tables.Units`;
+  n < r for a primitive prime divisor r of aⁿ − 1 with n ≥ 1, a `where` clause of `ppd∤n` in `Groups.Arithmetic.PrimitiveDivisors`.

It also proved the lemmas below, none of them special to it.  This issue takes them as candidates.  Each is to be searched for in agda-stdlib first: a reading of agda-stdlib 2.4.1 found none of them under another name, and it found that three of that development's first lemmas were agda-stdlib's `>⇒∤`, `coprime-+` and `1-coprimeTo` written out, so the search is to be repeated.

+  **A prime and a product**: `Prime r → r ∤ a → ∀ k → r ∤ a ^ k`; and, for an exact quotient, `n ∣ a → r ∤ a → r ∤ a / n`.
+  **Coprimality**: it passes to divisors (`a′ ∣ a → b′ ∣ b → Coprime a b → Coprime a′ b′`), to products (`Coprime a b → Coprime a c → Coprime a (b * c)`) and to powers on either side; `1 < a → Coprime a b → a ∤ b`; `Coprime a b → a ∣ c * b → a ∣ c`; `0 < x → Coprime x (x ∸ 1)`, and so `Coprime a (a ^ j ∸ 1)` for a, j ≥ 1; and `1 < a → Coprime a c → m < n → a ^ n ∤ c * a ^ m`, which says without a prime that the power of the characteristic in an order is too small.
+  **A number that is a power**: for x = q₀ʳ > 1, q₀ > 1; q₀ divides x when r ≥ 1; and q₀ < x when r ≥ 2.
+  **What a primitive prime divisor r of aⁿ − 1 does not divide**, for a ≥ 2 and n ≥ 1: a number m with 1 ≤ m ≤ n, so r is odd when n ≥ 2; a, and every power of a; aʲ − 1 unless n divides j, and a − 1 unless n = 1 (the two directions of `ppd-∣⇔`, as lemmas); aᵏ + 1 when n divides k and r is odd; and aᵏ + 1 when n does not divide 2k.

**Dependencies**: M5-7.

## Tasks

+  [ ] The four private helpers exported from one module, with one definition of each in the library
+  [ ] n < r for a primitive prime divisor, as a lemma beside `ppd∤n`
+  [ ] The candidates, each searched for in agda-stdlib and then cited by its name there or proved
+  [ ] What a primitive prime divisor does not divide, as lemmas of `Groups.Arithmetic.PrimitiveDivisors`, with one product evaluated in the examples

## Acceptance criteria

+  [ ] No helper of the list is private in one module and proved again in another
+  [ ] The examples show, by the exported lemmas alone, that a primitive prime divisor does not divide a product of powers of a and of numbers aʲ ± 1

[#52]: https://github.com/ualib/agda-groups/issues/52
[#60]: https://github.com/ualib/agda-groups/pull/60

---

### Issue M5-15: The core of a subgroup, decided, and core-free subgroups (#73)

**Labels**: `milestone-5-further`, `formalization`

## Description

The *core* of a subgroup H of a group G is the intersection of the conjugates of H.  It is the largest normal subgroup of G contained in H, and the kernel of the action of G on the cosets of H (Aschbacher (5.7), where it is written ker_H(G); Isaacs names it in Section 1A, just before Theorem 1.1).  H is *core-free* when its core is trivial, that is, when G is faithful on the cosets of H; a point stabilizer of a faithful transitive group is core-free, which is why the notion runs through the theory of permutation groups.

agda-algebras has the core as a subgroup that is a predicate (`Classical.Structures.Group.NormalCore`: `core`, `core-isSubgroup`, `core-normal`, `core-⊆`, `core-greatest`), and characterizes its members as the x whose conjugates all lie in H (`conj-mem-core`, `core-mem-conj`).  This library has no core: no decidable subgroup, no core-free subgroups, and nothing on the core in a quotient.  A development that uses the library proved the first, the second and a case of the fourth item below for itself, none of it special to that development; this issue takes them as candidates.  For a finite group G and a decidable subgroup H, the following:

+  **The core, decided**: the x with g x g⁻¹ in H for every g form a decidable subgroup, decided by a sweep of the enumeration (`all?`).  It has the elements of agda-algebras' `core`; and that it is a subgroup, that it is normal, that it lies in H and that it holds every normal subset of H each follow from agda-algebras' lemma, with nothing proved again on elements.  The predicate quantifies over the carrier, so the core of a subgroup at level ℓ is at the level of the carrier joined with ℓ, and `memo` brings it to 0ℓ.
+  **Core-free subgroups**: H is core-free when every x whose conjugates all lie in H is 1; exactly when the decided core lies in the trivial subgroup, so core-freeness is decidable; and exactly when no normal subgroup of G other than 1 lies in H.
+  **The kernel of the action on cosets**: an element of G fixes every coset of H (`cosetAction` of `Groups.Permutations.Actions`) exactly when it lies in the core, which is Aschbacher (5.7); so G is faithful on the cosets of H exactly when H is core-free.  The library has no kernel of an action today: say whether this issue defines it for every action, or states the item for cosets alone.
+  **The core in a quotient**: for a normal subgroup N of G inside H, with the quotient of `Groups.Homomorphisms.Quotients` ([#14]), the core of H/N in G/N is the image of the core of H.  In particular, with M the core of H, H/M is core-free in G/M, which is the passage from a transitive action to a faithful one.  (The development proved this case, from `ker-π≐N`.)
+  **A bound, if it costs little**: G modulo the core of H embeds in the symmetric group on the cosets of H (Isaacs, Theorem 1.1), so |G : core| divides |G : H|! (his Corollary 1.2, whose proof takes the core for the normal subgroup it finds in H).  As first written, this item cited Theorem 1.1 for the bound.

Aschbacher (5.7) and Isaacs' Section 1A with Theorem 1.1 and Corollary 1.2 were read from the books on 2026-12-23.  The number of each other statement in the plan's [sources], if a book states it, is to be read from the books before a module cites it, as the conventions file asks.

**Dependencies**: M3-2, M3-4, M3-6; M2-4 for the bound.

## Tasks

+  [ ] The decided core, with the elements of agda-algebras' core: a subgroup, normal, inside H and greatest
+  [ ] Core-free subgroups: the three forms, and a decision
+  [ ] The kernel of the action on the cosets of H
+  [ ] The core of H/N in G/N, and H/M core-free in G/M for M the core
+  [ ] The bound |G : core| divides |G : H|!, or why not yet
+  [ ] Examples: in S₃, the core of a subgroup of order 2 is trivial and the core of A₃ is A₃; and a subgroup whose core is neither 1 nor itself (in S₄ = Sym(4), a subgroup of order 8 has the normal four-group for its core, and its image in the quotient of order 6 is core-free), or a smaller such group if one serves

## Acceptance criteria

+  [ ] Proved for every finite group under the flags with no postulate
+  [ ] Nothing of agda-algebras' `NormalCore` is proved again
+  [ ] Each statement cites its number in the sources
+  [ ] The examples computed by evaluation, each with the time it takes

[#14]: https://github.com/ualib/agda-groups/issues/14

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-16: Products, permuting subgroups and the index in a quotient group (#74)

**Labels**: `milestone-5-further`, `formalization`

## Description

`Groups.Homomorphisms.Quotients` ([#14]) has the quotient G/N, the image and the preimage of a subgroup, the correspondence between the subgroups of G that contain N and the subgroups of G/N with its order (`π-⊆⇔`, `π⁻¹-⊆⇔` and the round trips), normality on both sides (`π-normal⇔`, `π⁻¹-normal⇔`), and the index (`index-π`, `index-π⁻¹`).  It says nothing of products: that (K/N)(L/N) = KL/N, so that the correspondence keeps which subgroups permute and which pairs factorize the group.  A development that uses the library proved the first four items below for itself, none of it special to that development; this issue takes them as candidates.  For a finite group G, a normal subgroup N, and decidable subgroups K and L, the following:

+  **Products**: if K contains N, the set KL of G and the set (K/N)(L/N) of G/N have the same elements, where L/N is `π[ L ]`, or `over L` when L contains N too.  The quotient keeps G's carrier, so this is a statement about two predicates on it, up to `≐`.  One inclusion holds because an equation of G is a congruence modulo N.  For the other, if x is congruent to k l modulo N, then n = x (k l)⁻¹ lies in N, so in K, and x = (n k) l.
+  **Permuting subgroups**: so, for K and L that contain N, K and L permute exactly when K/N and L/N do.
+  **Factorizations**: and K L = G exactly when (K/N)(L/N) = G/N (agda-algebras' `Factors`, as in [#51]).
+  **The index, for `over`**: |G/N : K/N| = |G : K| with K/N the `over` of K.  `index-π` is this for `π[ K ]`, and `over-≐` says that the two have the same elements, so it is one line.  It is asked for because `over` is the form whose elements are those of K, the one in which a statement about the subgroups above N is written.
+  **Images in general, if it costs little**: for K and L that need not contain N, the set `π[ K ] π[ L ]` of G/N is the set of the x congruent modulo N to an element of K L.

The number of each statement in the plan's [sources], if a book states it, is to be read from the books before a module cites it, as the conventions file asks; none is given here.

**Dependencies**: M3-3, M3-6.

## Tasks

+  [ ] The set K L in G and in G/N, for K containing N
+  [ ] Permuting subgroups and factorizations, each in both directions
+  [ ] The index for `over`
+  [ ] Images of products in general, or why not
+  [ ] Examples: a quotient in which a pair permutes and a pair does not, each read on both sides.  For instance S₄ = Sym(4) modulo its normal four-group: no two of the three subgroups of order 8 permute, and their images are the three subgroups of order 2 of a group of order 6, while A₄ and a subgroup of order 8 have product S₄

## Acceptance criteria

+  [ ] Proved for every finite group and every normal subgroup, under the flags with no postulate
+  [ ] The examples computed by evaluation, each with the time it takes

[#14]: https://github.com/ualib/agda-groups/issues/14
[#51]: https://github.com/ualib/agda-groups/issues/51

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-17: A supplement of a subgroup: the subgroups above H and the H-invariant subgroups of N (#75)

**Labels**: `milestone-5-further`, `formalization`

## Description

A subgroup N of G *supplements* a subgroup H when N H = G (agda-algebras' `Factors`, as in [#51]); a complement is a supplement that meets H trivially.  When N is also normal, the subgroups of G that contain H can be read inside N: K goes to K ∩ N, a subgroup of N that H normalizes and that contains N ∩ H, and K comes back as (K ∩ N) H.  This is how the subgroups above a point stabilizer H are found in a permutation group with a transitive normal subgroup N, where N H = G: they correspond to the H-invariant subgroups of N that contain the stabilizer in N, and to all the H-invariant subgroups of N when N is regular.

The pieces are in the libraries: Dedekind's rule (agda-algebras' `dedekindˡ` and `dedekindʳ`), the identity C = A (B ∩ C) of [#51] (`dedekind-identity`, Kurzweil and Stellmacher 1.1.11), and the product of two permuting subgroups with the product formula (`Groups.Subgroups.Products`).  Nothing puts them together.  A development that uses the library proved the items below for itself, none of it special to that development; this issue takes them as candidates.

Say that a subgroup Z is *H-invariant* when h z h⁻¹ lies in Z for every h in H and z in Z.  For a finite group G and decidable subgroups N and H, the following, each under the hypotheses it needs:

+  **For any N and H**: an H-invariant subgroup Z permutes with H (`normalizes⇒permutes`), so Z H is a subgroup (`product`), which contains H; and if moreover Z lies in N and contains N ∩ H, then Z H ∩ N = Z, by Dedekind's rule (Z H ∩ N = Z (H ∩ N), for Z ⊆ N).
+  **For N H = G, with N any subgroup**, and subgroups K and L that contain H: K = (K ∩ N) H, the mirror image of `dedekind-identity`; K ⊆ L exactly when K ∩ N ⊆ L ∩ N; K L = G exactly when (K ∩ N)(L ∩ N) = N; K and L permute exactly when K ∩ N and L ∩ N do; and |K| |N ∩ H| = |K ∩ N| |H|, from the product formula, the form without division of |K| = |K ∩ N| |H| / |N ∩ H|.
+  **For N normalized by H**, so for N normal: K ∩ N is H-invariant, for every subgroup K that contains H.
+  **For N normal with N H = G**: so K ↦ K ∩ N is an isomorphism of ordered sets from the subgroups of G that contain H onto the H-invariant subgroups of N that contain N ∩ H, with inverse Z ↦ Z H; and it keeps the pairs whose product is the whole and the pairs that permute.

The proofs, on paper.  For K containing H, Dedekind's rule gives (N ∩ K) H = N H ∩ K = K.  If K ∩ N ⊆ L ∩ N, then K = (K ∩ N) H ⊆ (L ∩ N) H = L.  If K L = G and x lies in N, write x = k l and k = a h with a in K ∩ N and h in H; then x = a (h l), where h l lies in L, and in N since it is a⁻¹ x.  Conversely, if N ⊆ (K ∩ N)(L ∩ N), an element x = n h of G is a (b h) with a in K ∩ N and b h in L.  If K and L permute and x = a b with a in K ∩ N and b in L ∩ N, then x = l k with l in L and k in K, and l = b′ h with b′ in L ∩ N and h in H; so x = b′ (h k), where h k lies in K, and in N since it is b′⁻¹ x.  Conversely, if K ∩ N and L ∩ N permute and x = k l, write k = a h and h l = b h′ with a in K ∩ N, b in L ∩ N and h, h′ in H; then a b = b″ a″ with b″ in L ∩ N and a″ in K ∩ N, and x = b″ (a″ h′).  No conjugate is taken in these, so the normality of N serves only to make K ∩ N invariant.

Three things that the development met, for whoever states these in Agda, are the following:

+  **The record of an invariant subgroup** reads only the predicate of Z.  Indexed by the decidable subgroup, a stated instance made Agda compare the deciders too, which cost 0.2 to 0.3 s at a subgroup of S₃ (measured at this library's commit 356b595); indexed by the predicate it cost nothing that the profile showed.
+  **`Normalizes`** of `Groups.Subgroups.Basic` is the two-sided condition for one element, and the one-sided condition above gives it for every h in H, taken at h and at h⁻¹, since H is a subgroup.  Say which form the statements take.  As first written, this item named `conj⊆⇒normalizes` for that step; that lemma is for one element and counts orders, and the step does not need it.
+  **Levels**: K ∩ N and Z H are at higher levels than K and Z in general, so the isomorphism as one statement about the subgroups at a level composes with itself when that level contains those of the group, of N and of H; the separate lemmas compose at every level.

Kurzweil and Stellmacher 1.1.11 was read from the book on 2026-12-23.  No number is given for the rest: each is to be searched for in the books of the plan's [sources] before a module cites it, as the conventions file asks, and the module proves it from the arguments above if none has it.

**Dependencies**: M3-3, M3-4, M5-6.

## Tasks

+  [ ] H-invariant subgroups: Z H is a subgroup, and Z H ∩ N = Z
+  [ ] For N H = G: K = (K ∩ N) H, the order, the products, the permuting and the orders, none of them assuming N normal
+  [ ] For N normalized by H: K ∩ N is H-invariant; and for N normal with N H = G, the isomorphism with its inverse
+  [ ] Examples in which each equivalence is met with both truth values, which an interval with two members cannot give.  For instance S₄ = Sym(4) with N = A₄ and H of order 2 generated by a transposition: the subgroups above H are H, one of order 4, two of order 6, one of order 8 and S₄; the two of order 6 do not permute, one of order 6 and the one of order 8 have product S₄, and their meets with A₄ have orders 1, 2, 3, 3, 4 and 12

## Acceptance criteria

+  [ ] Proved for every finite group under the flags with no postulate, each lemma under the hypotheses it uses
+  [ ] The examples computed by evaluation, each with the time it takes

[#51]: https://github.com/ualib/agda-groups/issues/51

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-18: The index of an intersection of two subgroups, and the factorization criterion in indices (#76)

**Labels**: `milestone-5-further`, `formalization`

## Description

The order criterion for a factorization ([#51]; Dixon 9.T.1: |A| |B| ≤ |G| |A ∩ B|, with equality exactly when G = A B) has a form in indices that no module states: |G : A ∩ B| ≤ |G : A| |G : B|, with equality exactly when G = A B (the last sentence of Dixon 1.T.2; Kurzweil and Stellmacher's Exercise 1.1.3 has the inequality).  `Groups.Factorization.Transitivity` has the index of A ∩ B in A (`index≤index` and `factors⇔index≡index`: |A : A ∩ B| ≤ |G : B|, the first part of Dixon 1.T.2), and `Groups.Subgroups.Tower` has the tower law (`tower`); the form in the index of A ∩ B in G follows from the two, or from the order criterion by Lagrange's theorem.  It is the form to use when subgroups are known by their indices, as point stabilizers are by the degrees of their actions.  A development that uses the library proved it for itself, for two subgroups whose intersection is a given subgroup H, with the arithmetic that passes between indices and orders; none of it is special to that development, and this issue takes it as a candidate.  For a finite group G and decidable subgroups A, B and H, the following:

+  **The inequality and the equality**: `index (A ∩ᵈ B) ≤ index A * index B`, and `Factors (set A) (set B)` exactly when `index A * index B ≡ index (A ∩ᵈ B)`.
+  **With the intersection named**: the same with a subgroup H that has the elements of A ∩ B in place of `A ∩ᵈ B` (by `≐⇒index≡`).  The second item of [#56] has one direction of it, as the equations |G : A| = |B : H| and |G : B| = |A : H|; whichever of the two issues is done first states what they share, and the other uses it.
+  **Indices against orders**: for subgroups K, L and H of G, |G : K| |G : L| is less than, equal to, or greater than |G : H| exactly when |G| |H| is less than, equal to, or greater than |K| |L|, by Lagrange's theorem and cancellation: six implications, stated once.  With them a statement in orders is read in indices and back, with no division.

One measurement, for the module's prose.  At a group given by a table an index costs nothing.  At a group of permutations it is a count of cosets through the group's product: at the image of S₃ in Sym(6) under `Groups.Permutations.Cayley`, a subgroup of order 6 taken as a group (`Groups.Subgroups.Group`), deciding one equation between a product of two indices and a third index took 70 s, and the same equation in orders took 18 s (2026-12-23, at this library's commit 356b595).  So the module should say which form to use where.

Of the plan's [sources], Dixon 9.T.1 and the first part of 1.T.2 are cited as the modules named above cite them.  The last sentence of 1.T.2 is the first item above, whole: "In particular, if |G:A| is also finite, then |G:A ∩ B| ≤ |G:A| |G:B| with equality if and only if G = AB."  Kurzweil and Stellmacher's Exercise 1.1.3 states the inequality alone.  Both were read from the books on 2026-12-23.  As first written, this description cited only the exercise for the form in indices.

**Dependencies**: M3-1, M5-6; [#56] shares its second item.

## Tasks

+  [ ] The inequality and the equality, in the index of A ∩ B in G
+  [ ] The same with the intersection named
+  [ ] Indices against orders, for ≤, = and <, in both directions
+  [ ] Examples: in S₃, two subgroups of order 2, where the inequality is strict (6 < 3 · 3) and the product is not S₃, and A₃ with a subgroup of order 2, where it is an equality (6 = 2 · 3) and the product is S₃; each equivalence applied in both directions

## Acceptance criteria

+  [ ] Proved for every finite group under the flags with no postulate
+  [ ] Each statement cites its number in the sources
+  [ ] The examples computed by evaluation, each with the time it takes

[#51]: https://github.com/ualib/agda-groups/issues/51
[#56]: https://github.com/ualib/agda-groups/issues/56

[sources]: https://github.com/ualib/agda-groups/blob/main/docs/GITHUB_PROJECT.md#sources

---

### Issue M5-19: The image of a homomorphism of finite groups: one module for Cayley's theorem and the permutation representation (#78)

**Labels**: `milestone-5-further`, `formalization`

## Description

The library builds the image of a map of a finite group into Sym(n) twice.  `Groups.Permutations.Cayley` ([#8]) builds the image of the left translations, the map of G onto it, and the isomorphism of G with it.  `Groups.Permutations.Representations` ([#55], in [#69]) builds the image of the permutation representation of any action, the map of G onto it, the isomorphism of G modulo the kernel with it and, for a faithful action, of G with it.  The second is the first written again at another map, and with [#69] Cayley's theorem is proved twice (`cayley-≅`, and `cayleyʳ` through `faithful⇒≅`), with `leftImage≐cayley` relating the two images.  The review of [#69] found this (its finding 5), and William decided on 2026-12-23 to file this issue.  It asks for one module, as follows:

+  **The image of a homomorphism** φ of a finite group G into a finite group H, in `Groups.Homomorphisms`: the image as a decidable subgroup of H, decided by a search of G; g ↦ φ(g) as a homomorphism of G onto the image, taken as a group; the kernel of φ as a normal decidable subgroup of G; G modulo the kernel isomorphic to the image, with the quotient group of `Groups.Homomorphisms.Quotients`, in the general form that [#69] exports for an action (`≐kernel⇒quotient≅image`: for every normal decidable subgroup N with the elements of the kernel); and, for φ one-to-one, G isomorphic to the image.
+  **Its two instances**: `Groups.Permutations.Representations` at the permutation representation of an action, and `Groups.Permutations.Cayley` at the left translations, each keeping its names; Cayley keeps its decider, which reads the element off one point where the general one searches.
+  **The three closure laws, opaque**: an element of an image carries the equation φ(g) = h.  [#69] found that with the equation of a product written out, as a chain of `trans` and `cong`, a lemma applied at the image taken as a group gives no answer in a minute, and that one opaque lemma for each law mends it (a⁻¹b in 0.1 s).  `Cayley.image` is built the first way: measured on 2026-12-23 for an arbitrary finite group, a⁻¹b took 4.4 s there and (ab)c exhausted a 4 GB heap after 59 s, and it has no section in `probes/`.  The general module states the three laws once, opaque, and both images take them.
+  **How it stands to the Agda Universal Algebra Library's theorem**: `Setoid.Homomorphisms.Noether`'s `FirstIsoTheorem` gives, for an epimorphism, an isomorphism of the algebra's quotient by the kernel congruence of the map (`kerquo`, the quotient by `kercon`) with the codomain.  That quotient is not the quotient group of `Groups.Homomorphisms.Quotients` by a normal subgroup, whose elements are enumerated and whose order is the index.  The module says which one it proves, and relates the two congruences.

One thing to design for is a statement at a concrete group.  [#69] found that `quotient≅image` and `quotient≅cosetImage` took a written type at Sym(3) and at D₄ only when the type gave the implicit level of `Quotients.quotientAlgebra`, which is the level of the kernel: with that level left for Agda to solve, the two quotients are compared by evaluation, and the comparison exhausted a 3 GB heap in seconds.  The general form, with the subgroup named in full, took a written type as it stands in every case tried, since it takes the subgroup that the statement writes, with its level.  So each theorem of the new module is restated in its examples at a concrete group, with its type written out.

**Dependencies**: M2-4, M3-6, M5-10.

## Tasks

+  [ ] A module of `Groups.Homomorphisms` for the image of a homomorphism of finite groups: the image, decided by a search; the map onto it; the kernel; G/N isomorphic to the image for every normal decidable N with the kernel's elements; and G isomorphic to the image for a one-to-one map; with the three closure laws of the image as opaque lemmas
+  [ ] `Groups.Permutations.Representations` and `Groups.Permutations.Cayley` as its instances, their public names and statements unchanged, so that Cayley's theorem is proved once
+  [ ] The kernel congruence of the map (`kercon`) related to the congruence of the kernel, in a sentence, and in a lemma if one is short
+  [ ] Probe sections for the image of an arbitrary homomorphism and for `Cayley.image`, with their bounds and their rows in `probes/README.md`
+  [ ] Examples that state each theorem at a concrete group with its type written out

## Acceptance criteria

+  [ ] One proof of each of the four statements (the image is a subgroup, the map is onto it, G/N is isomorphic to it, and a one-to-one map gives an isomorphism), under the library's flags, with no postulate
+  [ ] `make check`, `make probes` and `make probe-times` pass, and a⁻¹b at `Cayley.image` for an arbitrary finite group takes under 200 ms, the bound that [#58] set for a probe, where it takes 4.4 s

[#8]: https://github.com/ualib/agda-groups/issues/8
[#55]: https://github.com/ualib/agda-groups/issues/55
[#58]: https://github.com/ualib/agda-groups/issues/58
[#69]: https://github.com/ualib/agda-groups/pull/69

<!-- END GENERATED: milestone-5 -->

## Milestone 6: The release

<!-- BEGIN GENERATED: milestone-6 -->

### Issue M6-1: The README's results, the statements module and the changelog (#25)

**Labels**: `documentation`, `milestone-6-release`

## Description

The account of the library that the release carries, as follows:

+  **The README**, after agda-lattices': what the library proves, each result with its sources by theorem number; how to check it; the modules; releases and how to build on one; the license and citation; and the acknowledgment of the AI assistance, worded as agda-lattices words it.
+  **A statements module**, as agda-lattices' `Free.FJN` is for Freese, Ježek and Nation's book: each textbook result the library proves, as one definition whose type is its statement, named by its number in the main reference, Aschbacher's *Finite Group Theory*, 2nd ed. (William's decision of 2026-11-26; recorded in ADR 0001), or, for a result Aschbacher does not state, by its number in another book of the plan's sources, with a table from each statement to the module that proves it, and a check that every name in the table resolves.
+  **`CHANGELOG.md`**, from `v0.1.0`, after agda-lattices'.

**Dependencies**: M4-6, M5-1, M5-3, M5-4.

## Tasks

+  [ ] The README's results, with their sources
+  [ ] The statements module and its table, checked
+  [ ] `CHANGELOG.md`

## Acceptance criteria

+  [ ] `make check` passes with the statements module, and every name in its table resolves

---

### Issue M6-2: The documentation site (#26)

**Labels**: `documentation`, `milestone-6-release`

## Description

A site like agda-lattices' (William's decision of 2026-11-25): MkDocs Material, by the pipeline and in the theme of agda-algebras' site, with `NOTICE` recording what is taken from it, as agda-lattices' records it.  Every module is rendered with Agda's highlighting, every name a link to its definition, on this site or on agda-algebras' site.  `make site-full` in the dev shell builds it under `--strict`, its links are checked, and a workflow on `main` publishes it to GitHub Pages at `ualib.github.io/agda-groups` once William switches Pages on.

**Dependencies**: M6-1.

## Tasks

+  [ ] `mkdocs.yml`, the pipeline and the theme, with `NOTICE`
+  [ ] The publishing workflow, and the link checks

## Acceptance criteria

+  [ ] The site builds under `--strict` from a clean clone, with no broken link, and is published from `main`

---

### Issue M6-3: The first release, v0.1.0, with a Zenodo DOI (#27)

**Labels**: `milestone-6-release`

## Description

The first release, after agda-lattices' `v0.1.0`, as follows:

+  **The pins**: agda-algebras by its release on the released Agda 2.9.0 and agda-stdlib 2.4.1 if one exists by then, or else by its commit; the README's section on the toolchain says which.
+  **The tag**: `v0.1.0` on `main`, with release notes, checked from a fresh clone and from its archived copy.
+  **The archive**: William switches on the Zenodo integration before the release; then the concept DOI and the version DOI are recorded in `CITATION.cff` (M1-3) and the README, as agda-lattices records them.

**Dependencies**: M6-2.

## Tasks

+  [ ] The pins, and `CITATION.cff` validated
+  [ ] The tag and its release notes, checked from a fresh clone and from the archive
+  [ ] The Zenodo integration on (William), and the DOIs recorded

## Acceptance criteria

+  [ ] The release checks from its archive, and its DOI resolves

<!-- END GENERATED: milestone-6 -->

## Issues outside the milestones

<!-- BEGIN GENERATED: unplanned -->

_(no organically-filed issues; every issue on GitHub carries a `[MN-k]` planning prefix)_
<!-- END GENERATED: unplanned -->
