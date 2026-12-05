<!-- File: README.md -->

# agda-groups

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](./LICENSE)

Finite group theory in [Agda][], on the group theory of the [Agda Universal
Algebra Library][agda-algebras], as [agda-lattices][] is lattice theory on
it.

The Agda Universal Algebra Library develops groups as algebras of a
signature: subgroups and their lattice, cosets, conjugation, normal
subgroups as congruences, minimal normal subgroups, complements and
permuting subgroups, Dedekind's rule, centralizers, commutators, G-sets and
the regular and coset actions, products, wreath products, simple groups,
and groups given by their tables.  It has no Lagrange's theorem, no class
equation, and neither Cauchy's theorem nor Sylow's.  This library imports
those modules, rather than copying them, and adds the counting of finite
group theory and the theorems that rest on it, as follows:

+  finite groups, their subgroups and their orders, and Cayley's theorem;
+  cosets, the index and Lagrange's theorem; group actions and the
   orbit-stabilizer theorem; the product formula; normalizers,
   centralizers and the center; conjugacy classes and the class equation;
   quotient groups and the correspondence theorem;
+  p-groups and their centers, Cauchy's theorem, and Sylow's three
   theorems in full;
+  fixed-point-free automorphisms (Gorenstein, *Finite Groups*, Theorem
   10.1.2); abelian minimal normal subgroups, which are elementary
   abelian; the commutator subgroup and perfect groups; and the
   complements of an abelian normal subgroup and their 1-cocycles.

Every module is checked by Agda under `--without-K --exact-split --safe`,
with no postulate, and each result cites its source by theorem number in
the textbooks that state it.

## Status

The repository holds its plan, its toolchain, ADR 0001 (how a finite
group and its subgroups are represented) and its first modules.  The
module `Groups` re-exports them all, through a barrel module for each
directory under `src/Groups/` (`Groups.Finite`, `Groups.Subgroups`,
`Groups.Homomorphisms`, `Groups.Tables`, `Groups.Permutations` and
`Groups.Examples`), which lists its modules and re-exports them.  They
are the following:

+  the counting of finite setoids that later modules use:
   `Groups.Finite.Setoid`, `Groups.Finite.Subset` and `Groups.Finite.Sum`,
   with their evaluations in `Groups.Finite.Examples`;
+  finite groups and their subgroups, the types every later issue states
   its theorems over: `Groups.Finite.Group` (finite groups and their
   orders), `Groups.Subgroups.Basic` (decidable subgroups, their orders,
   and the subgroups built from them), `Groups.Subgroups.Generated`
   (subgroups given by generators), `Groups.Subgroups.Group` (a subgroup
   as a finite group) and `Groups.Subgroups.Notions` (normal subgroups,
   abelian and elementary abelian groups, the subgroups between two,
   complements and minimal normal subgroups);
+  cosets and the index: `Groups.Subgroups.Cosets` (left and right
   cosets, the coset spaces as finite setoids, the index in three forms,
   and Lagrange's theorem) and `Groups.Subgroups.Tower` (the index in a
   subgroup and the tower law), with the evaluations of the subgroup
   modules in `Groups.Subgroups.Examples.Basic`,
   `Groups.Subgroups.Examples.Cosets` and
   `Groups.Subgroups.Examples.Indices`;
+  products of subgroups: `Groups.Subgroups.Products` (the product
   formula, the products that are subgroups, the orders of complements,
   internal direct products, and translates of decidable subsets), with
   its evaluations in `Groups.Subgroups.Examples.Products` and
   `Groups.Subgroups.Examples.Permuting`;
+  homomorphisms and quotients: `Groups.Homomorphisms.Basic`
   (homomorphisms and isomorphisms from maps that preserve the product),
   `Groups.Homomorphisms.Quotients` (the quotient group G/N, a finite
   group of order |G : N|, its projection, and the correspondence
   theorem) and `Groups.Homomorphisms.SecondIsomorphism` (the second
   isomorphism theorem), with the evaluations in
   `Groups.Homomorphisms.Examples.Quotients` and
   `Groups.Homomorphisms.Examples.SecondIsomorphism`;
+  groups on `Fin n`: `Groups.Tables.Basic` (groups given by tables),
   `Groups.Tables.Retabulation` (every finite group as one),
   `Groups.Tables.TableGroup` (the Agda Universal Algebra Library's table
   groups) and `Groups.Tables.Cyclic` (ℤ/n), with that library's example
   groups (V₄, ℤ/2, ℤ/3, ℤ/6, S₃ and A₅) as finite groups, one module for
   each under `Groups.Examples.Small`, and the evaluations in
   `Groups.Tables.Examples`;
+  permutation groups and actions: `Groups.Permutations.Symmetric`
   (Sym(n), of order n!, with permutations stored as vectors of images and
   enumerated by a factorial numbering), `Groups.Permutations.Cayley`
   (Cayley's theorem, by the left regular representation),
   `Groups.Permutations.Actions` (actions of a finite group on a setoid,
   on the right, as Aschbacher writes them, and the actions on points,
   cosets, conjugates and subsets), `Groups.Permutations.Orbits`
   (stabilizers, fixed points and orbits, decided; the orbit-stabilizer
   theorem; the orbit equation; transitive actions as coset actions; and
   the stabilizer of a subset), `Groups.Permutations.Pairs` (the ordered
   and unordered pairs of points, 2-transitivity and 2-homogeneity,
   decided, and the stabilizer of a pair),
   `Groups.Permutations.Primitivity` (congruences and blocks,
   primitivity, Cameron's Theorem 1.7, and Aschbacher (5.18) to (5.20))
   and `Groups.Permutations.Homogeneity` (a criterion for a primitive
   group to be 2-homogeneous), with the evaluations in
   `Groups.Permutations.Examples.Symmetric`,
   `Groups.Permutations.Examples.Cayley`,
   `Groups.Permutations.Examples.Actions`,
   `Groups.Permutations.Examples.Orbits`,
   `Groups.Permutations.Examples.Alternating`,
   `Groups.Permutations.Examples.Pairs`,
   `Groups.Permutations.Examples.Primitivity`,
   `Groups.Permutations.Examples.Blocks`,
   `Groups.Permutations.Examples.Homogeneity`,
   `Groups.Permutations.Examples.Matching` and
   `Groups.Permutations.Examples.Bipartition`.

No barrel imports an examples module, so a module that imports a barrel
neither checks the evaluations nor takes their names; `make check` checks
them.

The plan, [`docs/GITHUB_PROJECT.md`](docs/GITHUB_PROJECT.md), has six
milestones, as follows:

1.  the repository and its toolchain;
2.  finite groups and counting, beginning with ADR 0001, the decision on
    how a finite group and its subgroups are represented so that they can
    be counted;
3.  cosets and actions;
4.  p-groups and Sylow's theorems;
5.  further textbook results;
6.  the release, with a documentation site and a Zenodo DOI.

Each milestone and issue is defined in the plan, and the issues are on
GitHub once the plan is populated.

## Checking the library

The toolchain is a [Nix][] flake, so a machine with Nix 2.28 or later, with
flakes enabled, needs nothing else:

    git clone https://github.com/ualib/agda-groups.git
    cd agda-groups
    nix develop --command make check

`make check` first runs the options check, `scripts/check-safety.sh`
(below), and the barrel check, `scripts/check-barrels.sh`, then generates
`src/EverythingGroups.agda`, which imports every module under `src/`, and
type-checks it with a heap limit of 6 GiB (`+RTS -M6G -A128M`), and last
checks the plan's structure (`make lint`).
It exits 0 when every module checks.  There is no separate test step:
type-checking is the test.

`make check-lean` runs the options check, its cases
(`scripts/test-check-safety.sh`) and the plan's lint, with no Agda, in a
few seconds.  The shell `.#lean` holds everything but Agda, so
`nix develop .#lean --command make check-lean` fetches no Agda at all.

The Agda is the released Agda 2.9.0, which Nix builds from source in about
an hour unless it can fetch it from the public binary cache
`formalverification` on [Cachix][], where the Agda Universal Algebra
Library's CI puts it.  To fetch it, run `cachix use formalverification`
once, or add the following lines to your Nix configuration
(`/etc/nix/nix.conf`, or the `nix.conf` in your user's Nix configuration
directory if you are a trusted user):

    extra-substituters = https://formalverification.cachix.org
    extra-trusted-public-keys = formalverification.cachix.org-1:KG/AJuuli2F4/bA56rUYC9V8ZE/Zw6iZjxJEf40cQOo=

The Agda Universal Algebra Library comes from the same cache, as its
package, which holds an interface file for each of its modules, so
`make check` checks this library's modules alone: from an empty build,
41 modules in 11 to 15 s on a workstation, where taking that library's
sources and checking the 161 of its modules this library imports took 36
to 40 s (2026-11-30).

### On GitHub

Two workflows run on every push to a pull request and to `main`, as
follows:

+  `check.yml` runs `nix develop --command make check`, reading the Agda
   and the Agda Universal Algebra Library's package from the cache
   `formalverification`, and keeps `_build/` between runs, so that a run
   checks only what changed.  Then it builds this library's package and
   checks a downstream module against it.  On a push to `main`, a second
   job pushes that package, and nothing else, to the cache; it alone uses
   the environment `cachix`, which holds the token and which only `main`
   may use.  A pull request whose files are all Markdown, other than
   literate Agda and the plan, passes it without running Agda.
+  `lean.yml` runs `nix develop .#lean --command make check-lean`, with no
   Agda, and reports in about a minute.

Each workflow's header says how it is built and why.

### From another flake

The flake exports this library with its interface files, as
`packages.<system>.agda-groups`: the sources, `agda-groups.agda-lib`
and an interface file for every module, built by Nix (16 s on a
workstation, 4.2 MiB, on 2026-11-30) and served by the cache
`formalverification`.  A library that depends on this one takes the
flake as an input, with nixpkgs and the Agda Universal Algebra Library
following this flake's own:

```nix
inputs = {
  agda-groups.url = "github:ualib/agda-groups/<commit>";
  agda-algebras.follows = "agda-groups/agda-algebras";
  nixpkgs.follows = "agda-groups/nixpkgs";
};
```

Its own `.agda-lib` says
`depend: standard-library-2.4 agda-algebras agda-groups`, and the
libraries file its shell writes names the standard library and the two
packages, with the Agda of `agda-algebras.packages.${system}.default`:

```nix
{
  cat ${agda-algebras.packages.${system}.default.libraryFile}
  echo "${agda-algebras.packages.${system}.agda-algebras}/agda-algebras.agda-lib"
  echo "${agda-groups.packages.${system}.agda-groups}/agda-groups.agda-lib"
  echo "$ROOT/<downstream>.agda-lib"
} > "$AGDA_DIR/libraries"
```

Alternatively, `legacyPackages.<system>.agdaPackages` is the Agda
Universal Algebra Library's package set with this library added: its
`agda.withPackages` gives an Agda that has the three libraries, and its
`mkDerivation`, with
`buildInputs = [ ap.standard-library ap.agda-algebras ap.agda-groups ]`,
builds a downstream library's own package on this one, as this flake
builds its own on the Agda Universal Algebra Library's.

Agda then checks no module of either library, on two conditions, as
follows:

+  **The pins**.  The cache holds this library's package only for a
   commit whose push to `main` CI built, as that commit's flake builds
   it.  A downstream that makes its `agda-algebras` input follow this
   flake's, as above, gets both packages from the cache.  One whose
   flake pins agda-algebras itself gets them only while the two pins
   agree; otherwise its Nix builds this library's package itself.
+  **No Agda option on the command line**.  An interface built under an
   option that the importing check does not use is checked again, and
   the store refuses the new interface: with `--exact-split` or
   `-WnoUserWarning` on the command line, a check fails with
   `Failed to write interface` and `permission denied`.  Give options in
   each module's `OPTIONS` pragma or in the library file's `flags:`;
   RTS options, `--library` flags and `--profile=modules` are harmless.

The flake's check `checks.<system>.downstream`
(`nix build .#checks.x86_64-linux.downstream -L`) checks a scratch
module that imports `Groups.Finite.Group` this way, against the
standard library and the two packages, and passes only if that module is
the one Agda checks.

### What the options check holds

Under `--safe` Agda refuses postulates, unsafe options and the pragmas
that switch a check off, so every theorem is proved from the type theory
alone.  `scripts/check-safety.sh` (`make safety`) makes that claim visible
without running Agda, and is what holds a module to `--exact-split`, which
no importing module enforces.  It fails, naming the file, on each of the
following:

+  a module (`.agda` or `.lagda.md`) whose code does not carry exactly
   `{-# OPTIONS --without-K --exact-split --safe #-}`, once, ahead of its
   first declaration;
+  a `postulate`, or one of the pragmas `TERMINATING`, `NON_TERMINATING`,
   `NO_TERMINATION_CHECK`, `NO_POSITIVITY_CHECK`, `NO_UNIVERSE_CHECK`,
   `NON_COVERING`, `INJECTIVE`, `INJECTIVE_FOR_INFERENCE`, `POLARITY` or
   `COMPILE`, in a module's code (the word in prose, in a comment or in a
   string is no failure);
+  a module in another literate format, which neither the check nor the
   aggregator reads;
+  a `flags` field in `agda-groups.agda-lib`, which would add options to
   every module without any pragma showing them.

No module may add `--lossy-unification`, which `--safe` accepts: no
module of the Agda Universal Algebra Library uses it, and a module that
needs it is a decision to record first.

### The toolchain

`flake.lock` pins every input, as follows:

+  the [Agda Universal Algebra Library][agda-algebras] at its release
   [`v3.0.0`][algebras-pin], named by its tag in `flake.nix` itself as
   well;
+  Agda 2.9.0 and the [Agda standard library][agda-stdlib] 2.4.1, both
   taken from that library's flake, so the one pin moves the library, the
   compiler and the standard library together;
+  nixpkgs, which follows that library's own pin;
+  the plan's engine, [github-project][].

`nix develop` writes a project-local Agda configuration (`.agda/`) and an
`agda` wrapper that names the standard library, the Agda Universal Algebra
Library and this library explicitly, so nothing in your own Agda
configuration takes part.  The Agda Universal Algebra Library is its
package in the Nix store, whose interface files Agda loads.  The library
does not depend on agda-lattices.

## The plan and its commands

The plan is one Markdown file in the format of [github-project][]: the
milestones, the labels, and every issue's text, with a graph of the
dependencies among the issues of each milestone.  Its engine is a pinned
input of this repository's flake, so `nix develop` puts it on `PATH`, and
`make help` lists the commands.  The ones in use are as follows:

+  `make lint` checks the plan's structure, offline;
+  `make populate-dry` shows what `make populate` would create on GitHub;
+  `make populate` creates the labels, the milestones and the issues;
+  `make update` brings the plan's generated regions up to date with the
   issues on GitHub.

After the first populate, an issue's text is edited on GitHub, and
`make update` mirrors it into the plan.

## Contributing and citing

[`CONTRIBUTING.md`](CONTRIBUTING.md) says how a contribution is checked,
how a module is written and cited, and how its types are stated over the
library's finite groups and subgroups.  To cite the library, use the
metadata in [`CITATION.cff`](CITATION.cff); a DOI comes with the first
release.

## License

The library is licensed under the Apache License 2.0 (`LICENSE`).

## Acknowledgment

The plan and the formal development in this repository are produced with
the assistance of large language models, chiefly Claude (Anthropic), used
as tools under the author's direction; the author takes full
responsibility for every definition, statement and proof.

[Agda]: https://wiki.portal.chalmers.se/agda/
[agda-algebras]: https://github.com/ualib/agda-algebras
[algebras-pin]: https://github.com/ualib/agda-algebras/releases/tag/v3.0.0
[Cachix]: https://www.cachix.org/
[agda-lattices]: https://github.com/ualib/agda-lattices
[agda-stdlib]: https://github.com/agda/agda-stdlib
[github-project]: https://github.com/williamdemeo/github-project
[Nix]: https://nixos.org/
