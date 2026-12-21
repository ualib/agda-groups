<!-- File: probes/README.md -->

# Probes: what a comparison costs at a concrete group

The modules here measure one thing each: how long Agda takes to see that
two spellings of the same term are equal, at the library's own concrete
groups.  They are not library modules.  They live outside `src/`, so the
aggregator, `make check` and the Nix package leave them out, and `make
probes` checks that they still check (the options check over this
directory, then Agda on each module under a 4 GB heap limit and a
timeout).  CI runs `make probes` after `make check`, and the options
check of `make safety`, in both tiers, reads this directory too.  Issue
58 measured with them, and ADR 0001, § 10, records what was decided;
issue 59's guard is to read their times.

## The modules

The modules are the following:

+  `Scratch.Baseline`: issue 58's probes.  A product of two to five
   factors written through one opening of a group's operations
   (`Group-Op`), given where the same product through another opening is
   expected, and agda-algebras' lemmas on cosets applied between such
   memberships; in an arbitrary group, in Sym(m) and in a subgroup of
   Sym(m) taken as a group (`AsGroup.asFiniteGroup`).  It is the
   issue's module as written, and its comments describe the library at
   `cf8c969`: the implicit lemmas it leaves out in Sym(m) check now
   (`Scratch.Implicit`).
+  `Scratch.Copies` and `Scratch.CopiesSym`: from agda-algebras' issue
   654.  A product in the type of a hypothesis against the same product
   written again in the term, with the names opened, in full or left to
   Agda; at the standard library's permutations, and at a subgroup of
   Sym(m).  `Scratch.Copies` imports nothing of this library and is the
   control.
+  `Scratch.Membership`: two copies of `AsGroup.asGroup` over the same
   parameters, one as the library writes it and one whose elements carry
   their proof of membership as an irrelevant field, with the library's
   own beside them (issue 63).
+  `Scratch.Long`: products of five to eight factors in a subgroup of
   Sym(m).
+  `Scratch.Inside`: five of `Scratch.Baseline`'s probes in a subgroup of
   Sym(m), outside an `opaque` block and inside one that unfolds the
   group's operations, as a definition that computes must be.
+  `Scratch.Implicit`: agda-algebras' lemmas on cosets with their
   elements implicit, in Sym(m) itself.

Four more modules were evidence for issue 58's decision alone, each a
variant of Sym(n) built beside the library: `Scratch.Opaque` (its
operations opaque), `Scratch.Irrelevant` (its two proofs irrelevant),
`Scratch.OpaqueProofs` (the proofs of a product stated by opaque lemmas)
and `Scratch.LongOpaque` (five to eight factors at the first).  The pull
request that added them removed them once the library had the remedy;
they are at commit
[`83977c0`](https://github.com/ualib/agda-groups/tree/83977c0577a242dc80e48bd8f033c23358dd1389/probes),
which ADR 0001, § 10, cites.

## Measuring

One module, its interface removed first, pinned to one core, on mains
power (on battery the same laptop takes nearly twice as long), from the
root of a checkout after one `nix develop`:

    find _build -name 'Baseline.agdai' -delete
    /usr/bin/time -v timeout 900 taskset -c 2 .agda/bin/agda +RTS -M4G -RTS \
      --profile=definitions -i probes probes/Scratch/Baseline.agda

The profile lists each definition that took about 10 ms or more; a probe
it does not list took under 10 ms.  Compare a change with its baseline in
one sitting, and compare ratios, never one day's figure with another's.
