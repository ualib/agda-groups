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
58 measured Sym(n) and its subgroups with them, and ADR 0001, § 10,
records what was decided; issue 59 ran the same probes over every other
group the library builds (the table below), and `make probe-times` holds
each probe to the bound written beside it; issue 66 ran them at
agda-algebras' sealed view of each slow group, and timed the moves
between a group and its view ("The same probes at a sealed view").

## The probes

Each section of a module is one group, and holds the eight probes of
issue 58, which are the following:

+  **Four products**, a⁻¹b, (ab)c, ((ab)c)d and (((ab)c)d)e (`two` to
   `five`): the product written through one opening of the group's
   operations (`module O₁ = Group-Op 𝒢`), given where the same product
   through another opening (`O₂`) is expected.  The two are one term
   written twice, and Agda compares them by evaluating both.
+  **Four applications** of agda-algebras' lemmas on left cosets
   (`Classical.Structures.Group.Cosets`), between memberships a⁻¹b ∈ K:
   `∼-sym` given its two elements (`sym-given`), and `∼-sym`, `∼-trans`
   and `∼-congˡ` with their elements left to Agda (`sym-implicit`,
   `trans-implicit`, `cong-implicit`).

A group is written `FiniteGroup.group (...)`, as a module that uses the
library writes it, and a subgroup of it taken as a group is
`AsGroup.asFiniteGroup` of a decidable subgroup that is a parameter of
the section.

## The modules

The modules are the following:

+  `Scratch.Baseline`: issue 58's probes, in an arbitrary group, in
   Sym(m) and in a subgroup of Sym(m) taken as a group.  It is the
   issue's module as written, and its comments describe the library at
   `cf8c969`: the implicit lemmas it leaves out in Sym(m) check now
   (`Scratch.Implicit`).
+  `Scratch.Tables`: the groups on `Fin n` of `Groups.Tables`, with
   their operations as parameters: a `FinGroup` record, a group from its
   laws (`fromEqs`), a table group of agda-algebras
   (`TableGroup.Build`), and a subgroup of the first.
+  `Scratch.Small`: the six small groups of `Groups.Examples.Small` (V₄,
   S₃, A₅, ℤ/2, ℤ/3 and ℤ/6, each by its table), and a subgroup of each.
+  `Scratch.Cyclic`: ℤ/n of `Groups.Tables.Cyclic`, addition modulo n,
   for any n and at n = 6, and a subgroup of each.
+  `Scratch.Retabulation`: the group on `Fin |G|` that
   `Groups.Tables.Retabulation` makes of a finite group G through its
   enumeration, for an arbitrary G, for Sym(m) and for Sym(3), and a
   subgroup of the second.
+  `Scratch.Quotients`: the quotient group of
   `Groups.Homomorphisms.Quotients`, of an arbitrary finite group, of
   Sym(m), of a subgroup of Sym(m), of S₃ and of ℤ/6 by their tables,
   and a subgroup of Sym(m)/N.
+  `Scratch.Induced`: the induced group of
   `Groups.Permutations.Induced`, the image of the permutation
   representation of an action taken as a group: of an arbitrary action
   of an arbitrary finite group, a subgroup of that image, and the image
   of D₄ on the cosets of a point stabilizer (issue 55; its rows were
   measured on 2026-12-23, below).
+  `Scratch.Units`: the units of ℤ/p of `Groups.Tables.Units`, the units
   of a finite field of `Fields.Basic`, and a subgroup of each.
+  `Scratch.UnitsWith`: a `with` over a product in the units of ℤ/p, over
   a law, over the group, and over its isomorphism with the units of the
   field ℤ/p (`Groups.Tables.PrimeFieldUnits`); not the eight probes, which
   compare (issue 65).
+  `Scratch.Linear`: GL_n(F) of `Groups.Linear.Basic` over any finite
   field, over ℤ/p and at GL₂(2); SL_n(F) of `Groups.Linear.SL`, a
   subgroup of GL_n(F) taken as a group; and any subgroup taken so.
+  `Scratch.Products`: the direct product G × K, the power Gᵏ, the
   product of a family and the power Gᴵ over a finite set, of
   `Groups.Products`, each over arbitrary finite groups and at one
   example by tables (ℤ/2 × S₃, (ℤ/3)², the family ℤ/2, ℤ/3, and
   (ℤ/3)^Bool), and a subgroup of each (issue 41; below); and the
   isomorphism of an internal direct product with the direct product of
   its factors, its type written out over any finite group and at
   ℤ/2 × S₃.
+  `Scratch.Parameter`: why a copy of `AsGroup.asGroup` that issue 59
   reported cost many times the original (below).
+  `Scratch.Views`: the probes at agda-algebras' sealed view of a group
   (`Classical.Sealed.Group`'s `Sealedᵍᵖ`: the group on the same setoid
   with its three operations behind `opaque`), one section for each
   group of the table with a probe over 200 ms or a lemma that does not
   check; then a subgroup of the view taken as a group, at four groups,
   and one statement of the library's own restated at a view (below).
+  `Scratch.ViewsProducts`: the same sections for the direct products
   and powers of `Scratch.Products`, in a module of their own (below).
+  `Scratch.Moves`: a product moved from the view of a group to the
   group by agda-algebras' `sealed-∙-cong-group`, at each group of
   `Scratch.Views` and `Scratch.ViewsProducts`, and how the two sides of
   a move are spelled, at one concrete group (below).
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

A probe that does not check, or that took more than four seconds when it
was measured, is left in its section as a comment that says which, so
that `make probes` takes about two minutes on the machine below
(126 and 118 s for the 21 modules under the profile on 2026-12-30, and
98 and 100 s for 18 on 2026-12-28); the
table gives its outcome.

Four more modules were evidence for issue 58's decision alone, each a
variant of Sym(n) built beside the library: `Scratch.Opaque` (its
operations opaque), `Scratch.Irrelevant` (its two proofs irrelevant),
`Scratch.OpaqueProofs` (the proofs of a product stated by opaque lemmas)
and `Scratch.LongOpaque` (five to eight factors at the first).  The pull
request that added them removed them once the library had the remedy;
they are at commit
[`83977c0`](https://github.com/ualib/agda-groups/tree/83977c0577a242dc80e48bd8f033c23358dd1389/probes),
which ADR 0001, § 10, cites.  A fifth, `Scratch.Sealed`, was the
prototype of a sealed view, built here from three opaque operations
before agda-algebras had one; issue 59 measured it at seven groups, and
`Scratch.Views` replaced it once agda-algebras' view was pinned.  It is
at commit
[`ebe0729`](https://github.com/ualib/agda-groups/blob/ebe0729129857c45574ed6b327004bc5a3ccde18/probes/Scratch/Sealed.agda),
with its rows of 2026-12-21 and 2026-12-23 in this file at that commit.

## Every group against every probe

Measured on 2026-12-21, between 00:18 and 00:20 local time, on an
i9-12900H laptop on mains power with a load average of 0.8 to 1.0: one
pass of `make probe-report` pinned to one core (`taskset -c 2`), each
module under a 4 GB heap, with Agda 2.9.0, agda-stdlib 2.4.1 and
agda-algebras 3.0.0, the library at `f3088d8`.  A second pass four
minutes later agreed with it: over the 112 probes of 20 ms or more the
median ratio was 1.00, and the extremes, 0.76 and 1.40, were both at A₅.

The entries read as follows:

+  a number is a time in milliseconds, and `<10` says that the profile
   did not list the probe, so that it took under about 10 ms;
+  `no` says that the probe does not check: Agda does not find the
   lemma's elements, and leaves them, or constraints on them, unsolved;
+  an entry marked † is of a probe left out of its module.  It was
   measured alone, one probe to a module, between 23:56 and 00:14 of the
   same night, under a timeout of 60 s, while other runs of the same
   session loaded up to three more cores (a load average of up to 5):
   `>60 s` says that Agda gave no answer in that time, and `heap, 21 s`
   that it exhausted the 4 GB heap after 21 s.

| Group | a⁻¹b | (ab)c | ((ab)c)d | (((ab)c)d)e | `∼-sym {a} {b}` | `∼-sym` | `∼-trans` | `∼-congˡ` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| An arbitrary group | <10 | <10 | <10 | <10 | <10 | <10 | <10 | <10 |
| Sym(m) | <10 | <10 | <10 | <10 | <10 | <10 | <10 | <10 |
| a subgroup of Sym(m) | <10 | 11 | 24 | 40 | 10 | 11 | 16 | 29 |
| A group on `Fin n`, as a record (`FinGroup`) | <10 | <10 | <10 | <10 | <10 | <10 | <10 | <10 |
| a subgroup of it | <10 | 11 | 22 | 39 | 10 | 10 | 15 | 29 |
| A group on `Fin n` from its laws (`fromEqs`) | <10 | <10 | <10 | <10 | <10 | <10 | <10 | <10 |
| A table group of agda-algebras (`TableGroup`) | <10 | <10 | <10 | <10 | <10 | <10 | <10 | <10 |
| V₄, by its table | <10 | <10 | <10 | <10 | <10 | no | no | <10 |
| a subgroup of V₄ | <10 | 27 | 151 | 910 | <10 | 10 | 15 | 66 |
| S₃, by its table | <10 | <10 | <10 | <10 | <10 | no | no | <10 |
| a subgroup of S₃ | <10 | 59 | 435 | 2,133 | <10 | 10 | 16 | 182 |
| A₅, by its table | 59 | 176 | 480 | 1,446 | 119 | >60 s † | >60 s † | 764 |
| a subgroup of A₅ | 64 | heap, 21 s † | heap, 21 s † | heap, 20 s † | 127 | 679 | 753 | heap, 21 s † |
| ℤ/2, by its table | <10 | <10 | <10 | <10 | <10 | no | no | <10 |
| a subgroup of ℤ/2 | <10 | 11 | 60 | 293 | <10 | <10 | 15 | 34 |
| ℤ/3, by its table | <10 | <10 | <10 | <10 | <10 | no | no | <10 |
| a subgroup of ℤ/3 | <10 | 20 | 93 | 578 | <10 | 10 | 15 | 49 |
| ℤ/6, by its table | <10 | <10 | <10 | <10 | <10 | no | no | <10 |
| a subgroup of ℤ/6 | <10 | 62 | 355 | 2,097 | <10 | 11 | 15 | 164 |
| ℤ/n, addition modulo n (`ℤ/ n`) | <10 | <10 | <10 | <10 | <10 | <10 | no | <10 |
| a subgroup of ℤ/n | <10 | 40 | 154 | 241 | 14 | 16 | 25 | 166 |
| ℤ/6, addition modulo 6 (`ℤ/ 6`) | <10 | <10 | <10 | <10 | <10 | no | no | <10 |
| a subgroup of it | <10 | 32 | 273 | 2,236 | 14 | 17 | 23 | 158 |
| An arbitrary finite group, re-tabulated | 14 | 16 | 28 | 44 | 20 | 21 | 33 | 30 |
| Sym(m), re-tabulated | 2,431 | 2,916 | >60 s † | >60 s † | 5.4 s † | 5.5 s † | 7.7 s † | 37.2 s † |
| a subgroup of it | 4.9 s † | 54.6 s † | >60 s † | >60 s † | 10.2 s † | 10.6 s † | 15.3 s † | >60 s † |
| Sym(3), re-tabulated | heap, 35 s † | >60 s † | >60 s † | >60 s † | heap, 36 s † | >60 s † | >60 s † | >60 s † |
| G/N, G an arbitrary finite group | <10 | <10 | <10 | <10 | <10 | <10 | <10 | <10 |
| Sym(m)/N | <10 | <10 | <10 | <10 | <10 | <10 | <10 | <10 |
| a subgroup of Sym(m)/N | 11 | 20 | 48 | 76 | 19 | 22 | 31 | 54 |
| H/N, H a subgroup of Sym(m) | <10 | 12 | 23 | 39 | 11 | 10 | 16 | 29 |
| S₃/A₃, S₃ by its table | <10 | <10 | <10 | <10 | <10 | no | no | <10 |
| (ℤ/6)/⟨3⟩, ℤ/6 by its table | <10 | <10 | <10 | <10 | <10 | no | no | <10 |
| The units of ℤ/p (`Units.U`) ¶ | <10 | <10 | <10 | <10 | <10 | <10 | <10 | <10 |
| a subgroup of them ¶ | 11 | 172 | 608 | 1,601 | 37 | 17 | 28 | heap, 46 s † |
| The units of ℤ/7 ¶ | <10 | <10 | <10 | 26 | <10 | no | no | no |
| The units of a finite field (`FinField.units`) | <10 | <10 | <10 | <10 | <10 | no | no | no |
| a subgroup of them | 10 | 24 | 45 | 74 | 15 | 55 | 86 | 83 |
| The units of the field ℤ/p | <10 | <10 | <10 | <10 | <10 | no | no | no |
| The units of the field ℤ/7 | <10 | <10 | <10 | 41 | <10 | no | no | >60 s † |
| GL_n(F), F a finite field | <10 | <10 | <10 | 23 | <10 | no | no | no |
| a subgroup of GL_n(F) | 11 | 26 | 68 | 402 | 17 | 18 | 28 | 56 |
| SL_n(F) | 615 | 2,029 | >60 s † | >60 s † | 1,089 | 1,164 | no | >60 s † |
| GL_n(p) | <10 | <10 | <10 | 26 | <10 | no | no | no |
| GL₂(2) | <10 | <10 | <10 | 19 | <10 | no | no | no |
| SL₂(2) | >60 s † | >60 s † | heap, 31 s † | heap, 26 s † | >60 s † | >60 s † | >60 s † | >60 s † |
| The induced group of an action, group and action arbitrary ‡ | 108 | 583 | 2,026 | 3,987 | 176 | 180 | 306 | 2,779 |
| a subgroup of it ‡ | 437 | 5.4 s † | 36.6 s † | >60 s † | 729 | 785 | 1,159 | 52.1 s † |
| The induced group of D₄ on the cosets of a point stabilizer ‡ | >60 s † | >60 s † | heap, 60 s † | >60 s † | >60 s † | >60 s † | >60 s † | >60 s † |

The rows marked ‡ are issue 55's, measured on 2026-12-23 on the same
laptop on mains power, at the revision that added `Scratch.Induced`:
the numbers in one pass of `make probe-report` over that module at 02:22
local time, pinned to one core, with a load average of 1.5 to 2.0, and
the entries marked † alone, one probe to a module, between 02:15 and
02:19, four at a time (a load average of about 4), under a timeout of
60 s and a 4 GB heap.

The rows marked ¶ are issue 65's, measured on 2026-12-29 on the same
laptop on mains power, at the revision that made the product of the units
of ℤ/p the field's, the two proofs in `fromResidue` irrelevant and the
proofs of the laws opaque (ADR 0003, § 2): the least of three passes pinned
to one core, alternating with the library as it was, with a load average of
3.1 to 3.2, and the entry marked † alone.  In the same passes the library
as it was took 19 and 77 ms at four and five factors in the units of ℤ/p,
320 ms and 2.3 s at three and four in a subgroup, and 106 ms for `∼-congˡ`.
`Scratch.UnitsWith` has the `with`s: 0.5 s over a product of three, 42 ms
over the commutative law, 46 ms over the group, 0.2 s over the isomorphism
for any prime and 0.6 s at 7.

What the table says is the following:

+  **A group whose operations are variables or opaque names costs
   nothing**: an arbitrary group, a `FinGroup` record, a group from its
   laws, a table group with its table a parameter, Sym(m), and a
   quotient of any of them (whose operations are the group's own).
+  **A subgroup taken as a group costs tens of milliseconds there**,
   for the proofs of membership its elements carry (issue 63), and far
   more over a group whose operations compute: 0.3 to 2.2 s for five
   factors in a subgroup of a small group given by its table or of ℤ/6,
   where the group itself costs nothing, and a subgroup of A₅ exhausts
   the heap at three factors.
+  **A group whose operations compute pays by the size of what a
   product is stuck on**: nothing over a table of 36 entries, 1.4 s for
   five factors over A₅'s table of 3,600, and no answer in a minute
   where the product is an index map applied to a product (a
   re-tabulated Sym(m)) or carries proofs that are compared (SL_n(F),
   whose elements carry det g = 1).
+  **The implicit lemmas do not check at a group whose operations
   compute**: Agda cannot read a and b off a⁻¹b once the product
   unfolds, so `∼-sym` and `∼-trans` want their elements given at every
   group given by a table, at ℤ/n, at the units and at GL_n(F), as they
   did in Sym(m) before its operations were opaque.

### The direct products and powers

Issue 41 added four ways of building a group (`Groups.Products`), and
`Scratch.Products` holds their probes.  Measured on 2026-12-28, between
12:19 and 12:21 local time, on the same laptop on mains power, with a
load average of 1.5 to 2.8 while other sessions ran: one pass over the
probe modules pinned to one core (`taskset -c 5`), under a 4 GB heap,
with agda-algebras 3.1.0, after the review of the pull request, which
made the functions from `Fin k` one enumeration with the dependent ones.
A second pass, at a load of up to 4.4, took 1.09 times as long (median,
1.00 to 1.21, over the 50 probes of 20 ms or more).  Against the first
measurement (2026-12-24, before that change) the median ratio over the
same probes is 0.98 (0.58 to 1.73): five factors in a subgroup of an
arbitrary Gᴵ took 171 ms against 99, four in a subgroup of (ℤ/3)² 284
ms against 217 and of (ℤ/3)^Bool 238 ms against 314, and `∼-sym` in a
subgroup of ℤ/2 × S₃ 38 ms against 65, each within its bound.  The
last four rows are of `Scratch.Tables` and `Scratch.Small`, measured in
the same pass, for comparison; they agree
with the table above (five factors in a subgroup of ℤ/3 took 608 ms
against 578, and of S₃ 2,143 ms against 2,133).  The entry marked † is
of a probe left out of its module, measured alone on 2026-12-24, one
probe to a module, twice (4,694 and 4,699 ms; 4,622 and 4,584 ms in the
module).

| Group | a⁻¹b | (ab)c | ((ab)c)d | (((ab)c)d)e | `∼-sym {a} {b}` | `∼-sym` | `∼-trans` | `∼-congˡ` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| G × K, G and K arbitrary finite groups | <10 | <10 | <10 | <10 | <10 | <10 | <10 | <10 |
| a subgroup of it | 16 | 30 | 113 | 293 | 34 | 33 | 50 | 116 |
| ℤ/2 × S₃, both by their tables | <10 | <10 | <10 | 22 | <10 | no | no | <10 |
| a subgroup of it | 16 | 67 | 460 | 4.7 s † | 25 | 38 | 50 | 237 |
| Gᵏ, G an arbitrary finite group | <10 | <10 | <10 | <10 | <10 | <10 | <10 | <10 |
| a subgroup of it | 11 | 15 | 35 | 60 | 20 | 21 | 30 | 57 |
| (ℤ/3)², ℤ/3 by its table | <10 | <10 | <10 | <10 | <10 | no | no | <10 |
| a subgroup of it | 10 | 51 | 284 | 1,083 | 16 | 20 | 29 | 112 |
| The product of a family Gᵢ, i ∈ `Fin k`, of arbitrary finite groups | <10 | <10 | <10 | <10 | <10 | <10 | <10 | <10 |
| a subgroup of it | 10 | 16 | 37 | 60 | 19 | 20 | 30 | 53 |
| The product of the family ℤ/2, ℤ/3, by their tables | <10 | <10 | <10 | <10 | <10 | <10 | <10 | <10 |
| a subgroup of it | 10 | 17 | 35 | 59 | 18 | 19 | 29 | 50 |
| Gᴵ, G an arbitrary finite group and I a finite set | <10 | <10 | <10 | <10 | <10 | <10 | <10 | <10 |
| a subgroup of it | 17 | 27 | 58 | 171 | 34 | 34 | 52 | 82 |
| (ℤ/3)^Bool, ℤ/3 by its table | <10 | <10 | <10 | <10 | <10 | no | no | <10 |
| a subgroup of it | 15 | 54 | 238 | 1,231 | 28 | 34 | 48 | 147 |
| a subgroup of a group on `Fin n`, as a record (`Scratch.Tables`) | <10 | 10 | 21 | 34 | <10 | <10 | 15 | 28 |
| a subgroup of ℤ/2, by its table (`Scratch.Small`) | <10 | 12 | 62 | 299 | <10 | 10 | 15 | 36 |
| a subgroup of ℤ/3, by its table | <10 | 21 | 97 | 608 | <10 | 10 | 16 | 51 |
| a subgroup of S₃, by its table | <10 | 75 | 455 | 2,143 | <10 | 11 | 16 | 176 |

What the table says is the following:

+  **The constructions cost nothing over arbitrary factors**: every
   probe is under 10 ms at G × K, Gᵏ, the product of a family and Gᴵ
   over arbitrary finite groups.  So is every probe at the product of
   the family ℤ/2, ℤ/3, the implicit lemmas included, though its
   factors compute by their tables: a coordinate's product there is
   stuck on its index, a variable, as in an arbitrary group.
+  **At a product or a power by tables** the group itself costs at most
   22 ms, and the implicit `∼-sym` and `∼-trans` do not check, as at
   any group whose operations compute.
+  **A subgroup of a product of two groups costs most**: five factors
   take 293 ms in a subgroup of an arbitrary G × K, against 60 to 171
   ms over the arbitrary power, family and power over a set, and 34 ms
   over a group on `Fin n`; and 4.7 s in a subgroup of ℤ/2 × S₃,
   against 2.1 s for S₃ alone, where a subgroup of (ℤ/3)² or of
   (ℤ/3)^Bool takes 1.1 to 1.2 s, against 0.6 s for ℤ/3.  The cost is
   the reduction machine's: with `--call-by-name` in the pragma of a
   scratch copy of the sections of a subgroup of an arbitrary G × K and
   of a subgroup of (ℤ/3)² (2026-12-24, 09:52), five factors took 12 ms
   in the first, and every probe of the second under 10 ms.

### The same probes at a sealed view

A *sealed view* of a group is the group on the same setoid with its
three operations behind `opaque`.  agda-algebras gives every group one
since its release 3.1.0 (`Classical.Sealed.Group`'s `Sealedᵍᵖ`), with
lemmas that move a product, a subgroup and a decidable subgroup between
a group and its view.  `Scratch.Views` and `Scratch.ViewsProducts`
repeat the eight probes at the view of every group of the two tables
above that has a probe over 200 ms or a lemma that does not check: 42
groups, 35 in the first module and the seven direct products and powers
in the second, each section being the section of the group's own module
with the group replaced by its view.  At the view every probe of every
one of them is under 10 ms, and every implicit lemma checks.

Measured on 2026-12-30, between 06:27 and 06:32 local time, on the same
laptop on mains power with a load average of 1.4 to 2.2: two passes of
`make probe-report` pinned to one core (`taskset -c 2`), each module
under a 4 GB heap, with Agda 2.9.0, agda-stdlib 2.4.1 and agda-algebras
3.1.0, the library at `b2e11b1`.  The first pass is given.  The second
agreed with it (over the 206 probes of 20 ms or more the median ratio
was 0.96, and the extremes were 0.70 and 1.10), and neither listed any
of the 336 probes at a view.  The first 35 rows were first measured on
2026-12-28 (11:48 to 11:52, a load average of 1.0 to 1.2, the library
at `199e01e`), before issue 65 changed the units of ℤ/p and issue 41
added the products; neither of that sitting's passes listed a probe at
a view either, and over the 145 probes of 20 ms or more that both
sittings list, this one took 1.06 times as long (median).  The columns
are as follows:

+  the slowest of the group's own probes in the same pass, from its
   section of its own module, in milliseconds, so that the two sides
   are of one sitting (`none in the pass` where every probe of the
   section is left out of its module);
+  what the pass does not hold of the group's own probes: those that
   do not check, and those left out of their modules, quoted from the
   two tables above with their marks (an entry marked † or ‡ was
   measured alone, on the day its table gives);
+  the eight probes at the view, of which the profile listed none;
+  a product of five factors moved from the view to the group
   (`Scratch.Moves`; "What the view leaves to the group", below).

| Group | Its own slowest probe, in the pass | Its probes outside the pass | Each of the eight, at the view | (((ab)c)d)e, moved |
| --- | --- | --- | --- | --- |
| V₄, by its table | <10 | `∼-sym` and `∼-trans` do not check | <10 | <10 |
| a subgroup of V₄ | 912 |  | <10 | 12 |
| S₃, by its table | <10 | `∼-sym` and `∼-trans` do not check | <10 | <10 |
| a subgroup of S₃ | 2,120 |  | <10 | 12 |
| A₅, by its table | 1,658 | `∼-sym` and `∼-trans`: >60 s † | <10 | <10 |
| a subgroup of A₅ | 787 | (ab)c and longer, and `∼-congˡ`: heap, 20 to 21 s † | <10 | 12 |
| ℤ/2, by its table | <10 | `∼-sym` and `∼-trans` do not check | <10 | <10 |
| a subgroup of ℤ/2 | 316 |  | <10 | 12 |
| ℤ/3, by its table | <10 | `∼-sym` and `∼-trans` do not check | <10 | <10 |
| a subgroup of ℤ/3 | 609 |  | <10 | 12 |
| ℤ/6, by its table | <10 | `∼-sym` and `∼-trans` do not check | <10 | <10 |
| a subgroup of ℤ/6 | 2,193 |  | <10 | 12 |
| ℤ/n, addition modulo n (`ℤ/ n`) | <10 | `∼-trans` does not check | <10 | 10 |
| a subgroup of ℤ/n | 262 |  | <10 | 13 |
| ℤ/6, addition modulo 6 (`ℤ/ 6`) | <10 | `∼-sym` and `∼-trans` do not check | <10 | <10 |
| a subgroup of it | 2,239 |  | <10 | 12 |
| Sym(m), re-tabulated | 2,974 | ((ab)c)d and (((ab)c)d)e: >60 s †; the four lemmas: 5.4 to 37.2 s † | <10 | <10 |
| a subgroup of it | none in the pass | every probe: 4.9 s to >60 s † | <10 | 12 |
| Sym(3), re-tabulated | none in the pass | every probe: heap, 35 to 36 s, or >60 s † | <10 | <10 |
| S₃/A₃, S₃ by its table | <10 | `∼-sym` and `∼-trans` do not check | <10 | 11 |
| (ℤ/6)/⟨3⟩, ℤ/6 by its table | <10 | `∼-sym` and `∼-trans` do not check | <10 | 11 |
| a subgroup of the units of ℤ/p | 1,416 | `∼-congˡ`: heap, 46 s † | <10 | 13 |
| The units of ℤ/7 | 26 | the three implicit lemmas do not check | <10 | <10 |
| The units of a finite field | <10 | the three implicit lemmas do not check | <10 | 11 |
| The units of the field ℤ/p | <10 | the three implicit lemmas do not check | <10 | 11 |
| The units of the field ℤ/7 | 42 | `∼-sym` and `∼-trans` do not check; `∼-congˡ`: >60 s † | <10 | 11 |
| GL_n(F), F a finite field | 26 | the three implicit lemmas do not check | <10 | 11 |
| a subgroup of GL_n(F) | 523 |  | <10 | 14 |
| SL_n(F) | 1,690 | `∼-trans` does not check; ((ab)c)d, (((ab)c)d)e and `∼-congˡ`: >60 s † | <10 | 13 |
| GL_n(p) | 27 | the three implicit lemmas do not check | <10 | 12 |
| GL₂(2) | 20 | the three implicit lemmas do not check | <10 | 10 |
| SL₂(2) | none in the pass | every probe: >60 s, or heap, 26 to 31 s † | <10 | 12 |
| The induced group of an action, group and action arbitrary | 3,835 |  | <10 | 14 |
| a subgroup of it | 1,275 | (ab)c and longer, and `∼-congˡ`: 5.4 s to >60 s ‡ | <10 | 21 |
| The induced group of D₄ on the cosets of a point stabilizer | none in the pass | every probe: >60 s, or heap, 60 s ‡ | <10 | 12 |
| a subgroup of G × K, G and K arbitrary finite groups | 301 |  | <10 | 15 |
| ℤ/2 × S₃, both by their tables | 22 | `∼-sym` and `∼-trans` do not check | <10 | 11 |
| a subgroup of it | 505 | (((ab)c)d)e: 4.7 s † | <10 | 14 |
| (ℤ/3)², ℤ/3 by its table | <10 | `∼-sym` and `∼-trans` do not check | <10 | 10 |
| a subgroup of it | 1,070 |  | <10 | 13 |
| (ℤ/3)^Bool, ℤ/3 by its table | <10 | `∼-sym` and `∼-trans` do not check | <10 | <10 |
| a subgroup of it | 1,288 |  | <10 | 14 |

The products' seven sections are in a module of their own because of
what Agda's profile reads, not because of the probes.  The profile
charges a garbage collection to the definition being checked when it
runs.  With all 42 sections in `Scratch.Views` (2026-12-29), each of six
runs of the guard's script listed one probe at the view of SL₂(2) at 95
to 99 ms, against the module's bound of 100 ms, and not the same one of
the eight from run to run; with the runtime's allocation area set to 2,
8 and 64 MB (`GHCRTS=-A2m` and so on), the one probe listed was instead
at a subgroup of ℤ/6, at ℤ/2 and at V₄, at 64, 39 and 16 ms.  With its
35 sections `Scratch.Views` listed none in six runs, and
`Scratch.ViewsProducts` none of its 56 in six.  So a probe at a view
that one run lists at 100 ms or so and the next does not is a
collection, and `CONTRIBUTING.md` lets a module of views stand beside
`Scratch.Views` for that reason.

So the view is the remedy for every row, as ADR 0001's decision 19 took
it to be.  The library's side of it is `Groups.Finite.Sealed` (the view
of a finite group is a finite group, with the group's own enumeration)
and `Groups.Subgroups.Sealed` (the order of a subgroup across the view,
the view of a subgroup taken as a group, and its inclusion), and
`Groups.Subgroups.Examples.Sealed` applies lemmas through it.

### What the view leaves to the group

A view seals the three operations and nothing else, so three things
still cost, as follows:

+  **A move**.  A statement about the group itself is proved by moving
   its hypothesis into the view and its conclusion out, and a move is a
   comparison at the group.  `Scratch.Moves` takes a⁻¹b, (((ab)c)d)e
   and (ga)⁻¹(gb) from the view to the group at each of the 42 groups,
   by agda-algebras' `sealed-∙-cong-group` and `sealed-⁻¹-cong-group`,
   one operation at a time.  In the pass above the slowest of the 126
   took 21 ms (five factors, in a subgroup of the induced group of an
   action), and 89 were not listed.
+  **How a move is spelled**.  That holds for one spelling: both sides
   in the operations of `Group-Op` itself (`Group-Op._∙_ 𝒢`, not the
   `_∙_` of `open Group-Op 𝒢`), the view named in full or by a `let`,
   and the lemma given every element, spelled the same way.  The type
   of a use is then the lemma's own type as written, and Agda evaluates
   nothing.  `Scratch.Moves`' last section spells the move of a⁻¹b the
   other ways at A₄ = ⟨t, v₁⟩ in A₅ taken as a group.  Each alone, one
   to a module, four or five at a time, each on a core of its own
   (2026-12-28, 11:55 to 11:57, mains power, a load average of 1.4 to
   2.5, a 4 GB heap): so
   spelled, the move took under 10 ms; and it exhausted the heap after
   22 s with each of the view's side in the names of an opening of
   `Group-Op` at the view, the view named by a definition, the group's
   side in the names of an opening of `Group-Op` at the group, and the
   statement spelled out with one of the lemma's elements through the
   definition.  `respects`, which carries a membership along a move,
   took under 10 ms given its two elements, and exhausted the heap
   after 29 s with them left to Agda.  (agda-algebras' own probes found
   the first of the four cheap at S₃ × V₄, 23 ms for eight factors; it
   is not cheap where the group's side cannot be evaluated even once.)
+  **The lemmas in the group itself, at the same group**, the same
   minutes: with their elements left to Agda, `∼-sym`, `∼-trans` and
   `∼-congˡ` each exhausted the heap after 31 s; given their elements,
   with the statement in the operations of `Group-Op` itself, `∼-sym`
   and `∼-trans` took under 10 ms, and `∼-congˡ` exhausted the heap
   after 21 s; and `∼-trans`, given its elements, with the statement in
   the names of an opening, exhausted it after 22 s.  So giving a lemma
   its elements is a remedy for some lemmas and one spelling, and the
   view is one for all three, in any names.
+  **The order of the two steps, for a subgroup**.  The view of a
   subgroup taken as a group (`Groups.Subgroups.Sealed`'s
   `sealedAsGroup`) is under 10 ms at every probe (the rows "a subgroup
   of" above).  A subgroup of the view taken as a group is another
   group: the product of two members is a pair whose proof of
   membership unfolds.  In the first pass of 2026-12-28
   (`Scratch.Views`' sections `...SubOfView`), with the entries marked †
   measured alone at 11:47, five at a time, and the last of them once
   more by itself:

   | A subgroup of the view, as a group | a⁻¹b | (ab)c | ((ab)c)d | (((ab)c)d)e | `∼-sym {a} {b}` | `∼-sym` | `∼-trans` | `∼-congˡ` |
   | --- | --- | --- | --- | --- | --- | --- | --- | --- |
   | of A₅ | 14 | 27 | 68 | 134 | 31 | 30 | 45 | 99 |
   | of S₃ | 17 | 29 | 75 | 134 | 26 | 30 | 43 | 91 |
   | of ℤ/6, by its table | 14 | 30 | 74 | 136 | 30 | 28 | 43 | 96 |
   | of Sym(m), re-tabulated | 2,528 | 2,483 | 7.0 s † | 10.7 s † | 5.5 s † | 5.5 s † | 8.1 s † | 10.9 s † |

   The pass above agrees within 13 ms in the first three rows, but for
   five factors of A₅, which read 251 and 240 ms in its two passes and
   137 ms a few minutes later, as a collection charged to it would.  So
   take the subgroup as a group first, and its view last.
+  **Whatever is not a product**.  The enumeration, the decided
   equality and the deciders of subgroups compute in the view as in the
   group, which is what lets an order be evaluated there, and a
   statement whose type holds a count is still compared by evaluating
   it.  `Groups.Subgroups.Cyclic`'s `∣cyclic∣≡ord`, restated at S₃ as
   `(g : Fin 6) → ∣ cyclic g ∣ ≡ ord g`, exhausted a 4 GB heap after
   55 s at S₃ itself (one statement to a module, about 10:28 the same
   morning, beside two other checks) and took 247 and 234 ms at the
   view of S₃ in the two passes above (`Scratch.Views`' `CyclicOrderS3`,
   the one definition at a view over 200 ms).  It read 362 and 363 ms
   in the passes of 2026-12-28, from which its bound was taken, and
   363 ms again on 2026-12-30 with the allocation area at 64 MB, where
   it read 227 to 259 ms at the default and at 2 and 8 MB: a collection
   of about 125 ms, charged to it or not.  Alone in a module of its own
   it took 293 and 299 ms, and 104 ms twice at the prototype's view
   (10:30 and 10:31 on 2026-12-28), so for this statement
   agda-algebras' view cost two to three times the prototype's; why was
   not measured.  The review of pull request 68 found this cost and its
   cure;
   it also found one that a view does not cure, a `with` over a pair
   whose type names the order of an element, which is issue 79's.

### The rows over 200 ms

Issue 58 set 200 ms as the bound of a probe, on this machine on mains
power.  No group with a probe over it is changed (ADR 0001, decision
19): a lemma is applied at it through its view, where every probe is
under 10 ms (the table above).  Each such group, and the reason its own
probes cost what they do, are as follows:

+  **A subgroup of a group given by its table** (V₄, S₃, A₅, ℤ/2, ℤ/3,
   ℤ/6) **or of ℤ/n**: an element is a pair of an element and its proof
   of membership, a product's proof names both factors, and the
   reduction machine writes each out wherever it occurs.  With
   call-by-name, and at the sealed view, every probe is 10 ms or less.
   The group is where the examples compute, so its operations stay
   transparent, and a lemma is applied in the view.  Whether the proof
   of membership stays relevant is issue 63's.
+  **A₅ by its table**: a product of two variables is stuck on a table
   of 3,600 entries, copied with each factor.  The same remedy, and
   under 10 ms at the view.
+  **A re-tabulated Sym(m)**: a product is the index map applied to a
   product of two enumerated permutations, which costs seconds to
   evaluate at variables whatever the machine shares.  Re-tabulation is
   a way to compute in a group by its table and to state that it is
   isomorphic to one on `Fin n` (ADR 0001, § 1), not a group to apply
   lemmas in; at the view of Sym(3) re-tabulated every probe is under
   10 ms.
+  **A subgroup of the units of ℤ/p**: an element carries its proof of
   membership, over a product that computes.  Until issue 65 a product
   carried the proofs that its remainder is positive and below p as well,
   which took most of the time; they are irrelevant now (ADR 0003, § 2).
   The same remedy for what is left.
+  **The implicit lemmas at the units of the field ℤ/p**: an element
   carries the proof that it is not 0, over a product that computes.  The
   same remedy.
+  **A subgroup of GL_n(F), and SL_n(F)**: GL_n(F) itself costs 23 ms at
   five factors, its two proofs being irrelevant fields (ADR 0003), so
   its operations stay transparent; a member of SL_n(F) carries its
   proof that the determinant is 1.  The same remedy.
+  **A subgroup of a direct product or a power** (of arbitrary groups,
   G × K at five factors; by tables, ℤ/2 × S₃, (ℤ/3)² and (ℤ/3)^Bool):
   the reason of a subgroup of a group given by its table, an element
   that is a pair of an element and its proof of membership, here over
   a product that is itself a pair or a family of products; with
   call-by-name it vanishes (above).  The same remedy, issue 66's view,
   and until then a lemma applied there is given its elements.
+  **The implicit lemmas that do not check**: Agda reads a and b off
   a⁻¹b only where the product does not unfold, so at a group whose
   operations compute `∼-sym` and `∼-trans` are applied in the view,
   where every one of them checks, or are given their elements, as
   `sym-given` does.
+  **The induced group of an action, a subgroup of it, and the image of
   D₄ on its cosets** (issue 55): an element of the image is a
   permutation with an element g of the group that it is the image of
   and the equation φ(g) = σ, and a product's element carries the
   product of the witnesses and the equation of the product.  A single
   product or a single inverse compares at once; nested, the witnesses
   and the equations are compared too.  With the equation of a product
   written out, a chain of `trans` and `cong` through `∙ₛ≡∘ₚ`, a⁻¹b gave
   no answer in a minute at an arbitrary action.  The library states the
   three laws as opaque lemmas instead
   (`Groups.Permutations.Representations`, above `inImage-isSubgroup`),
   which gives the first row; with the equations recomputed from the
   decided equality of permutations as well, five factors took 2.6 s,
   and a subgroup's 60 s, but Agda no longer found the elements of
   `∼-sym`, `∼-trans` and `∼-congˡ`, so that was not kept.  At a concrete
   action nothing nested answers: the coset space is enumerated by
   first members, the witnesses are elements of a subgroup of Sym(4)
   taken as a group, and the section for Sym(3) on the cosets of ⟨(0 1)⟩
   exhausted the heap in 40 s as well.  The remedy is the one for a
   subgroup, a sealed view: at the view, every probe of the three rows
   is under 10 ms (the table above).  Whether the equation that an
   element of an image carries stays relevant is issue 63's question, as
   it is for a subgroup's proof of membership.  The examples apply each lemma of
   `Groups.Permutations.Induced` at D₄ with the lemma's own type, where
   nothing is compared, in milliseconds.
+  **Cayley's image** (`Groups.Permutations.Cayley`), which is built as
   the induced group was first, with the equations written out, has no
   section yet: measured alone on 2026-12-23, for an arbitrary finite
   group, a⁻¹b took 4.4 s there and (ab)c exhausted the 4 GB heap after
   59 s.

### With call-by-name in the probe module

The cost in most rows is Agda's fast reduction machine, which shares
each evaluated factor and writes it out again in every place it occurs
(Agda's issue 4060; ADR 0001, § 10).  With `--call-by-name` added to the
`OPTIONS` pragma of the probe module alone (a section to a module, all
eight probes, between 00:02 and 00:15 of the same night, under the same
load as the entries marked †), every probe of `Scratch.Small`,
`Scratch.Tables`, `Scratch.Cyclic` and `Scratch.Quotients` took 10 ms or
less or did not check, A₅ and its subgroup included, and the probes of
SL_n(F) took 37 to 298 ms each, where three of them gave no answer in a
minute.  It does not reach everything: the sections of a re-tabulated
Sym(m), of the units of the field ℤ/7 and of SL₂(2) still did not finish
in two minutes; the implicit lemmas at the units of the field ℤ/p took
2.7 to 8.9 s before failing (2.1 to 6.9 s without it); and `∼-congˡ` in
a subgroup of the units of ℤ/p took 2.1 s (before issue 65).  Nor does
it find an element that the default does not: every section whose
implicit lemmas do not check without it does not check with it.  The
options check allows no module that pragma, so this is a measurement, not
a remedy in use.

Issue 55's rows were measured the same way on 2026-12-23 (a section to a
module, all eight probes, four modules at a time under a load average of
4 to 5).  With call-by-name every probe of the induced group of an
arbitrary action took 34 ms or less, where five factors take 4.0 s
without it; and every probe of a subgroup of it checked, in 122 ms or
less, the four that are left out of the module included.  It does not
reach the concrete action: a⁻¹b in the image of D₄ on its cosets gave no
answer in 150 s with it, as without it.

### Why a copy of `asGroup` cost more

Issue 59 reported that a copy of `AsGroup.asGroup` whose module takes a
group, a predicate and a proof, where the library's takes a finite group
and a decidable subgroup, took 33.9 s for (ab)c in a subgroup of Sym(m)
where the library's took 1.8 s.  The cause is the module's parameter.
Agda's reduction machine shares a module's parameter among its uses: once
a product has evaluated the group, the machine writes the evaluated
group out wherever the parameter occurs in the result (in the type of
every element and of every proof of membership).  The library's
`AsGroup` takes a `FiniteGroup`, and `Sym m` is defined by a record
expression, which Agda reads as a definition by copatterns: it does not
reduce until a field is asked for, so it is written out as `Sym m`, and
each use projects the group afresh.

`Scratch.Parameter` holds the copies, which differ in one thing each.
The times of (ab)c, each copy in a module of its own, at three
revisions (2026-12-21, 00:00 to 00:04, mains power, load average 3.2 to
4.9; the memory is the peak at `cf8c969`), are as follows:

| The module takes, and is given | `cf8c969` | `0352c59` | `f3088d8` |
| --- | --- | --- | --- |
| a group, a predicate, a proof; `symGroup m` (the issue's copy) | 34.3 s, 6.8 GB | 557 ms | 24 ms |
| the same; `FiniteGroup.group (Sym m)` | 33.0 s, 6.7 GB | 634 ms | 28 ms |
| a group, a decidable subgroup; `symGroup m` | 55.1 s, 11.8 GB | 981 ms | 39 ms |
| the library's `asGroup`; a finite group that reduces to a constructor | 59.4 s, 9.7 GB | 1,082 ms | 43 ms |
| a finite group, a predicate, a proof; `Sym m` | 3.4 s, 1.4 GB | 53 ms | 20 ms |
| the library's `asGroup`; `Sym m` | 2.4 s, 1.4 GB | 41 ms | 13 ms |
| the issue's copy; `symGroup m` behind copatterns | 1.2 s, 1.0 GB | 20 ms | 10 ms |

So the library's own `asGroup` is as slow as the copy when its finite
group reduces to a constructor, and the copy is faster than the library
when its group does not reduce.  With `--no-fast-reduce` or
`--call-by-name` in the probe module's pragma, every copy took 12 ms or
less at `0352c59` and at `f3088d8` (2026-12-20, 23:29 to 23:31).  The
issue's copy takes 14 times the library's `asGroup` at `cf8c969`, 14
times at `0352c59` (the proofs of a permutation irrelevant) and 1.8
times at `f3088d8` (the operations opaque too); the library's `asGroup`
at a constructor takes 25, 26 and 3.3 times.

### What the isomorphism GL₂(2) ≅ S₃ pays since pull request 64

`Groups.Linear.Examples.Isomorphism` checks the table of its isomorphism
by deciding, at the six indices i, that the index in GL₂(2) of the
element that the table gives for Sym(3)'s `rank (unrank i)` is i
(`k∘h-table`, and `k∘h` after it).  Alone and alternated with the
revision before pull request 64, twice (2026-12-20, 23:41, mains power,
load average 2.4 to 2.6), `k∘h-table` took 105 and 105 ms before and 186
and 184 ms after, and `k∘h` 141 and 141 ms before and 276 and 336 ms
after.  Neither part costs alone, before or after: Sym(3)'s
`rank (unrank i)` at the six indices is under 10 ms, and over the 120 of
Sym(5) it took 79 and 79 ms before and 85 and 84 ms after; GL₂(2)'s
index of its own r-th element took 12 ms at both.  The two composed took
103 and 103 ms before and 163 and 161 ms after.  The cause of the rise
was not found; it is about a quarter of a second in one examples
module.

## The guard

`make probe-times` (`scripts/check-probe-times.sh`) checks each module
here with `--profile=definitions`, its interface file removed first, and
fails when a definition took more than the bound written beside it.  A
bound is a comment directly above what it bounds, as follows:

    -- bound: 100 ms

Above a definition's type signature it bounds that definition; above a
`module` it bounds every definition in it that has none nearer, so the
bound above a file's own `module ... where` line is the file's.  The
bounds are absolute (William's decision of 2026-12-21; ADR 0001, § 10,
decision 20): 100 ms for every definition of every module, and, for a
definition that took 25 ms or more in the pass above, four times its
time, rounded up.  The rules that keep the guard from passing by
accident are the following:

+  a definition that the profile does not list took under about 10 ms,
   is within any bound, and is not missing;
+  a definition of the module that the profile lists and that no bound
   reaches fails, so a new probe cannot go unguarded;
+  a bound with no declaration after it fails, and so does a module that
   Agda does not check or checks without printing a profile.

`make probe-report` prints every listed time beside its bound and fails
only where Agda does; `make probe-times PROBE_SCALE=2` doubles every
bound, for a slower machine, and `PROBE_PRINT=1` has the guard print the
times it read; and `make probe-times-test` runs the guard's cases,
which need no Agda (`make check-lean` runs them).

What the margin of four allows, as measured, is the following:

+  **A runner of CI**.  Two runs of the full check on GitHub's runners
   (an EPYC 7763; runs 50752625773 and 50753709814, 2026-12-21) took
   1.66 and 1.68 times the laptop's time at the median over the 112
   probes of 20 ms or more, 0.90 to 3.31 times, and agreed with each
   other (median ratio 1.00, 0.64 to 1.32).  No probe passed its bound;
   the nearest came to 0.65 of it.  CI runs the guard with every bound
   doubled (`PROBE_SCALE=2`), after `make probes`; a pass over the 16
   modules takes about two minutes there.
+  **Battery power**.  On the same laptop on battery (2026-12-21, 23:02
   and 23:15, load average 0.9 to 1.5), a pass took 131 and 150 s
   against 69 s, and in the first the probes took 1.93 times their time
   on mains power at the median (1.45 to 2.66 times).  The guard passes
   there with the bounds as written, the nearest probe at 0.72 of its
   bound.
+  **A control would not do better**.  `Scratch.Copies`, which imports
   nothing of this library, ran 2.3 to 2.4 times slower on the runner,
   where the median probe ran 1.66 times slower: bounds scaled by it
   would be about 40% looser than the machine warrants.

## Measuring

One module, its interface removed first, pinned to one core, on mains
power (on battery the same laptop takes nearly twice as long), from the
root of a checkout after one `nix develop`:

    find _build -name 'Baseline.agdai' -delete
    /usr/bin/time -v timeout 900 taskset -c 2 .agda/bin/agda +RTS -M4G -RTS \
      --profile=definitions -i probes probes/Scratch/Baseline.agda

The profile lists each definition that took about 10 ms or more; a probe
it does not list took under 10 ms.  For every module at once, in the dev
shell:

    taskset -c 2 make probe-report

Read `cat /sys/class/power_supply/AC*/online` (1 on mains power) and
`uptime` before a run and record both with the times.  Compare a change
with its baseline in one sitting, and compare ratios, never one day's
figure with another's.  A time includes any garbage collection that ran
while the definition was checked, up to about 130 ms where one was seen
("The same probes at a sealed view"), so a reading that doubles in one
pass and not in the next is not the definition's.

## Adding a group

A new construction of a group comes with a section here for the group
and one for a subgroup of it taken as a group (`CONTRIBUTING.md`, "A
lemma is stated for an arbitrary group").  Copy a section of
`Scratch.Tables` (the eight probes and the two openings), write the
group as `FiniteGroup.group (...)` in the three places, and give the
section's parameters in the module's telescope.  Then run `make
probe-report`, leave as a comment any probe that does not check or takes
more than four seconds, write a bound of four times its time above each
probe the report lists at 25 ms or more, and add the group's row to the
table above with the machine and its state, and, for a probe over
200 ms, the reason or the issue that has it.

A group with a probe over 200 ms, or a lemma that does not check, also
gets its section at the view: in `Scratch.Views`, or in a module of
views beside it as `Scratch.ViewsProducts` is, the same section with
the group written `Sealedᵍᵖ (FiniteGroup.group (...))`, in
`Scratch.Moves` its three moves, and its row in the table at the view,
from a pass that holds the group's own section too (`CONTRIBUTING.md`,
"Compute in the group, apply lemmas in its sealed view").
