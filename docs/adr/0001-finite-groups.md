<!-- File: docs/adr/0001-finite-groups.md -->

# ADR 0001: finite groups

File: `agda-groups/docs/adr/0001-finite-groups.md`

+  **Status**: Accepted (William, 2026-11-26).  He chose the option of
   every decision area on 2026-11-26, reopened the representation of
   subgroups the same day, and accepted the record as revised, before the
   merge; §§ 2 to 4 record the option the second spike measured, which he
   asked for.  M2-2 to M2-4 implement it.  § 10 was added on 2026-12-20,
   by William's decisions on [#58], revised the same day after the
   review of [#64], extended on 2026-12-21 and 22 by his decisions on
   [#59], and on 2026-12-28 by his decisions on [#66].
+  **Date**: 2026-11-26 (§§ 2 to 4, 6, 8 and 9 revised, and the record
   accepted, the same day); § 8 revised 2026-11-27 (a barrel module for
   each directory) and 2026-11-28 (M2-4's modules by subject, and no
   barrel imported inside `src/`), and 2026-11-30 (two modules split, and
   the barrel rule checked, by M1-4, [#37]); § 10 added 2026-12-20
   ([#58]) and extended 2026-12-21 ([#59]), 2026-12-28 ([#66]) and
   2026-12-30 (the direct products at the view).
+  **Tracking**: [#5] (M2-1, this record); [#6], [#7] and [#8] (M2-2 to
   M2-4, which implement it); [#10] (M3-2, the action on the conjugates of
   a subgroup, § 4); [#12] (M3-4, normalizers and generated subgroups,
   §§ 2 and 4); [#14] (M3-6, the enumeration of a quotient, § 6); [#19]
   (M4-5, the two forms of the number of Sylow subgroups, § 4); [#20]
   (M4-6, the worked examples, § 4); [#25] (M6-1, the statements module,
   § 7); [#37] (M1-4, two modules split and the barrel rule checked, § 8);
   [#58] (M2-6, what a comparison costs at a concrete group, § 10); [#59]
   (M1-6, the same probes for every concrete group, § 10); [#63] (M2-7,
   the proof of membership that a subgroup's element carries, § 10);
   [#66] (M2-8, lemmas at a concrete group through agda-algebras' sealed
   view, § 10); [#71] (M1-7, the pin that brought the view, § 10).
+  **Ancestry**: the plan's "One notion of finite group" and "Two rules
   for the types of subgroups" ([`GITHUB_PROJECT.md`], "Scope and
   decisions", from the setup pull request [#1]); [#2] (M1-1, the
   toolchain and the options check, PR [#28]); agda-algebras' [ADR 008]
   (its two-layer discipline for finite algebras), its irredundant
   enumerations and its decidable subgroups; GAP's subgroups, given by
   generators ([GAP]); the spike at commits [`c86d93e`] (the first) and
   [`1996be2`] (the second, which adds the setoid route); and the
   companion note [`finite-groups.md`], which explains the design and
   records the search of prior formalizations.

## Executive summary

**The idea**.  A finite group is agda-algebras' `Group` together with an
*irredundant enumeration* of its carrier: a bijection, up to the group's
own equality, between the carrier and `Fin n`, where n is the order.  A
subgroup is agda-algebras' *decidable subgroup*: a predicate on the
carrier, with a proof that it is a subgroup and a decision procedure for
its membership.  Two subgroups are equal when they have the same
elements (`≐`, a pair of inclusions), which the enumeration decides.  A
subgroup is given as GAP gives it, by generators: x lies in ⟨A⟩ when a
word in A and its inverses evaluates to x, and the decision procedure
reads a vector of such words, one for each element reached, that a
search computes and Agda checks.  Inclusion, normalizers and conjugates
are then decided by testing the generators alone.

**Why it is shaped this way**.  Four facts decided it, as follows:

+  agda-algebras is built on setoids, and its group theory on predicate
   subgroups up to `≐`; William's view (2026-11-26) is that setoids make
   the mathematics clearer and simpler, so the library keeps them rather
   than designing around them;
+  the two traps that the plan's rules guard against are traps for
   predicates in general: a decidable subgroup has a decided `≐`, and a
   disjunction about every decidable subgroup proves no excluded middle,
   since a subgroup built from a proposition P is decidable only when P
   is (§ 3);
+  by generators, no check on A₅ that the spike measured takes longer
   than by the tables of the first spike (Boolean vectors over the
   enumeration), beyond one index that took 130 ms against 129, and the
   counts of conjugates take a quarter of the time; two checks that a
   search of all 2⁶⁰ subsets of A₅ cannot reach take a third of a second
   or less, once their certificates are checked (§§ 3 and 4);
+  a lookup of the index map (an element's position in the enumeration)
   through the enumeration agda-algebras derives by deduplication costs
   141 ms on A₅, against 23 ms for sixty lookups through an enumeration
   given directly, so the enumeration is data a finite group carries
   (§ 1).

**Where it stands**.  Accepted.  The spike built every notion in Agda
under the library's flags with no postulate: the first spike
([`c86d93e`]) the finite groups and the tables, the second ([`1996be2`])
the decidable subgroups given by generators, beside the tables on the
same examples.  On A₅ the distinct conjugates of its Sylow subgroups take
167 to 206 ms by generators against 635 to 649 ms by tables, and A₄'s
Sylow counts inside A₅ 36 ms against 1,044 ms.  William chose the option
of each area on 2026-11-26, and accepted the record the same day.  § 10
(2026-12-20) makes the operations of Sym(n) opaque and the two proofs
that a permutation carries irrelevant, so that a lemma applied in Sym(n)
costs about what it costs in an arbitrary group, and one applied in a
subgroup of it tens of milliseconds, against seconds before.  Extended
on 2026-12-21, it leaves every other construction as it is: the same
probes, run over each of them, cost seconds or more wherever a group's
operations compute, a lemma is applied there through agda-algebras'
sealed view of the group, and a guard holds each probe's time to a bound
in the check.  On 2026-12-28 the view was adopted: at the view of each
of the 42 groups whose own probes are slow or do not check, every probe
is under 10 ms, and a module computes in the group, applies lemmas in
the view, and moves what it proved across.

**Where it goes**.  M2-2 to M2-4 implement the types in the modules of
§ 8; M3-6 gives quotients an enumeration with a cheap index map (§ 6);
M4-5 proves the two forms of the number of Sylow subgroups equal, and
M4-6 computes both on small groups (§ 4).  § 10 leaves one item open:
the proof of membership that an element of a subgroup carries ([#63]).

---

## 1.  The type of a finite group

(See also [#7], [`finite-groups.md`] §§ 1 and 2, and `Spike.Finite`,
`Spike.A5.IndexCost` and `Spike.TableGroups` at [`c86d93e`].)

**Decision**.  A finite group is a record of agda-algebras' `Group α ρ`
and agda-algebras' `IrredundantEnumeration` of its carrier, as data, and
its order is the enumeration's size.

+  **The terms**.  A *setoid* is a type with an equivalence relation `≈`
   that plays the part of equality; agda-algebras' algebras have setoid
   carriers.  An *irredundant enumeration* (agda-algebras'
   [`Setoid.Algebras.Finite.Irredundant`]) is a size `icard` with an
   enumeration `ienum[_] : Fin icard → carrier` that reaches every element
   up to `≈` and no element twice.  Its *index map* `idx` sends an element
   to its position.  In the vocabulary of Mines, Richman and Ruitenburg
   ([MRR], Chapter I, § 2), the carrier is then a *finite set*: a
   *discrete* set (equality decidable) in bijection with {1, ..., n}.
+  **The record**: `FiniteGroup α ρ` has the fields `group : Group α ρ`
   and `irredundant : IrredundantEnumeration (proj₁ group)`; `order` is
   `icard`.  The index map, decidable equality (`x ≈ y` exactly when `idx
   x ≡ idx y`) and a `FiniteAlgebra` witness are derived, so that
   agda-algebras' finite group theory (`NormalClosureᵈ`,
   `MinimalNormalDescent`, `cosetAlgebra-FiniteAlgebra`) applies.
+  **Where the enumeration comes from**: the identity, for a group on
   `Fin n` with propositional equality (agda-algebras' `TableGroup` and
   its examples); the indices of G that a subgroup's decider accepts, for
   a subgroup as a group (§ 6); one with an index map that normalizes no
   proof, for a quotient (§ 6); and agda-algebras' deduplication,
   `fromFiniteAlgebra`, for a group known only by a `FiniteAlgebra`
   witness (decidable `≈` and an enumeration that may repeat), which is
   correct and slow to evaluate.
+  **Groups on `Fin n`**, the second candidate of [#5], are a constructor
   and a view (M2-4), not the type: `FinGroup` is a group on `Fin n` with
   propositional equality, and *re-tabulation* takes every finite group to
   an isomorphic one, through its enumeration.

**Evidence**.  The record run of `spike/check.sh` at [`c86d93e`]
(2026-11-26, Agda 2.9.0, `--profile=definitions`), as follows:

+  **The index map through deduplication** (`Spike.A5.IndexCost`): on A₅,
   one lookup took 141 ms and the sixty lookups of one conjugate table
   21,156 ms (194, 195 and 182 ms, and 23,621, 23,641 and 20,960 ms, in
   three earlier runs the same day; 171 ms and 19,653 ms in the record run
   at [`1996be2`]), against 23 ms for the same sixty lookups through the
   identity enumeration given directly.  The module that makes A₅'s
   counts through the deduplicated enumeration, `Spike.A5.Derived`, was
   stopped by `timeout 1200` after 20 minutes with no result; the
   distinct conjugates of one subgroup alone need 3,600 lookups, about 21
   minutes at that rate.
+  **The order without lookups**: through deduplication A₅'s order, 60,
   took 45 ms, so a group that is only counted needs no given enumeration.
+  **Re-tabulation** (`Spike.TableGroups`, `Spike.A4Examples`): A₄ inside
   A₅, re-tabulated onto `Fin 12`, counted its Sylow subgroups in 2,203
   ms against 1,057 ms for A₄ itself, since Agda keeps no table of a
   function's values; V₄, S₃ and A₅ re-tabulated have orders 4, 6 and 60
   by definition (`Spike.TableGroupExamples`).
+  **Applies to agda-algebras**: `toFiniteAlgebra` feeds
   `cosetAlgebra-FiniteAlgebra`, whose coset space gave the indices of
   § 4.

**Status**.  Chosen by William on 2026-11-26; M2-3 ([#7]) implements the
record in `Groups.Finite.Group`, and M2-4 ([#8]) the groups on `Fin n`.
Open: the quotient's enumeration ([#14], § 6).  Groups of permutations of
`Fin n`, the third candidate of [#5], were not tried; Cayley's theorem
(M2-4) passes to them.

## 2.  Subgroups as decidable predicates, given by generators

(See also [#7], [#12], [`finite-groups.md`] § 3, and `Spike.Setoid`,
`Spike.Generated`, `Spike.A5.Setoid`, `Spike.A5.SetoidNaive` and
`Spike.A5.Cyclic` at [`1996be2`].)

**Decision**.  The library's subgroup of G is agda-algebras'
`DecSubgroup`; two subgroups are equal when they have the same elements,
which G's enumeration decides; and a subgroup is given by generators,
with the textbook predicate and a decider that a checked certificate
makes fast.

+  **The terms**.  A *decidable subgroup* (agda-algebras'
   [`Classical.Structures.Group.Subgroups`]) is a predicate on G's
   carrier, a proof that it is a subgroup (it respects `≈` and is closed
   under the operations), and a decision procedure, a *decider*, for its
   membership.  `H ≐ K` (agda-stdlib's `Relation.Unary`) is the pair of
   inclusions H ⊆ K and K ⊆ H.  The type of decidable subgroups at level
   ℓ lies a universe above G's carrier, so a setoid of subgroups (the
   Sylow p-subgroups, § 4) does too.
+  **Order, inclusion and equality**: the order of H is the number of
   indices its decider accepts; H ⊆ K is decided at the enumerated
   elements and carried to every element by the respects field; `H ≐ K`
   is decided as two inclusions; and a failed inclusion yields a witness,
   an element of H outside K, by a search.
+  **The generated subgroup** ⟨A⟩ of a list A: x lies in it when some
   *word*, a list of elements of A and their inverses, evaluates to x.
   That is the textbook's description, and a proof of membership carries
   its word.  Its *universal property*: a subgroup that holds A holds
   ⟨A⟩, by induction on words.
+  **Its decider** reads a *Schreier vector*: for each index of G, a word
   that reaches it, or nothing.  A breadth-first search computes it, as
   GAP's orbit algorithm does, and three decided checks make it a
   *certificate*: the identity is reached, the reached indices are closed
   under every letter, and every word evaluates to its index.  A concrete
   group discharges the checks by evaluation, so the search is never
   trusted: a wrong one fails to type-check.
+  **Decisions by the generators alone**, from the universal property:
   ⟨A⟩ ⊆ K exactly when every element of A lies in K, as GAP tests
   inclusion of groups; g normalizes ⟨A⟩ exactly when g a g⁻¹ and g⁻¹ a g
   lie in ⟨A⟩ for every a in A; and two conjugates g⟨A⟩g⁻¹ and h⟨A⟩h⁻¹
   are compared through the |A| elements g a g⁻¹ each way.
+  **Constructions carry their proofs**: a conjugate (the preimage of H
   under conjugation) and a normalizer (the textbook predicate,
   conjugation by g and by g⁻¹ maps H into H) are subgroups by one proof
   each, for every H, and come with the textbook decider, which tests
   every enumerated element; a table needs a closure check of n² products
   for each new one.
+  **Certificates live in records**: `Generators` holds a list with its
   Schreier vector and certificate, and `Adjoined B` the certificates of
   every ⟨x, B⟩, so that no certificate stands in a type at a call (see
   the evidence).
+  **Tables** (agda-stdlib's `Subset n` over the enumeration, with a
   Boolean closure check) are not the library's subgroups.  `memo H`
   remembers a decider as its table over the enumeration, with `memo H ≐
   H`, for a computation that asks one decider many questions; and a
   search over all 2ⁿ subsets serves only the smallest groups.

**Evidence**.  The record run of `spike/check.sh` at [`1996be2`]
(2026-11-26, the same machine and toolchain: all 24 modules in 1 minute
50 seconds; `spike/README.md`, "The setoid route, measured"), as
follows:

+  **Building a subgroup**: the certificates of ⟨s⟩, ⟨t⟩ and V in A₅
   took under 10 ms each and A₄'s 12 ms, against 142 to 170 ms for the
   closure checks of their tables in the same run.  Here s = (0 1 2 3 4)
   and t = (0 1 2) are agda-algebras' generators of A₅, V is the subgroup
   of the double transpositions that fix the point 4, and A₄ the
   stabilizer of the point 4.
+  **Normalizers**: the orders of the normalizers of the Sylow 5-, 3- and
   2-subgroups (10, 6 and 12) took 21, 12 and 22 ms by generators, and
   90, 61 and 81 ms by the textbook decider; by tables, 190 ms for the
   three, after 242, 246 and 297 ms of closure checks.
+  **Deciders alone are not enough**: Agda does not remember what a
   function has answered, so with conjugates built from deciders and
   compared over the whole enumeration, the 60 conjugates of the Sylow
   5-subgroup took 2,314 ms, against 644 ms by tables and 167 ms by
   generators; with the normalizer's textbook decider asked afresh, the
   index of the normalizer took 388 ms, and 115 ms with the decider
   remembered by `memo`.
+  **The trap**: a module opened with arguments defines copies of its
   names, and Agda compares a copy with the original by evaluating both.
   The 60 certificates of the ⟨x, t⟩, x in A₅, passed where the
   parameter's type spelled `t ∷ []` as a projection of a record,
   exhausted the 6 GB heap in 49 s, the evaluation under a bound variable
   being symbolic; held in the record `Adjoined`, which Agda compares by
   name, they cost their own check, 3,982 ms.  § 10 meets the same
   comparison at Sym(n), where the copies are the group's operations,
   and decides its remedy.
+  **GAP** ([GAP], `master` at `407bf981`): `Subgroup(G, gens)` makes a
   subgroup from generators and records G as its parent
   (`lib/grp.gd:3946-3956`); two domains are equal when their sets of
   elements are (`lib/domain.gd:61-65`); `IsSubset` for two groups tests
   the generators (`lib/magma.gi:1232-1238`); and a stabilizer chain keeps
   a Schreier tree, "the orbit and transversal" of its generators
   (`lib/stbc.gd:760-775`).
+  **Why the first spike chose tables**, and why that no longer holds:
   MathComp gets equality of subgroups without an axiom from Boolean
   tables, whose designers left characteristic functions because they
   "had forced us to use setoid" ([GMRTT], § 3.3), for quotients; here a
   quotient is a setoid quotient on the same carrier (§ 6), and `≐`
   decided is the equality the mathematics uses.

**Status**.  Revised 2026-11-26, after William reopened the option of
tables chosen that morning; M2-3 ([#7]) implements it in
`Groups.Subgroups.Basic` and `Groups.Subgroups.Generated`, and M3-4 ([#12])
states the normalizer and the subgroup generated by a decidable subset
with it.  A certificate checked by evaluation serves a concrete group
only, so a theorem about every finite group (the commutator subgroup as
a decidable subgroup, ⟨H, x⟩ in Sylow's first theorem) needs a decider
of ⟨A⟩ for every finite group: M3-4 ([#12]) gives one, by closing A
under the letters in at most |G| steps, which the pigeonhole principle
of M2-2 bounds, and the certified Schreier vector stays the faster
decider of the same predicate for a concrete group.  Open: stabilizer
chains, for permutation groups too large to list.

## 3.  The two rules: equality and betweenness of subgroups

(See also [#7], [`finite-groups.md`] § 4, the plan's "Two rules",
`Spike.Rules`, `Spike.RulesExamples` and `Spike.Oracle` at [`c86d93e`],
and `Spike.SetoidRules` and `Spike.SetoidRulesExamples` at [`1996be2`].)

**Decision**.  An equality of subgroups is `≐`, never `≡`; a statement
may end in a disjunction about every decidable subgroup between two; and
the witnessed form serves where a statement quantifies over subgroups
that are predicates.

+  **The rules**, as the plan states them for subgroups that are
   predicates: *the first rule*, that two subgroups with the same
   elements are not propositionally equal, so an equality of subgroups is
   a pair of inclusions; *the second rule*, that a premise ending in a
   disjunction about every subgroup proves excluded middle, so such a
   premise carries a witness ("a subgroup between H and K that holds an
   element outside H contains K").
+  **Over decidable subgroups both rules are met**: `≐` is the equality,
   and it is decided; and the subgroup that the second rule builds from a
   proposition P, "x is 1, or P holds and x is in K", is decidable only
   when P is, so a disjunction about every decidable subgroup decides
   nothing new.
+  **The generator condition**: for H = ⟨B⟩ and a decidable K, every
   element x of K outside H generates K together with B (K ⊆ ⟨x, B⟩).  A
   search decides it, with one ⟨x, B⟩ for each x.  From it, every
   decidable subgroup L between H and K is H or K: L ⊆ H is decided, and
   otherwise a search finds an x in L outside H, so that ⟨x, B⟩ ⊆ L holds
   K.  Conversely, when H ⊆ K, the disjunction for the subgroups ⟨x, B⟩
   gives the condition.

**Evidence**.  At [`c86d93e`], `Spike.Oracle` proves, for S₃, that the
disjunctive premise over agda-algebras' predicate subgroups gives `P ⊎ ¬
P` for every proposition P, by the subgroup above.  At [`1996be2`],
`between` and `generates` (`Spike.SetoidRules`) prove the two directions
for every finite group, and `Spike.SetoidRulesExamples` decides the
condition on S₃ (yes between 1 and A₃, no between 1 and S₃, where ⟨s⟩
lies between) in under 10 ms each, against 22 ms for the search of S₃'s
64 subsets by tables; and on A₅ (every subgroup between ⟨t⟩ and A₄ is
one of the two, that is, ⟨t⟩ is maximal in A₄) in 93 ms, after 3,982 ms
for the 60 certificates of the ⟨x, t⟩, where the search by tables would
run over 2⁶⁰ subsets.  The search of prior formalizations found the same
trap in the Symmetry book's Rocq formalization, whose counting form of
Lagrange's theorem assumes the subgroup decidable, since otherwise
"finiteness of [G/H] (or of [H]) would decide [P]" ([`finite-groups.md`]
§ 9.9).

**Status**.  Revised 2026-11-26; M2-3 ([#7]) states the notions over
decidable subgroups, with both forms where a statement serves both, and
the witnessed forms where agda-algebras' notions (`MinimalNormal`,
`MinimalNormalDescent`) quantify over predicates.  No open follow-up.

## 4.  Counting conjugates and Sylow subgroups

(See also [#10], [#12], [#19], [#20], [`finite-groups.md`] § 5,
`Spike.Counting`, `Spike.Sylow` and `Spike.SylowExamples` at
[`c86d93e`], and `Spike.A5.Setoid` and `Spike.A5.Cyclic` at
[`1996be2`].)

**Decision**.  The number nₚ of Sylow p-subgroups is defined in two
forms, the textbook's first (§ 5): the size of the finite setoid
Syl_p(G), and the number of distinct conjugates of one Sylow p-subgroup
in hand; Sylow's third theorem proves them equal.

+  **The textbook form**: with pᵃ the largest power of p dividing |G|,
   Syl_p(G) is the setoid of the decidable subgroups of order pᵃ, under
   `≐`, as Aschbacher writes it ([Aschbacher], § 6, p. 19), and nₚ is its
   size as a finite setoid: the length of an irredundant enumeration of
   it (§ 1).  Sylow's second theorem enumerates it in general, by the
   conjugates of P; for a concrete group the search through generated
   subgroups checks it directly, since a subgroup of prime order is ⟨x⟩
   for each of its elements x other than 1 (by Lagrange's theorem).
+  **The computed form**: the number of distinct conjugates g P g⁻¹ of
   one Sylow p-subgroup P, decided by the generators (§ 2), which is the
   index of its normalizer, |G : N_G(P)|, by the orbit-stabilizer theorem
   (Aschbacher (5.12)).
+  **The conjugates of a subgroup H as a finite setoid**: G's elements,
   with g and h the same when g H g⁻¹ ≐ h H h⁻¹, which is the coset space
   G/N_G(H); so G acts on the conjugates of H by left multiplication on
   cosets (agda-algebras' `CosetAction`), and the setoid of subgroups is
   never acted on directly.
+  **Sylow's third theorem** (Aschbacher, Sylow's Theorem (3)) states the
   textbook form: |Syl_p(G)| = |G : N_G(P)| ≡ 1 (mod p), so that it
   divides |G : P|.
+  **The other counts** are as follows: the index |G : K| as the number
   of left cosets counted by their first members (x K = y K exactly when
   x⁻¹ y ∈ K), and as the size of agda-algebras' coset space G/K; the
   normalizer as a decidable subgroup.

**Evidence**.  The record run at [`1996be2`], as follows:

+  **A₅**: the distinct conjugates of its Sylow 5-, 3- and 2-subgroups
   number 6, 10 and 5, in 167, 206 and 169 ms by generators
   (`Spike.A5.Setoid`), against 644, 649 and 635 ms by tables in the same
   run; the indices of their normalizers are 6, 10 and 5, in 94, 130 and
   74 ms by the coset space and 61, 161 and 95 ms by first members,
   against 114, 129 and 92 ms and 613, 562 and 595 ms by tables.
+  **A₄ inside A₅**, with no group built on A₄: its Sylow 3-subgroup ⟨t⟩
   has 4 conjugates by the elements of A₄, and V has 1, in 36 ms, against
   1,044 ms by tables through A₄ as a finite group (§ 6).
+  **The textbook form evaluated**: |Syl₅(A₅)| = 6 and |Syl₃(A₅)| = 10,
   as the distinct cyclic subgroups of orders 5 and 3, in 308 and 204 ms
   after 632 ms for the 60 certificates of the ⟨x⟩ (`Spike.A5.Cyclic`),
   where tables range over 2⁶⁰ subsets; n₂(S₃) = 3 and n₃(S₃) = 1 the
   same way in under 10 ms, against 21 ms for S₃'s 64 subsets by tables.
+  **Typed**: at [`c86d93e`], `Spike.Sylow` states the theorem over tables
   with the textbook nₚ, and over decidable subgroups with the statement
   that every Sylow p-subgroup is a conjugate of P.

**Status**.  Revised 2026-11-26, with the rule of § 5.  M4-5 ([#19])
proves the theorem in its textbook form and the equality of the two
forms; M3-4 ([#12]) the number of conjugates as the index of the
normalizer; M3-2 ([#10]) the action on the conjugates; M4-6 ([#20]) both
forms on small groups.  Open: A₅'s Sylow 2-subgroups are not cyclic, so
the search for them adjoins a second generator, as GAP's cyclic
extension does; not tried.

## 5.  Both forms of a definition, the textbook's first

(See also [#6], [#7], [#19] and § 4.)

**Decision**.  Where a notion has a textbook definition and a computed
one, the library gives both, the textbook's first (even when it is the
slower to evaluate), with the theorem that they agree.

+  **The rule is William's** (2026-11-26), stated for the number of
   Sylow subgroups "and other definitions": both forms, "the 'natural' or
   classical (and potentially slower) one first".  *Classical* there
   means the textbook's definition, not classical logic: both forms are
   constructive.
+  **Its cases in the plan** include the following: the number of Sylow
   p-subgroups (§ 4); the number of conjugates of a subgroup (the size of
   its orbit, and the index of its normalizer); the index (the number of
   cosets, and |G|/|H| by Lagrange's theorem); the subgroup generated by
   a subset (the least subgroup that holds it, as the universal property
   states it, and the indices a Schreier vector reaches, with the
   certificate as the theorem that they agree); and the statements about
   every subgroup between two (the disjunction, and the generator
   condition, § 3).

**Evidence**.  § 4: the textbook nₚ evaluates on A₅ for p = 3 and 5 by
the search through cyclic subgroups, and the computed one for every p;
neither alone gives both Aschbacher's statement and a computed number
for every group.

**Status**.  Chosen by William on 2026-11-26; M2-2 to M2-4 and each later
issue apply it where a notion has the two forms.  No open follow-up.

## 6.  Subgroups and quotients as finite groups

(See also [#7], [#14], [`finite-groups.md`] § 6, and
`Spike.Constructions`, `Spike.SubgroupEnumeration`,
`Spike.ConstructionExamples` and `Spike.A4Examples` at [`c86d93e`].)

**Decision**.  A subgroup is a finite group on the subtype of its
members, enumerated by the indices of G that its decider accepts; a
quotient G/N is a finite group on G's carrier under the congruence of N,
whose enumeration's index map normalizes no proof.

+  **A subgroup**: the carrier `Σ[ x ∈ G ] x ∈ H`, compared in G, with
   G's operations and equations (agda-algebras' `setoidEqsToGroup`), and
   the irredundant enumeration by the indices of G whose elements H's
   decider accepts, in increasing order, whose index map walks G's index
   set once.  A theorem about finite groups applies to H this way (a
   Sylow subgroup of a subgroup); a count inside H needs no group built on
   it, since H's elements are G's indices that its decider accepts (§ 4).
+  **A quotient by a normal subgroup N** (a decidable subgroup whose
   normality is decided, by a sweep or by its generators): agda-algebras'
   congruence of N (x ∼ y when x y⁻¹ ∈ N) as the equality on G's carrier,
   so no representative is chosen until the order is counted, as
   agda-algebras' [ADR 008] prefers; its order by deduplication, and, for
   computing inside it, an enumeration with a cheap index map (least
   representatives are one way).

**Evidence**.  At [`c86d93e`], `Spike.ConstructionExamples` and
`Spike.A4Examples`: A₃ and ⟨s⟩ in S₃ are finite groups of orders 3 and
2, and A₄ in A₅ of order 12; |S₃/A₃| = 2, |V₄/⟨1⟩| = 2 and |A₅/1| = 60
(272 ms) by deduplication; through A₄'s own enumeration, its Sylow
3-subgroup has 4 conjugates, its normalizer has order 3, and its Sylow
2-subgroup is normal, in 1,057 ms.  At [`1996be2`], the same counts
inside A₅, with no group built on A₄, took 36 ms (§ 4).  The spike's
subgroups as groups were enumerated by the positions of their tables,
which are the indices their deciders accept.

**Status**.  The subgroup's enumeration was part of the option of § 1
that William chose on 2026-11-26, and M2-3 ([#7]) implements it in
`Groups.Subgroups.Group`.  The quotient's is decided here, for M3-6 to
implement.  Open: the quotient group and its enumeration, M3-6
([#14]).

## 7.  The references

(See also [#5]'s comment of 2026-11-26, [#25], and the plan's "Sources".)

**Decision**.  Aschbacher's *Finite Group Theory* is the library's main
reference (William, 2026-11-26): the library follows its order where it
can, a module cites Aschbacher's number first and the plan's other books
beside it, and the statements module of M6-1 ([#25]) names each result
by Aschbacher's number where he states it.

+  **Why Aschbacher**, as William's comment on [#5] gives it: Aschbacher
   treats an action as a representation, a homomorphism into Sym(X),
   Aut(V) or Aut(H) ([Aschbacher], § 4), which is how agda-algebras sees
   a G-set; the book covers Sylow's theorem (§ 6), 1-cohomology (§ 17),
   coprime action (§ 18) and central extensions (§ 33); and MathComp's
   finite group theory cites it in more files than Gorenstein, Isaacs or
   Kurzweil and Stellmacher.
+  **The foundations**: Mines, Richman and Ruitenburg ([MRR]) name the
   notions (§ 1).
+  **The design**: GAP ([GAP]), for subgroups given by generators and
   decided through them (§ 2); Gonthier, Mahboubi, Rideau, Tassi and
   Théry ([GMRTT]) and the MathComp book ([MC]), for finite types, finite
   functions and finite sets, and the tables of the first spike.
+  **The others**: Kurzweil and Stellmacher, where a reader should learn
   from it; Gorenstein, for the results the plan cites by his numbers
   (Theorem 10.1.2 of M5-1); and the Symmetry book, read for its ideas,
   since its groups need univalence, which the flags can neither prove
   nor postulate.

**Evidence**.  At MathComp's `master` of 2026-11-24, a grep of the 31
files of `finite_group/` and `solvable/` finds Aschbacher on 64 lines in
10 files and Kurzweil and Stellmacher on none; `action.v` reads "This is
Aschbacher (5.2)" ([`finite-groups.md`] § 9.1).  MathComp's
`Sylow's_theorem` states Aschbacher's four parts and proves them as
Aschbacher's § 6 does, through the maximal p-subgroups.

**Status**.  Decided by William on 2026-11-26, recorded here and not
reopened.  [#25]'s description names the main reference, and the plan's
"Scope and decisions" records it.  The order of a module's citations is
amended (William, 2026-12-04, made the rule of `CONTRIBUTING.md` in [#82]):
a module cites first the book that states a result most clearly, and gives
Aschbacher's number beside it; Aschbacher stays the main reference.

## 8.  The modules of M2-2 to M2-4

(See also [#6], [#7], [#8] and [`finite-groups.md`] § 7.)

**Decision**.  The types live in modules nested by topic under `Groups`,
as follows:

+  **M2-2** ([#6]): `Groups.Finite.Setoid` (`FiniteSetoid`, a setoid with
   an irredundant enumeration, the four fields of agda-algebras' record
   for a setoid that is not an algebra, at any universe level, since the
   setoid of a group's subgroups lies a universe above the group; sizes,
   bijections, the pigeonhole principle); `Groups.Finite.Subset`
   (detachable subsets as tables, which `memo` builds, and their sizes);
   `Groups.Finite.Sum` (sums and products, partitions, sums modulo p);
+  **M2-3** ([#7]): `Groups.Finite.Group` (`FiniteGroup`, `order`, the
   index map, decidable equality, `fromFiniteAlgebra`, `toFiniteAlgebra`);
   `Groups.Subgroups.Basic` (the library's subgroups, agda-algebras'
   `DecSubgroup`: membership, order, inclusion and equality decided, the
   witness of a failed inclusion, conjugates and normalizers with their
   textbook deciders, and `memo`); `Groups.Subgroups.Generated` (words, the
   generated subgroup and its universal property, Schreier vectors and
   their certificates, the records `Generators` and `Adjoined`, and the
   decisions by generators); `Groups.Subgroups.Group` (a subgroup as a
   finite group); `Groups.Subgroups.Notions` (normal subgroups, abelian
   groups, powers, elementary abelian p-groups, the subgroups between two
   with the generator condition, complements, minimal normal subgroups);
+  **M2-4** ([#8]), by subject, as Aschbacher's chapters group them:
   `Groups.Homomorphisms.Basic` (homomorphisms, monomorphisms and
   isomorphisms from maps that preserve the product), where M3-6's
   quotient groups ([#14]) will go; `Groups.Tables.Basic` (`FinGroup`),
   `Groups.Tables.Retabulation`, `Groups.Tables.TableGroup`
   (agda-algebras' table groups) and `Groups.Tables.Cyclic` (ℤ/n);
   `Groups.Permutations.Symmetric` (Sym(n)) and
   `Groups.Permutations.Cayley` (Cayley's theorem), the subject of
   Aschbacher's Chapter 2, where M3-2's actions ([#10]) will go; and
   agda-algebras' example groups as finite groups, one module for each
   under the barrel `Groups.Examples.Small`.  (M2-4 put re-tabulation and
   the table groups in `Groups.Tables.Basic`, and the six groups in
   `Groups.Examples.Small`; M1-4, [#37], gave each a module of its own, so
   that a module that needs S₃ no longer checks A₅, nor one that needs
   `FinGroup` the isomorphisms of re-tabulation);
+  **The barrels** (2026-11-27): each directory `Groups/X/` has a
   *barrel* `Groups.X`, a module that declares nothing, lists the
   directory's modules and re-exports them, and `Groups` re-exports the
   barrels (`Groups.Finite`, `Groups.Subgroups`, `Groups.Homomorphisms`,
   `Groups.Tables`, `Groups.Permutations`, `Groups.Examples`).  A module
   with submodules is a barrel, so a directory's first module is
   `Groups.X.Basic`.  An examples module is named in its barrel and
   imported by none, so that importing a barrel checks no evaluation; a
   directory whose examples take more than one module holds them in a
   directory `Examples/` of their own, whose barrel no other barrel
   imports (`Groups.Permutations.Examples`);
+  **Imports inside the library** (2026-11-28): the barrels are for
   readers and for users of the library, and no module inside `src/`
   imports one, this library's or another's (agda-algebras'
   `Classical.Structures.Group`, `Overture`, `Setoid.Functions`).  A
   module imports each name from the module that declares it, and from
   agda-stdlib's `.Base` module where that holds it, as agda-stdlib's own
   modules do.  Since M1-4 ([#37]), `scripts/check-barrels.sh` checks it
   (`make barrels`, in `make check` and `make check-lean`), with
   agda-algebras' definition of a barrel: a module whose code, with its
   comments and pragmas set aside, is module headers, imports and `open`
   statements.

**Evidence**.  The spike's modules are the first draft of each, by
topic: `Spike.Finite` (at [`c86d93e`]) of `Groups.Finite.Group`;
`Spike.Setoid`, `Spike.Generated` and `Spike.SetoidRules` (at
[`1996be2`]) of `Groups.Subgroups.Basic`, `Groups.Subgroups.Generated`
and the subgroups between two; `Spike.SubgroupEnumeration` of
`Groups.Subgroups.Group`; `Spike.TableGroups` of `Groups.Tables.Basic`.

The imports were measured on M2-4's branch ([#35]) on 2026-11-28, by
modules that import one module each, three runs each, as follows:

+  **Loading**.  A module that imports
   `Classical.Structures.Group.Basic` alone loads in 1.38 to 1.43 s, one
   that imports agda-algebras' barrel `Classical.Structures.Group` (30
   modules) in 1.73 to 1.78 s, and one that imports every module of this
   library but the examples, as its root barrel does, in 2.11 to 2.20 s.
   Through that barrel, the examples of Sym(n) took 3.2 s; importing the
   modules directly, they take 2.68 to 2.84 s.
+  **Re-checking**.  After one definition was added to
   `Groups.Subgroups.Notions`, Agda re-checked a module that imported a
   barrel over it only for `Subgroups`, and did not re-check a module
   that imported `Groups.Subgroups.Basic` directly.
+  **The libraries this one builds on**.  agda-stdlib 2.4.1 imports
   `Data.Nat` in 6 of its own modules and `Data.Nat.Base` in 269;
   agda-algebras imports `Classical.Structures.Group` in 2 of its modules
   and its group modules directly in 35; agda-lattices imports its barrel
   `Lattices.Free` in none of its own.

**Status**.  Chosen by William on 2026-11-26, and revised with § 2 the
same day.  M2-2 to M2-4 may split a module, and say so in their pull
requests.  Revised by William on 2026-11-27, in M2-3's pull request
([#34]): a barrel for each directory, so `Groups.Subgroup` became
`Groups.Subgroups.Basic` and `Groups.Subgroup.Generated`, `.Group`,
`.Notions` and `.Examples` moved under `Groups.Subgroups`; M2-4 ([#8])
brings its modules to the same form.  Revised by William on 2026-11-28,
in M2-4's pull request ([#35]): the modules of M2-4 by subject, under
`Groups.Homomorphisms`, `Groups.Tables` and `Groups.Permutations`, rather
than a directory for each (`Groups.Table`, `Groups.Symmetric`,
`Groups.Cayley`), so that the barrels read as chapters and fill as M3
adds to them; and no barrel imported inside `src/`.

## 9.  The spike

(See also [#5] and `spike/README.md` at [`1996be2`].)

**Decision**.  The spike lives on the issue branch at two commits, which
this record cites, and the commit of the same pull request after its
revision removes it.  Merged with a merge commit, as pull requests [#1]
and [#28] were, the pull request keeps both commits in `main`'s
history.

+  **What it is**: scratch modules under `spike/`, outside the library
   file's `include: src`, checked by `spike/check.sh` (`agda -i spike -i
   src`, under `make check`'s heap limit): 18 at [`c86d93e`], and at
   [`1996be2`] the same 18 with seven more for the setoid route;
   `Spike.A5.Derived` is the one left out, since it does not finish.
+  **What it is not**: library code.  M2-2 to M2-4 write the library's
   modules afresh, and may take from the spike what serves, with `git
   show 1996be2:spike/Spike/Generated.agda`, say.

**Evidence**.  The record runs: at [`c86d93e`], 17 modules in 1 minute
22 seconds; at [`1996be2`], 24 in 1 minute 50 seconds; each time the
options check of M1-1 (`scripts/check-safety.sh`) passed over every
module of `spike/` (each with `--without-K --exact-split --safe` and no
postulate).

**Status**.  Chosen by William on 2026-11-26.  The pull request that
adds this record removes the spike, in the commit after its revision.

---

## 10.  What a comparison costs at a concrete group

(See also [#58], [#59], [#63], [#64], [#66], [#71], agda-algebras'
[agda-algebras#654], [agda-algebras#653] and [agda-algebras#658], Agda's
[agda#4060], [`finite-groups.md`] § 10, [`probes/README.md`] and
[`CONTRIBUTING.md`].)

**Decision**.  The group Sym(n) is built from opaque operations, and the
two proofs that a permutation carries are irrelevant fields; whatever
computes through the operations does so inside an `opaque` block that
unfolds them.  No other construction is changed: a module computes in a
concrete group and applies lemmas in agda-algebras' sealed view of it,
and the times of the probes are held to bounds by a guard.

The terms are the following:

+  **The conversion check** is how Agda decides that two terms are the
   same: where they differ as written, it evaluates both and compares
   what it reaches.
+  **A copy** is the name that opening a module with arguments gives
   each of its definitions (`open Group-Op 𝒢` gives `_∙_`, `ε`, `_⁻¹`).
   Agda 2.9.0 keeps a copy where it checks a type and replaces it by the
   original where it checks a term, so a statement written with opened
   names, and the term or the lemma of another module that meets it,
   differ as written, and the conversion check evaluates both
   ([agda-algebras#654], its comment of 2026-12-19).  In an arbitrary
   group nothing evaluates; in Sym(n) everything does.
+  **An irrelevant field** of a record (a dot before its name) is checked
   where a value is built and never compared: two values that differ
   only there are one term.  Under `--safe` it has no projection, and
   agda-stdlib's `recompute` gives a proof back from a decision procedure.
+  **An opaque definition** (`opaque`) does not unfold, except inside an
   `opaque` block whose `unfolding` clause names it or a definition of
   its block.  Unfolding is per block and transitive; it does not reach
   the type signatures the block checks, nor a module nested in the
   block; and whatever a block defines is opaque in turn.
+  **A probe** is a definition whose only content is one comparison: a
   product written through one opening of a group's operations, given
   where the same product through another opening is expected, or a
   lemma on cosets applied between two such memberships.  Agda's
   `--profile=definitions` prints the time of each definition that took
   about 10 ms or more, so a probe's time is the comparison's.
+  **A sealed view** of a group is the group on the same setoid, with
   its three operations as opaque names: it is isomorphic to the group
   by the identity map, and a comparison in it stops at the names, as in
   an arbitrary group.  agda-algebras' is `Sealedᵍᵖ`
   (`Classical.Sealed.Group`, since its release 3.1.0).
+  **A move** is an equation between a product of the view and the same
   product of the group, or a membership carried along one.  It is a
   comparison at the group itself; agda-algebras' `sealed-∙-cong-group`
   and `sealed-⁻¹-cong-group` prove it one operation at a time.

The decision's parts are as follows:

+  **The operations**: `symGroup`'s product, identity and inverse are
   `_∙ₛ_`, `εₛ` and `_⁻¹ₛ`, in one opaque block of
   `Groups.Permutations.Symmetric` with the group laws; outside it,
   `∙ₛ≡∘ₚ`, `εₛ≡idₚ` and `⁻¹ₛ≡⁻¹` say what they stand for.  A product in
   the group is then compared by its factors, as in an arbitrary group,
   and agda-algebras' lemmas on cosets find their implicit elements; in
   a subgroup of it taken as a group (§ 6), whose elements carry their
   proofs of membership, the comparison still reads those proofs (52 ms
   for five factors, under 10 ms with the membership irrelevant, [#63]).
+  **The proofs**: `Perm`'s `images-preimages` and `preimages-images`
   are irrelevant fields, and functions of the same names and types give
   them back by `recompute` from the decided equality of vectors.  Each
   is an equation in a type whose equality is decided, so any two of its
   proofs are equal anyway (agda-stdlib's `Decidable⇒UIP`): nothing a
   proof could tell is lost, and the proofs that carry content (the word
   that puts x in ⟨A⟩, a certificate, a subgroup element's membership)
   stay relevant.  Inside a block that unfolds the operations, the
   irrelevant proofs are what keep a comparison cheap.
+  **Computing**: a definition that computes through the operations (an
   order or a size by `refl`, a decision by `from-yes`, a generator
   certificate solved with `_`) sits in an opaque block with `unfolding
   _∙ₛ_`, whose clause also names the block before it in its module, or,
   at the top of a module that opens opaque names of another, that
   module's last block: a convention, which lets a block read every
   earlier one by transitivity.  Only what computes goes inside, since
   inside a block a comparison costs what it did before the operations
   were opaque, less the proofs, and a lemma with implicit elements may
   not find them at concrete permutations.  A library definition keeps
   its data transparent and proves in a block only the laws that read
   the operations (`natural-ε` and `natural-∙` in
   `Groups.Permutations.Actions`; `leftRegular-∙ₛ` and `toImage-∙` in
   `Groups.Permutations.Cayley`), and a proof whose witnesses are data
   (the image's subgroup proof in `Groups.Permutations.Cayley`, whose
   witnesses `fromImage` reads) steps through `∙ₛ≡∘ₚ`, `εₛ≡idₚ` and
   `⁻¹ₛ≡⁻¹` instead.  `CONTRIBUTING.md` gives the rule, with Agda's
   traps.
+  **What does not change**: the vectors and the equality of
   permutations, the enumeration and the order of Sym(n), and every
   example, which still checks by evaluation; the proof of membership
   that an element of a subgroup taken as a group carries stays relevant
   (decision 18, [#63]).
+  **The probes**: in `probes/` on `main`, outside `src/`, so the
   aggregator, `make check` and the Nix package leave them out; `make
   probes` checks that they still check, and CI runs it after `make
   check`, with the options check over `probes/` in both tiers (decision
   17).  The prototypes that were evidence only are cited at [`83977c0`]
   and removed.
+  **The other constructions** (decision 19): none is changed.  [#59]
   ran the probes over every group the library builds, and every group
   whose operations compute has a probe over the 200 ms that [#58] set:
   a subgroup of a group given by its table, A₅, a subgroup of ℤ/n, a
   re-tabulated Sym(m), a subgroup of the units of ℤ/p, a subgroup of
   GL_n(F) and SL_n(F) among them.  A lemma is applied at such a group
   through its sealed view, which agda-algebras' [agda-algebras#658]
   gives a group (`Classical.Sealed.Group`, over a view of any algebra),
   which its release 3.1.0 brought and [#71] pinned, and which [#66]
   adopted (the view, below); the group itself, where the examples
   compute, stays as it is, and each row over 200 ms has its reason in
   the table of [`probes/README.md`].  GL_n(F)'s operations
   stay transparent, which [ADR 0003] left to [#59]: the group itself
   costs 23 ms at five factors, its two proofs being irrelevant fields.
+  **The guard** (decision 20): `make probe-times` checks each probe
   module under the profile and fails when a definition took more than
   the bound written beside it (`-- bound: N ms`, above a definition or
   above a module for every definition in it).  The bounds are absolute:
   100 ms for every definition, and four times the time measured on
   William's laptop for a probe of 25 ms or more.  CI runs the guard in
   the full check after `make probes`, with every bound doubled
   (`PROBE_SCALE=2`); the lean check runs the guard's cases, which need
   no Agda.
+  **The rule** (decision 21): a lemma about groups is stated and proved
   in a module over an arbitrary finite group, never at a concrete one,
   and a pull request that adds a way of building a group, or a concrete
   group, adds its probes (the group and a subgroup of it taken as a
   group), a bound above each probe of 25 ms or more, and its row in the
   table, with the reason or the issue for a probe over 200 ms.
   [`CONTRIBUTING.md`] states it.  What a module over a group takes
   (below) is a finding, and no rule: William asked on 2026-12-22 why
   one would be needed, and it is not, since the cost shows only where a
   module is applied at a concrete group and compared there, is 24 ms
   against 13 ms with Sym(n)'s operations opaque, and vanishes at a
   sealed view; a lemma that needs no enumeration is rightly stated over
   a group.
+  **The view** (decision 22), as follows:
   +  `Groups.Finite.Sealed`'s `sealed` makes the view of a finite group
      a finite group: `Sealedᵍᵖ` of its group, with the group's own
      enumeration, so that the carrier, the equality, the index map, the
      deciders and the order are the group's, and only the three
      operations do not unfold;
   +  `Groups.Subgroups.Sealed` says that the order of a subgroup is the
      same across agda-algebras' `sealed-decSubgroup` and
      `unsealed-decSubgroup`, names the view of a subgroup taken as a
      group, `sealedAsGroup`, and proves its inclusion in the view of
      the group a one-to-one homomorphism;
   +  a module computes in the group, applies a lemma in the view with
      its elements left to Agda, and moves across what the lemma took
      and gave; a membership needs no move, since a subgroup of the
      group is one of the view with the same predicate;
   +  a move is spelled as the lemma that proves it spells it: both
      sides in the operations of `Group-Op` itself, the view named in
      full or by a `let`, and every element given, so that the type of
      a use is the lemma's type as written and nothing is evaluated;
   +  a subgroup is taken as a group first, and the view last;
   +  a pull request that adds a group with a probe over 200 ms, or a
      lemma that does not check, adds its sections at the view
      (`Scratch.Views` or a module of views beside it, and
      `Scratch.Moves`) and its row;
   +  the prototype `Scratch.Sealed` is cited at [`ebe0729`] and
      removed, as decision 17 did for the first four.

   [`CONTRIBUTING.md`] states the rule ("Compute in the group, apply
   lemmas in its sealed view"), and `Groups.Subgroups.Examples.Sealed`
   is its pattern.

**Evidence**.  Measured on an i9-12900H on mains power, by `agda
--profile=definitions` on one probe module at a time, its interface
removed, pinned to one core, with Agda 2.9.0, agda-stdlib 2.4.1 and
agda-algebras 3.0.0.  Other sessions loaded the machine in every sitting
(at `cf8c969` the issue's five factors took 28.4 s, against the issue's
18.6 s), and on battery it takes nearly twice as long, so a figure is set
only beside figures of its own sitting.  The issue bounds every probe
of `Scratch.Baseline` at 200 ms: with both remedies the slowest takes
52 ms, and the third candidate (below) stays over it at 699 ms.  The
evidence is as follows:

+  **The issue's probes** (`Scratch.Baseline`; `Scratch.Implicit` for the
   implicit lemmas in Sym(m)), at three revisions in one sitting of
   2026-12-20: `cf8c969` (as it was), `0352c59` (the proofs irrelevant)
   and `1114fc5` (both):

   | Probe | Sym(m), as it was | proofs irrelevant | both | subgroup of Sym(m), as it was | proofs irrelevant | both |
   | --- | --- | --- | --- | --- | --- | --- |
   | a⁻¹b | 275 ms | under 10 ms | under 10 ms | 1.5 s | 12 ms | under 10 ms |
   | (ab)c | 395 ms | under 10 ms | under 10 ms | 2.6 s | 35 ms | 14 ms |
   | ((ab)c)d | 839 ms | under 10 ms | under 10 ms | 11.5 s | 93 ms | 31 ms |
   | (((ab)c)d)e | 1.6 s | under 10 ms | under 10 ms | 28.4 s | 171 ms | 52 ms |
   | `∼-sym {a} {b}` | 509 ms | under 10 ms | under 10 ms | 3.1 s | 24 ms | 15 ms |
   | `∼-sym`, implicit | does not check | does not check | under 10 ms | 5.0 s | 38 ms | 14 ms |
   | `∼-trans`, implicit | does not check | does not check | under 10 ms | 8.5 s | 60 ms | 21 ms |
   | `∼-congˡ`, implicit | does not check | does not check | under 10 ms | 18.5 s | 115 ms | 35 ms |

   "Under 10 ms" means that the profile did not list the definition;
   "does not check" means that Agda left constraints on the elements
   unsolved.
+  **Longer products** (`Scratch.Long`, `Scratch.LongOpaque`), the same
   sitting: five to eight factors in a subgroup take 207, 347, 470 and
   606 ms with the proofs irrelevant, 49, 79, 110 and 150 ms with both,
   and 51, 76, 108 and 143 ms with opaque operations alone (the prototype
   `Scratch.Opaque`, at `cf8c969`).  In every arm the time grows faster
   than the number of factors (2.8 to 3.1 times from five to eight), but
   a factor adds about 133 ms with the proofs irrelevant alone, which
   passes 200 ms at five, and 31 to 34 ms with the operations opaque.
+  **Inside a block that unfolds the operations** (`Scratch.Inside`), the
   same sitting: five factors take 174 ms with both, and 20.7 s with
   opaque operations alone (a scratch tree: `cf8c969` with `symGroup`'s
   operations opaque, the proofs relevant), and `∼-congˡ` with its
   elements implicit 90 ms against 14.0 s; outside a block the two agree
   (51 and 50 ms).  This is what decided "both".  The arm can be rebuilt
   from the repository as `c32870f` with the two dots before `Perm`'s
   fields removed: in a sitting of the same evening (21:20 local time,
   load average 1.6 to 2.9, two runs), five factors took 16.4 and 17.0 s
   inside a block against 142 and 127 ms with both, `∼-congˡ` 11.0 and
   11.3 s against 85 and 79 ms, and outside a block 42 and 43 ms against
   43 and 39 ms.
+  **Where the doubling comes from**: agda-algebras' findings of
   2026-12-20 on [agda-algebras#654] trace it to Agda's fast reduction
   machine.  The curried operations read both arguments off one tuple,
   so the place of a product's second factor holds a closure over its
   first, and decoding the result copies the evaluated first factor into
   each place; so the term doubles with each factor.  A probe here bears
   it out: `Scratch.Baseline` at `main` (`bf25d4e`, before this change),
   with `--no-fast-reduce` added to its own pragma alone, the library and
   the proofs as they were, gave five factors in a subgroup in 387 and
   403 ms against 21.2 and 22.5 s, `∼-congˡ` with implicit elements in
   309 and 329 ms against 14.7 and 14.8 s, and the whole module in 3.6
   and 3.7 s against 65.6 and 67.8 s (the evening sitting above).  So the
   permutations' proofs made each copy large, and the machine made the
   copies.  `--no-fast-reduce` is no remedy for the library: it is an
   option of the module that sets it, so every module that compares
   would have to set it.
+  **The prototypes and the third candidate**, at `cf8c969`, the same
   sitting: five factors in a subgroup take 51 ms with opaque operations
   (`Scratch.Opaque`), 184 ms with irrelevant proofs (`Scratch.Irrelevant`,
   which `0352c59` matches at 171 ms), and 699 ms with the proofs as they
   were and those of a product stated by opaque lemmas
   (`Scratch.OpaqueProofs`, the issue's untested third candidate, which
   changes no interface).
+  **The copies** (`Scratch.CopiesSym`, from [agda-algebras#654]), the
   same sitting: a⁻¹b in a subgroup, written again in a term, 1.6 s as it
   was, 15 ms with the proofs irrelevant and 11 ms with both; another
   module's lemma applied to a statement written with opened names,
   2.9 s, 26 ms and 17 ms.
+  **The membership proof** (`Scratch.Membership`: two copies of
   `asGroup` over its own parameters, one as written and one whose
   elements carry their membership as an irrelevant field), the same
   sitting, five factors: 26.4 s for the library's `asGroup`, 25.2 s for
   the copy as written and 6.4 s with the membership irrelevant, at
   `cf8c969`; 183, 179 and 30 ms at `0352c59`; 52, 42 and under 10 ms at
   `1114fc5`.  The copy as written times as the original does, so it is
   a control, and with the proofs irrelevant most of what is left is the
   membership; with the operations opaque it is small.
+  **The library's check**, `make check` from an empty build, three
   alternated pairs in each of two sittings: `cf8c969` 28.1, 27.5 and
   27.7 s against `0352c59` 28.9, 27.4 and 27.1 s (2026-12-20, just
   after midnight); `cf8c969` 28.2, 31.0 and 33.9 s against `1114fc5` 30.5, 29.2
   and 29.8 s (the same morning, the load rising from 2.4 to 4.0); 78
   modules each.  The examples modules that compute in blocks check in
   the times they took before: in the evening sitting, each of the nine
   alone, its interface removed, two rounds alternated with `main`
   (`bf25d4e`), took 30.2 and 29.1 s in all there and 30.2 and 29.3 s
   here, and no module moved by more than 0.17 s.  (Earlier, opaque
   operations alone and both gave `Primitivity`'s examples 844 and 836 ms
   in all, `Matching`'s 798 and 803 ms.)  `Scratch.Baseline` as a whole
   checks in 2.3 s (0.77 GB) after the change, against 65.6 and 67.8 s
   at `main`, the same evening.
+  **The census of what opaque operations break** (`0352c59` with the
   operations opaque, in a scratch clone; then the same repairs on
   `cf8c969`, which break and repair the same definitions): in the
   library, two modules, `Groups.Permutations.Cayley` (three proofs that
   read Sym(|G|)'s product) and `Groups.Permutations.Actions` (the
   natural action's two laws); in the examples, nine modules.  The
   census's 56 rows there, one for each definition that stopped checking
   in the order Agda met them, were 20 evaluations by `refl`, 15
   decisions by `from-yes` or `toWitness`, 7 orders or sizes by `refl`, 7
   generator certificates, 6 applications of a lemma to a computed value,
   and one type that evaluated a decision, which no block can unfold and
   which became a definition of its own (`t∈ℍ` in the examples of
   `Groups.Permutations.Actions`).  The census stopped in the examples of
   `Groups.Permutations.Bipartition`, where a definition had not reported
   after fifteen minutes at a 6 GB heap: it lacked the unfolding of its
   module's generator certificate, and two more blocks there finished the
   sweep, 57 blocks in all.  A definition that lacks the clause it needs
   fails slowly: another took about six minutes to report.  The review
   of [#64] cut the blocks to 53: in `Blocks` the memberships of ρ, ρ²
   and τ are opaque and the three elements transparent, which leaves six
   blocks with nothing to unfold, and in `Bipartition` and `Orbits` three
   definitions and one that compute nothing left their blocks.  The
   census's rows were kept in the scratch clone alone; what rebuilds it
   from the repository is its outcome: made transparent one at a time,
   each of the 53 blocks of the examples and the three of the library
   (`leftRegular-∙ₛ`, `toImage-∙`, and the natural action's laws) fails
   at its own definition, none in more than a few seconds (the evening
   sitting).  [#62] merged first, and its isomorphism GL₂(2) ≅ S₃ read
   Sym(3)'s product in its law for products, which the review of [#64]
   found failing; that law is now proved in a block of its own, the
   isomorphism's maps transparent.  [#61] merged next, and its four
   examples modules of factorizations of S₄ took 33 blocks, found the
   same way; made transparent one at a time, 32 failed at their own
   definitions in seconds, and the block of `Basic`'s generator
   certificates gave no answer in three minutes, the slow failure
   above.
+  **The implicit lemmas in Sym(m)**: with the proofs irrelevant alone,
   Agda leaves the constraints of `∼-sym`, `∼-trans` and `∼-congˡ`
   unsolved (2.6 s for the module); with both, each checks in under
   10 ms.
+  **Every other group under the probes** ([#59]): 46 groups against
   eight probes, in one pass of 2026-12-21 on the same laptop (mains
   power, load average 0.8 to 1.0, the library at `f3088d8`); a second
   pass agreed (median ratio 1.00 over 112 probes of 20 ms or more, 0.76
   to 1.40).  The table is in [`probes/README.md`].  Five factors take
   under 10 ms in an arbitrary group, a `FinGroup` record, a group from
   its laws, Sym(m) and a quotient of any of them; 39 to 76 ms in a
   subgroup of one of those; under 10 ms in V₄, S₃, ℤ/2, ℤ/3 and ℤ/6
   given by their tables and in ℤ/n, and 0.3 to 2.2 s in a subgroup of
   each; 1.4 s in A₅, whose subgroup exhausts a 4 GB heap at three
   factors; 67 ms in the units of ℤ/p and 12 s in a subgroup of them
   (under 10 ms and 1.6 s since 2026-12-29: [ADR 0003], § 2);
   23 ms in GL_n(F) and 0.4 s in a subgroup of it.  A re-tabulated
   Sym(m) takes 2.4 s at two factors, and it and SL_n(F) give no answer
   in a minute at four.  `∼-sym` and `∼-trans` with their elements
   implicit do not check at any group given by a table, at ℤ/n, at the
   units or at GL_n(F).
+  **The sealed view, as a prototype** (`Scratch.Sealed`, in `probes/`
   alone, at [`ebe0729`]): every probe under 10 ms, the implicit lemmas
   included, at the view of A₅, of a subgroup of A₅, of S₃ and of ℤ/6,
   and of Sym(3) re-tabulated, in the same pass.
+  **The view at the pin** ([#66]; `Scratch.Views`): the eight probes at
   `Sealedᵍᵖ` of each of the 35 groups of the table with a probe over
   200 ms or a lemma that does not check, in two passes of `make
   probe-report` pinned to one core (2026-12-28, 11:48 to 11:52, the
   same laptop on mains power, load average 1.0 to 1.2, agda-algebras
   3.1.0, the library at `199e01e`).  The profile listed none of the
   280 probes in either pass, so each took under 10 ms, and every
   implicit lemma checks.  In the same passes the groups' own sections
   took about what they took on 2026-12-21 (five factors 2.0 s in a
   subgroup of S₃, 1.6 s in A₅), and the passes agreed (median ratio
   1.00 over 147 probes of 20 ms or more, 0.95 to 1.25).
+  **The moves** (`Scratch.Moves`, the same passes): a⁻¹b, (((ab)c)d)e
   and (ga)⁻¹(gb) taken from the view to the group at each of the 35
   groups by `sealed-∙-cong-group` and `sealed-⁻¹-cong-group`; the
   slowest of the 105 took 19 ms, and 84 were not listed.
+  **The same with the direct products** (`Scratch.ViewsProducts`; two
   passes of the same kind on 2026-12-30, 06:27 to 06:32, load average
   1.4 to 2.2, the library at `b2e11b1`, after [#81] changed the units
   of ℤ/p and [#82] added the products): seven more groups, 42 in all.
   The profile listed none of the 336 probes at a view in either pass;
   the slowest of the 126 moves took 21 ms, and 89 were not listed.
+  **What the profile charges to a probe** (2026-12-29 and 30): a
   garbage collection that runs while a definition is checked is in
   its time.  With all 42 sections in `Scratch.Views`, each of six runs
   listed one probe at the view of SL₂(2) at 95 to 99 ms, against the
   module's bound of 100 ms, a different one from run to run, and one
   at another group with another allocation area (`GHCRTS=-A2m`, `-A8m`,
   `-A64m`: 64, 39 and 16 ms); with 35 sections, and with the products'
   seven in a module of their own, none in six runs of each.  So the
   products' views are a module beside `Scratch.Views`.
+  **How a move is spelled** (the last section of `Scratch.Moves`; each
   alone, one to a module, four or five at a time, 2026-12-28, 11:55 to
   11:57, load average 1.4 to 2.5, a 4 GB heap), at A₄ = ⟨t, v₁⟩ in A₅
   taken as a group: a⁻¹b moved in under 10 ms with both sides in the
   operations of `Group-Op` itself and the view named by a `let`, and
   exhausted the heap after 22 s in each of four other spellings (the
   view's side in the names of an opening, the view named by a
   definition, the group's side in the names of an opening, and one of
   the lemma's elements through the definition); `respects` along the
   move took under 10 ms given its two elements, and exhausted the heap
   after 29 s without them.
+  **The lemmas in the group itself**, the same group and minutes: with
   their elements implicit, `∼-sym`, `∼-trans` and `∼-congˡ` each
   exhausted the heap after 31 s; given their elements, with the
   statement in the operations of `Group-Op` itself, `∼-sym` and
   `∼-trans` took under 10 ms and `∼-congˡ` exhausted the heap after
   21 s; `∼-trans`, given its elements, with the statement in the names
   of an opening, exhausted it after 22 s.  So "given its elements",
   which decision 19 had a lemma be until the view was pinned, serves
   some lemmas in one spelling.
+  **The example** (`Groups.Subgroups.Examples.Sealed`): the three
   lemmas with implicit elements in the view of A₄, and `∼-congˡ`'s
   statement in A₄'s own operations proved through the view with two
   moves; the module checks in 2.0 s, and the profile lists neither the
   lemmas nor the moves.
+  **The order of the two steps** (`Scratch.Views`, the same passes): a
   subgroup of the view taken as a group took 14 to 136 ms over the
   eight probes at A₅, S₃ and ℤ/6, and 2.5 to 10.9 s at a re-tabulated
   Sym(m), where the view of the subgroup taken as a group took under
   10 ms.
+  **A statement that is not a product** (`Scratch.Views`'
   `CyclicOrderS3`): `∣cyclic∣≡ord` restated at S₃ exhausted the heap
   after 55 s at the group and took 362 and 363 ms at its view in the
   two passes, the one definition over 200 ms at a view; the view seals
   the operations and not the enumeration, over which a count unfolds.
   It is bounded at 1,500 ms.  The passes of 2026-12-30 read 247 and
   234 ms, and 363 ms came back with the allocation area at 64 MB, so
   about 125 ms of the first reading was a collection.
+  **The two modules**: every statement of `Groups.Finite.Sealed` and
   `Groups.Subgroups.Sealed` holds by `refl`, or by agda-algebras'
   `sealed-∙-group` and this library's lemmas on maps that preserve the
   product, at an arbitrary finite group; `make check` passes with 126
   modules.
+  **Call-by-name, as a control**: the doubling is Agda's issue
   [agda#4060], evaluation by need whose sharing is lost when the
   machine hands back a term.  With `--call-by-name` in the probe
   module's pragma alone, every probe at a group given by its table, at
   ℤ/n and at their subgroups took 10 ms or less, and SL_n(F)'s 37 to
   298 ms; a re-tabulated Sym(m) still gave no answer in two minutes.
   It is no remedy: it is an option of the module that compares, and
   the options check allows a module one pragma.
+  **What a module over a group takes** (`Scratch.Parameter`): [#59]
   reported a copy of `asGroup`, over a group, a predicate and a proof,
   that took 33.9 s for (ab)c where the library's took 1.8 s.  The cause
   is the parameter: the machine shares it, and writes the evaluated
   group out wherever it occurs, while a `FiniteGroup` defined by a
   record expression does not reduce on its own.  Each copy in a module
   of its own, at `cf8c969`: the issue's copy 34.3 s, the library's
   `asGroup` 2.4 s, the library's given a finite group that reduces to
   a constructor 59.4 s, and the issue's copy given the group behind
   copatterns 1.2 s; at `f3088d8`, 24, 13, 43 and 10 ms.  With
   `--no-fast-reduce` or `--call-by-name` in the probe module every copy
   took 12 ms or less.
+  **The guard on a runner**: two runs of the full check on GitHub's
   runners (an EPYC 7763; runs 50752625773 and 50753709814, 2026-12-21)
   took 1.66 and 1.68 times the laptop's time at the median over the
   112 probes of 20 ms or more (0.90 to 3.31 times), and agreed with
   each other (median ratio 1.00, 0.64 to 1.32).  No probe passed its
   bound; the nearest came to 0.65 of it, so to a third of it with the
   bounds doubled.  One pass over the 16 modules took 111 s there
   against 65 s on the laptop.  `Scratch.Copies`, which imports nothing
   of this library and could serve as a control, ran 2.3 to 2.4 times
   slower there, so bounds scaled by a control would loosen by about
   40%.
+  **The guard's cases**: 58 cases that need no Agda (a stand-in prints
   the profile), and one that reads a real profile with every bound
   scaled to zero.  A battery of 38 mutations of the script, each the
   smallest break of one rule, fails a case every time; five of them
   passed at first, and each got a case that fails it.  Running the
   guard in two shells found one defect of the script itself: two awks
   read a name that begins with a character of several bytes
   differently, until the program that reads the bounds was made to read
   bytes.
+  **The guard on battery power** (the same laptop, 2026-12-21, 23:02
   and 23:15): the probes took 1.93 times their time on mains power at
   the median (1.45 to 2.66 times), and the guard passes with the bounds
   as written, the nearest probe at 0.72 of its bound.
+  **The isomorphism GL₂(2) ≅ S₃**, the one example that pays for [#64]:
   alone and alternated with the revision before it, twice, its table
   check (`k∘h-table`) took 105 and 105 ms before and 186 and 184 ms
   after, and `k∘h` 141 and 141 ms against 276 and 336 ms.  Neither part
   costs alone (Sym(3)'s `rank (unrank i)` under 10 ms, GL₂(2)'s index
   map 12 ms, before and after); the two composed took 103 ms before and
   162 ms after.  The cause was not found.

**Status**.  Decided by William on 2026-12-20.  The session that measured
this first recommended the irrelevant proofs alone; William, leaning
toward opaque operations as the more usual practice in Agda and as
keeping every proof relevant, asked what opaque operations alone would
cost, and chose both once the probes inside a block that unfolds the
operations showed that opaque operations alone pay there what was paid
before.  [#58]'s pull request, [#64], implements it in
`Groups.Permutations.Symmetric`, `Groups.Permutations.Cayley`,
`Groups.Permutations.Actions`, nine examples modules, the examples of
the general linear groups (one block, after [#62] merged) and those of
factorizations (33 blocks, after [#61] merged, as William decided).  On
its review, William had CI run the probes (decision 17).  agda-algebras'
sealed views ([agda-algebras#658]) came the same day; they leave the
transparent group, where the examples compute, as it is, and there the
irrelevant proofs are what keep a comparison cheap.  One item is open:
the membership proof that an element of a subgroup taken as a group
carries, kept relevant (decision 18), with the options it could take and
several interfaces to choose from, [#63], which weighs the view among
them.

For the other constructions and the guard, decided by William on
2026-12-21, on [#59]'s measurements: the sealed views at the pin, over
opaque operations for each construction now, a view of this library's
own, or stated reasons alone (decision 19); and absolute bounds with CI
at twice them, over CI at the bounds as written, bounds relative to a
control, or a guard on his machine alone (decision 20).  On
2026-12-22 he chose the rule's wording, without a sentence that would
have had every module over a group take a `FiniteGroup` (decision 21),
and had [#66] filed for the view.  [#59]'s pull request adds the probes,
the table, the guard and its cases, the step in CI and the rule.

For the view, decided by William on 2026-12-28, on [#66]'s measurements,
after agda-algebras' release 3.1.0 (2026-12-23) and its pin here
([#71]): what the library moves across, the two modules with the
inclusion and its six statements, over the two modules without it and
over `sealed` alone; the example, the round trip at A₄ in A₅, over the
lemmas in the view alone and over a smaller group; the prototype cited
and removed, over kept as a control; the statement of
`Groups.Subgroups.Cyclic` guarded at the view of S₃, over recorded
alone; and the rule's wording, with its five parts and the sections at
the view that a slow group adds, over a short rule and over the rule
without that item (decision 22).  agda-algebras' normal subgroups across
the view ([agda-algebras#659]) are not in its release 3.1.0, so nothing
here moves a normal subgroup.

---

## 11.  Decision log

| # | Decision | Status | Evidence |
| --- | --- | --- | --- |
| 1 | A finite group is agda-algebras' `Group` with agda-algebras' `IrredundantEnumeration` of its carrier, as data; its order is `icard` (§ 1) | Accepted; chosen 2026-11-26; M2-3 ([#7]) | 141 ms per index lookup through deduplication on A₅, 23 ms for sixty through a given enumeration; the deduplicated module stopped at 20 minutes |
| 2 | Groups on `Fin n` are a constructor and a view, by re-tabulation, not the type (§ 1) | Accepted; chosen 2026-11-26; M2-4 ([#8]) | Re-tabulated A₄ 2,203 ms against 1,057 ms |
| 3 | A subgroup is agda-algebras' `DecSubgroup`, and equality of subgroups is `≐`, decided over the enumeration (§ 2) | Accepted; revised 2026-11-26 from tables; M2-3 ([#7]) | The second spike; William's preference for setoids |
| 4 | A subgroup is given by generators: membership is a word, decided by a Schreier vector whose certificate a concrete group checks by evaluation; inclusion, normalizers and conjugates are decided by the generators (§ 2) | Accepted; 2026-11-26; M2-3 ([#7]), M3-4 ([#12]) | A₅'s conjugates 167 to 206 ms against 635 to 649 ms by tables; certificates 12 ms or less against closure checks of 142 to 170 ms |
| 5 | Certificates are held in records (`Generators`, `Adjoined`), never in a type at a call (§ 2) | Accepted; 2026-11-26; M2-3 ([#7]) | The heap exhausted in 49 s, against 3,982 ms in a record |
| 6 | A decider asked many questions is remembered as a table (`memo`); tables are otherwise a search for the smallest groups (§ 2) | Accepted; 2026-11-26; M2-3 ([#7]) | Deciders composed: 2,314 ms; the normalizer's index 388 ms afresh, 115 ms remembered |
| 7 | Equality of subgroups is `≐`; a statement may end in a disjunction about every decidable subgroup between two, from the generator condition; the witnessed form serves predicates (§ 3) | Accepted; revised 2026-11-26; M2-3 ([#7]) | `disjunctive→LEM` for predicates on S₃; `between` and `generates`, decided on S₃ and on A₅ |
| 8 | nₚ in two forms, the textbook's first: the size of the finite setoid Syl_p(G), and the number of conjugates of one P; Sylow's third theorem equates them (§ 4) | Accepted; revised 2026-11-26; M4-5 ([#19]) | A₅'s computed forms in 167 to 206 ms; its textbook forms for p = 5 and 3 in 308 and 204 ms |
| 9 | Both forms of a definition, the textbook's first, with the theorem that they agree (§ 5) | Accepted; William's rule of 2026-11-26 | § 4 |
| 10 | A subgroup is a finite group enumerated by the indices its decider accepts (§ 6) | Accepted; chosen 2026-11-26; M2-3 ([#7]) | A₄'s Sylow counts in 1,057 ms as a group, 36 ms inside A₅ |
| 11 | A quotient is a finite group on G's carrier under N's congruence, with an index map that normalizes no proof (§ 6) | Accepted; for M3-6 ([#14]) | The orders of S₃/A₃ and A₅/1, 2 and 60, by deduplication |
| 12 | Aschbacher is the main reference; Mines, Richman and Ruitenburg the vocabulary; GAP, Gonthier et al. and the MathComp book the design (§ 7) | Decided by William, 2026-11-26; the order of citations amended 2026-12-28 ([#82]) | His comment on [#5]; Aschbacher on 64 lines of MathComp |
| 13 | The modules of M2-2 to M2-4, nested by topic under `Groups`, with a barrel for each directory; M2-4's by subject (§ 8) | Accepted; chosen and revised 2026-11-26; barrels added by William 2026-11-27 ([#34]); M2-4's placed by subject by William 2026-11-28 ([#35]) | The spike's modules |
| 14 | The spike is cited at its two commits and removed by the same pull request (§ 9) | Accepted; chosen 2026-11-26 | `spike/check.sh`: 17 modules in 1 minute 22 seconds, then 24 in 1 minute 50 seconds |
| 15 | Inside `src/`, a module imports each name from the module that declares it, never through a barrel (§ 8) | Decided by William, 2026-11-28 ([#35]); checked by `make barrels` since [#37] | Loading 1.4 s through a module of agda-algebras' group theory, 1.75 s through its barrel; an edit behind a barrel re-checks the barrel's importers; agda-stdlib, agda-algebras and agda-lattices import their barrels from almost none of their own modules |
| 16 | Sym(n)'s operations are opaque (`_∙ₛ_`, `εₛ`, `_⁻¹ₛ`) and a permutation's two proofs are irrelevant fields; whatever computes through the operations unfolds them in an `opaque` block (§ 10) | Decided by William, 2026-12-20 ("both"); [#58] | Five factors in a subgroup of Sym(m): 28.4 s as it was, 171 ms with the proofs irrelevant, 52 ms with both; inside a block that unfolds the operations, 20.7 s with opaque operations alone and 174 ms with both; `make check` unchanged; 57 blocks in nine examples modules, 53 after the review of [#64]; one in the examples of [#62] and 33 in those of [#61] |
| 17 | The probes live in `probes/`, outside `src/`, on `main`, checked by `make probes`, which CI runs after `make check`, with the options check over `probes/` in both tiers; the prototypes are cited at [`83977c0`] and removed (§ 10) | Decided by William, 2026-12-20; [#58]; CI added on the review of [#64] | `Scratch.Baseline` checks in 2.3 s after the change, against 65.6 and 67.8 s at `main`, in one sitting |
| 18 | The proof of membership that an element of a subgroup taken as a group carries stays relevant; [#63] weighs it irrelevant, the subgroup's operations opaque, and several interfaces to choose from (§ 10) | Decided by William, 2026-12-20; [#63] | Five factors, the copy of `asGroup` as written against the copy with the membership irrelevant: 179 and 30 ms with the proofs irrelevant and the operations transparent, 42 ms and under 10 ms with both |
| 19 | No construction but Sym(n) is changed: a lemma is applied at a concrete group through agda-algebras' sealed view of it, and each row over 200 ms has its reason in the table (§ 10) | Decided by William, 2026-12-21; [#59]; the view released in agda-algebras 3.1.0, pinned by [#71], adopted by [#66] (decision 22) | Five factors: 0.3 to 2.2 s in a subgroup of a small group given by its table, 1.4 s in A₅, a 4 GB heap exhausted in a subgroup of A₅; every probe under 10 ms at a prototype of the view |
| 20 | The probes' times are held to absolute bounds written beside them, 100 ms and four times the laptop's time for a probe of 25 ms or more, by `make probe-times`, which CI runs in the full check with the bounds doubled (§ 10) | Decided by William, 2026-12-21; [#59] | Two runs on a runner: 1.66 and 1.68 times the laptop's time at the median, 0.90 to 3.31 times, the nearest probe at 0.65 of its bound; 38 mutations of the script each fail a case |
| 21 | A lemma is stated and proved for an arbitrary finite group, and a new way of building a group, or a concrete group, comes with its probes, their bounds and its row in the table; what a module over a group takes is a finding, not a rule (§ 10) | Decided by William, 2026-12-22; [#59] | Every probe under 10 ms in an arbitrary group, against the table's rows; the copy of `asGroup` over a group 24 ms against the library's 13 ms at `f3088d8`, 34.3 s against 2.4 s at `cf8c969` |
| 22 | A module computes in the group and applies lemmas in its sealed view: `sealed` makes the view of a finite group a finite group with the group's enumeration, and `sealedAsGroup` is the view of a subgroup taken as a group, with its inclusion; a move is spelled as the lemma spells it; a group with a slow probe comes with its sections at the view; the prototype is cited at [`ebe0729`] and removed (§ 10) | Decided by William, 2026-12-28; [#66] | 336 probes at the view of 42 groups, each under 10 ms in two passes; five factors moved in 21 ms at most, and a 4 GB heap for two factors in each of four other spellings; `∼-congˡ` in A₄ ≤ A₅ through the view in under 10 ms, against the heap in the group; a subgroup of the view as a group 14 to 136 ms, and 2.5 to 10.9 s at a re-tabulated Sym(m) |

## References

+  **Issues**: [#5] (M2-1, this record, and William's comment of
   2026-11-26 on the main reference); [#2] (M1-1); [#6], [#7], [#8]
   (M2-2 to M2-4); [#10] (M3-2); [#12] (M3-4); [#14] (M3-6); [#19]
   (M4-5); [#20] (M4-6); [#25] (M6-1); [#58] (M2-6, § 10); [#59] (M1-6,
   § 10); [#63] (M2-7); [#66] (M2-8, the sealed views, § 10); [#71]
   (M1-7, the pin of agda-algebras 3.1.0); agda-algebras'
   [agda-algebras#653], [agda-algebras#654] and [agda-algebras#659];
   Agda's [agda#4060].
+  **Pull requests**: [#1] (the setup, which brought the plan); [#28]
   (M1-1); [#34] (M2-3, which added the barrels of § 8); [#62] (M5-8,
   whose ADR 0003 follows § 10).
+  **Docs**: the companion note [`finite-groups.md`]; the plan,
   [`GITHUB_PROJECT.md`]; agda-algebras' [ADR 008]; [ADR 0003], on the
   groups of matrices; the rules for contributors, [`CONTRIBUTING.md`];
   the probes, [`probes/README.md`], with the prototypes at [`83977c0`]
   and at [`ebe0729`].
+  **The spike**: `spike/` at [`c86d93e`] and at [`1996be2`], each with
   its `README.md`.
+  **Code** (agda-algebras at `66c324f8`): [`Setoid.Algebras.Finite`]
   (`FiniteAlgebra`), [`Setoid.Algebras.Finite.Irredundant`]
   (`IrredundantEnumeration`, `irredundantEnumeration`),
   [`Classical.Structures.Group.Subgroups`] (`IsSubgroup`,
   `DecSubgroup`), [`Classical.Structures.Group.Conjugation`]
   (`Conjugate`, whose laws give the conjugates and normalizers of § 2).
+  **GAP** ([GAP], `master` at `407bf981`, 2026-11-26): [`lib/grp.gd`],
   [`lib/domain.gd`], [`lib/magma.gi`], [`lib/stbc.gd`].
+  **Books and papers**, as follows:
   +  [Aschbacher]: M. Aschbacher, *Finite Group Theory*, 2nd ed.,
      Cambridge Studies in Advanced Mathematics 10, Cambridge University
      Press, 2000;
   +  [MRR]: R. Mines, F. Richman and W. Ruitenburg, *A Course in
      Constructive Algebra*, Universitext, Springer, 1988;
   +  [GMRTT]: G. Gonthier, A. Mahboubi, L. Rideau, E. Tassi and L.
      Théry, "A modular formalisation of finite group theory", TPHOLs
      2007, Lecture Notes in Computer Science 4732, 86-101, doi
      10.1007/978-3-540-74591-4_8;
   +  [MC]: A. Mahboubi and E. Tassi, *Mathematical Components*, Zenodo,
      2022, doi 10.5281/zenodo.7118596;
   +  [GAP]: The GAP Group, *GAP: Groups, Algorithms, and Programming*,
      <https://www.gap-system.org>, read in its source at
      <https://github.com/gap-system/gap>.

[#1]: https://github.com/ualib/agda-groups/pull/1
[#2]: https://github.com/ualib/agda-groups/issues/2
[#5]: https://github.com/ualib/agda-groups/issues/5
[#6]: https://github.com/ualib/agda-groups/issues/6
[#7]: https://github.com/ualib/agda-groups/issues/7
[#8]: https://github.com/ualib/agda-groups/issues/8
[#10]: https://github.com/ualib/agda-groups/issues/10
[#12]: https://github.com/ualib/agda-groups/issues/12
[#14]: https://github.com/ualib/agda-groups/issues/14
[#19]: https://github.com/ualib/agda-groups/issues/19
[#20]: https://github.com/ualib/agda-groups/issues/20
[#25]: https://github.com/ualib/agda-groups/issues/25
[#28]: https://github.com/ualib/agda-groups/pull/28
[#34]: https://github.com/ualib/agda-groups/pull/34
[#35]: https://github.com/ualib/agda-groups/pull/35
[#37]: https://github.com/ualib/agda-groups/issues/37
[#58]: https://github.com/ualib/agda-groups/issues/58
[#59]: https://github.com/ualib/agda-groups/issues/59
[#61]: https://github.com/ualib/agda-groups/pull/61
[#62]: https://github.com/ualib/agda-groups/pull/62
[#63]: https://github.com/ualib/agda-groups/issues/63
[#64]: https://github.com/ualib/agda-groups/pull/64
[#66]: https://github.com/ualib/agda-groups/issues/66
[#81]: https://github.com/ualib/agda-groups/pull/81
[#82]: https://github.com/ualib/agda-groups/pull/82
[`CONTRIBUTING.md`]: ../../CONTRIBUTING.md
[agda-algebras#653]: https://github.com/ualib/agda-algebras/issues/653
[agda-algebras#654]: https://github.com/ualib/agda-algebras/issues/654
[agda-algebras#658]: https://github.com/ualib/agda-algebras/pull/658
[agda#4060]: https://github.com/agda/agda/issues/4060
[ADR 0003]: 0003-matrix-groups.md
[`probes/README.md`]: ../../probes/README.md
[`83977c0`]: https://github.com/ualib/agda-groups/tree/83977c0577a242dc80e48bd8f033c23358dd1389/probes
[`ebe0729`]: https://github.com/ualib/agda-groups/blob/ebe0729129857c45574ed6b327004bc5a3ccde18/probes/Scratch/Sealed.agda
[#71]: https://github.com/ualib/agda-groups/issues/71
[agda-algebras#659]: https://github.com/ualib/agda-algebras/issues/659
[`finite-groups.md`]: ../notes/finite-groups.md
[`GITHUB_PROJECT.md`]: ../GITHUB_PROJECT.md
[`c86d93e`]: https://github.com/ualib/agda-groups/tree/c86d93e2796e7568962b6eaa94b6efce1b31e15f/spike
[`1996be2`]: https://github.com/ualib/agda-groups/tree/1996be2fb8250b67d55debb0b7335699cab2eb58/spike
[ADR 008]: https://github.com/ualib/agda-algebras/blob/66c324f89de176c2d5b4d3513d76034e4ffff2dd/docs/adr/008-two-layer-congruence-discipline.md
[`Setoid.Algebras.Finite`]: https://github.com/ualib/agda-algebras/blob/66c324f89de176c2d5b4d3513d76034e4ffff2dd/src/Setoid/Algebras/Finite.lagda.md
[`Setoid.Algebras.Finite.Irredundant`]: https://github.com/ualib/agda-algebras/blob/66c324f89de176c2d5b4d3513d76034e4ffff2dd/src/Setoid/Algebras/Finite/Irredundant.lagda.md
[`Classical.Structures.Group.Subgroups`]: https://github.com/ualib/agda-algebras/blob/66c324f89de176c2d5b4d3513d76034e4ffff2dd/src/Classical/Structures/Group/Subgroups.lagda.md
[`Classical.Structures.Group.Conjugation`]: https://github.com/ualib/agda-algebras/blob/66c324f89de176c2d5b4d3513d76034e4ffff2dd/src/Classical/Structures/Group/Conjugation.lagda.md
[`lib/grp.gd`]: https://github.com/gap-system/gap/blob/407bf9814f63742fe2a296a06582d568bf2c5d77/lib/grp.gd#L3946-L3956
[`lib/domain.gd`]: https://github.com/gap-system/gap/blob/407bf9814f63742fe2a296a06582d568bf2c5d77/lib/domain.gd#L61-L65
[`lib/magma.gi`]: https://github.com/gap-system/gap/blob/407bf9814f63742fe2a296a06582d568bf2c5d77/lib/magma.gi#L1232-L1238
[`lib/stbc.gd`]: https://github.com/gap-system/gap/blob/407bf9814f63742fe2a296a06582d568bf2c5d77/lib/stbc.gd#L760-L775
[Aschbacher]: #references
[MRR]: #references
[GMRTT]: #references
[MC]: #references
[GAP]: #references
