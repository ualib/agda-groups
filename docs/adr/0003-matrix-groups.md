<!-- File: docs/adr/0003-matrix-groups.md -->

# ADR 0003: groups of matrices

File: `agda-groups/docs/adr/0003-matrix-groups.md`

+  **Status**: Accepted (William, 2026-12-19).  He chose the option of each
   decision area in the session of [#53]; the record writes his choices
   down.  § 6 was revised on 2026-12-20, after the review of [#62], and
   § 2 on 2026-12-24 and 2026-12-29, for [#65].
+  **Date**: 2026-12-19.
+  **Tracking**: [#53] (M5-8, the general linear groups over a prime
   field); [#54] (M5-9, ADR 0002, groups given by generators, which meets
   this record where a group of matrices is too large to list); [#58]
   (M2-6, the proofs a record carries, measured on Sym(n)).
+  **Ancestry**: ADR 0001 ([`0001-finite-groups.md`]), whose finite groups
   and decidable subgroups these groups are; the note
   [`matrix-groups.md`], which explains the design and holds the
   measurements; agda-algebras' issue [agda-algebras#654] (where the cost
   of comparing two spellings of one term comes from).

## Executive summary

**The idea**.  A group of matrices is a finite group in the sense of ADR
0001, built over a field F of q elements given on `Fin q`.  A matrix is
data, a vector of rows, compared by propositional equality, with the
textbook's matrix as a function beside it and a bridge between the two.
An element of GL_n(F) is a matrix held with its inverse, the two inverse
laws irrelevant, and the group is enumerated by its rows, which are an
ordered basis of Fⁿ: so its order is the number of ordered bases, (qⁿ −
1)(qⁿ − q) ⋯ (qⁿ − qⁿ⁻¹), proved for every n and q by building the
enumeration, not by listing.  The determinant is the textbook's
alternating multilinear form with value 1 at I and the expansion along
the first row, proved equal by the uniqueness of such forms.

**Why it is shaped this way**.  Four measurements decided it, as follows:

+  a product of matrices given as functions is evaluated again at every
   entry: one entry of a product of eight 3 × 3 matrices took 29 s, and
   82 ms as data (§ 1);
+  a finite group decides its equality through its index map, and an
   enumeration of GL₃(2) that filters the 512 matrices took 2.5 s for one
   index; by ordered bases, about 1.4 ms (§ 3);
+  a search for an inverse is out of reach past GL₂(3) (§ 3);
+  with the inverse laws as ordinary fields, the probes of [#58] at GL_n
   exhausted a 4 GB heap; with them irrelevant, the probe module checked
   in 2.9 s (§ 3).

**Where it stands**.  Accepted, and implemented by the pull request of
[#53]: `Fields` (`Basic`, `PrimeField`), `LinearAlgebra` (`Basic`,
`Matrices`, `Span`, `Bases`, `Determinant`) and `Groups.Linear` (`Basic`,
`GL`, `SL`, and two examples modules).

**Where it goes**.  A field of prime power order is one more value of the
field record; the symplectic, unitary and orthogonal groups follow the
same pattern; a group of matrices too large to list is ADR 0002's ([#54]).
William intends `Fields` and `LinearAlgebra` to become libraries of their
own (the repositories ualib/agda-fields, ualib/agda-linear-algebra and
ualib/agda-rings exist for it).

---

## 1.  Matrices: data, with functions beside them

(See also [#53] and [`matrix-groups.md`] §§ 2 and 3.)

**Decision**.  A matrix over F is data, `Vec (Vec F n) n`, compared by
`≡`, and the textbook's matrix (a_ij) is a function `Fin n → Fin n → F`
beside it, with a bridge between the two (William, 2026-12-19: "Data +
bases, along with the abstract representation of Matrices as functions
`Fin n -> Fin n -> F`, with a conversion bridge").

+  **The terms**.  A *vector* is agda-stdlib's `Vec F n`; a *matrix* is a
   vector of its rows.  The *bridge* is `toMatrix` (tabulate a function)
   and `entries` (read the entries), inverse up to the equality of each
   (`bridge`, an `Inverse` of the setoids), which carry the product and
   the identity (`toMatrix-·`, `entries-·`, `toMatrix-I`).
+  **Products**: v A is the combination of the rows of A with the
   coefficients v, and the i-th row of A B is the i-th row of A times B.
+  **Where each form serves**: the groups compute with data; the
   determinant is defined and reasoned about on functions, and reaches
   matrices as data through the bridge (§ 4).
+  **Under `≡`**: a Boolean test of a matrix is a decidable subset with
   no proof of congruence (`respects` is `subst`), and equality is
   agda-stdlib's `≡-dec`.

**Evidence**.  The spike of 2026-12-19 ([`matrix-groups.md`] § 3): one
entry of a product of a word in two elements of GL₃(3) took 513 ms, 4,718
ms and 29,309 ms for words of length 4, 6 and 8 as functions, and 38, 62
and 82 ms as data, which reached 222 ms for a word of length 40.  Agda's
evaluator keeps no table of a function's values, so a product of
functions evaluates every entry of every partial product again; data is
evaluated once and shared.  This is ADR 0001's finding about enumerations
(§ 1 there), met again in the matrices.

**Status**.  Adopted 2026-12-19; `LinearAlgebra.Basic` and
`LinearAlgebra.Matrices` implement it.

## 2.  The field: a field on Fin q

(See also [#65], [#81] and [`matrix-groups.md`] §§ 1 and 4.)

**Decision**.  A field of q elements is a record on `Fin q` under `≡`,
`FinField`, as `FinGroup` is a group on `Fin n`: its operations, the laws
of a commutative ring, 0 ≠ 1, and an inverse map with a⁻¹ a = 1 for a ≠
0.  The linear algebra and the groups are stated over any such field;
ℤ/p, for p prime, is its first instance (`Fields.PrimeField`).

+  **The textbook's form**: every nonzero element is a unit
   (`nonzero⇒unit`; Hungerford, Definition III.1.5).
+  **The two libraries' rings**: agda-algebras' `CommutativeRing` is
   derived by its `eqsToCommutativeRing`, and agda-stdlib's, whose sums the
   linear algebra uses, is built from the same laws.
+  **ℤ/p**: the operations modulo p of `Groups.Tables.Cyclic`, addition,
   negation and multiplication, whose laws are proved there for every n ≥
   1; the inverse is found by a search, which succeeds since x ↦ x a is
   one to one on `Fin p` for a ≠ 0 (Euclid's lemma) and so onto.
+  **The units of ℤ/p**: the field's multiplicative group is isomorphic
   to the group U(ℤ/p) of `Groups.Tables.Units`, on `Fin (p − 1)`, in
   which Fermat's little theorem is proved, by i ↦ i + 1 (`U≅units` in
   `Groups.Tables.PrimeFieldUnits`, which imports both, so that neither
   imports the other).  The product of U(ℤ/p) is the field's, `_*ₘ_`, read
   through that map, so the library has one definition of multiplication
   modulo n.
+  **The two proofs in an element of U(ℤ/p)**, that its residue is
   positive and that it is less than p, are irrelevant arguments of
   `fromResidue`, which builds the element from the residue.  Any two
   proofs of m < n are equal, and agda-stdlib's `fromℕ<` takes its proof
   so.
+  **The proofs of the group laws of U(ℤ/p)**, and the proofs that the two
   maps are homomorphisms (`toUnit-isHom`, `fromUnit-isHom`), are opaque,
   so that a `with` over the group or over `U≅units` checks; the product,
   the inverse and the maps compute.

**Evidence**.  No library offers ℤ/p as a ring or a field: agda-stdlib
2.4.1 has no ℤ/n ring and only `HeytingField`, with an apartness;
agda-algebras has commutative rings and no fields.  Reaching the field's
operations through the record cost nothing measurable: 270, 396 and 280
ms against 257, 292 and 270 ms for 20,000 multiplications and additions
modulo 7.  agda-stdlib's `Algebra.Solver.Ring.Simple` does not serve
such a field: over operations that do not compute, its normal forms keep
coefficients such as 1 · 1 that do not reduce to 1 (`UnequalTerms`).
Its `Algebra.Solver.Ring.NaturalCoefficients.Default`, over the
commutative semiring of the field, does, for identities without
negation: it proved (b + c) a = b a + c a, (a + b)² = a² + (ab + ab) +
b², (ab)(cd) = (ac)(bd) and 1 · a · 1 = a over an arbitrary field (the
review of [#62], and again on 2026-12-20).  The identities of the
modules are proved by hand.

On 2026-12-24 U(ℤ/p) kept a product of its own, the class of the product of
two residues, since a version through `_*ₘ_` had compared five factors in
seconds.  The review of [#81] found that this measured two proofs and not
the product.  `fromResidue` took the proofs that a residue is positive and
less than p as ordinary arguments, so Agda compared them whenever it
compared two products, and through `_*ₘ_` the first is longer.

The first table compares six versions under the probes of `Scratch.Units`
([#58]'s products of variables), in milliseconds: 2026-12-29, one core,
`--profile=definitions`, a 4 GB heap, the lesser of two passes, the fourth
row with each probe alone.  "Its own" product is that of [`f773fc8`], and
the field's is the one above; the two proofs are ordinary arguments
("relevant"), the same behind two opaque names, or irrelevant.

| The product of U(ℤ/p), and the two proofs | five factors | three in a subgroup | four in a subgroup |
| --- | ---: | ---: | ---: |
| its own, relevant (2026-12-24) | 74 | 330 | 2,408 |
| its own, relevant and opaque | 24 | 192 | 1,132 |
| its own, irrelevant | <10 | 85 | 394 |
| the field's, relevant | 2,985 | 1,056 | 23,983 |
| the field's, relevant and opaque | 31 | 233 | 1,337 |
| the field's, irrelevant (adopted) | <10 | 133 | 651 |

William chose the field's product on this comparison.  Comparing is not all
that Agda does with a product: a `with` or a `rewrite` normalizes the terms
it is over, and there the field's product costs more.  The second table has
a `with` over each of six terms, in milliseconds (2026-12-28, each alone in
a module, five at a time, 50 s and a 4 GB heap at most):

| A `with` over | its own, relevant, the laws not opaque (2026-12-24) | its own, irrelevant, the laws opaque | the field's, irrelevant, the laws not opaque | the field's, irrelevant, the laws opaque (adopted) |
| --- | ---: | ---: | ---: | ---: |
| (xy)z, any prime | 128 | 115 | 569 | 567 |
| (xy)z, at 7 | 310 | 362 | 629 | 675 |
| ((wx)y)z, at 7 | 23,849 | 23,743 | >50 s | >50 s |
| (xy)z and its associativity law, any prime | 1,745 | 686 | >50 s | 4,739 |
| the same at 7 | 4,135 | 1,578 | >50 s | 7,285 |
| the group U(ℤ/p), any prime | >50 s | 50 | >50 s | 55 |

So on 2026-12-29 the laws became opaque, and William kept the field's
product: one definition, with a `with` over a product at about 2 to 5 times
the cost it had, and one over four factors at 7 past 50 s.  No module of the
library has such a `with`, and applying a law to a product of four factors
at 7 takes about 10 ms.  Why the field's product costs more there was not
found: the normal forms of (xy)z have about the same size.

The irrelevant arguments have one more effect: Agda no longer reads the
proof `p∤a` off a type that names `[ a ]ᵤ p∤a`, so it is given where it was
left as `_`.

Irrelevant arguments of a function are no obstacle to a version of the
library in Cubical Agda, should one be wanted: in scratch modules under
`--cubical` (Agda 2.9.0, 2026-12-28) a function with two such arguments
checks, respects paths and computes under transport, as the same function
does with relevant ones.  A record with an irrelevant field is different: it
checks there, and its other fields do not compute under transport, where
those of the record with a relevant field do.  An element of GL_n(F) (§ 3)
and a permutation (ADR 0001, § 10) are such records.

A `with` over `U≅units`, built by `groupIso` from the two groups, gave no
answer in a minute or exhausted a 4 GB heap, for a variable prime and at 7,
since the term holds the two groups and the proofs of their laws.  With the
laws of U(ℤ/p) alone opaque it did the same; with the two proofs that the
maps are homomorphisms opaque it takes 0.2 and 0.6 s
(`Scratch.UnitsWith`).

**Status**.  Adopted 2026-12-19; `Fields.Basic` and `Fields.PrimeField`.
The product's home and the isomorphism, 2026-12-24 ([#65]);
`Groups.Tables.Cyclic` and `Groups.Tables.PrimeFieldUnits`.  The product
of U(ℤ/p), the irrelevant proofs and the opaque ones, 2026-12-28 and 29
(the review of [#81]); `Groups.Tables.Units`.  A field of prime power order is
not added here ([#53]).

## 3.  GL_n(F): elements with their inverses, enumerated by ordered bases

(See also [#58], [agda-algebras#654] and [`matrix-groups.md`] §§ 3 and
4.)

**Decision**.  An element of GL_n(F) is a matrix with its inverse and the
two laws, the laws irrelevant fields; two elements are equal when their
matrices are; the group is enumerated by its rows, an ordered basis; and
the textbook's GL_n(F), the invertible matrices, is a decidable subset
of the matrices beside it, decided by the determinant.

+  **The record** `GLElement n`: `matrix`, `inverse`, and `.inverseʳ`,
   `.inverseˡ`.  Where a proof is needed it is given back by agda-stdlib's
   `recompute` from the decided equality of matrices, by a match on the
   constructor, since an irrelevant field's projection may not be used
   where a proof is needed (William, 2026-12-19, after the probes below).
+  **The enumeration**: a k-frame is a list of k independent vectors,
   and the (k + 1)-frames are numbered by pairs of a k-frame and the
   position of a vector among the qⁿ − qᵏ outside its span
   (`LinearAlgebra.Bases`).  The rows of an invertible matrix are an
   n-frame, and the matrix of an n-frame is invertible (its inverse is the
   coordinates of the standard basis in its rows), so GL_n(F) is in
   bijection with the n-frames and takes their enumeration.  Its order is
   then the count, `order-GL`.
+  **The textbook's form**: the invertible matrices among the q^(n²),
   decided by det A ≠ 0, number |GL_n(F)| (`∣invertible∣`), since a
   finite setoid has one size.
+  **Not a group without an enumeration**: none of ADR 0001's theorems
   would apply to it, and the enumeration costs nothing until evaluated.

**Evidence**.  The spike ([`matrix-groups.md`] § 3) measured three ways
to list GL₂(3) and GL₃(2), as follows:

| What | GL₂(3) | GL₃(2) |
| --- | ---: | ---: |
| Count the invertible matrices by the determinant, a direct numbering | 15 ms | 365 ms |
| The same, by a search for an inverse | 2,104 ms | out of reach |
| One index lookup in the filtered enumeration (position 154 of 168) | | 2,513 ms |
| Decode and encode every element of the enumeration by bases | 89 ms | 755 ms |
| Decide that I is central, equality read off the indices | 193 ms | 1,682 ms |

The probes of [#58], at GL_n(F) and at a subgroup of it taken as a group,
with F and n variables (2026-12-19, mains power, pinned to one core), as
follows:

| Probe | GL_n, laws ordinary | GL_n, laws irrelevant | subgroup, ordinary | subgroup, irrelevant |
| --- | ---: | ---: | ---: | ---: |
| a⁻¹b | 100 ms | under 10 ms | 642 ms | under 10 ms |
| (ab)c | 108 ms | under 10 ms | 875 ms | 22 ms |
| ((ab)c)d | 306 ms | under 10 ms | 4,233 ms | 60 ms |
| (((ab)c)d)e | 2,171 ms | 20 ms | heap exhausted, 4 GB, 58 s | 399 ms |
| `∼-sym {a} {b}` | 180 ms | under 10 ms | 1,307 ms | 18 ms |
| `∼-trans`, implicit | | | 2,946 ms | 29 ms |

The whole probe module exhausted 4 GB in 67 s with ordinary laws and
checked in 2.9 s with irrelevant ones.  Evaluated by the library: the
counts of the invertible matrices, decided by the determinant, 48 and
168 in 16 and 335 ms, and an index round trip in GL₃(2) in 24 ms.  The
order of GL_n(F) is the size of the enumeration, `Fin` of the order
formula's product by construction, so |GL₂(3)| = 48 and |GL₃(2)| = 168 by
`refl` (under 10 ms) evaluate the formula, not the enumeration; the
counts of the invertible matrices are the check of the enumeration.

**SL_n(F) as a group of its own** (`SLGroup`, by `AsGroup.asFiniteGroup`)
is another matter: its elements are pairs of an element of GL_n(F) and a
relevant proof that the determinant is 1.  The review of [#62] measured
[#58]'s probe `two` in `SLGroup 2` over ℤ/3: a 4 GB heap exhausted after
263 s, where [#58] measured 993 ms in a subgroup of Sym(m); with the
membership written as `True (det g ≟ 1#)`, 21 ms.  The proof is an
equation in `Fin q`, which carries nothing that a decision does not give
back (agda-stdlib's `Decidable⇒UIP`).

**Status**.  Adopted 2026-12-19; `Groups.Linear.Basic` and
`Groups.Linear.GL`.  The irrelevant laws anticipated [#58]'s decision for
`Perm`, which William took on 2026-12-20: irrelevant proofs, as here, and
Sym(n)'s operations behind opaque names besides ([#64]); whether GL_n(F)'s
operations should be opaque too is for [#59], which measures every
construction.  SL_n(F)'s proof of membership stays relevant (William,
2026-12-20), to be decided with that of every subgroup taken as a group
in [#63].

## 4.  The determinant: expansion along the first row, with Hungerford's uniqueness

(See also [`matrix-groups.md`] § 5.)

**Decision**.  The determinant is given in two forms, the textbook's
first, with the theorem that they agree (ADR 0001, § 5): Hungerford's,
the unique alternating multilinear form with value 1 at I (Definition
VII.3.4), and the expansion along the first row (Proposition VII.3.6);
multiplicativity follows from the uniqueness, as Hungerford proves his
Theorem VII.3.5(iii) (William, 2026-12-19).

+  **Alternating**: the expansion vanishes on two equal rows; rows 0 and
   1 by expanding twice and pairing the terms of the two orders of each
   pair of columns, which holds in characteristic 2; rows below the first
   through the minors; rows 0 and s ≥ 2 by exchanging rows 1 and s.
+  **Uniqueness** (Theorem VII.3.5(i)): an alternating multilinear form D
   has D(A) = det(A) D(I), by induction on n, with no sign of a
   permutation: expand the first row, clear its column from the other
   rows, apply the induction to the minor, and count the exchanges that
   bring eⱼ, e₀, …, ê_j, … to I.
+  **Invertibility** (Proposition VII.3.7): A is invertible exactly when
   det A ≠ 0, and exactly when its rows are independent.

**Evidence**.  The routes weighed on 2026-12-19 ([`matrix-groups.md`] §
5) were this one, Leibniz's sum over Sym(n) with the sign homomorphism,
and deferring the determinant and SL_n(p) to another issue; William
chose this one.  The module, 1,500 lines, checks in 1.1 s (Agda's
`--profile=modules`, 2026-12-20, two rounds of 1,137 and 1,153 ms, one
core, load 2; the control `Groups.Subgroups.Examples.Cosets` 148 and 142
ms), the longest of the modules of [#53]; with all of them, a cold `make
check` grows from 22.2 s to 26.7 s (two runs each, `cf8c969` against
the branch at `391b094`, the same day).

**Status**.  Adopted 2026-12-19; `LinearAlgebra.Determinant`.  Open: the
sign homomorphism of Sym(n), and the alternating groups as its kernel,
which Leibniz's route would have given.

## 5.  Modules, names and citations

(See also [#53].)

**Decision**.  The field and the linear algebra are namespaces of this
library beside `Groups`, `Fields` and `LinearAlgebra`, to become
libraries of their own (William intends it; the repositories exist), and
the groups are `Groups.Linear`; Rotman leads the citations of the groups, and
Hungerford those of the field and the determinant (William, 2026-12-19).

+  **The modules**: `Fields.Basic`, `Fields.PrimeField`;
   `LinearAlgebra.Basic`, `.Matrices`, `.Span`, `.Bases`, `.Determinant`;
   `Groups.Linear.Basic`, `.GL`, `.SL`, and the examples
   `Groups.Linear.Examples.Orders` and `.Isomorphism`; each directory with
   its barrel.
+  **The citations**: Rotman's numbers for the groups (Theorem 8.5, Lemma
   8.6, Theorem 8.9(i), Theorem 9.28, Corollary VI.6(i)), with Wilson
   (§ 3.3), Rose (2.16, 2.17), Isaacs (§ 7A) and Aschbacher (§ 13) beside
   them; Hungerford's for the field and the determinant (Definition
   III.1.5, Definitions VII.3.1 and VII.3.4, Theorem VII.3.5,
   Propositions VII.3.6 and VII.3.7).  None of the books cited gives the
   orders of the stabilizers for every n; they are the orbit-stabilizer
   theorem's.

**Evidence**.  Aschbacher states no order formula for GL_n(q) (only a
table of the simple groups' orders, Table 16.1); Rotman numbers every
result here for every n.  William wrote on 2026-12-19 that he would
rather have the fields, the linear algebra and the rings in libraries of
their own, and that this can wait; he made the repositories the same day.

**Status**.  Adopted 2026-12-19.  Open: the move of `Fields` and
`LinearAlgebra` to their own libraries.

## 6.  Spelling a statement at a concrete group

(See also [agda-algebras#654], [#59] and [#62].)

**Decision**.  A counting theorem's type names only what a statement of
it at a concrete group can write, and the theorem is stated over n with
an instance of `NonZero n` where the books ask n ≥ 1, as follows:

+  **The original names**: GL_n(F) is `GL 𝔽 n`, through the module
   `GeneralLinear` opened without its parameter.  An open without
   arguments brings the original name into scope, where `open
   GeneralLinear 𝔽` makes a *copy*, a new definition that Agda unfolds to
   the original; the nonzero vectors, their action, the points and q are
   likewise `GLTheory`'s, `GLActions`' and `FinField`'s names applied to
   𝔽, and no module re-exports a copy.
+  **`NonZero n`, not `suc n`**: as agda-stdlib states such lemmas, so
   that `GL 𝔽 2`, with the numeral, is the spelling.
+  **For the user**: write the theorem's names, not copies such as
   `module L = GeneralLinear 𝔽` gives, and the theorem's expressions, not
   their values (`FinField.q 𝔽 ^ 3 ∸ 1`, not 7).

**Evidence**.  At `b06b7d1` the types named copies: those of the private
opens of `GLActions`, and `SLTheory`'s, which re-exported `GeneralLinear
𝔽`.  The review of [#62] measured `order≡∣orbit∣*∣stabilizer∣` at
GL₃(2), restated through the names a module can write, at 3,970 ms, and
`index-SL` at GL₂(3) at 1,219 ms; this record's first measurements gave
4.6 to 7.9 s for |Z(GL₂(3))| = 2 in every spelling but the theorem's own
copy, `SLTheory.GL 𝔽₃ (suc 1)`.  After the change, on 2026-12-20 (one
core, load 1.5, `--profile=definitions`), every counting theorem of
`Groups.Linear.GL` and `Groups.Linear.SL` restated at GL₃(2) or GL₂(3)
in the original names took under 10 ms (the count of the points, 23 ms);
through copies made by `module L₂ = GeneralLinear 𝔽₂` and its kind, the
orbit count at GL₃(2) took 3,146 ms, the center at GL₂(3) 1,889 ms and
the index 987 ms; with the value 7 for q³ − 1, the orbit count took
3,179 ms.  In each slow case Agda compared the two sides by counting.
Agda keeps a copy wherever it checks a type and compares a copy with its
original by reduction ([agda-algebras#654]).

**Status**.  Adopted on 2026-12-20, after the review of [#62], in
`Groups.Linear.GL` (`order-GL`, `∣invertible∣`, `onVectors-transitive`,
`e₀`, `order≡∣orbit∣*∣stabilizer∣`, `onPoints-transitive`,
`order≡#points*∣stabilizer∣`) and `Groups.Linear.SL` (`detᴴ`,
`det-onto`, `index-SL`, `order-SL`, `SLGroup`, `∣scalars∣`, `∣center∣`),
with `transitive⇒order` at the top level of `Groups.Permutations.Orbits`;
`Groups.Linear.Examples.Orders` states |Z(GL₂(3))| = 2 and |GL₂(3) :
SL₂(3)| = 2 so.  The modules this library had before, whose types name
their opens' copies (`Cosets`, `OrbitsBy`), are [#59]'s to measure.

---

## 7.  Decision log

| # | Decision | Status | Evidence |
| --- | --- | --- | --- |
| 1 | Matrices are data, `Vec (Vec F n) n` under `≡`, with the function form beside them and a bridge (§ 1) | Adopted 2026-12-19 (William) | 29 s against 82 ms for one entry of a product of eight matrices |
| 2 | A field of q elements is a record on `Fin q` under `≡`; ℤ/p its first instance (§ 2) | Adopted 2026-12-19 (William) | No library has ℤ/p; the record costs nothing measurable |
| 3 | An element of GL_n(F) is a matrix with its inverse, the laws irrelevant; GL_n(F) is enumerated by ordered bases, the textbook's subset beside it (§ 3) | Adopted 2026-12-19 (William) | One index in 2.5 s filtered, 1.4 ms by bases; [#58]'s probes: 4 GB exhausted against 2.9 s |
| 4 | The determinant: the expansion along the first row, Hungerford's characterization, multiplicativity by uniqueness (§ 4) | Adopted 2026-12-19 (William) | The module checks in 1.1 s |
| 5 | `Fields`, `LinearAlgebra` and `Groups.Linear`; Rotman leads, Hungerford for the field and the determinant (§ 5) | Adopted 2026-12-19 (William) | Rotman numbers every result for every n |
| 6 | A counting theorem's type names the originals, over n with `NonZero n`; a statement at a concrete group writes those names and the theorem's expressions (§ 6) | Adopted 2026-12-20 (the review of [#62]) | Under 10 ms, against 1.0 to 3.2 s through copies or values |
| 7 | One multiplication modulo n, in `Groups.Tables.Cyclic`; it is the product of U(ℤ/p) too, whose elements are built with irrelevant proofs and whose laws have opaque proofs; U(ℤ/p) is isomorphic to the units of the field ℤ/p, in a module that imports both, with the proofs that the maps are homomorphisms opaque (§ 2) | Adopted 2026-12-29 (William, [#65], after the review of [#81]); on 2026-12-24 U(ℤ/p) had kept its own product | Five factors in U(ℤ/p) compare in under 10 ms, against 74 ms before and 3.0 s through the field's product with relevant proofs; a `with` over (xy)z takes 0.6 s, against 0.1 s before; a `with` over the group or the isomorphism checks, and did not before |

## References

+  **Issues and pull requests**: [#53] (M5-8); [#54] (M5-9, ADR 0002);
   [#58] (M2-6); [#59] (M1-6); [#62] (the pull request of [#53]); [#63]
   (M2-7); [#64] (the pull request of [#58]); [#65] (M5-13); [#81] (the
   pull request of [#65]); [agda-algebras#654].
+  **Docs**: the note [`matrix-groups.md`]; ADR 0001
   [`0001-finite-groups.md`].
+  **Code**: `Fields.Basic`, `Fields.PrimeField`, `LinearAlgebra.Basic`,
   `LinearAlgebra.Matrices`, `LinearAlgebra.Span`, `LinearAlgebra.Bases`,
   `LinearAlgebra.Determinant`, `Groups.Linear.Basic`, `Groups.Linear.GL`,
   `Groups.Linear.SL`, `Groups.Linear.Examples.Orders`,
   `Groups.Linear.Examples.Isomorphism`, `LinearAlgebra.Examples`;
   `Groups.Tables.Cyclic`, `Groups.Tables.Units`,
   `Groups.Tables.PrimeFieldUnits`;
   `transitive⇒order` in `Groups.Permutations.Orbits`.
+  **Books**: J. J. Rotman, *An Introduction to the Theory of Groups*, 4th
   ed., Graduate Texts in Mathematics 148, Springer, 1995; T. W.
   Hungerford, *Algebra*, Graduate Texts in Mathematics 73, Springer,
   1974; R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in
   Mathematics 251, Springer, 2009; J. S. Rose, *A Course on Group
   Theory*, Cambridge University Press, 1978; I. M. Isaacs, *Finite Group
   Theory*, Graduate Studies in Mathematics 92, American Mathematical
   Society, 2008; M. Aschbacher, *Finite Group Theory*, 2nd ed., Cambridge
   University Press, 2000.

[#53]: https://github.com/ualib/agda-groups/issues/53
[#54]: https://github.com/ualib/agda-groups/issues/54
[#58]: https://github.com/ualib/agda-groups/issues/58
[#59]: https://github.com/ualib/agda-groups/issues/59
[#62]: https://github.com/ualib/agda-groups/pull/62
[#63]: https://github.com/ualib/agda-groups/issues/63
[#64]: https://github.com/ualib/agda-groups/pull/64
[#65]: https://github.com/ualib/agda-groups/issues/65
[#81]: https://github.com/ualib/agda-groups/pull/81
[`f773fc8`]: https://github.com/ualib/agda-groups/blob/f773fc8/src/Groups/Tables/Units.lagda.md
[agda-algebras#654]: https://github.com/ualib/agda-algebras/issues/654
[`matrix-groups.md`]: ../notes/matrix-groups.md
[`probes/README.md`]: ../../probes/README.md
[`0001-finite-groups.md`]: 0001-finite-groups.md
