<!-- File: docs/notes/matrix-groups.md -->

# Groups of matrices: a design note

File: `agda-groups/docs/notes/matrix-groups.md`

This note is the design behind issue 53 (M5-8), the general linear groups
GL_n(p) over a prime field: what a matrix is, where the field comes from,
how GL_n(p) is a finite group in the sense of ADR 0001, and how its order
is proved for every n and p.  It records the candidates, the measurements
that chose among them, and the cost of each in proofs.  The decisions are
William's, of 2026-12-19, and their record is
[ADR 0003](../adr/0003-matrix-groups.md).

## 1.  What is needed

A finite group of ADR 0001 is agda-algebras' `Group` together with an
irredundant enumeration of its carrier, as data.  For GL_n(p) that asks
for the following:

+  **a field**: ℤ/p for p prime, with its equality decided;
+  **vectors and matrices** over it, with the product of matrices;
+  **invertibility**: which matrices lie in GL_n(p), and the inverse of
   one that does;
+  **an enumeration** of GL_n(p), whose size is the group's order, and
   whose index map is what the finite group's decided equality reads
   (`FiniteSetoid._≟_` compares `idx x` with `idx y`), so that every
   equality test inside the group costs two index lookups;
+  **the order formula** |GL_n(p)| = (pⁿ − 1)(pⁿ − p) ⋯ (pⁿ − pⁿ⁻¹) for
   every n and p, which cannot be a computation;
+  **the determinant**, a homomorphism onto the units, whose kernel is
   SL_n(p).

Neither agda-stdlib 2.4.1 nor agda-algebras has ℤ/n as a ring, a field
(agda-stdlib has only `HeytingField`, with an apartness), matrices or a
determinant.  agda-algebras has commutative rings as equational algebras
(`Classical.Structures.CommutativeRing`, with `eqsToCommutativeRing` from
laws stated with `≡`, and a bridge to agda-stdlib's bundle).  The library
has `Groups.Tables.Cyclic`, with addition and negation modulo n and their
laws (multiplication modulo n and its laws joined them later, for issue
65), and `_^ᶠ_` (`Groups.Finite.Sum`), the functions from `Fin k` to a
finite setoid as a finite setoid.

## 2.  The candidates

The candidates, one choice on each axis, are as follows:

+  **Matrices** as data, `Vec (Vec F n) n`, compared by `≡`; or as
   functions, `Fin n → Fin n → F`, compared pointwise (the form of the
   library's `_^ᶠ_`).
+  **The field** ℤ/p on `Fin p`, built here from `Groups.Tables.Cyclic`,
   either called directly or reached through a record of a field's
   operations and laws (so that a later field of prime power order is one
   more instance).  No library provides it.
+  **Invertibility** decided by the determinant (expansion along the first
   row), by the rows' independence (no nonzero c with cA = 0, a search of
   pⁿ vectors), or by a search for an inverse (p^(n²) matrices).
+  **The enumeration** of GL_n(p) as a filter of all p^(n²) matrices (the
   library's `Counting.finite` of a decidable subset), whose size is a
   count and the formula a theorem; or by **ordered bases**, a mixed
   radix whose i-th digit picks one of the pⁿ − pⁱ vectors outside the
   span of i rows already chosen (the frames put the new vector at the
   head, outside the span of the rows after it), so that the size is the
   product by
   definition and the index of a matrix is read off its rows; or no
   enumeration at all, only a decidable membership in the matrices and a
   count.

## 3.  The measurements

Scratch modules on the issue branch (not committed), Agda 2.9.0 under
`--profile=definitions`, 2026-12-19, CPU governor `powersave`, load 1.0 to
1.7; the control `Groups.Subgroups.Examples.Cosets` checked in 1.67 to 1.80
s.  Each time is one definition's.

| What | GL₂(3) | GL₃(2) |
| --- | ---: | ---: |
| Count the invertible matrices through the library's enumeration of functions, by the determinant | 49 ms | 1,282 ms |
| The same, by independent rows | 127 ms | 1,778 ms |
| The same, by a search for an inverse | 2,104 ms | out of reach (512² products) |
| The same as vectors of vectors, through `Counting.∣_∣` | 48 ms | 1,310 ms |
| Touching one entry of each of the 512 matrices of that enumeration | | 513 ms |
| Counting by the determinant over a direct base-p numbering of matrices | 15 ms | 365 ms |
| One index lookup in the filtered enumeration (position 154 of 168) | | 2,513 ms |
| Decoding every element of the enumeration by ordered bases, each checked invertible | 52 ms | 529 ms |
| Decoding and encoding every element (the round trip) | 89 ms | 755 ms |
| Deciding that I is central over the whole group, equality by `≡-dec` | 113 ms | 1,134 ms |
| The same, equality read off the indices, as a finite group's | 193 ms | 1,682 ms |
| The inverse of every element by its coordinates in the basis of its rows, checked | 68 ms | 604 ms |

One entry of a product of a word in two elements of GL₃(3), as functions
and as vectors of vectors, is as follows:

| Length of the word | 4 | 6 | 8 | 20 | 40 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Functions | 513 ms | 4,718 ms | 29,309 ms | | |
| Vectors of vectors | 38 ms | 62 ms | 82 ms | 101 ms | 222 ms |

The field's operations reached through a record cost what they cost
called directly: 270, 396 and 280 ms against 257, 292 and 270 ms for
20,000 multiplications and additions modulo 7.

What the numbers say is as follows:

+  **Matrices are data**.  Agda's evaluator keeps no table of a function's
   values, so a product of functions evaluates every entry of every
   partial product again, and a word of length m costs about nᵐ; a
   vector of vectors is evaluated once and shared.  This is ADR 0001's
   finding about the enumeration (data, not a derived function), met
   again in the matrices themselves.  Under `≡`, a vector of vectors also
   makes every Boolean test a decidable subset with no proof of
   congruence (`respects` is `subst`), and its equality is agda-stdlib's
   `≡-dec`.
+  **The enumeration is by ordered bases**.  A filter of all matrices
   decides its index map by counting the invertible matrices below an
   element, so one lookup took 2.5 s on GL₃(2), and an equality test two;
   by ordered bases the index of a matrix is computed from its rows, about
   1.4 ms a matrix, and a decision over the whole of GL₃(2) takes about a
   second.  It is also the textbook's count made into the enumeration.
+  **Invertibility needs no search**.  A search for an inverse is out of
   reach beyond GL₂(3).  The enumeration by bases never decides
   invertibility, since every matrix it reaches is invertible by
   construction; the decision is needed only for the textbook's form of
   GL_n(p), a decidable subset of the matrices, where the determinant
   decides it in 15 and 365 ms over a direct numbering.
+  **The library's enumeration of functions is slow to decode**: half of
   the time of every count above was spent decoding matrices from it, so
   the matrices get a direct base-p numbering of their own.
+  **The field through a record is free**, so the linear algebra can be
   written over any field of q elements on `Fin q`, with ℤ/p its first
   instance and nothing of prime power order added.

## 4.  The design

The design below was recommended on these measurements and chosen by
William on 2026-12-19, with one addition of his: matrices as functions
beside the data, with a bridge between the two.

+  **The field**: `FinField`, a field on `Fin q` under propositional
   equality, as `FinGroup` is a group on `Fin n`: its operations, its
   laws with `≡`, and an inverse for each nonzero element; agda-algebras'
   commutative ring is derived from it by `eqsToCommutativeRing`, and
   agda-stdlib's is built from the same laws, for agda-stdlib's sums.
   ℤ/p, for p prime, is its first instance, with the operations modulo p
   of `Groups.Tables.Cyclic`, and the inverse of a ≠ 0 from Euclid's
   lemma (agda-stdlib's `Data.Nat.Primality`): x ↦ a x is injective on
   `Fin p`, so onto, by the library's `injective⇒onto-Fin`.
+  **Vectors and matrices** as data, `Vec F n` and `Vec (Vec F n) n`,
   under `≡`, with a direct base-q numbering each.
+  **GL_n(F)** as the matrices with a two-sided inverse, the inverse held
   beside the matrix as `Perm` holds a permutation's, and the two laws
   irrelevant fields (§ 8), compared by the matrix alone; enumerated by
   ordered bases, so that its order is the number of ordered bases, and
   the index of an element is read off its rows.
+  **The textbook's form beside it**: GL_n(F) as the decidable subset of
   the matrices that are invertible, decided by the determinant; its size
   is the order, by `size-unique` through the bijection of the two, so
   the order formula holds for the textbook's count too.  ADR 0001's rule,
   both forms with the textbook's first, is met as for the index and nₚ.
+  **The count of ordered bases**, which builds the enumeration and is the
   proof of the formula: the span of k independent vectors is in
   bijection with F^k, so it has qᵏ elements and its complement qⁿ − qᵏ;
   the ordered k-tuples of independent vectors are enumerated by pairs of
   an independent (k − 1)-tuple and a vector outside its span, so there
   are ∏ (qⁿ − qⁱ) of them; and n independent vectors span Fⁿ (their span
   has qⁿ elements), so the matrix whose rows they are has an inverse.
   The regular action of GL_n(F) on ordered bases is then stated as the
   books state it.
+  **Not an enumeration-free group**: without an enumeration none of the
   library's theorems (Lagrange's theorem, the orbit-stabilizer theorem,
   the center as a decidable subgroup) would apply, and the enumeration by
   bases costs nothing until it is evaluated.  A group given only by
   generators, too large to list, is ADR 0002's (issue 54).

## 5.  The determinant

The determinant is the largest proof of the issue, larger than the order
formula.  The routes weighed were the following, and William chose the
first on 2026-12-19:

+  **Expansion by minors, with Hungerford's uniqueness**.  The computed form
   is the expansion along the first row (Hungerford, Proposition VII.3.6,
   which expands along every row and column; evaluated above).  The
   textbook's form is Hungerford's definition, the unique alternating
   multilinear form with value 1 at I (Theorem VII.3.3 and Definition
   VII.3.4), and det(AB) = det(A) det(B) is his Theorem VII.3.5(iii), proved
   as he proves it: C ↦ det(CB) is alternating and multilinear, so it is
   det(C) det(B) by uniqueness.  Three proofs, for every n, by induction: the
   expansion is multilinear in each row; it vanishes on two equal rows (rows
   below the first by the minors, rows 0 and 1 by expanding twice and
   pairing the terms of each two columns, which works in characteristic 2);
   and an alternating multilinear form D satisfies D(A) = det(A) D(I), by
   expanding the first row, clearing its column from the others, and
   applying the induction to the minor.  No sign of a permutation is
   needed.  An estimate of 1,000 to 1,500 lines.
+  **Leibniz's sum over Sym(n)**, with the sign homomorphism, which the
   library lacks and which would also give the alternating groups as its
   kernel: the sum runs over the library's enumeration of Sym(n), and
   multiplicativity needs the sum over all maps Fin n → Fin n, the
   vanishing of the maps that are not injective, and the sign's
   multiplicativity.  An estimate of 1,500 to 2,500 lines.
+  **Deferred**: GL_n(p), its order, center and actions here, with
   invertibility by the rows' independence, and the determinant, SL_n(p)
   and its index in an issue of their own.

Invertibility from the determinant: det(A) det(A⁻¹) = det(I) = 1 gives
det(A) ≠ 0 for A invertible, and conversely a matrix whose rows are
dependent has determinant 0 (one row is a combination of the others), so
det(A) ≠ 0 makes the rows independent, and the count above gives the
inverse.  Hungerford's Proposition 3.7 states the equivalence.

## 6.  The rest of the issue, on this design

+  **SL_n(p)**: the kernel of the determinant, a normal subgroup; the
   determinant is onto the units (diag(a, 1, …, 1)), so the index is the
   number of units, p − 1, by the cosets of the kernel as the fibers of
   the determinant.
+  **The center**: the scalar matrices, since a matrix that commutes with
   every elementary matrix I + E_ij is scalar.
+  **The actions**: on the nonzero vectors, v · g = v g, transitive since
   every nonzero vector is the first row of an invertible matrix (extend
   it to an ordered basis), with the stabilizer's order from the
   orbit-stabilizer theorem; on the points, the nonzero vectors up to
   nonzero scalars, transitive by the same, (pⁿ − 1)/(p − 1) points.
+  **The small cases**: |GL₂(2)| = 6, |GL₂(3)| = 48 and |GL₃(2)| = 168 by
   definition, and by the textbook's count in 15 and 365 ms; GL₂(2) ≅ S₃
   through its action on the three nonzero vectors.

## 7.  Where the decision is recorded

A new representation is recorded as an ADR before the code that rests on
it (`CONTRIBUTING.md`).  The choices were a new ADR (numbered 0003, since
issue 54 names its record ADR 0002), a section of ADR 0001, or part of
ADR 0002; William chose a new ADR on 2026-12-19, since the design is one
that every later classical group follows and it is not about groups given
by generators.

## 8.  What the implementation met

Three costs of the type checker shaped the modules, each recorded with
its measurement in ADR 0003, as follows:

+  **The proofs an element carries**.  With the inverse laws as ordinary
   fields, the probes of issue 58 at GL_n exhausted a 4 GB heap; as
   irrelevant fields, recomputed from the decided equality of matrices,
   they check in 2.9 s (ADR 0003, § 3).
+  **A statement at a concrete group**.  Spelled with another copy of a
   name than the theorem's type uses, or with a value for one of its
   expressions, a statement makes Agda evaluate both sides to compare
   them: |Z(GL₂(3))| = 2 took 4.6 to 7.9 s so.  The first types named
   copies that no other module could write, those of the modules'
   private opens and of `SLTheory`'s public re-export of `GeneralLinear
   𝔽`; the review of pull request 62 found that, and the counting
   theorems now name the originals, over n with `NonZero n`, so that a
   statement in those names takes under 10 ms, and one through a copy
   made by `module L = GeneralLinear 𝔽` takes 1 to 3 s (ADR 0003, § 6).
+  **Reduction at an unknown index**.  A type that mentions the
   enumeration of a concrete group at an index not yet known reduces the
   enumeration as far as it can: one congruence in the isomorphism GL₂(2)
   ≅ S₃ took 7.6 s so, and 14 ms with the elements read from a tabulated
   vector, at which the reduction stops at once.  The laws of that
   isomorphism are decided over the group's own enumeration, 313 ms for
   the 36 pairs.

agda-stdlib's `Algebra.Solver.Ring.Simple` did not serve: over a field
whose operations do not compute, its normal forms keep coefficients such
as 1 · 1, so the field's identities are proved by hand.  Its
`Algebra.Solver.Ring.NaturalCoefficients.Default`, over the field's
commutative semiring, proves the identities without negation (found in
the review of pull request 62).
