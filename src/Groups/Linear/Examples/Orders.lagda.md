---
layout: default
file: "src/Groups/Linear/Examples/Orders.lagda.md"
title: "Groups.Linear.Examples.Orders module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Examples: the orders of GL₂(2), GL₂(3) and GL₃(2)

This is the `Groups.Linear.Examples.Orders` module of the agda-groups library.

The small general linear groups, evaluated by Agda, as follows (`GL₂(2) ≅ S₃` is
`Groups.Linear.Examples.Isomorphism`'s):

+  **Their orders**: `|GL₂(2)| = 6`, `|GL₂(3)| = 48` (Isaacs, § 1F, p. 40:
   "`GL(2, 3)`, which has order 48") and `|GL₃(2)| = 168` (Rose, Exercise 385:
   "Let `G = GL₃(ℤ₂)`.  (i) Then `|G| = 168`"), by `refl`.  The order is the
   size of the enumeration by ordered bases, which is `Fin` of the order
   formula's product by construction, so these evaluate the formula, as
   `formula[3,2]` does.
+  **The textbook's counts**, which check the enumeration: the invertible
   matrices among the 81 matrices over `ℤ/3` of size 2 and among the 512 over
   `ℤ/2` of size 3, decided by the determinant, number 48 and 168.
+  **`SL₂(3)` and the center of `GL₂(3)`**: `|SL₂(3)| = 24`, as a subgroup and
   as a finite group of its own, by evaluation; and, as instances of
   `Groups.Linear.SL`'s theorems, written in the names their types use (ADR
   0003, § 6), the index `|GL₂(3) : SL₂(3)| = 2` (`index-SL`) and the two
   elements of the center, the scalar matrices `I` and `2I`
   (`|Z(GL_n(q))| = q − 1`, `∣center∣`).
+  **The points of `F₂³`**: seven, the points of the Fano plane.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Linear.Examples.Orders where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Nat.Primality                 using  ( prime? )
import Data.Nat.Base
import Data.Fin.Base
open import Relation.Binary.PropositionalEquality
                                               using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable         using  ( from-yes )

-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic                       using  ( FinField )
open import Fields.PrimeField                  using  ( primeField )
open import Groups.Finite.Group                using  ( FiniteGroup )
open import Groups.Finite.Setoid               using  ( FiniteSetoid )
open import Groups.Finite.Subset               using  ( module Counting )
open import Groups.Linear.Basic                using  ( module GeneralLinear )
open import Groups.Linear.GL                   using  ( module GLActions )
open import Groups.Linear.SL                   using  ( module SLTheory )
open import Groups.Subgroups.Basic             using  ( module Subgroups )
open import Groups.Subgroups.Cosets            using  ( module Cosets )
open import Groups.Subgroups.Normalizers       using  ( module Normalizers )
open import LinearAlgebra.Bases                using  ( ∏ )
open import LinearAlgebra.Determinant          using  ( module Determinant )
open import LinearAlgebra.Matrices             using  ( module Matrices )

open FiniteSetoid using ( size )
open GeneralLinear using ( GL )
```
-->

#### The fields with two and three elements

```agda
-- ℤ/2 and ℤ/3.
𝔽₂ 𝔽₃ : FinField
𝔽₂ = primeField 2 (from-yes (prime? 2))
𝔽₃ = primeField 3 (from-yes (prime? 3))

private
  module L₂ = GeneralLinear 𝔽₂
  module L₃ = GeneralLinear 𝔽₃
  module S₃′ = SLTheory 𝔽₃
  module A₂ = GLActions 𝔽₂
```

#### The orders

```agda
-- |GL₂(2)| = 6, |GL₂(3)| = 48 and |GL₃(2)| = 168, by the order formula.
∣GL₂[2]∣ : FiniteGroup.order (L₂.GL 2) ≡ 6
∣GL₂[2]∣ = refl

-- |GL₂(3)| = 48 (Isaacs, § 1F, p. 40) ...
∣GL₂[3]∣ : FiniteGroup.order (L₃.GL 2) ≡ 48
∣GL₂[3]∣ = refl

-- ... and |GL₃(2)| = 168 (Rose, Exercise 385(i)).
∣GL₃[2]∣ : FiniteGroup.order (L₂.GL 3) ≡ 168
∣GL₃[2]∣ = refl

-- The order formula's product for GL₃(2): (8 − 1)(8 − 2)(8 − 4) = 168.
formula[3,2] :
  ∏ 3 (λ i → 2 Data.Nat.Base.^ 3
             Data.Nat.Base.∸ 2 Data.Nat.Base.^ Data.Fin.Base.toℕ i) ≡ 168
formula[3,2] = refl

-- The textbook's counts: the invertible matrices, decided by the determinant.
#invertible[2,3] :
  Counting.∣_∣ (Matrices.matrices 𝔽₃ 2) (Determinant.invertible 𝔽₃ 2) ≡ 48
#invertible[2,3] = refl

-- The invertible 3 × 3 matrices over ℤ/2 number 168.
#invertible[3,2] :
  Counting.∣_∣ (Matrices.matrices 𝔽₂ 3) (Determinant.invertible 𝔽₂ 3) ≡ 168
#invertible[3,2] = refl
```

#### SL₂(3), the center of GL₂(3), and the points of F₂³

```agda
-- |SL₂(3)| = 24.
∣SL₂[3]∣ : Subgroups.∣_∣ (L₃.GL 2) (S₃′.SL 2) ≡ 24
∣SL₂[3]∣ = refl

-- SL₂(3) taken as a finite group of its own has 24 elements.
∣SLGroup₂[3]∣ : FiniteGroup.order (S₃′.SLGroup 2) ≡ 24
∣SLGroup₂[3]∣ = refl

-- The center of GL₂(3) has two elements, by the theorem |Z(GL_n(q))| = q − 1.
-- The statement names the group as the theorem's type does, `GL 𝔽₃ 2`:
-- through a copy such as `L₃.GL 2`, Agda would compare the two by counting
-- the center.
∣Z[GL₂[3]]∣ : Subgroups.∣_∣ (GL 𝔽₃ 2) (Normalizers.center (GL 𝔽₃ 2)) ≡ 2
∣Z[GL₂[3]]∣ = SLTheory.∣center∣ 𝔽₃ 2

-- SL₂(3) has index 2 in GL₂(3), by the theorem |GL_n(q) : SL_n(q)| = q − 1.
index[SL₂[3]] : Cosets.index (GL 𝔽₃ 2) (SLTheory.SL 𝔽₃ 2) ≡ 2
index[SL₂[3]] = SLTheory.index-SL 𝔽₃ 2

-- F₂³ has seven points.
#points[3,2] : size (A₂.points 3) ≡ 7
#points[3,2] = refl
```

