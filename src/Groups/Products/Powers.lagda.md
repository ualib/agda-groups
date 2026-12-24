---
layout: default
file: "src/Groups/Products/Powers.lagda.md"
title: "Groups.Products.Powers module"
date: "2026-12-23"
author: "the agda-groups development team"
---

### Products of families and powers of finite groups

This is the `Groups.Products.Powers` module of the agda-groups library.

The **direct product** of a family G₀, ..., Gₖ₋₁ of groups is the set of
the families x, with x i in Gᵢ, under the product (x y) i = x i y i
(Aschbacher, § 1; Gorenstein, § 1.2; Isaacs, p. 342; Kurzweil and
Stellmacher, § 1.6; Rotman, Exercise 2.74, and p. 308 for a family
indexed by any set).  The **power** Gᵏ is the product of k copies of G,
the families x : `Fin k` → G, and Gᴵ the families on a set I; an
elementary abelian p-group of order pⁿ is the power (ℤ/p)ⁿ (Aschbacher,
§ 1, after (1.12); Rotman, p. 42).  The Agda Universal Algebra Library
builds each as a group (`⨅ᵍ`, `GroupPower` and `_^ᵍ_`, in
`Classical.Structures.Group.Power`), the families under the pointwise
equality.  This module makes each a finite group of this library, with
an enumeration of the families from `Groups.Finite.Sum`, as follows:

+  **The product of a family**, `⨅ᴳ`, enumerated by `⨅ᶠ`, of order
   |G₀| ⋯ |Gₖ₋₁| by the recursion that builds it.  The Agda Universal
   Algebra Library's `⨅ᵍ` takes its factors at one pair of levels, and
   so does `⨅ᴳ`.
+  **The power** Gᵏ, `_^ᴳ_`, enumerated by `_^ᶠ_`, the product G × Gᵏ⁻¹
   carried to the families on `Fin k`, of order |G|ᵏ by `size-^ᶠ`.  As a
   group it is the product of the constant family, and so is the finite
   group `⨅ᴳ (λ _ → 𝔾)`; the two enumerations list the same families in
   the same order, by one recursion, dependent in `⨅ᶠ`.
+  **The power over a finite set** I, `_^ᴳ[_]`: for a type I with a
   finite structure under propositional equality, of size n, the
   families on I correspond to those on `Fin n` through I's enumeration,
   so Gᴵ is Gⁿ carried along that bijection, of order |G|ⁿ.  The equality
   of I must be `≡`, for the reason `Groups.Finite.Sum` gives: over a
   setoid with a coarser equality, the families include those that do not
   respect it, and their number is not |G|ⁿ.

The index map of each is computed from those of the factors (ADR 0001,
§ 1), so a power of a small group can be computed in.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Products.Powers where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base                using  ( Fin )
open import Data.Nat.Base                using  ( ℕ ; _^_ )
open import Data.Nat.Properties          using  ( *-1-commutativeMonoid )
open import Level                        using  ( Level ; _⊔_ )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ )

import Relation.Binary.PropositionalEquality as ≡

open import Algebra.Properties.CommutativeMonoid.Sum *-1-commutativeMonoid
  using () renaming ( sum to ∏ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Power
                                            using  ( _^ᵍ_ ; ⨅ᵍ
                                                   ; module GroupPower )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Finite.Setoid        using  ( FiniteSetoid ; toIrredundant )
open import Groups.Finite.Sum           using  ( _^ᶠ_ ; size-^ᶠ ; _^ᶠ[_]
                                               ; size-^ᶠ[] ; ⨅ᶠ ; size-⨅ᶠ )

open FiniteGroup using ( group ; finite ; order )
open FiniteSetoid using ( size )

private variable α ρ ℓ : Level
```
-->

#### The finite groups

Each is one record: the Agda Universal Algebra Library's group and an
enumeration from `Groups.Finite.Sum`, whose setoid is the group's, the
families under the pointwise equality, by definition.

```agda
-- The direct product of a family Gᵢ, i ∈ Fin k, of finite groups ...
⨅ᴳ : ∀ {k} → (Fin k → FiniteGroup α ρ) → FiniteGroup α ρ
⨅ᴳ 𝔾 = record  { group        = ⨅ᵍ (λ i → group (𝔾 i))
               ; irredundant  = toIrredundant (⨅ᶠ (λ i → finite (𝔾 i))) }

-- ... of order the product of the orders.
∣⨅G∣≡∏∣G∣ : ∀ {k} (𝔾 : Fin k → FiniteGroup α ρ)
  → order (⨅ᴳ 𝔾) ≡ ∏ (λ i → order (𝔾 i))
∣⨅G∣≡∏∣G∣ 𝔾 = size-⨅ᶠ (λ i → finite (𝔾 i))

-- The power Gᵏ: the families x : Fin k → G ...
infixl 8 _^ᴳ_
_^ᴳ_ : FiniteGroup α ρ → ℕ → FiniteGroup α ρ
𝔾 ^ᴳ k = record  { group        = group 𝔾 ^ᵍ k
                 ; irredundant  = toIrredundant (finite 𝔾 ^ᶠ k) }

-- ... of order |G|ᵏ.
∣Gᵏ∣≡∣G∣ᵏ : (𝔾 : FiniteGroup α ρ) (k : ℕ) → order (𝔾 ^ᴳ k) ≡ order 𝔾 ^ k
∣Gᵏ∣≡∣G∣ᵏ 𝔾 k = size-^ᶠ (finite 𝔾) k

-- The power Gᴵ over a finite set I: a type with a finite structure under ≡ ...
infixl 8 _^ᴳ[_]
_^ᴳ[_] : {I : Type ℓ} → FiniteGroup α ρ → FiniteSetoid (≡.setoid I)
  → FiniteGroup (α ⊔ ℓ) (ρ ⊔ ℓ)
_^ᴳ[_] {I = I} 𝔾 E = record
  { group        = GroupPower.⨅ᵍ-Group I (group 𝔾)
  ; irredundant  = toIrredundant (finite 𝔾 ^ᶠ[ E ]) }

-- ... of order |G|^|I|.
∣Gᴵ∣≡∣G∣^∣I∣ : {I : Type ℓ} (𝔾 : FiniteGroup α ρ)
  (E : FiniteSetoid (≡.setoid I)) → order (𝔾 ^ᴳ[ E ]) ≡ order 𝔾 ^ size E
∣Gᴵ∣≡∣G∣^∣I∣ 𝔾 E = size-^ᶠ[] (finite 𝔾) E
```
