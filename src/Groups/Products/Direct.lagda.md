---
layout: default
file: "src/Groups/Products/Direct.lagda.md"
title: "Groups.Products.Direct module"
date: "2026-12-23"
author: "the agda-groups development team"
---

### The direct product of two finite groups

This is the `Groups.Products.Direct` module of the agda-groups library.

The **direct product** G × K of two groups G and K is the set of the
pairs (g, k), g in G and k in K, with the product (g, k)(g′, k′) = (g g′,
k k′) (Rotman, p. 40; Aschbacher, § 1, and Gorenstein, § 1.2, for a
finite family; Isaacs, p. 66; Kurzweil and Stellmacher, § 1.6).  The Agda
Universal Algebra Library builds it as a group, `_×ᵍ_` of
`Classical.Structures.Group.Product`, on the pairs under the pointwise
equality.  This module makes it a finite group of this library, with the
enumeration of the product of the two finite setoids (`Groups.Finite.Sum`'s
`_×ᶠ_`, by `Fin (m * n)`), so that its order is |G| |K| by definition.
None of the five books states that order as a result; Rotman uses it
("the direct product has the right order", p. 177).  The index map of
G × K is computed from those of G and K, as agda-stdlib's `combine` of
the two positions, never through a search or a deduplication (ADR 0001,
§ 1), so a product of small groups can be computed in.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Products.Direct where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Nat.Base                using  ( _*_ )
open import Level                        using  ( Level ; _⊔_ )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Product
                                         using  ( _×ᵍ_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Finite.Setoid        using  ( toIrredundant )
open import Groups.Finite.Sum           using  ( _×ᶠ_ )

open FiniteGroup using ( group ; finite ; order )

private variable α ρ β σ : Level
```
-->

#### The finite group G × K

The finite group G × K is one record: the Agda Universal Algebra
Library's group `_×ᵍ_` and the enumeration of the product of the two
finite setoids, whose setoid is that group's, pairs under the pointwise
equality, by definition.

```agda
-- The direct product G × K of two finite groups.
infixr 2 _×ᴳ_
_×ᴳ_ : FiniteGroup α ρ → FiniteGroup β σ → FiniteGroup (α ⊔ β) (ρ ⊔ σ)
𝔾 ×ᴳ 𝕂 = record  { group        = group 𝔾 ×ᵍ group 𝕂
                 ; irredundant  = toIrredundant (finite 𝔾 ×ᶠ finite 𝕂) }

-- |G × K| = |G| |K|.
∣G×K∣≡∣G∣*∣K∣ : (𝔾 : FiniteGroup α ρ) (𝕂 : FiniteGroup β σ)
  → order (𝔾 ×ᴳ 𝕂) ≡ order 𝔾 * order 𝕂
∣G×K∣≡∣G∣*∣K∣ _ _ = refl
```
