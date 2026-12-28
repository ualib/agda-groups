---
layout: default
file: "src/Groups/Subgroups/Sealed.lagda.md"
title: "Groups.Subgroups.Sealed module"
date: "2026-12-28"
author: "the agda-groups development team"
---

### Subgroups and the sealed view

This is the `Groups.Subgroups.Sealed` module of the agda-groups library.

`Groups.Finite.Sealed` gives a finite group `G` its sealed view, the
finite group on the same setoid whose operations do not unfold, in which
a module applies lemmas at a concrete group.  This module says what
subgroups do there, in three parts, as follows:

+  **The order of a subgroup**.  A subgroup of `G` is a subgroup of the
   view with the same predicate and the same decision procedure (the Agda
   Universal Algebra Library's `sealed-decSubgroup`, and
   `unsealed-decSubgroup` back), and the two groups have one enumeration,
   so its order `|H|` is the same number on both sides, by definition.
+  **A subgroup taken as a group**.  The view of `H` as a group is the
   view of the finite group that `Groups.Subgroups.Group` makes of `H`:
   the subgroup first, the view last.  In the other order, a subgroup of
   the view taken as a group, the product of two members is a pair whose
   second part is a proof of membership that does unfold, and a
   comparison pays for it (`probes/README.md` has both measured).
+  **The inclusion**.  The map that takes a member of `H` to itself as an
   element of `G` is a one-to-one homomorphism from the view of `H` to
   the view of `G`, so an equation between products in the view of `H`
   can be read in the view of `G`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Subgroups.Sealed where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Product.Base        using  ( proj₁ )
open import Function.Base            using  ( id )
open import Function.Bundles         using  ( Func )
open import Level                    using  ( Level ; _⊔_ )
open import Relation.Binary.Bundles  using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                     using  ( _≡_ ; refl )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Sealed.Group            using  ( Sealedᵍᵖ ; sealed-∙-group
                                                     ; sealed-decSubgroup
                                                     ; unsealed-decSubgroup )
open import Classical.Structures.Group.Basic  using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Subgroups
                                              using  ( DecSubgroup )
open import Setoid.Algebras.Basic             using  ( 𝕌[_] )
open import Setoid.Functions.Injective        using  ( IsInjective )
open import Setoid.Homomorphisms.Basic        using  ( mon )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Finite.Sealed        using  ( sealed )
open import Groups.Homomorphisms.Basic  using  ( module Homomorphisms )
open import Groups.Subgroups.Basic      using  ( module Subgroups )
open import Groups.Subgroups.Group      using  ( module AsGroup )

-- The operations of `Group-Op` itself, at the group they are given.
open Group-Op  using  ()  renaming  ( ε to one ; _⁻¹ to inv )

private variable α ρ : Level
```
-->

Everything below is about one finite group `G`, the parameter `𝔾` of the
module `SealedSubgroups`.

<!--
```agda
module SealedSubgroups (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using  ( setoid )
  open Setoid setoid  using  ( _≈_ ) renaming ( sym to ≈sym ; trans to ≈trans )
  open Subgroups 𝔾    using  ( ∣_∣ )
  open AsGroup 𝔾      using  ( asGroup ; asFiniteGroup )

  private variable ℓ : Level
```
-->

#### The order of a subgroup

```agda
  -- A subgroup of G has the same order as a subgroup of the view ...
  ∣sealed∣≡∣H∣ : (H : DecSubgroup 𝒢 ℓ)
    → Subgroups.∣_∣ (sealed 𝔾) (sealed-decSubgroup 𝒢 H) ≡ ∣ H ∣
  ∣sealed∣≡∣H∣ H = refl

  -- ... and a subgroup of the view the same order as a subgroup of G.
  ∣unsealed∣≡∣H∣ : (H : DecSubgroup (Sealedᵍᵖ 𝒢) ℓ)
    → ∣ unsealed-decSubgroup 𝒢 H ∣ ≡ Subgroups.∣_∣ (sealed 𝔾) H
  ∣unsealed∣≡∣H∣ H = refl
```

#### A subgroup taken as a group

Everything from here on is about one decidable subgroup `H` of `G`.

```agda
  module _ (H : DecSubgroup 𝒢 ℓ) where

    -- The view of H taken as a group: the subgroup first, the view last.
    sealedAsGroup : FiniteGroup (α ⊔ ℓ) ρ
    sealedAsGroup = sealed (asFiniteGroup H)

    -- Its order is the order of H.
    ∣sealedAsGroup∣≡∣H∣ : FiniteGroup.order sealedAsGroup ≡ ∣ H ∣
    ∣sealedAsGroup∣≡∣H∣ = refl
```

#### The inclusion

A member of `H` is a pair of an element of `G` and its proof of
membership, and two members are equal when their elements are, so the
first projection is a one-to-one map of the setoids.  It preserves the
product of the views: the product of `x` and `y` in the view of `H` is
their product in `H`, whose element is the product of their elements in
`G`, which is the product of those elements in the view of `G`.  A map
that preserves the product preserves the identity and inverses
(`Groups.Homomorphisms.Basic`), and the two equations are stated here
with the operations of `Group-Op` itself, the names that the Agda
Universal Algebra Library's lemmas for moving a product use.

<!--
```agda
    open Homomorphisms  (FiniteGroup.group sealedAsGroup)
                        (FiniteGroup.group (sealed 𝔾))
      using  ( PreservesProduct ; preserves-ε ; preserves-⁻¹ ; groupMon )
```
-->

```agda
    -- The inclusion of H in G, from the view of H to the view of G.
    inclusion : Func  (FiniteGroup.setoid sealedAsGroup)
                      (FiniteGroup.setoid (sealed 𝔾))
    inclusion = record { to = proj₁ ; cong = id }

    -- It preserves the product ...
    inclusion-∙ : PreservesProduct inclusion
    inclusion-∙ x y = ≈trans  (sealed-∙-group (asGroup H) x y)
                              (≈sym (sealed-∙-group 𝒢 (proj₁ x) (proj₁ y)))

    -- ... the identity ...
    inclusion-ε : proj₁ (one (Sealedᵍᵖ (asGroup H))) ≈ one (Sealedᵍᵖ 𝒢)
    inclusion-ε = preserves-ε inclusion inclusion-∙

    -- ... and inverses.
    inclusion-⁻¹ : (x : 𝕌[ proj₁ (asGroup H) ])
      → proj₁ (inv (Sealedᵍᵖ (asGroup H)) x) ≈ inv (Sealedᵍᵖ 𝒢) (proj₁ x)
    inclusion-⁻¹ = preserves-⁻¹ inclusion inclusion-∙

    -- It is one-to-one ...
    inclusion-injective : IsInjective inclusion
    inclusion-injective = id

    -- ... so it is a monomorphism of the views.
    inclusionMon : mon  (FiniteGroup.algebra sealedAsGroup)
                        (FiniteGroup.algebra (sealed 𝔾))
    inclusionMon = groupMon inclusion inclusion-∙
      λ {x} {y} → inclusion-injective {x} {y}
```
