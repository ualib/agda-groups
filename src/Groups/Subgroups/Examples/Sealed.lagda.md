---
layout: default
file: "src/Groups/Subgroups/Examples/Sealed.lagda.md"
title: "Groups.Subgroups.Examples.Sealed module"
date: "2026-12-28"
author: "the agda-groups development team"
---

### Lemmas at a concrete group, through its sealed view

This is the `Groups.Subgroups.Examples.Sealed` module of the agda-groups
library.

It applies lemmas about cosets at a subgroup of `A₅` taken as a group,
through the sealed view of `Groups.Finite.Sealed` and
`Groups.Subgroups.Sealed`, and it is the pattern for any module that
applies a lemma at a concrete group: compute in the group, apply the
lemma in the view, and move what was proved across.

The group is `A₄ = ⟨t, v₁⟩`, the stabilizer of a point in `A₅`
(`Groups.Subgroups.Examples.Basic`), taken as a group, and `K` is its
Klein four-subgroup `V = ⟨v₁, v₂⟩`.  The lemmas are the Agda Universal
Algebra Library's on the left cosets of `K`
(`Classical.Structures.Group.Cosets`), where `a ∼ b` says `a⁻¹b ∈ K`:
`∼-sym`, `∼-trans` and `∼-congˡ`, whose elements are implicit.  In `A₄`
itself, a group whose product is a pair of a lookup in a table of 3,600
entries and a proof of membership, each of the three exhausts a heap of
4 GB in half a minute with its elements left to Agda, and `∼-congˡ`
does with its elements given as well (`probes/README.md`, "What the view
leaves to the group").  In the view each checks at once, and Agda finds
the elements.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Subgroups.Examples.Sealed where

-- Imports from agda-stdlib ----------------------------------------------------
open import Agda.Primitive           using  () renaming ( Set to Type )
open import Data.Product.Base        using  ( proj₁ ; proj₂ )
open import Function.Bundles         using  ( Func )
open import Level                    using  ( 0ℓ )
open import Relation.Binary.Bundles  using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                     using  ( _≡_ ; refl ; trans )
open import Relation.Unary           using  ( Pred ; _∈_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Sealed.Group      using  ( Sealedᵍᵖ ; sealed-∙-group
                                               ; sealed-⁻¹-group
                                               ; sealed-∙-cong-group
                                               ; sealed-⁻¹-cong-group
                                               ; sealed-decSubgroup
                                               ; unsealed-decSubgroup )
open import Classical.Structures.Group.Basic
                                        using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Cosets
                                        using  ( module Coset )
open import Classical.Structures.Group.Subgroups
                                        using  ( DecSubgroup ; IsSubgroup )
open import Setoid.Algebras.Basic       using  ( 𝕌[_] ; 𝔻[_] )
open import Setoid.Homomorphisms.Basic  using  ( mon )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Alternating5
                                        using  ( a5 )
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Finite.Sealed        using  ( sealed ; sealed-order )
open import Groups.Subgroups.Basic      using  ( module Subgroups )
open import Groups.Subgroups.Examples.Basic
                                        using  ( module A₅ )
open import Groups.Subgroups.Generated  using  ( module Generated )
open import Groups.Subgroups.Group      using  ( module AsGroup )
open import Groups.Subgroups.Sealed     using  ( module SealedSubgroups )

-- The operations of `Group-Op` itself, at the group they are given.
open Group-Op  using  ()  renaming  ( _∙_ to mul ; ε to one ; _⁻¹ to inv )

open A₅                  using  ( 𝔸₄ ; 𝕍 ; order-A₄ ; order-V )
open Generated a5        using  ( ⟨_⟩ )
open AsGroup a5          using  ( asGroup ; restrict )
open SealedSubgroups a5  using  ( ∣sealed∣≡∣H∣ ; ∣unsealed∣≡∣H∣
                                ; sealedAsGroup ; ∣sealedAsGroup∣≡∣H∣
                                ; inclusion ; inclusion-∙ ; inclusion-ε
                                ; inclusion-⁻¹ ; inclusion-injective
                                ; inclusionMon )
```
-->

Everything below is in the module `A₄-sealed`.

<!--
```agda
module A₄-sealed where
  private
    -- The group of A₅.
    𝒜 : Group 0ℓ 0ℓ
    𝒜 = FiniteGroup.group a5
```
-->

#### What the view keeps: the enumeration and the orders

The view of a finite group is enumerated as the group is, so an order
still evaluates there: `|A₅| = 60` by `refl`, and by the lemma.  A
subgroup of `A₅` is a subgroup of the view with the same decision
procedure, so `|A₄| = 12` there, and `|V| = 4` for the subgroup of the
view brought back; and the view of `A₄` taken as a group has order 12.

```agda
  -- |A₅| = 60 in the view, by evaluation ...
  view-order : FiniteGroup.order (sealed a5) ≡ 60
  view-order = refl

  -- ... and it is the order of A₅.
  view-order-lemma : FiniteGroup.order (sealed a5) ≡ FiniteGroup.order a5
  view-order-lemma = sealed-order a5

  -- |A₄| = 12, as a subgroup of the view of A₅.
  view-order-A₄ : Subgroups.∣_∣ (sealed a5) (sealed-decSubgroup 𝒜 ⟨ 𝔸₄ ⟩) ≡ 12
  view-order-A₄ = trans (∣sealed∣≡∣H∣ ⟨ 𝔸₄ ⟩) order-A₄

  -- |V| = 4, for V taken to the view and back.
  order-V-back : Subgroups.∣_∣ a5
                   (unsealed-decSubgroup 𝒜 (sealed-decSubgroup 𝒜 ⟨ 𝕍 ⟩)) ≡ 4
  order-V-back = trans (∣unsealed∣≡∣H∣ (sealed-decSubgroup 𝒜 ⟨ 𝕍 ⟩)) order-V

  -- The view of A₄ taken as a group has order 12.
  view-of-A₄-order : FiniteGroup.order (sealedAsGroup ⟨ 𝔸₄ ⟩) ≡ 12
  view-of-A₄-order = trans (∣sealedAsGroup∣≡∣H∣ ⟨ 𝔸₄ ⟩) order-A₄
```

#### The group, its subgroup and the view

`ℋ` is `A₄` as a group, and `K` the members of `A₄` that lie in `V`.  The
subgroup of the view is `K` with the same predicate, so a membership in
`K` is one statement on both sides.

```agda
  -- A₄ = ⟨t, v₁⟩, as a group.
  ℋ : Group 0ℓ 0ℓ
  ℋ = asGroup ⟨ 𝔸₄ ⟩

  -- Its members.
  A₄ : Type
  A₄ = 𝕌[ proj₁ ℋ ]

  -- V = ⟨v₁, v₂⟩, as a subgroup of A₄ ...
  K : DecSubgroup ℋ 0ℓ
  K = restrict ⟨ 𝔸₄ ⟩ ⟨ 𝕍 ⟩

  -- ... its predicate ...
  𝑲 : Pred A₄ 0ℓ
  𝑲 = K .proj₁ .proj₁

  -- ... and the same predicate as a subgroup of the view of A₄.
  Kᵛ : DecSubgroup (Sealedᵍᵖ ℋ) 0ℓ
  Kᵛ = sealed-decSubgroup ℋ K
```

<!--
```agda
  open Setoid 𝔻[ proj₁ ℋ ]            using  ( _≈_ ; sym )
                                      renaming ( refl to ≈refl )
  open IsSubgroup (K .proj₁ .proj₂)   using  ( respects )
```
-->

#### The lemmas, in the view

The view is `Sealedᵍᵖ ℋ`, named `𝒱` by a `let` in the telescope of the
module below, which Agda replaces by what it stands for.  The three
statements are written with the view's operations, and each proof is the
lemma alone: Agda reads `a`, `b` and `c` off the products, which do not
unfold.

```agda
  module _ (let 𝒱 = Sealedᵍᵖ ℋ) where
    open Coset 𝒱 𝑲 (Kᵛ .proj₁ .proj₂)  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

    -- If a⁻¹b ∈ K then b⁻¹a ∈ K ...
    view-sym : (a b : A₄) → mul 𝒱 (inv 𝒱 a) b ∈ 𝑲 → mul 𝒱 (inv 𝒱 b) a ∈ 𝑲
    view-sym a b = ∼-sym

    -- ... if a⁻¹b ∈ K and b⁻¹c ∈ K then a⁻¹c ∈ K ...
    view-trans : (a b c : A₄) → mul 𝒱 (inv 𝒱 a) b ∈ 𝑲 → mul 𝒱 (inv 𝒱 b) c ∈ 𝑲
      → mul 𝒱 (inv 𝒱 a) c ∈ 𝑲
    view-trans a b c = ∼-trans

    -- ... and if a⁻¹b ∈ K then (ga)⁻¹(gb) ∈ K.
    view-cong : (g a b : A₄) → mul 𝒱 (inv 𝒱 a) b ∈ 𝑲
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b) ∈ 𝑲
    view-cong g a b = ∼-congˡ g
```

#### The moves

A statement about the group itself is proved in three steps: its
hypothesis is moved into the view, the lemma is applied there, and the
conclusion is moved out.  A move is an equation between a product of the
view and the same product of the group, from the Agda Universal Algebra
Library's `sealed-∙-cong-group` and `sealed-⁻¹-cong-group`, one operation
at a time, the innermost first; `respects` then carries a membership
along it.

A move is the one place where the group's own operations meet the
view's, and it costs nothing only when Agda does not have to evaluate
them: when the type of a use is, as written, the type of the lemma.  So
both sides are written with the operations of `Group-Op` itself (`mul ℋ`,
`inv ℋ`, and not the names of an opening of `Group-Op ℋ`), the view is
named in full or by a `let` (and not by a definition), and the lemma and
`respects` are given every element, spelled the same way.  With an
opening's names on either side, with the view named by a definition, or
with the elements of `respects` left to Agda, the first move below
exhausts a heap of 4 GB (`probes/README.md`).

```agda
    -- a⁻¹b in the view is a⁻¹b in A₄.
    move-a⁻¹b : (a b : A₄) → mul 𝒱 (inv 𝒱 a) b ≈ mul ℋ (inv ℋ a) b
    move-a⁻¹b a b =
      sealed-∙-cong-group ℋ  (inv 𝒱 a) (inv ℋ a) b b
                             (sealed-⁻¹-group ℋ a) (≈refl {b})

    -- (ga)⁻¹(gb) in the view is (ga)⁻¹(gb) in A₄.
    move-ga⁻¹gb : (g a b : A₄)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul ℋ (inv ℋ (mul ℋ g a)) (mul ℋ g b)
    move-ga⁻¹gb g a b =
      sealed-∙-cong-group ℋ
        (inv 𝒱 (mul 𝒱 g a)) (inv ℋ (mul ℋ g a)) (mul 𝒱 g b) (mul ℋ g b)
        (sealed-⁻¹-cong-group ℋ (mul 𝒱 g a) (mul ℋ g a) (sealed-∙-group ℋ g a))
        (sealed-∙-group ℋ g b)
```

#### The lemma, in the group

The statement of `∼-congˡ` in `A₄` itself, in the group's own operations:
for all `g`, `a` and `b` in `A₄`, if `a⁻¹b ∈ K` then `(ga)⁻¹(gb) ∈ K`.

```agda
    -- If a⁻¹b ∈ K then (ga)⁻¹(gb) ∈ K, in A₄ itself, through the view.
    cong-in-A₄ : (g a b : A₄) → mul ℋ (inv ℋ a) b ∈ 𝑲
      → mul ℋ (inv ℋ (mul ℋ g a)) (mul ℋ g b) ∈ 𝑲
    cong-in-A₄ g a b a∼b =
      respects  {mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)}
                {mul ℋ (inv ℋ (mul ℋ g a)) (mul ℋ g b)}
                (move-ga⁻¹gb g a b)
                (view-cong g a b
                  (respects  {mul ℋ (inv ℋ a) b} {mul 𝒱 (inv 𝒱 a) b}
                             (sym  {mul 𝒱 (inv 𝒱 a) b} {mul ℋ (inv ℋ a) b}
                                   (move-a⁻¹b a b))
                             a∼b))
```

#### The inclusion of the view of A₄ in the view of A₅

The view of `A₄` taken as a group is `sealedAsGroup` of it, the view of
`ℋ` with its enumeration.  The first projection takes it into the view
of `A₅`, preserving the three operations; the equality of `A₅` is `≡` on
`Fin 60`.

```agda
    -- The inclusion takes a member of A₄ to its element of A₅.
    included : (x : A₄) → Func.to (inclusion ⟨ 𝔸₄ ⟩) x ≡ proj₁ x
    included x = refl

    -- It preserves the product of the views ...
    included-∙ : (x y : A₄)
      → proj₁ (mul 𝒱 x y) ≡ mul (Sealedᵍᵖ 𝒜) (proj₁ x) (proj₁ y)
    included-∙ = inclusion-∙ ⟨ 𝔸₄ ⟩

    -- ... the identity ...
    included-ε : proj₁ (one 𝒱) ≡ one (Sealedᵍᵖ 𝒜)
    included-ε = inclusion-ε ⟨ 𝔸₄ ⟩

    -- ... and inverses.
    included-⁻¹ : (x : A₄) → proj₁ (inv 𝒱 x) ≡ inv (Sealedᵍᵖ 𝒜) (proj₁ x)
    included-⁻¹ = inclusion-⁻¹ ⟨ 𝔸₄ ⟩

    -- Two members of A₄ with one element of A₅ are equal in A₄.
    included-injective : (x y : A₄) → proj₁ x ≡ proj₁ y → x ≈ y
    included-injective x y = inclusion-injective ⟨ 𝔸₄ ⟩ {x} {y}

  -- The inclusion, as a monomorphism from the algebra of the view of A₄ to
  -- that of the view of A₅.  The two algebras are left to Agda: written
  -- out, the type took 0.7 s to compare with the lemma's.
  A₄↪A₅ : mon _ _
  A₄↪A₅ = inclusionMon ⟨ 𝔸₄ ⟩
```
