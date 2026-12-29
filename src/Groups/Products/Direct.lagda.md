---
layout: default
file: "src/Groups/Products/Direct.lagda.md"
title: "Groups.Products.Direct module"
date: "2026-12-23"
author: "the agda-groups development team"
---

### The direct product of two finite groups

This is the `Groups.Products.Direct` module of the agda-groups library.

The **direct product** `G × K` of two groups `G` and `K` is the set of the pairs
`(g, k)`, `g` in `G` and `k` in `K`, with the product
`(g, k)(g′, k′) = (g g′, k k′)` (Rotman, p. 40; Aschbacher, § 1, and Gorenstein,
§ 1.2, for a finite family; Isaacs, p. 66; Kurzweil and Stellmacher, § 1.6).
The Agda Universal Algebra Library builds it as a group, `_×ᵍ_` of
`Classical.Structures.Group.Product`, on the pairs under the pointwise equality.
This module makes it a finite group of this library, with the enumeration of the
product of the two finite setoids (`Groups.Finite.Sum`'s `_×ᶠ_`, by
`Fin (m * n)`), so that its order is `|G| |K|` by definition.  None of the five
books states that order as a result; Rotman uses it ("the direct product has the
right order", p. 177).  The index map of `G × K` is computed from those of `G`
and `K`, as agda-stdlib's `combine` of the two positions, never through a search
or a deduplication (ADR 0001, § 1), so a product of small groups can be computed
in.

The results about `G × K` are the following:

+  **The coordinates**: the projections `(g, k) ↦ g` and `(g, k) ↦ k` are
   homomorphisms (Rotman, p. 144, and Exercise 2.73), and the inclusions
   `g ↦ (g, 1)` and `k ↦ (1, k)` are monomorphisms (Kurzweil and Stellmacher,
   § 1.6, the embeddings `εⱼ`).
+  **The factors**: `G × 1` and `1 × K` are decidable subgroups of `G × K`, of
   orders `|G|` and `|K|`, isomorphic to `G` and `K` by the inclusions
   ("isomorphic replicas", Rotman, p. 40; Isaacs, p. 66).  They are the Agda
   Universal Algebra Library's fattened predicates `𝒢 ᶠ× J` and `H ×ᶠ 𝒦` at the
   trivial subgroups `J` of `K` and `H` of `G`, subgroups by its `ᶠ×-isSubgroup`
   and `×ᶠ-isSubgroup`, decided by the deciders of those trivial subgroups.
+  **The internal direct product** (Rotman, Exercise 2.60; Isaacs, p. 66 and
   p. 342; Kurzweil and Stellmacher, D1 to D3 of § 1.6): `G × 1` and `1 × K` are
   normal, they meet trivially, and every element of `G × K` is the product of
   an element of each, so `G × K` is the internal direct product of its factors,
   as `Groups.Subgroups.Products`' `IsDirect` and the Agda Universal Algebra
   Library's `Factors` state it.  Conversely (Rotman 2.29; Aschbacher (1.9);
   Gorenstein 1.2.12; Isaacs X.23; Kurzweil and Stellmacher 1.6.1), an internal
   direct product `MN` of two normal subgroups that meet trivially is isomorphic
   to `M × N`: `Groups.Subgroups.Products`' `direct-≅`, restated here between
   finite groups as `direct-≅ᴳ`, with `MN` as a finite group behind the opaque
   name `internal`.  Its proof is `direct-≅` itself, since the group of the
   finite group `M × N` is, by definition, the direct product of the groups of
   `M` and `N`.
+  **Abelian groups** (Rotman, Exercise 2.61): `G × K` is abelian if and only if
   `G` and `K` are.

Each result is stated for arbitrary finite groups `G` and `K`, the parameters of
the module `DirectProduct`; the examples are in `Groups.Products.Examples`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Products.Direct where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Nat.Base                using  ( _*_ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ ; _×_ )
open import Function.Bundles             using  ( Func ; Inverse ; _⇔_ ; mk⇔ )
open import Level                        using  ( Level ; _⊔_ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic
                                         using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Complements
                                         using  ( module Complements )
open import Classical.Structures.Group.Conjugation
                                         using  ( module Conjugate )
open import Classical.Structures.Group.Product
                                         using  ( _×ᵍ_ ; _ᶠ×_
                                                ; module GroupProduct )
                                         renaming ( _×ᶠ_ to _×ᶠᵍ_ )
open import Classical.Structures.Group.Subgroups
                                         using  ( DecSubgroup )
open import Setoid.Algebras.Basic        using  ( 𝔻[_] )
open import Setoid.Homomorphisms.Basic   using  ( hom ; mon )
open import Setoid.Homomorphisms.Isomorphisms
                                         using  ( _≅_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Finite.Setoid        using  ( toIrredundant ; inverse⇒≡ )
open import Groups.Finite.Subset        using  ( subsetoid ; module Counting )
open import Groups.Finite.Sum           using  ( _×ᶠ_ )
open import Groups.Homomorphisms.Basic  using  ( module Homomorphisms
                                               ; module Isomorphisms )
open import Groups.Subgroups.Basic      using  ( module Subgroups )
open import Groups.Subgroups.Group      using  ( module AsGroup )
open import Groups.Subgroups.Notions    using  ( module Notions )
open import Groups.Subgroups.Products   using  ( module Products )

open FiniteGroup using ( group ; algebra ; finite ; order ; Carrier )

private variable α ρ β σ ℓ ℓ′ : Level
```
-->

#### The finite group G × K

The finite group `G × K` is one record: the Agda Universal Algebra Library's
group `_×ᵍ_` and the enumeration of the product of the two finite setoids, whose
setoid is that group's, pairs under the pointwise equality, by definition.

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

Everything below is about two finite groups `G` and `K`, the parameters of the
module `DirectProduct`.

<!--
```agda
module DirectProduct (𝔾 : FiniteGroup α ρ) (𝕂 : FiniteGroup β σ) where
  private
    -- The group G, ...
    𝒢 : Group α ρ
    𝒢 = group 𝔾

    -- ... the group K ...
    𝒦 : Group β σ
    𝒦 = group 𝕂

    -- ... and the group G × K.
    𝒫 : Group (α ⊔ β) (ρ ⊔ σ)
    𝒫 = group (𝔾 ×ᴳ 𝕂)

  open FiniteGroup 𝔾  using () renaming ( setoid to setoid₁ )
  open FiniteGroup 𝕂  using () renaming ( setoid to setoid₂ )
  open Setoid setoid₁ using ()
                      renaming ( _≈_ to _≈₁_ ; refl to refl₁ ; sym to sym₁
                               ; trans to trans₁ )
  open Setoid setoid₂ using ()
                      renaming ( _≈_ to _≈₂_ ; refl to refl₂ ; sym to sym₂
                               ; trans to trans₂ )
  open Group-Op 𝒢     using ()
                      renaming ( _∙_ to _∙₁_ ; ε to ε₁ ; ∙-cong to ∙-cong₁
                               ; idʳ-law to idʳ₁ )
  open Group-Op 𝒦     using ()
                      renaming ( _∙_ to _∙₂_ ; ε to ε₂ ; ∙-cong to ∙-cong₂
                               ; idˡ-law to idˡ₂ ; idʳ-law to idʳ₂ )
  open Group-Op 𝒫     using ()
                      renaming ( _∙_ to _∙ₓ_ ; _⁻¹ to _⁻¹ₓ )
  open Setoid (FiniteGroup.setoid (𝔾 ×ᴳ 𝕂))
                      using () renaming ( _≈_ to _≈₁₂_ )
  open Conjugate 𝒢    using ()
                      renaming ( conj to conj₁ ; conj-cong to conj-cong₁
                               ; conj-ε to conj-ε₁ )
  open Conjugate 𝒦    using ()
                      renaming ( conj to conj₂ ; conj-cong to conj-cong₂
                               ; conj-ε to conj-ε₂ )
  open Conjugate 𝒫    using () renaming ( conj to conjₓ )
  open GroupProduct 𝒢 𝒦
                      using  ( ∙ₓ-pointwise ; εₓ-pointwise ; ⁻¹ₓ-pointwise
                             ; ᶠ×-isSubgroup ; ×ᶠ-isSubgroup )
  open Subgroups 𝔾    using ()
                      renaming ( set to set₁ ; isSubgroup to isSubgroup₁
                               ; _∈?_ to _∈?₁_ ; trivial to trivial₁ )
  open Subgroups 𝕂    using ()
                      renaming ( set to set₂ ; isSubgroup to isSubgroup₂
                               ; _∈?_ to _∈?₂_ ; trivial to trivial₂ )
  open Subgroups (𝔾 ×ᴳ 𝕂)  using ( set ; subset ; ∣_∣ )
  open AsGroup (𝔾 ×ᴳ 𝕂)    using ( asGroup ; asFiniteGroup )
  open Products (𝔾 ×ᴳ 𝕂)   using ( IsDirect )
  open Complements 𝒫       using ( Factors )
  open Homomorphisms 𝒫 𝒢   using () renaming ( groupHom to groupHom₁ )
  open Homomorphisms 𝒫 𝒦   using () renaming ( groupHom to groupHom₂ )
  open Homomorphisms 𝒢 𝒫   using () renaming ( groupMon to groupMon₁ )
  open Homomorphisms 𝒦 𝒫   using () renaming ( groupMon to groupMon₂ )
  open Counting (finite (𝔾 ×ᴳ 𝕂))
                           using () renaming ( finite to finiteˢ )
```
-->

#### Projections and inclusions

The projections are homomorphisms, the first and second coordinates of the Agda
Universal Algebra Library's `∙ₓ-pointwise`, which says that the product of
`G × K` is computed coordinatewise.  The inclusions preserve the product since
`1 = 1 · 1`, and each is one-to-one, as its first or second coordinate shows.

```agda
  -- The projection (g , k) ↦ g ...
  π₁ : hom (algebra (𝔾 ×ᴳ 𝕂)) (algebra 𝔾)
  π₁ = groupHom₁ (record { to = proj₁ ; cong = proj₁ })
                 (λ x y → ∙ₓ-pointwise x y .proj₁)

  -- ... and the projection (g , k) ↦ k.
  π₂ : hom (algebra (𝔾 ×ᴳ 𝕂)) (algebra 𝕂)
  π₂ = groupHom₂ (record { to = proj₂ ; cong = proj₂ })
                 (λ x y → ∙ₓ-pointwise x y .proj₂)

  private
    -- The inclusion g ↦ (g , 1) preserves the product ...
    ι₁-∙ : ∀ g h → (g ∙₁ h , ε₂) ≈₁₂ ((g , ε₂) ∙ₓ (h , ε₂))
    ι₁-∙ g h =
      sym₁ (∙ₓ-pointwise (g , ε₂) (h , ε₂) .proj₁) ,
      trans₂ (sym₂ (idʳ₂ ε₂)) (sym₂ (∙ₓ-pointwise (g , ε₂) (h , ε₂) .proj₂))

    -- ... and so does the inclusion k ↦ (1 , k).
    ι₂-∙ : ∀ k l → (ε₁ , k ∙₂ l) ≈₁₂ ((ε₁ , k) ∙ₓ (ε₁ , l))
    ι₂-∙ k l =
      trans₁ (sym₁ (idʳ₁ ε₁)) (sym₁ (∙ₓ-pointwise (ε₁ , k) (ε₁ , l) .proj₁)) ,
      sym₂ (∙ₓ-pointwise (ε₁ , k) (ε₁ , l) .proj₂)

  -- The inclusion g ↦ (g , 1), a monomorphism ...
  ι₁ : mon (algebra 𝔾) (algebra (𝔾 ×ᴳ 𝕂))
  ι₁ = groupMon₁  (record { to = λ g → g , ε₂ ; cong = λ e → e , refl₂ })
                  ι₁-∙ proj₁

  -- ... and the inclusion k ↦ (1 , k).
  ι₂ : mon (algebra 𝕂) (algebra (𝔾 ×ᴳ 𝕂))
  ι₂ = groupMon₂  (record { to = λ k → ε₁ , k ; cong = λ e → refl₁ , e })
                  ι₂-∙ proj₂
```

#### The factors

`G × 1` is the set of the pairs whose second coordinate is 1, and `1 × K` the
set of those whose first coordinate is 1: the Agda Universal Algebra Library's
fattened predicates at the trivial subgroups, decided by the deciders of those
subgroups.  A member of `G × 1` is `(g, 1)` for its first coordinate `g`, so
`g ↦ (g, 1)` is a bijection of `G` with `G × 1`, and `|G × 1| = |G|`; with the
inclusion's product law it is an isomorphism of `G` with `G × 1` as a group.

```agda
  -- The factor G × 1 ...
  G×1 : DecSubgroup 𝒫 σ
  G×1 = ((𝒢 ᶠ× set₂ trivial₂) , ᶠ×-isSubgroup (isSubgroup₂ trivial₂)) ,
        λ x → x .proj₂ ∈?₂ trivial₂

  -- ... and the factor 1 × K.
  1×K : DecSubgroup 𝒫 ρ
  1×K = ((set₁ trivial₁ ×ᶠᵍ 𝒦) , ×ᶠ-isSubgroup (isSubgroup₁ trivial₁)) ,
        λ x → x .proj₁ ∈?₁ trivial₁

  -- G × 1 is in bijection with G ...
  G×1↔G : Inverse (subsetoid (subset G×1)) setoid₁
  G×1↔G = record
    { to         = λ x → x .proj₁ .proj₁
    ; from       = λ g → (g , ε₂) , refl₂
    ; to-cong    = proj₁
    ; from-cong  = λ e → e , refl₂
    ; inverse    = proj₁ , λ {x} e → e , sym₂ (x .proj₂)
    }

  -- ... and 1 × K with K.
  1×K↔K : Inverse (subsetoid (subset 1×K)) setoid₂
  1×K↔K = record
    { to         = λ x → x .proj₁ .proj₂
    ; from       = λ k → (ε₁ , k) , refl₁
    ; to-cong    = proj₂
    ; from-cong  = λ e → refl₁ , e
    ; inverse    = proj₂ , λ {x} e → sym₁ (x .proj₂) , e
    }

  -- So |G × 1| = |G| ...
  ∣G×1∣≡∣G∣ : ∣ G×1 ∣ ≡ order 𝔾
  ∣G×1∣≡∣G∣ = inverse⇒≡ (finiteˢ (subset G×1)) (finite 𝔾) G×1↔G

  -- ... and |1 × K| = |K|.
  ∣1×K∣≡∣K∣ : ∣ 1×K ∣ ≡ order 𝕂
  ∣1×K∣≡∣K∣ = inverse⇒≡ (finiteˢ (subset 1×K)) (finite 𝕂) 1×K↔K

  -- G is isomorphic to G × 1 by the inclusion ...
  G≅G×1 : algebra 𝔾 ≅ algebra (asFiniteGroup G×1)
  G≅G×1 = Isomorphisms.groupIso 𝒢 (asGroup G×1)
    (record { to = λ g → (g , ε₂) , refl₂ ; cong = λ e → e , refl₂ })
    (record { to = λ x → x .proj₁ .proj₁ ; cong = proj₁ })
    ι₁-∙
    (λ x → refl₁ , sym₂ (x .proj₂))
    (λ _ → refl₁)

  -- ... and K to 1 × K.
  K≅1×K : algebra 𝕂 ≅ algebra (asFiniteGroup 1×K)
  K≅1×K = Isomorphisms.groupIso 𝒦 (asGroup 1×K)
    (record { to = λ k → (ε₁ , k) , refl₁ ; cong = λ e → refl₁ , e })
    (record { to = λ x → x .proj₁ .proj₂ ; cong = proj₂ })
    ι₂-∙
    (λ x → sym₁ (x .proj₂) , refl₂)
    (λ _ → refl₂)
```

#### The internal direct product

A conjugate `x ^ g` in `G × K` is computed coordinatewise, so a pair whose
second coordinate is 1 has conjugates of the same kind, and `G × 1` is normal;
so is `1 × K`.  A pair in both has both coordinates 1, so it is the identity;
and `(g, k) = (g, 1)(1, k)`.

```agda
  -- Conjugation in G × K is coordinatewise.
  conj-pointwise : ∀ g x → conjₓ g x ≈₁₂ ( conj₁ (g .proj₁) (x .proj₁)
                                         , conj₂ (g .proj₂) (x .proj₂) )
  conj-pointwise g x =
    trans₁ (∙ₓ-pointwise (g ∙ₓ x) (g ⁻¹ₓ) .proj₁)
           (∙-cong₁ (∙ₓ-pointwise g x .proj₁) (⁻¹ₓ-pointwise g .proj₁)) ,
    trans₂ (∙ₓ-pointwise (g ∙ₓ x) (g ⁻¹ₓ) .proj₂)
           (∙-cong₂ (∙ₓ-pointwise g x .proj₂) (⁻¹ₓ-pointwise g .proj₂))

  -- G × K is the internal direct product of G × 1 and 1 × K: both are
  -- normal, and they meet trivially, ...
  direct : IsDirect G×1 1×K
  direct = record
    { normalˡ  = λ g {x} x∈ →
                 trans₂  (conj-pointwise g x .proj₂)
                         (trans₂  (conj-cong₂ (g .proj₂) x∈)
                                  (conj-ε₂ (g .proj₂)))
    ; normalʳ  = λ g {x} x∈ →
                 trans₁  (conj-pointwise g x .proj₁)
                         (trans₁  (conj-cong₁ (g .proj₁) x∈)
                                  (conj-ε₁ (g .proj₁)))
    ; meet     = λ (x∈G×1 , x∈1×K) →
                 trans₁ x∈1×K (sym₁ (εₓ-pointwise .proj₁)) ,
                 trans₂ x∈G×1 (sym₂ (εₓ-pointwise .proj₂))
    }

  -- ... and every element of G × K is a product of an element of each.
  factors : Factors (set G×1) (set 1×K)
  factors (g , k) =
    (g , ε₂) , (ε₁ , k) , refl₂ , refl₁ ,
    trans₁ (sym₁ (idʳ₁ g)) (sym₁ (∙ₓ-pointwise (g , ε₂) (ε₁ , k) .proj₁)) ,
    trans₂ (sym₂ (idˡ₂ k)) (sym₂ (∙ₓ-pointwise (g , ε₂) (ε₁ , k) .proj₂))
```

#### Abelian groups

If `G × K` is abelian, so is `G`, read off the first coordinates of
`(g, 1)(h, 1) = (h, 1)(g, 1)`, and so is `K`; conversely, a product is abelian
when it is so in each coordinate.

```agda
  -- G × K is abelian if and only if G and K are.
  abelian⇔ : Notions.IsAbelian (𝔾 ×ᴳ 𝕂)
    ⇔ (Notions.IsAbelian 𝔾 × Notions.IsAbelian 𝕂)
  abelian⇔ = mk⇔
    (λ ab →
      (λ g h → trans₁  (sym₁ (∙ₓ-pointwise (g , ε₂) (h , ε₂) .proj₁))
                       (trans₁  (ab (g , ε₂) (h , ε₂) .proj₁)
                                (∙ₓ-pointwise (h , ε₂) (g , ε₂) .proj₁))) ,
      (λ k l → trans₂  (sym₂ (∙ₓ-pointwise (ε₁ , k) (ε₁ , l) .proj₂))
                       (trans₂  (ab (ε₁ , k) (ε₁ , l) .proj₂)
                                (∙ₓ-pointwise (ε₁ , l) (ε₁ , k) .proj₂))))
    (λ (ab₁ , ab₂) x y →
      trans₁  (∙ₓ-pointwise x y .proj₁)
              (trans₁  (ab₁ (x .proj₁) (y .proj₁))
                       (sym₁ (∙ₓ-pointwise y x .proj₁))) ,
      trans₂  (∙ₓ-pointwise x y .proj₂)
              (trans₂  (ab₂ (x .proj₂) (y .proj₂))
                       (sym₂ (∙ₓ-pointwise y x .proj₂))))
```

#### Internal direct products as direct products of finite groups

`Groups.Subgroups.Products`' `direct-≅` says that an internal direct product
`MN` of two normal subgroups of a finite group that meet trivially is isomorphic
to the direct product of `M` and `N` as groups.  Here it is between finite
groups: the group of `asFiniteGroup M ×ᴳ asFiniteGroup N` is that direct
product, by definition, so the proof is `direct-≅`'s.

The finite group `MN` is `internal`, an opaque name, and the isomorphism and the
accessor `member`, which reads a member of `MN` as an element of `G`, are opaque
with it.  The reason is the cost of the type at a concrete group.  Written out
at `ℤ/2 × S₃` and its two factors, with `asFiniteGroup` of the product subgroup
for its codomain, the type of the isomorphism exhausted a 4 GB heap, as that of
`direct-≅`, whose codomain is `asGroup` of it, did at the Klein four-group `V₄`
and two of its subgroups of order 2.  With the codomain behind `internal` the
type checks at `ℤ/2 × S₃` in under 10 ms (`Scratch.Products`).  So a module
states the isomorphism at its own groups, and evaluates it in a block that
unfolds `internal` (`Groups.Products.Examples.Direct`).  The type names
`AsGroup` and `Products` in full: through openings of the two modules, its check
took 3.3 s, and 18 ms in full names.

```agda
opaque
  -- The internal direct product MN of two subgroups, as a finite group.
  internal : (𝔾 : FiniteGroup α ρ)
    (M : DecSubgroup (group 𝔾) ℓ) (N : DecSubgroup (group 𝔾) ℓ′)
    → Products.IsDirect 𝔾 M N → FiniteGroup (α ⊔ ρ ⊔ ℓ ⊔ ℓ′) ρ
  internal 𝔾 M N D = AsGroup.asFiniteGroup 𝔾
    (Products.product 𝔾 M N (Products.direct-permutes 𝔾 M N D))

  -- An internal direct product MN is isomorphic to M × N, as finite groups.
  direct-≅ᴳ : (𝔾 : FiniteGroup α ρ)
    (M : DecSubgroup (group 𝔾) ℓ) (N : DecSubgroup (group 𝔾) ℓ′)
    (D : Products.IsDirect 𝔾 M N)
    → algebra (AsGroup.asFiniteGroup 𝔾 M ×ᴳ AsGroup.asFiniteGroup 𝔾 N)
      ≅ algebra (internal 𝔾 M N D)
  direct-≅ᴳ 𝔾 M N D = Products.direct-≅ 𝔾 M N D

  -- A member of MN, as an element of G.
  member : (𝔾 : FiniteGroup α ρ)
    (M : DecSubgroup (group 𝔾) ℓ) (N : DecSubgroup (group 𝔾) ℓ′)
    (D : Products.IsDirect 𝔾 M N) → Carrier (internal 𝔾 M N D) → Carrier 𝔾
  member 𝔾 M N D = proj₁
```
