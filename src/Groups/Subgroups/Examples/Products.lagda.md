---
layout: default
file: "src/Groups/Subgroups/Examples/Products.lagda.md"
title: "Groups.Subgroups.Examples.Products module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### Products of subgroups, evaluated

This is the `Groups.Subgroups.Examples.Products` module of the agda-groups
library.

It evaluates `Groups.Subgroups.Products` on `S₃`, on the Klein four-group `V₄`
and on `ℤ/6` (`Groups.Examples.Small`), and the product of decidable subsets of
`Groups.Subgroups.Basic`.  Each check is a named definition, so that
`--profile=definitions` reports the time of each.  A theorem applied to concrete
subgroups is given a type with numerals where it states an equation of numbers
(`formula : 4 * 1 ≡ 2 * 2` for the product formula), so that Agda computes both
sides while it checks the instance; a decision is checked by its Boolean,
`does`, and a membership or an inclusion that a theorem takes comes from its
decider, by `toWitness`.  The subgroups of `S₃` are
`Groups.Subgroups.Examples.Basic`'s `S₃-decisions`, on `Fin 6` as `e`, `r`,
`r²`, `s`, `rs`, `r²s`, whose `product` and `complements` evaluate `|A₃⟨s⟩| = 6`
and decide that `⟨s⟩` is a complement to `A₃`; the theorems here are applied to
those.  `A₅`'s case, a product of two subgroups neither of which is normal, is
`Groups.Subgroups.Examples.Permuting`'s, since `A₅` took this module over three
seconds.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Subgroups.Examples.Products where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base              using  ( true ; false )
open import Data.Fin.Patterns           using  ( 1F ; 2F ; 3F ; 4F ; 5F )
open import Data.List.Base              using  ( [] ; _∷_ )
open import Data.Nat.Base               using  ( _*_ ; _/_ )
open import Data.Product.Base           using  ( _,_ ; proj₁ ; _×_ )
open import Data.Unit.Base              using  ( tt )
open import Data.Vec.Base               using  ( toList )
open import Function.Bundles            using  ( Func ; Inverse ; Equivalence )
open import Level                       using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable  using  ( does ; toWitness
                                               ; toWitnessFalse )
open import Relation.Nullary.Negation   using  ( ¬_ )
open import Relation.Unary              using  ( _∈_ ; _⊆_ ; _≐_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic
                                        using  ( module Group-Op )
open import Classical.Structures.Group.Subgroups
                                        using  ( IsSubgroup )
open import Setoid.Homomorphisms.Isomorphisms
                                        using  ( _≅_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Cyclic6    using  ( z6 )
open import Groups.Examples.Small.KleinFour  using  ( v4 )
open import Groups.Examples.Small.Symmetric3
                                             using  ( s3 )
open import Groups.Finite.Group              using  ( FiniteGroup )
open import Groups.Finite.Subset             using  ( DecSubset
                                                    ; module Counting )
open import Groups.Subgroups.Basic           using  ( module Subgroups )
open import Groups.Subgroups.Examples.Basic  using  ( module S₃-decisions )
open import Groups.Subgroups.Generated       using  ( module Generated )
open import Groups.Subgroups.Notions         using  ( module Notions )
open import Groups.Subgroups.Products        using  ( module Products )
```
-->

#### Products in S₃

`⟨s⟩⟨rs⟩ = {e, r², s, rs}` and `⟨rs⟩⟨s⟩ = {e, r, s, rs}` are two sets of four
elements, each by its table, so `⟨s⟩` and `⟨rs⟩` do not permute, and their
product is not a subgroup, nor closed under inverses; the product formula reads
`4 · 1 = 2 · 2`.

```agda
module S₃-products where
  open S₃-decisions  using  ( 𝔸₃ ; 𝕊 )
  open Subgroups s3  using  ( set ; trivial ; _∩ᵈ_ ; _∙ᵈ_ ; _⊆?_ )
  open Generated s3  using  ( Generators ; mkGenerators ; ⟨_⟩ ; normalizerGen )
  open Notions s3    using  ( IsComplement ; isComplement? ; normal? )
  open Products s3   using  ( product-formula ; product-formula/ ; ∣HK∣≡∣KH∣
                            ; ⁻¹-closed⇒permutes ; isSubgroup⇔permutes
                            ; normalizes⇒permutes ; _permutes_
                            ; normal-permutes ; ∣product∣≡∣HK∣
                            ; HK⊆KH⇒permutes ; permutes?
                            ; ∣N∩K∣≡1 ; ∣NK∣≡∣G∣ ; ∣N∣*∣K∣≡∣G∣ ; ∣K∣≡index
                            ; orders⇒complement ; complement-⊆⇒≐ )
  open Group-Op (FiniteGroup.group s3)  using  ( _⁻¹ )
  open Counting (FiniteGroup.finite s3)
    using  ( table ) renaming ( _⊆?_ to _⊆?ˢ_ )

  -- ⟨rs⟩, by its generator.
  ℝ𝕊 : Generators
  ℝ𝕊 = mkGenerators (4F ∷ []) _

  -- ⟨s⟩⟨rs⟩ = {e, r², s, rs} ...
  s-rs : toList (table (⟨ 𝕊 ⟩ ∙ᵈ ⟨ ℝ𝕊 ⟩))
       ≡ true ∷ false ∷ true ∷ true ∷ true ∷ false ∷ []
  s-rs = refl

  -- ... and ⟨rs⟩⟨s⟩ = {e, r, s, rs}, another set of the same size.
  rs-s : toList (table (⟨ ℝ𝕊 ⟩ ∙ᵈ ⟨ 𝕊 ⟩))
       ≡ true ∷ true ∷ false ∷ true ∷ true ∷ false ∷ []
  rs-s = refl

  -- The product formula for ⟨s⟩ and ⟨rs⟩: 4 · 1 = 2 · 2 ...
  formula : 4 * 1 ≡ 2 * 2
  formula = product-formula ⟨ 𝕊 ⟩ ⟨ ℝ𝕊 ⟩

  -- ... in Aschbacher's form, 4 = 2 · 2 / 1 ...
  formula/ : 4 ≡ 2 * 2 / 1
  formula/ = product-formula/ ⟨ 𝕊 ⟩ ⟨ ℝ𝕊 ⟩

  -- ... and |⟨s⟩⟨rs⟩| = |⟨rs⟩⟨s⟩| = 4.
  sizes : 4 ≡ 4
  sizes = ∣HK∣≡∣KH∣ ⟨ 𝕊 ⟩ ⟨ ℝ𝕊 ⟩

  -- ⟨s⟩ and ⟨rs⟩ do not permute; A₃ and ⟨s⟩ do.
  permuting : does (permutes? ⟨ 𝕊 ⟩ ⟨ ℝ𝕊 ⟩) ∷ does (permutes? ⟨ 𝔸₃ ⟩ ⟨ 𝕊 ⟩)
              ∷ [] ≡ false ∷ true ∷ []
  permuting = refl

  -- So ⟨s⟩⟨rs⟩ is not a subgroup ...
  not-subgroup : ¬ IsSubgroup _ (DecSubset.set (⟨ 𝕊 ⟩ ∙ᵈ ⟨ ℝ𝕊 ⟩))
  not-subgroup sg = toWitnessFalse {a? = permutes? ⟨ 𝕊 ⟩ ⟨ ℝ𝕊 ⟩} tt
    (Equivalence.to (isSubgroup⇔permutes ⟨ 𝕊 ⟩ ⟨ ℝ𝕊 ⟩) sg)

  -- ... nor closed under inverses.
  not-⁻¹-closed : ¬ (∀ {x} → x ∈ DecSubset.set (⟨ 𝕊 ⟩ ∙ᵈ ⟨ ℝ𝕊 ⟩)
                           → x ⁻¹ ∈ DecSubset.set (⟨ 𝕊 ⟩ ∙ᵈ ⟨ ℝ𝕊 ⟩))
  not-⁻¹-closed inv = toWitnessFalse {a? = permutes? ⟨ 𝕊 ⟩ ⟨ ℝ𝕊 ⟩} tt
    (⁻¹-closed⇒permutes ⟨ 𝕊 ⟩ ⟨ ℝ𝕊 ⟩ inv)
```

`A₃⟨s⟩ = S₃` (`S₃-decisions`' `product`, `|A₃⟨s⟩| = 6`).  `A₃` is normal, so it
permutes with `⟨s⟩`, by the Agda Universal Algebra Library's `normal-permutes`;
it does again by `normalizes⇒permutes`, since `⟨s⟩` lies in the normalizer of
`A₃`, and by the one inclusion `A₃⟨s⟩ ⊆ ⟨s⟩A₃`, decided.  The subgroup `A₃⟨s⟩`
has order 6.

```agda
  -- A₃ and ⟨s⟩ permute, since A₃ is normal ...
  A₃⇄S : set ⟨ 𝔸₃ ⟩ permutes set ⟨ 𝕊 ⟩
  A₃⇄S = normal-permutes (set ⟨ 𝕊 ⟩) (toWitness {a? = normal? ⟨ 𝔸₃ ⟩} tt)

  -- ... since ⟨s⟩ normalizes A₃ ...
  A₃⇄Sᴺ : set ⟨ 𝔸₃ ⟩ permutes set ⟨ 𝕊 ⟩
  A₃⇄Sᴺ = normalizes⇒permutes ⟨ 𝔸₃ ⟩ ⟨ 𝕊 ⟩
            (toWitness {a? = ⟨ 𝕊 ⟩ ⊆? normalizerGen 𝔸₃} tt)

  -- ... and since A₃⟨s⟩ ⊆ ⟨s⟩A₃.
  A₃⇄Sˢ : set ⟨ 𝔸₃ ⟩ permutes set ⟨ 𝕊 ⟩
  A₃⇄Sˢ = HK⊆KH⇒permutes ⟨ 𝔸₃ ⟩ ⟨ 𝕊 ⟩
            (toWitness {a? = (⟨ 𝔸₃ ⟩ ∙ᵈ ⟨ 𝕊 ⟩) ⊆?ˢ (⟨ 𝕊 ⟩ ∙ᵈ ⟨ 𝔸₃ ⟩)} tt)

  -- The subgroup A₃⟨s⟩, of order 6.
  A₃S-order : 6 ≡ 6
  A₃S-order = ∣product∣≡∣HK∣ ⟨ 𝔸₃ ⟩ ⟨ 𝕊 ⟩ A₃⇄S
```

`⟨s⟩` is a complement to `A₃` (`S₃-decisions`' `complements`), so the theorems
on complements apply: `|A₃ ∩ ⟨s⟩| = 1`, `|A₃⟨s⟩| = 6`, `|A₃| |⟨s⟩| = 6` and
`|⟨s⟩| = |S₃ : A₃| = 2`.  The orders give `⟨rs⟩` as another complement, and
`N(⟨s⟩)`, which holds `⟨s⟩` and is a complement too, is `⟨s⟩`.

```agda
  -- ⟨s⟩ is a complement to A₃.
  S-complement : IsComplement ⟨ 𝔸₃ ⟩ ⟨ 𝕊 ⟩
  S-complement = toWitness {a? = isComplement? ⟨ 𝔸₃ ⟩ ⟨ 𝕊 ⟩} tt

  -- |A₃ ∩ ⟨s⟩| = 1 ...
  meet-order : 1 ≡ 1
  meet-order = ∣N∩K∣≡1 ⟨ 𝔸₃ ⟩ ⟨ 𝕊 ⟩ (IsComplement.meet S-complement)

  -- ... |A₃⟨s⟩| = |S₃| = 6 ...
  product-order : 6 ≡ 6
  product-order = ∣NK∣≡∣G∣ ⟨ 𝔸₃ ⟩ ⟨ 𝕊 ⟩ (IsComplement.factors S-complement)

  -- ... |A₃| |⟨s⟩| = 3 · 2 = 6 ...
  orders : 3 * 2 ≡ 6
  orders = ∣N∣*∣K∣≡∣G∣ ⟨ 𝔸₃ ⟩ ⟨ 𝕊 ⟩ S-complement

  -- ... and |⟨s⟩| = |S₃ : A₃| = 2.
  complement-index : 2 ≡ 2
  complement-index = ∣K∣≡index ⟨ 𝔸₃ ⟩ ⟨ 𝕊 ⟩ S-complement

  -- ⟨rs⟩ is a complement to A₃, by the orders.
  RS-complement : IsComplement ⟨ 𝔸₃ ⟩ ⟨ ℝ𝕊 ⟩
  RS-complement = orders⇒complement ⟨ 𝔸₃ ⟩ ⟨ ℝ𝕊 ⟩
    (toWitness {a? = (⟨ 𝔸₃ ⟩ ∩ᵈ ⟨ ℝ𝕊 ⟩) ⊆? trivial} tt) refl

  -- ⟨s⟩ ⊆ N(⟨s⟩), both complements to A₃, so N(⟨s⟩) = ⟨s⟩.
  normalizer-complement : set ⟨ 𝕊 ⟩ ≐ set (normalizerGen 𝕊)
  normalizer-complement = complement-⊆⇒≐ ⟨ 𝔸₃ ⟩ ⟨ 𝕊 ⟩ (normalizerGen 𝕊)
    S-complement (toWitness {a? = isComplement? ⟨ 𝔸₃ ⟩ (normalizerGen 𝕊)} tt)
    (toWitness {a? = ⟨ 𝕊 ⟩ ⊆? normalizerGen 𝕊} tt)
```

#### Internal direct products: V₄ and ℤ/6

`V₄`, on `Fin 4` under the exclusive or of the two-bit codes, is the internal
direct product of `⟨a⟩` and `⟨b⟩` for the codes `a = 1` and `b = 2`, whose
product is 3: the two are normal and meet trivially, decided by `isDirect?`, so
`⟨a⟩⟨b⟩` is a normal subgroup of order `2 · 2`, the whole group, and the
isomorphism `⟨a⟩ × ⟨b⟩ ≅ ⟨a⟩⟨b⟩` sends `(a, b)` to 3.  `ℤ/6` is the internal
direct product of `⟨3⟩` and `⟨2⟩`, of orders 2 and 3, and `⟨2⟩` is a complement
to `⟨3⟩`, by the orders.

```agda
module V₄-direct where
  open Subgroups v4  using  ( set ; _∈?_ ; ∣_∣ ; _∙ᵈ_ )
  open Generated v4  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Notions v4    using  ( IsNormal )
  open Products v4   using  ( IsDirect ; isDirect? ; direct-commute
                            ; direct-permutes ; direct-normal ; ∣MN∣≡∣M∣*∣N∣
                            ; direct-unique ; direct-≅ ; product )

  -- ⟨a⟩ and ⟨b⟩, by their generators.
  𝔸 𝔹 : Generators
  𝔸 = mkGenerators (1F ∷ []) _
  𝔹 = mkGenerators (2F ∷ []) _

  -- They are normal and meet trivially.
  direct : IsDirect ⟨ 𝔸 ⟩ ⟨ 𝔹 ⟩
  direct = toWitness {a? = isDirect? ⟨ 𝔸 ⟩ ⟨ 𝔹 ⟩} tt

  -- a ∈ ⟨a⟩ ...
  a∈ : 1F ∈ set ⟨ 𝔸 ⟩
  a∈ = toWitness {a? = 1F ∈? ⟨ 𝔸 ⟩} tt

  -- ... and b ∈ ⟨b⟩.
  b∈ : 2F ∈ set ⟨ 𝔹 ⟩
  b∈ = toWitness {a? = 2F ∈? ⟨ 𝔹 ⟩} tt

  -- a b = b a = 3.
  commute : 3F ≡ 3F
  commute = direct-commute ⟨ 𝔸 ⟩ ⟨ 𝔹 ⟩ direct a∈ b∈

  -- ⟨a⟩⟨b⟩ is normal ...
  normal : IsNormal (DecSubset.set (⟨ 𝔸 ⟩ ∙ᵈ ⟨ 𝔹 ⟩))
  normal = direct-normal ⟨ 𝔸 ⟩ ⟨ 𝔹 ⟩ direct

  -- ... of order |⟨a⟩| |⟨b⟩| = 2 · 2 = 4 ...
  order-MN : 4 ≡ 2 * 2
  order-MN = ∣MN∣≡∣M∣*∣N∣ ⟨ 𝔸 ⟩ ⟨ 𝔹 ⟩ direct

  -- ... so the subgroup ⟨a⟩⟨b⟩ is V₄.
  order-product : ∣ product ⟨ 𝔸 ⟩ ⟨ 𝔹 ⟩ (direct-permutes ⟨ 𝔸 ⟩ ⟨ 𝔹 ⟩ direct) ∣
                ≡ FiniteGroup.order v4
  order-product = refl

  -- a b = a b, so a = a and b = b.
  unique : (1F ≡ 1F) × (2F ≡ 2F)
  unique = direct-unique ⟨ 𝔸 ⟩ ⟨ 𝔹 ⟩ direct a∈ b∈ a∈ b∈ refl

  -- The isomorphism ⟨a⟩ × ⟨b⟩ ≅ ⟨a⟩⟨b⟩ sends (a , b) to a b = 3.
  iso : proj₁ (Func.to (proj₁ (_≅_.to (direct-≅ ⟨ 𝔸 ⟩ ⟨ 𝔹 ⟩ direct)))
                       ((1F , a∈) , (2F , b∈)))
      ≡ 3F
  iso = refl

module ℤ₆-direct where
  open Subgroups z6  using  ( set ; _∈?_ )
  open Generated z6  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Notions z6    using  ( IsComplement )
  open Products z6   using  ( IsDirect ; isDirect? ; ∣MN∣≡∣M∣*∣N∣ ; direct-≅
                            ; orders⇒complement )

  -- ⟨3⟩, of order 2, and ⟨2⟩, of order 3.
  𝕋 𝔻 : Generators
  𝕋 = mkGenerators (3F ∷ []) _
  𝔻 = mkGenerators (2F ∷ []) _

  -- They are normal and meet trivially ...
  direct : IsDirect ⟨ 𝕋 ⟩ ⟨ 𝔻 ⟩
  direct = toWitness {a? = isDirect? ⟨ 𝕋 ⟩ ⟨ 𝔻 ⟩} tt

  -- ... so |⟨3⟩⟨2⟩| = 2 · 3 = 6 ...
  order-MN : 6 ≡ 2 * 3
  order-MN = ∣MN∣≡∣M∣*∣N∣ ⟨ 𝕋 ⟩ ⟨ 𝔻 ⟩ direct

  -- ... and ⟨2⟩ is a complement to ⟨3⟩, by the orders.
  complement : IsComplement ⟨ 𝕋 ⟩ ⟨ 𝔻 ⟩
  complement = orders⇒complement ⟨ 𝕋 ⟩ ⟨ 𝔻 ⟩
    (λ {x} → IsDirect.meet direct {x}) refl

  -- The isomorphism sends (3 , 2) to 3 + 2 = 5.
  iso : proj₁ (Func.to (proj₁ (_≅_.to (direct-≅ ⟨ 𝕋 ⟩ ⟨ 𝔻 ⟩ direct)))
                       ((3F , toWitness {a? = 3F ∈? ⟨ 𝕋 ⟩} tt) ,
                        (2F , toWitness {a? = 2F ∈? ⟨ 𝔻 ⟩} tt)))
      ≡ 5F
  iso = refl
```

#### Products and translates of decidable subsets

`Z = ⟨s⟩⟨rs⟩ = {e, r², s, rs}` is a decidable subset of `S₃` that is not a
subgroup, and `Z Z`, the product of decidable subsets, is `S₃`.  The translate
of `Z` by `r` is `r Z = {e, r, rs, r²s}`, of the size of `Z`, the bijection
`z ↦ r z` sending `s` to `rs`; it lies in `A₃ Z`, since `r ∈ A₃`, and `A₃ Z` is
`S₃`.

```agda
module S₃-translates where
  open S₃-decisions  using  ( 𝔸₃ ; 𝕊 )
  open S₃-products   using  ( ℝ𝕊 )
  open Subgroups s3  using  ( subset ; _∈?_ ; _∙ˢ_ ; _∙ᵈ_ )
  open Generated s3  using  ( ⟨_⟩ )
  open Products s3   using  ( translate ; translateᵈ ; translateᵈ-≐ ; Z↔yZ
                            ; ∣yZ∣≡∣Z∣ ; yZ⊆YZ )
  open Counting (FiniteGroup.finite s3)
    using  ( table ) renaming ( ∣_∣ to ∣_∣ˢ )

  -- Z = ⟨s⟩⟨rs⟩, as a decidable subset.
  Z : DecSubset (FiniteGroup.setoid s3) 0ℓ
  Z = ⟨ 𝕊 ⟩ ∙ᵈ ⟨ ℝ𝕊 ⟩

  -- Z Z = S₃.
  ZZ : ∣ Z ∙ˢ Z ∣ˢ ≡ 6
  ZZ = refl

  -- r Z = {e, r, rs, r²s} ...
  rZ : toList (table (translateᵈ 1F Z))
     ≡ true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ []
  rZ = refl

  -- ... the textbook's r Z ...
  rZ-textbook : DecSubset.set (translateᵈ 1F Z) ≐ translate 1F Z
  rZ-textbook = translateᵈ-≐ 1F Z

  -- ... of the size of Z, 4 ...
  rZ-size : 4 ≡ 4
  rZ-size = ∣yZ∣≡∣Z∣ 1F Z

  -- ... where z ↦ r z sends s to rs.
  r-s : proj₁ (Inverse.to  (Z↔yZ 1F Z)
                            (3F , toWitness {a? = DecSubset.decide Z 3F} tt))
      ≡ 4F
  r-s = refl

  -- r Z lies in A₃ Z ...
  rZ⊆A₃Z : DecSubset.set (translateᵈ 1F Z) ⊆ DecSubset.set (subset ⟨ 𝔸₃ ⟩ ∙ˢ Z)
  rZ⊆A₃Z = yZ⊆YZ (subset ⟨ 𝔸₃ ⟩) Z (toWitness {a? = 1F ∈? ⟨ 𝔸₃ ⟩} tt)

  -- ... which is S₃.
  A₃Z : ∣ subset ⟨ 𝔸₃ ⟩ ∙ˢ Z ∣ˢ ≡ 6
  A₃Z = refl
```
