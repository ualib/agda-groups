---
layout: default
file: "src/Groups/Subgroups/Examples/Normalizers.lagda.md"
title: "Groups.Subgroups.Examples.Normalizers module"
date: "2026-12-07"
author: "the agda-groups development team"
---

### Normalizers, centralizers and the center, evaluated

This is the `Groups.Subgroups.Examples.Normalizers` module of the
agda-groups library.

It evaluates `Groups.Subgroups.Normalizers` on `S₃` and `V₄`
(`Groups.Examples.Small`), and applies each of its theorems.  Each check is a
named definition proved by `refl`, or by a theorem whose instance Agda reduces
to numbers, so that `--profile=definitions` reports its time.  A membership or a
normality that a theorem needs is supplied by its decider, through agda-stdlib's
`from-yes`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Subgroups.Examples.Normalizers where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true ; false )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F ; 4F ; 5F )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Product.Base            using  ( _,_ ; proj₁ )
open import Data.Unit.Base               using  ( tt )
open import Function.Base                using  ( id )
open import Function.Bundles             using  ( Equivalence )
open import Level                        using  ( 0ℓ ; lift )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( does ; from-yes )
open import Relation.Unary               using  ( _∈_ ; _⊆_ ; _≐_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic
                                     using  ( module Group-Op )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.KleinFour   using  ( v4 )
open import Groups.Examples.Small.Symmetric3  using  ( s3 )
open import Groups.Finite.Group               using  ( FiniteGroup )
open import Groups.Finite.Subset              using  ( module Counting )
open import Groups.Subgroups.Basic            using  ( module Subgroups )
open import Groups.Subgroups.Generated        using  ( module Generated )
open import Groups.Subgroups.Group            using  ( module AsGroup )
open import Groups.Subgroups.Normalizers      using  ( module Normalizers )
open import Groups.Subgroups.Notions          using  ( module Notions )

open Equivalence using ( to )
```
-->

#### S₃

In `S₃`, encoded as `e`, `r`, `r²`, `s`, `rs`, `r²s` on 0 to 5, take `⟨s⟩` and
`A₃ = ⟨r⟩`, by generators.  The acceptance check is the first: the center of
`S₃` is trivial, holding `e` and not `r`.  The centralizers of the six elements
have orders 6, 3, 3, 2, 2, 2, by one comparison each, and `C(r)` has order 3 as
the centralizer of the singleton `{r}` too.  The conjugates of `⟨s⟩` by `r` have
order 2.  The normalizer decided by one inclusion is `⟨s⟩` for `⟨s⟩` and `S₃`
for `A₃`, as the textbook decider says (`Groups.Subgroups.Examples.Basic`).

```agda
module S₃-normalizers where
  open Subgroups s3    using  ( set ; isSubgroup ; subset ; ∣_∣ ; _∈?_ ; _⊆?_
                              ; whole ; preimage ; conjugateᵈ ; normalizer
                              ; centralizer )
  open Generated s3    using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Notions s3      using  ( normal? ; normalGen? ; IsNormal )
  open AsGroup s3      using  ( asGroup ; restrict )
  open Normalizers s3  using  ( ∣preimage∣≡∣H∣ ; ∣conjugateᵈ∣≡∣H∣
                              ; conj⊆⇒normalizes ; preimage⊆⇒normalizes
                              ; Normalizes⇔⊆ ; normalizes⊆? ; normalizer⊆
                              ; H⊆N[H] ; normal-in-normalizer
                              ; normalizer-largest ; normal⇔G⊆N[H] ; singleton
                              ; centralizerᵉ ; centralizerᵉ-≐ ; center
                              ; ∈center⇔ ; center-normal ; center-abelian
                              ; center⊆centralizerᵉ )
  open Counting (FiniteGroup.finite s3)  using  () renaming ( ∣_∣ to ∣_∣ˢ )
  open Conjugate (FiniteGroup.group s3)  using  ( conjugate-syntax )

  -- ⟨s⟩ and A₃ = ⟨r⟩, by generators.
  𝕊 𝔸₃ : Generators
  𝕊   = mkGenerators (3F ∷ []) _
  𝔸₃  = mkGenerators (1F ∷ []) _

  -- The center of S₃ is trivial: it holds e and not r.
  center-S₃ : ∣ center ∣ ∷ [] ≡ 1 ∷ []
  center-S₃ = refl

  -- ... e is central, and r is not.
  central : does (0F ∈? center) ∷ does (1F ∈? center) ∷ [] ≡ true ∷ false ∷ []
  central = refl

  -- The orders of the centralizers of e, r, r², s, rs and r²s.
  centralizers :  ∣ centralizerᵉ 0F ∣ ∷ ∣ centralizerᵉ 1F ∣
                  ∷ ∣ centralizerᵉ 2F ∣ ∷ ∣ centralizerᵉ 3F ∣
                  ∷ ∣ centralizerᵉ 4F ∣ ∷ ∣ centralizerᵉ 5F ∣ ∷ []
               ≡ 6 ∷ 3 ∷ 3 ∷ 2 ∷ 2 ∷ 2 ∷ []
  centralizers = refl

  -- The singleton {s} has one element ...
  singleton-s : ∣ singleton 3F ∣ˢ ≡ 1
  singleton-s = refl

  -- ... and the centralizer of {r} has order 3, the same subgroup as C(r).
  C-singleton-r : ∣ centralizer (singleton 1F) ∣ ≡ 3
  C-singleton-r = refl

  -- C(r) is the centralizer of {r}.
  C[r]-≐ : set (centralizerᵉ 1F) ≐ set (centralizer (singleton 1F))
  C[r]-≐ = centralizerᵉ-≐ 1F

  -- r⁻¹ ⟨s⟩ r and r ⟨s⟩ r⁻¹ have the order of ⟨s⟩, 2.
  conjugate-orders : 2 ≡ 2
  conjugate-orders = ∣preimage∣≡∣H∣ 1F ⟨ 𝕊 ⟩

  -- ... the second.
  conjugate-orders′ : 2 ≡ 2
  conjugate-orders′ = ∣conjugateᵈ∣≡∣H∣ 1F ⟨ 𝕊 ⟩

  -- r does not normalize ⟨s⟩, and s does, by one inclusion.
  one-inclusion :  does (normalizes⊆? ⟨ 𝕊 ⟩ 1F) ∷ does (normalizes⊆? ⟨ 𝕊 ⟩ 3F)
                   ∷ []
                ≡ false ∷ true ∷ []
  one-inclusion = refl

  -- N(⟨s⟩) = ⟨s⟩ and N(A₃) = S₃, decided by one inclusion.
  normalizers : ∣ normalizer⊆ ⟨ 𝕊 ⟩ ∣ ∷ ∣ normalizer⊆ ⟨ 𝔸₃ ⟩ ∣ ∷ [] ≡ 2 ∷ 6 ∷ []
  normalizers = refl
```

The theorems, applied.  `A₃` is normal, by its generators; so conjugation by `s`
maps `A₃` into `A₃`, and `s` normalizes `A₃` by that one inclusion, and by the
inclusion `s⁻¹ A₃ s ⊆ A₃` that `A₃`'s decider decides; `A₃` is normal in `S₃` as
`N(A₃)` holds every element; `S₃`, which holds `A₃` with `A₃` normal in it, lies
in `N(A₃)`; and `⟨s⟩` lies in `N(⟨s⟩)` and is normal in it.

```agda
  -- A₃ is normal.
  A₃-normal : IsNormal (set ⟨ 𝔸₃ ⟩)
  A₃-normal = from-yes (normalGen? 𝔸₃)

  -- s normalizes A₃, from s A₃ s⁻¹ ⊆ A₃ ...
  s-normalizes : Subgroups.Normalizes s3 ⟨ 𝔸₃ ⟩ 3F
  s-normalizes = conj⊆⇒normalizes ⟨ 𝔸₃ ⟩ 3F (λ {x} → A₃-normal 3F {x})

  -- ... and from s⁻¹ A₃ s ⊆ A₃.
  s-normalizes′ : Subgroups.Normalizes s3 ⟨ 𝔸₃ ⟩ 3F
  s-normalizes′ =
    preimage⊆⇒normalizes ⟨ 𝔸₃ ⟩ 3F
      (λ {x} → from-yes (preimage 3F ⟨ 𝔸₃ ⟩ ⊆? ⟨ 𝔸₃ ⟩) {x})

  -- s ⟨s⟩ s⁻¹ ⊆ ⟨s⟩, the textbook's conjugate.
  s⟨s⟩s⁻¹⊆⟨s⟩ : [ set ⟨ 𝕊 ⟩ ]^ 3F ⊆ set ⟨ 𝕊 ⟩
  s⟨s⟩s⁻¹⊆⟨s⟩ = to (Normalizes⇔⊆ ⟨ 𝕊 ⟩ 3F) (from-yes (normalizes⊆? ⟨ 𝕊 ⟩ 3F))

  -- N(A₃) holds every element.
  G⊆N[A₃] : ∀ g → g ∈ set (normalizer ⟨ 𝔸₃ ⟩)
  G⊆N[A₃] = to (normal⇔G⊆N[H] ⟨ 𝔸₃ ⟩) A₃-normal

  -- A₃ is normal in S₃ taken as a group ...
  A₃◁S₃ : Conjugate.IsNormal  (asGroup (whole 0ℓ))
                              (restrict (whole 0ℓ) ⟨ 𝔸₃ ⟩ .proj₁ .proj₁)
  A₃◁S₃ (g , _) {x , _} x∈A₃ = A₃-normal g {x} x∈A₃

  -- ... so S₃ lies in N(A₃).
  S₃⊆N[A₃] : set (whole 0ℓ) ⊆ set (normalizer ⟨ 𝔸₃ ⟩)
  S₃⊆N[A₃] {g} =
    normalizer-largest  ⟨ 𝔸₃ ⟩ (whole 0ℓ) (λ {x} _ → lift tt)
                        (λ h {x} → A₃◁S₃ h {x}) {g}

  -- ⟨s⟩ lies in N(⟨s⟩) ...
  ⟨s⟩⊆N[⟨s⟩] : set ⟨ 𝕊 ⟩ ⊆ set (normalizer ⟨ 𝕊 ⟩)
  ⟨s⟩⊆N[⟨s⟩] = H⊆N[H] ⟨ 𝕊 ⟩

  -- ... and is normal in it.
  ⟨s⟩◁N[⟨s⟩] :
    Conjugate.IsNormal (asGroup (normalizer ⟨ 𝕊 ⟩))
                       (restrict (normalizer ⟨ 𝕊 ⟩) ⟨ 𝕊 ⟩ .proj₁ .proj₁)
  ⟨s⟩◁N[⟨s⟩] = normal-in-normalizer ⟨ 𝕊 ⟩
```

The center's theorems: `Z(S₃)` is normal, by its theorem and by the decider of
`Groups.Subgroups.Notions`; it is abelian; and it lies in `C(r)`.

```agda
  -- Z(S₃) is normal, by the theorem and by the decider ...
  center-normality : does (normal? center) ≡ true
  center-normality = refl

  -- ... the theorem's proof.
  Z◁S₃ : IsNormal (set center)
  Z◁S₃ = center-normal

  -- Z(S₃) is abelian ...
  Z-abelian : Notions.Abelian s3 center
  Z-abelian = center-abelian

  -- ... and lies in C(r).
  Z⊆C[r] : set center ⊆ set (centralizerᵉ 1F)
  Z⊆C[r] = center⊆centralizerᵉ 1F
```

#### V₄

`V₄` is abelian, so its center is `V₄`, of order 4, by the theorem and by
evaluation; and its identity commutes with every element.

```agda
module V₄-center where
  open Group-Op (FiniteGroup.group v4)  using  ( _∙_ )
  open Setoid (FiniteGroup.setoid v4)   using  ( _≈_ )
  open Subgroups v4    using  ( ∣_∣ ; _∈?_ ; set )
  open Notions v4      using  ( isAbelian? )
  open Normalizers v4  using  ( center ; ∈center⇔ ; abelian⇔G⊆Z )

  -- Z(V₄) = V₄.
  center-V₄ : ∣ center ∣ ≡ 4
  center-V₄ = refl

  -- Every element is central, since V₄ is abelian.
  all-central : ∀ g → g ∈ set center
  all-central = to abelian⇔G⊆Z (from-yes isAbelian?)

  -- The identity commutes with every element.
  e-commutes : ∀ x → 0F ∙ x ≈ x ∙ 0F
  e-commutes = to (∈center⇔ 0F) (from-yes (0F ∈? center))
```
