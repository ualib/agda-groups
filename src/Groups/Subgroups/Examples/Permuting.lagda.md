---
layout: default
file: "src/Groups/Subgroups/Examples/Permuting.lagda.md"
title: "Groups.Subgroups.Examples.Permuting module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### Permuting subgroups that are not normal, evaluated

This is the `Groups.Subgroups.Examples.Permuting` module of the
agda-groups library.

It evaluates the case of `Groups.Subgroups.Products` that Sylow's third theorem
uses, a subgroup normalized by another, neither of them normal, on `A₅`
(`Groups.Examples.Small`).  The subgroups are
`Groups.Subgroups.Examples.Basic`'s `A₅`: the Sylow 2-subgroup `V = ⟨v₁, v₂⟩`,
the double transpositions that fix the point 4, with 1, and the Sylow 3-subgroup
`⟨t⟩`.  Neither is normal, decided by their generators; `t` normalizes `V`,
decided by `t` alone, so `V` and `⟨t⟩` permute, and the subgroup `V⟨t⟩` has
order `12 = 4 · 3 / 1`: it is the stabilizer `A₄` of the point 4.  The product
formula itself is checked on `S₃` by `Groups.Subgroups.Examples.Products`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Subgroups.Examples.Permuting where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base              using  ( false )
open import Data.List.Base              using  ( [] ; _∷_ )
open import Data.Unit.Base              using  ( tt )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable  using  ( does ; toWitness )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Alternating5
                                             using  ( a5 ; a5-t )
open import Groups.Subgroups.Basic           using  ( module Subgroups )
open import Groups.Subgroups.Examples.Basic  using  ( module A₅ )
open import Groups.Subgroups.Generated       using  ( module Generated )
open import Groups.Subgroups.Notions         using  ( module Notions )
open import Groups.Subgroups.Products        using  ( module Products )
```
-->

```agda
module A₅-permuting where
  open A₅            using  ( 𝔾₃ ; 𝕍 )
  open Subgroups a5  using  ( set )
  open Generated a5  using  ( ⟨_⟩ ; gen⊆? ; normalizerGen )
  open Notions a5    using  ( normalGen? )
  open Products a5   using  ( _permutes_ ; normalizes⇒permutes
                            ; ∣product∣≡∣HK∣ )

  -- Neither V nor ⟨t⟩ is normal.
  normality : does (normalGen? 𝕍) ∷ does (normalGen? 𝔾₃) ∷ []
            ≡ false ∷ false ∷ []
  normality = refl

  -- t normalizes V, so V and ⟨t⟩ permute.
  V⇄T : set ⟨ 𝕍 ⟩ permutes set ⟨ 𝔾₃ ⟩
  V⇄T = normalizes⇒permutes ⟨ 𝕍 ⟩ ⟨ 𝔾₃ ⟩
          (toWitness {a? = gen⊆? (a5-t ∷ []) (normalizerGen 𝕍)} tt)

  -- The subgroup V⟨t⟩ has order 12.
  order-VT : 12 ≡ 12
  order-VT = ∣product∣≡∣HK∣ ⟨ 𝕍 ⟩ ⟨ 𝔾₃ ⟩ V⇄T
```
