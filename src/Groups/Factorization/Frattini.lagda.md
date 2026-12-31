---
layout: default
file: "src/Groups/Factorization/Frattini.lagda.md"
title: "Groups.Factorization.Frattini module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### The Frattini argument

This is the `Groups.Factorization.Frattini` module of the agda-groups
library.

The Frattini argument, after Aschbacher (6.3): for subgroups `X` and `H` of a
finite group `G`, `G = N_G(X) H` exactly when every conjugate `X^g` of `X` by an
element of `G` is a conjugate `X^h` by an element `h` of `H`.  Here
`X^g = g⁻¹ X g` is Aschbacher's conjugate, `Groups.Subgroups.Basic`'s
`preimage g X`, and `X^g = X^h` is `Groups.Permutations.Actions`'
`SameConjugate X g h`.  Aschbacher takes `H` normal and `X` any subset of `H`,
and writes `G = H N_G(X)`.  Here `H` is any subgroup, since neither of his
hypotheses on `H` is needed for the factorization, and `Factors-sym` gives the
other order; but `X` is a subgroup, since `preimage` and `normalizer` take one.
His second sentence, that `H` has `|G : H N_G(X)|` orbits of equal length on the
conjugates of `X`, is not stated here.  The proof is the two directions of
`Groups.Permutations.Actions`' `sameConjugate⇔`: `X^g = X^h` exactly when
`g h⁻¹` normalizes `X`, that is, when `g` lies in `N_G(X) h`.

Its best-known case, `G = N_G(P) N` for `N` normal and `P` a Sylow p-subgroup of
`N` (Aschbacher (6.2); Gorenstein 1.3.7; Isaacs 1.13; Kurzweil and Stellmacher
3.2.7; Rotman 4.18), follows from it with Sylow's second theorem applied in `N`,
and belongs with that theorem.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Factorization.Frattini where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Product.Base            using  ( _,_ ; _×_ ; ∃-syntax )
open import Function.Bundles             using  ( _⇔_ ; mk⇔ )
open import Level                        using  ( Level )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Unary               using  ( _∈_ )

import Algebra.Properties.Group as GroupProperties

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group  using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Complements
                                     using  ( module Complements )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; DecSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group           using  ( FiniteGroup )
open import Groups.Permutations.Actions   using  ( module Actions )
open import Groups.Subgroups.Basic        using  ( module Subgroups )

private variable α ρ : Level
```
-->

Everything below is about one finite group `𝔾`, the parameter of the module
`Frattini`.

<!--
```agda
module Frattini (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾   using ( setoid )
  open Setoid setoid   using ( _≈_ )
                       renaming  ( refl to ≈refl ; sym to ≈sym
                                 ; trans to ≈trans )
  open Group-Op 𝒢      using ( _∙_ ; _⁻¹ ; ∙-cong )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using ( //-rightDividesˡ ; //-rightDividesʳ )
  open Complements 𝒢   using ( Factors )
  open Subgroups 𝔾     using ( set ; isSubgroup ; normalizer )
  open Actions 𝔾       using  ( SameConjugate ; normalizes⇒sameConjugate
                              ; sameConjugate⇒normalizes )

  private variable ℓ ℓ′ : Level
```
-->

If `g = n h` with `n` in `N_G(X)` and `h` in `H`, then `g h⁻¹ = n` normalizes
`X`, so `X^g = X^h`.  Conversely, if `X^g = X^h` with `h` in `H`, then `g h⁻¹`
lies in `N_G(X)`, and `g = (g h⁻¹) h`.

```agda
  module _ (X : DecSubgroup 𝒢 ℓ) (H : DecSubgroup 𝒢 ℓ′) where
    private
      module N = IsSubgroup (isSubgroup (normalizer X))

    -- The Frattini argument (Aschbacher (6.3)): G = N_G(X) H exactly when
    -- every conjugate of X is a conjugate by an element of H.
    frattini-argument :
      Factors (set (normalizer X)) (set H)
        ⇔ (∀ g → ∃[ h ] (h ∈ set H × SameConjugate X g h))
    frattini-argument = mk⇔ to from
      where
      -- Every conjugate of X by an element of G is one by an element of H.
      Conjugates : _
      Conjugates =
        ∀ g → ∃[ h ] (h ∈ set H × SameConjugate X g h)

      -- g = n h gives g h⁻¹ = n.
      gh⁻¹≈n : ∀ {g n h} → g ≈ n ∙ h → g ∙ h ⁻¹ ≈ n
      gh⁻¹≈n {g} {n} {h} g≈nh =
        ≈trans (∙-cong g≈nh ≈refl) (//-rightDividesʳ h n)

      to : Factors (set (normalizer X)) (set H) → Conjugates
      to fac g with fac g
      ... | n , h , n∈N , h∈H , g≈nh =
        h , h∈H ,
        normalizes⇒sameConjugate X g h (N.respects (≈sym (gh⁻¹≈n g≈nh)) n∈N)

      from : Conjugates → Factors (set (normalizer X)) (set H)
      from conj g with conj g
      ... | h , h∈H , s =
        g ∙ h ⁻¹ , h , sameConjugate⇒normalizes X g h s , h∈H ,
        ≈sym (//-rightDividesˡ h g)
```
