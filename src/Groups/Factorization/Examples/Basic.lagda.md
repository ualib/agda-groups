---
layout: default
file: "src/Groups/Factorization/Examples/Basic.lagda.md"
title: "Groups.Factorization.Examples.Basic module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Five factorizations of S₄, evaluated

This is the `Groups.Factorization.Examples.Basic` module of the
agda-groups library.

It decides five factorizations of `S₄ = Sym(4)`
(`Groups.Permutations.Symmetric`, whose product `στ` applies `τ` first) by two
proper subgroups, and evaluates the order criterion of
`Groups.Factorization.Basic` (Dixon 9.T.1) on them.  The subgroups are given by
generators (`Groups.Subgroups.Generated`), with their certificates checked here:
the stabilizer `G₀ ≅ S₃` of the point 0, the cyclic groups `C₄ = ⟨(0 1 2 3)⟩`,
`C₃ = ⟨(0 1 2)⟩` and `T = ⟨(0 1)⟩`, the Klein four-group
`V = ⟨(0 1)(2 3), (0 2)(1 3)⟩`, the dihedral group `D₄ = ⟨(0 1 2 3), (0 2)⟩` and
the alternating group `A₄ = ⟨(0 1 2), (1 2 3)⟩`.  Each check is a named
definition, so that `--profile=definitions` reports its time; a factorization
that a theorem needs is supplied by its decider, `factors?`, through
agda-stdlib's `from-yes`.  The checks compare lists of numbers, not tuples: a
tuple of computed numbers on the left of `≡ (6 , 4 , ...)` ran past five
minutes, and the same list checks in under 0.1 s.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Factorization.Examples.Basic where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Nat.Base                using  ( _*_ )
open import Data.Vec.Base                using  ()
                                         renaming  ( [] to []ᵛ
                                                   ; _∷_ to infixr 5 _∷ᵛ_ )
open import Function.Bundles             using  ( Equivalence )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( from-yes )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Factorization.Basic     using  ( module Factorizations )
open import Groups.Permutations.Symmetric  using  ( Perm ; fromImages ; Sym
                                                  ; _∙ₛ_ )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Generated     using  ( module Generated )
```
-->

#### The subgroups

```agda
module S₄-factorizations where
  open Generated (Sym 4)       using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Subgroups (Sym 4)       using  ( set ; ∣_∣ ; _∩ᵈ_ )
  open Factorizations (Sym 4)  using  ( Factors ; factors? ; factors⇔orders )

  -- (0 1 2 3), (0 1 2), (1 2 3), (1 2), (0 1), (0 2), (0 1)(2 3), (0 2)(1 3).
  c₄ c₃ c₃′ t₁₂ t₀₁ t₀₂ v₁ v₂ : Perm 4
  c₄   = fromImages (1F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ 0F ∷ᵛ []ᵛ) refl refl
  c₃   = fromImages (1F ∷ᵛ 2F ∷ᵛ 0F ∷ᵛ 3F ∷ᵛ []ᵛ) refl refl
  c₃′  = fromImages (0F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ 1F ∷ᵛ []ᵛ) refl refl
  t₁₂  = fromImages (0F ∷ᵛ 2F ∷ᵛ 1F ∷ᵛ 3F ∷ᵛ []ᵛ) refl refl
  t₀₁  = fromImages (1F ∷ᵛ 0F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ []ᵛ) refl refl
  t₀₂  = fromImages (2F ∷ᵛ 1F ∷ᵛ 0F ∷ᵛ 3F ∷ᵛ []ᵛ) refl refl
  v₁   = fromImages (1F ∷ᵛ 0F ∷ᵛ 3F ∷ᵛ 2F ∷ᵛ []ᵛ) refl refl
  v₂   = fromImages (2F ∷ᵛ 3F ∷ᵛ 0F ∷ᵛ 1F ∷ᵛ []ᵛ) refl refl

  opaque
    unfolding _∙ₛ_
    -- G₀, C₄, C₃, T, V, D₄ and A₄, with their certificates checked here.
    𝔾₀ ℂ₄ ℂ₃ 𝕋 𝕍 𝔻₄ 𝔸₄ : Generators
    𝔾₀  = mkGenerators (c₃′ ∷ t₁₂ ∷ []) _
    ℂ₄  = mkGenerators (c₄ ∷ []) _
    ℂ₃  = mkGenerators (c₃ ∷ []) _
    𝕋   = mkGenerators (t₀₁ ∷ []) _
    𝕍   = mkGenerators (v₁ ∷ v₂ ∷ []) _
    𝔻₄  = mkGenerators (c₄ ∷ t₀₂ ∷ []) _
    𝔸₄  = mkGenerators (c₃ ∷ c₃′ ∷ []) _

  opaque
    unfolding _∙ₛ_ 𝔾₀
    -- Their orders.
    orders :  ∣ ⟨ 𝔾₀ ⟩ ∣ ∷ ∣ ⟨ ℂ₄ ⟩ ∣ ∷ ∣ ⟨ ℂ₃ ⟩ ∣ ∷ ∣ ⟨ 𝕋 ⟩ ∣ ∷ ∣ ⟨ 𝕍 ⟩ ∣
              ∷ ∣ ⟨ 𝔻₄ ⟩ ∣ ∷ ∣ ⟨ 𝔸₄ ⟩ ∣ ∷ []
              ≡ 6 ∷ 4 ∷ 3 ∷ 2 ∷ 4 ∷ 8 ∷ 12 ∷ []
    orders = refl
```

#### Five factorizations, and the order criterion

`S₄ = G₀ C₄ = G₀ V = G₀ D₄ = A₄ T = C₃ D₄`, each decided by `factors?`.  The
order criterion (Dixon 9.T.1), applied to `S₄ = G₀ D₄`, gives
`|G₀| |D₄| = 24 |G₀ ∩ D₄|`, that is, `6 · 8 = 24 · 2`.  The meets of the five
pairs have orders 1, 1, 2, 1 and 1, so the orders above give
`|A| |B| = 24 |A ∩ B|` for the other four pairs too.  Conversely, the orders
alone give a factorization: `6 · 4 = 24 · 1` gives `S₄ = G₀ C₄` again, without
the decider.

```agda
  opaque
    unfolding _∙ₛ_ orders
    -- S₄ = G₀ C₄ ...
    G₀C₄ : Factors (set ⟨ 𝔾₀ ⟩) (set ⟨ ℂ₄ ⟩)
    G₀C₄ = from-yes (factors? ⟨ 𝔾₀ ⟩ ⟨ ℂ₄ ⟩)

  opaque
    unfolding _∙ₛ_ G₀C₄
    -- ... S₄ = G₀ V ...
    G₀V : Factors (set ⟨ 𝔾₀ ⟩) (set ⟨ 𝕍 ⟩)
    G₀V = from-yes (factors? ⟨ 𝔾₀ ⟩ ⟨ 𝕍 ⟩)

  opaque
    unfolding _∙ₛ_ G₀V
    -- ... S₄ = G₀ D₄ ...
    G₀D₄ : Factors (set ⟨ 𝔾₀ ⟩) (set ⟨ 𝔻₄ ⟩)
    G₀D₄ = from-yes (factors? ⟨ 𝔾₀ ⟩ ⟨ 𝔻₄ ⟩)

  opaque
    unfolding _∙ₛ_ G₀D₄
    -- ... S₄ = A₄ T ...
    A₄T : Factors (set ⟨ 𝔸₄ ⟩) (set ⟨ 𝕋 ⟩)
    A₄T = from-yes (factors? ⟨ 𝔸₄ ⟩ ⟨ 𝕋 ⟩)

  opaque
    unfolding _∙ₛ_ A₄T
    -- ... and S₄ = C₃ D₄.
    C₃D₄ : Factors (set ⟨ ℂ₃ ⟩) (set ⟨ 𝔻₄ ⟩)
    C₃D₄ = from-yes (factors? ⟨ ℂ₃ ⟩ ⟨ 𝔻₄ ⟩)

  -- The order criterion for G₀ D₄: |G₀| |D₄| = |S₄| |G₀ ∩ D₄| ...
  G₀D₄-orders : ∣ ⟨ 𝔾₀ ⟩ ∣ * ∣ ⟨ 𝔻₄ ⟩ ∣ ≡ 24 * ∣ ⟨ 𝔾₀ ⟩ ∩ᵈ ⟨ 𝔻₄ ⟩ ∣
  G₀D₄-orders = Equivalence.to (factors⇔orders ⟨ 𝔾₀ ⟩ ⟨ 𝔻₄ ⟩) G₀D₄

  opaque
    unfolding _∙ₛ_ C₃D₄
    -- ... and the meets of the five pairs have orders 1, 1, 2, 1 and 1.
    meets :  ∣ ⟨ 𝔾₀ ⟩ ∩ᵈ ⟨ ℂ₄ ⟩ ∣ ∷ ∣ ⟨ 𝔾₀ ⟩ ∩ᵈ ⟨ 𝕍 ⟩ ∣ ∷ ∣ ⟨ 𝔾₀ ⟩ ∩ᵈ ⟨ 𝔻₄ ⟩ ∣
             ∷ ∣ ⟨ 𝔸₄ ⟩ ∩ᵈ ⟨ 𝕋 ⟩ ∣ ∷ ∣ ⟨ ℂ₃ ⟩ ∩ᵈ ⟨ 𝔻₄ ⟩ ∣ ∷ []
             ≡ 1 ∷ 1 ∷ 2 ∷ 1 ∷ 1 ∷ []
    meets = refl

  opaque
    unfolding _∙ₛ_ meets
    -- Conversely, |G₀| |C₄| = |S₄| |G₀ ∩ C₄|, computed, gives S₄ = G₀ C₄.
    G₀C₄-by-orders : Factors (set ⟨ 𝔾₀ ⟩) (set ⟨ ℂ₄ ⟩)
    G₀C₄-by-orders = Equivalence.from (factors⇔orders ⟨ 𝔾₀ ⟩ ⟨ ℂ₄ ⟩) refl
```
