---
layout: default
file: "src/Groups/Factorization/Examples/Frattini.lagda.md"
title: "Groups.Factorization.Examples.Frattini module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### The Frattini argument in S₄, evaluated

This is the `Groups.Factorization.Examples.Frattini` module of the
agda-groups library.

It evaluates `Groups.Factorization.Frattini` on `S₄ = Sym(4)`
(`Groups.Permutations.Symmetric`, whose product `στ` applies `τ` first), with
the subgroups of `Groups.Factorization.Examples.Basic`: the cyclic groups
`C₄ = ⟨(0 1 2 3)⟩` and `C₃ = ⟨(0 1 2)⟩`, the Klein four-group `V` and the
alternating group `A₄`.  The normalizers are those of
`Groups.Subgroups.Generated`'s `normalizerGen`, the textbook predicate decided
by the generators.  The conjugate `X^g` is `g⁻¹ X g`, `Groups.Subgroups.Basic`'s
`preimage g X`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Factorization.Examples.Frattini where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( false )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Product.Base            using  ( _×_ ; ∃-syntax )
open import Data.Vec.Base                using  ()
                                         renaming  ( [] to []ᵛ
                                                   ; _∷_ to infixr 5 _∷ᵛ_ )
open import Function.Bundles             using  ( Equivalence )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( does ; from-yes ; from-no )
open import Relation.Nullary.Negation    using  ( ¬_ )
open import Relation.Unary               using  ( _∈_ ; _⊆_ ; _≐_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Factorization.Basic     using  ( module Factorizations )
open import Groups.Factorization.Frattini  using  ( module Frattini )
open import Groups.Permutations.Symmetric  using  ( Perm ; fromImages ; Sym
                                                  ; _∙ₛ_ )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Generated     using  ( module Generated )
```
-->

The normalizer of `C₃` in `S₄` has order 6, and `S₄ = N(C₃) A₄`; so every
conjugate of `C₃` in `S₄` is a conjugate by an element of `A₄` (Aschbacher
(6.3)).  The normalizer of `C₄` has order 8 and holds `V`, so `N(C₄) V` is
`N(C₄)`, not `S₄`; so, by the converse, some conjugate of `C₄` is no conjugate
by an element of `V`.

```agda
module S₄-frattini where
  open Generated (Sym 4)       using  ( Generators ; mkGenerators ; ⟨_⟩
                                      ; normalizerGen )
  open Subgroups (Sym 4)       using  ( set ; ∣_∣ ; preimage ; _⊆?_ )
  open Factorizations (Sym 4)  using  ( Factors ; factors? )
  open Frattini (Sym 4)        using  ( frattini-argument )

  -- (0 1 2 3), (0 1 2), (1 2 3), (0 1)(2 3), (0 2)(1 3).
  c₄ c₃ c₃′ v₁ v₂ : Perm 4
  c₄   = fromImages (1F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ 0F ∷ᵛ []ᵛ) refl refl
  c₃   = fromImages (1F ∷ᵛ 2F ∷ᵛ 0F ∷ᵛ 3F ∷ᵛ []ᵛ) refl refl
  c₃′  = fromImages (0F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ 1F ∷ᵛ []ᵛ) refl refl
  v₁   = fromImages (1F ∷ᵛ 0F ∷ᵛ 3F ∷ᵛ 2F ∷ᵛ []ᵛ) refl refl
  v₂   = fromImages (2F ∷ᵛ 3F ∷ᵛ 0F ∷ᵛ 1F ∷ᵛ []ᵛ) refl refl

  opaque
    unfolding _∙ₛ_
    -- C₄, C₃, V and A₄, with their certificates checked here.
    ℂ₄ ℂ₃ 𝕍 𝔸₄ : Generators
    ℂ₄  = mkGenerators (c₄ ∷ []) _
    ℂ₃  = mkGenerators (c₃ ∷ []) _
    𝕍   = mkGenerators (v₁ ∷ v₂ ∷ []) _
    𝔸₄  = mkGenerators (c₃ ∷ c₃′ ∷ []) _

  opaque
    unfolding _∙ₛ_ ℂ₄
    -- |N(C₃)| = 6 and |N(C₄)| = 8 ...
    normalizers : ∣ normalizerGen ℂ₃ ∣ ∷ ∣ normalizerGen ℂ₄ ∣ ∷ [] ≡ 6 ∷ 8 ∷ []
    normalizers = refl

  opaque
    unfolding _∙ₛ_ normalizers
    -- ... S₄ = N(C₃) A₄ ...
    N[C₃]A₄ : Factors (set (normalizerGen ℂ₃)) (set ⟨ 𝔸₄ ⟩)
    N[C₃]A₄ = from-yes (factors? (normalizerGen ℂ₃) ⟨ 𝔸₄ ⟩)

  -- ... so every conjugate of C₃ is one by an element of A₄ ...
  C₃-conjugates :
    ∀ g → ∃[ h ] (  h ∈ set ⟨ 𝔸₄ ⟩
                 ×  set (preimage g ⟨ ℂ₃ ⟩) ≐ set (preimage h ⟨ ℂ₃ ⟩) )
  C₃-conjugates = Equivalence.to (frattini-argument ⟨ ℂ₃ ⟩ ⟨ 𝔸₄ ⟩) N[C₃]A₄

  opaque
    unfolding _∙ₛ_ N[C₃]A₄
    -- ... while V lies in N(C₄) ...
    V⊆N[C₄] : set ⟨ 𝕍 ⟩ ⊆ set (normalizerGen ℂ₄)
    V⊆N[C₄] {x} = from-yes (⟨ 𝕍 ⟩ ⊆? normalizerGen ℂ₄) {x}

  opaque
    unfolding _∙ₛ_ V⊆N[C₄]
    -- ... so S₄ ≠ N(C₄) V ...
    N[C₄]V : does (factors? (normalizerGen ℂ₄) ⟨ 𝕍 ⟩) ≡ false
    N[C₄]V = refl

  opaque
    unfolding _∙ₛ_ N[C₄]V
    -- ... and some conjugate of C₄ is no conjugate by an element of V.
    C₄-not-by-V :
      ¬ (∀ g → ∃[ h ] (  h ∈ set ⟨ 𝕍 ⟩
                      ×  set (preimage g ⟨ ℂ₄ ⟩) ≐ set (preimage h ⟨ ℂ₄ ⟩) ))
    C₄-not-by-V c =
      from-no  (factors? (normalizerGen ℂ₄) ⟨ 𝕍 ⟩)
               (Equivalence.from (frattini-argument ⟨ ℂ₄ ⟩ ⟨ 𝕍 ⟩) c)
```
