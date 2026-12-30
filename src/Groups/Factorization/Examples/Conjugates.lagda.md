---
layout: default
file: "src/Groups/Factorization/Examples/Conjugates.lagda.md"
title: "Groups.Factorization.Examples.Conjugates module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Conjugates and overgroups of the factors of S₄, evaluated

This is the `Groups.Factorization.Examples.Conjugates` module of the
agda-groups library.

It evaluates the theorems of `Groups.Factorization.Basic` about the conjugates
and the overgroups of the factors on `S₄ = Sym(4)`
(`Groups.Permutations.Symmetric`, whose product `στ` applies `τ` first), with
the subgroups of `Groups.Factorization.Examples.Basic`: the stabilizer `G₀ ≅ S₃`
of the point 0, the cyclic group `C₃ = ⟨(0 1 2)⟩`, the dihedral group
`D₄ = ⟨(0 1 2 3), (0 2)⟩` and the alternating group `A₄`.  The conjugate `A^g`
is `g⁻¹ A g`, `Groups.Subgroups.Basic`'s `preimage g A`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Factorization.Examples.Conjugates where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true ; false )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Nat.Base                using  ( _≤_ )
open import Data.Product.Base            using  ( _,_ ; _×_ ; ∃-syntax )
open import Data.Vec.Base                using  ()
                                         renaming  ( [] to []ᵛ
                                                   ; _∷_ to infixr 5 _∷ᵛ_ )
open import Function.Bundles             using  ( Equivalence )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( does ; from-yes ; from-no )
open import Relation.Nullary.Negation    using  ( ¬_ )
open import Relation.Unary               using  ( _∉_ ; _⊆_ ; _≐_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Factorization.Basic     using  ( module Factorizations )
open import Groups.Finite.Subset           using  ( DecSubset )
open import Groups.Permutations.Symmetric  using  ( Perm ; fromImages ; Sym
                                                  ; _∙ₛ_ )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Generated     using  ( module Generated )
```
-->

#### The subgroups

```agda
module S₄-conjugates where
  open Generated (Sym 4)       using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Subgroups (Sym 4)       using  ( set ; ∣_∣ ; _∩ᵈ_ ; _∙ᵈ_ ; preimage
                                      ; _⊆?_ ; _∈?_ )
  open Factorizations (Sym 4)  using  ( Factors ; factors?
                                      ; ∣A∣*∣B∣≤∣G∣*∣A∩B∣ ; factors⇔orders
                                      ; common-conjugate
                                      ; factors-conjugates ; meet-conjugate
                                      ; factors-conjugate⇒whole
                                      ; factors⇒¬conjugate
                                      ; factors-overgroup ; dedekind-identity )

  -- (0 1 2 3), (0 1 2), (1 2 3), (1 2), (0 1), (0 2).
  c₄ c₃ c₃′ t₁₂ t₀₁ t₀₂ : Perm 4
  c₄   = fromImages (1F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ 0F ∷ᵛ []ᵛ) refl refl
  c₃   = fromImages (1F ∷ᵛ 2F ∷ᵛ 0F ∷ᵛ 3F ∷ᵛ []ᵛ) refl refl
  c₃′  = fromImages (0F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ 1F ∷ᵛ []ᵛ) refl refl
  t₁₂  = fromImages (0F ∷ᵛ 2F ∷ᵛ 1F ∷ᵛ 3F ∷ᵛ []ᵛ) refl refl
  t₀₁  = fromImages (1F ∷ᵛ 0F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ []ᵛ) refl refl
  t₀₂  = fromImages (2F ∷ᵛ 1F ∷ᵛ 0F ∷ᵛ 3F ∷ᵛ []ᵛ) refl refl

  opaque
    unfolding _∙ₛ_
    -- G₀, C₃, D₄ and A₄, with their certificates checked here.
    𝔾₀ ℂ₃ 𝔻₄ 𝔸₄ : Generators
    𝔾₀  = mkGenerators (c₃′ ∷ t₁₂ ∷ []) _
    ℂ₃  = mkGenerators (c₃ ∷ []) _
    𝔻₄  = mkGenerators (c₄ ∷ t₀₂ ∷ []) _
    𝔸₄  = mkGenerators (c₃ ∷ c₃′ ∷ []) _

  opaque
    unfolding _∙ₛ_ 𝔾₀
    -- S₄ = G₀ D₄ ...
    G₀D₄ : Factors (set ⟨ 𝔾₀ ⟩) (set ⟨ 𝔻₄ ⟩)
    G₀D₄ = from-yes (factors? ⟨ 𝔾₀ ⟩ ⟨ 𝔻₄ ⟩)

  opaque
    unfolding _∙ₛ_ G₀D₄
    -- ... and S₄ = C₃ D₄.
    C₃D₄ : Factors (set ⟨ ℂ₃ ⟩) (set ⟨ 𝔻₄ ⟩)
    C₃D₄ = from-yes (factors? ⟨ ℂ₃ ⟩ ⟨ 𝔻₄ ⟩)
```

#### Conjugates of the factors

From `S₄ = G₀ D₄`, one element `k` gives `G₀^(0 1) = G₀^k` and
`D₄^(0 1 2) = D₄^k`; so Dixon 9.7 gives `S₄ = G₀^(0 1) D₄^(0 1 2)`, and the
decider of the product agrees.  The meet `G₀^(0 1) ∩ D₄^(0 1 2)` is a conjugate
of `G₀ ∩ D₄`, so it has order 2.

```agda
  -- One element conjugates G₀ to G₀^(0 1) and D₄ to D₄^(0 1 2) ...
  G₀D₄-common :
    ∃[ k ] (  set (preimage t₀₁ ⟨ 𝔾₀ ⟩) ≐ set (preimage k ⟨ 𝔾₀ ⟩)
           ×  set (preimage c₃ ⟨ 𝔻₄ ⟩) ≐ set (preimage k ⟨ 𝔻₄ ⟩) )
  G₀D₄-common = common-conjugate ⟨ 𝔾₀ ⟩ ⟨ 𝔻₄ ⟩ G₀D₄ t₀₁ c₃

  -- S₄ = G₀^(0 1) D₄^(0 1 2) ...
  G₀D₄-conjugates :
    Factors (set (preimage t₀₁ ⟨ 𝔾₀ ⟩)) (set (preimage c₃ ⟨ 𝔻₄ ⟩))
  G₀D₄-conjugates = factors-conjugates ⟨ 𝔾₀ ⟩ ⟨ 𝔻₄ ⟩ G₀D₄ t₀₁ c₃

  opaque
    unfolding _∙ₛ_ C₃D₄
    -- ... as the decider says ...
    G₀D₄-conjugates-decided :
      does (factors? (preimage t₀₁ ⟨ 𝔾₀ ⟩) (preimage c₃ ⟨ 𝔻₄ ⟩)) ≡ true
    G₀D₄-conjugates-decided = refl

  -- ... the meet of the conjugates is a conjugate of G₀ ∩ D₄ ...
  G₀ᵍ∩D₄ʰ :
    ∃[ k ] (  set (preimage t₀₁ ⟨ 𝔾₀ ⟩ ∩ᵈ preimage c₃ ⟨ 𝔻₄ ⟩)
           ≐  set (preimage k (⟨ 𝔾₀ ⟩ ∩ᵈ ⟨ 𝔻₄ ⟩)) )
  G₀ᵍ∩D₄ʰ = meet-conjugate ⟨ 𝔾₀ ⟩ ⟨ 𝔻₄ ⟩ G₀D₄ t₀₁ c₃

  opaque
    unfolding _∙ₛ_ G₀D₄-conjugates-decided
    -- ... so it has the order of G₀ ∩ D₄.
    ∣G₀ᵍ∩D₄ʰ∣ :  ∣ preimage t₀₁ ⟨ 𝔾₀ ⟩ ∩ᵈ preimage c₃ ⟨ 𝔻₄ ⟩ ∣
                 ∷ ∣ ⟨ 𝔾₀ ⟩ ∩ᵈ ⟨ 𝔻₄ ⟩ ∣ ∷ []
                 ≡ 2 ∷ 2 ∷ []
    ∣G₀ᵍ∩D₄ʰ∣ = refl
```

#### No factorization by two conjugates

`G₁ = G₀^(0 1)`, the stabilizer of the point 1, is a conjugate of `G₀`, and
`(0 1)` lies outside `G₀`, so `S₄ ≠ G₀ G₁` (Kurzweil and Stellmacher, Exercise
1.1.5).  The decider agrees, and so does the order criterion (Dixon 9.T.1):
`|G₀| |G₁| = 36` is not `24 |G₀ ∩ G₁| = 48`.  The inequality `36 ≤ 48` is its
other half, which holds for every pair of subgroups.  Since `S₄ = G₀ D₄` and
`G₀` is proper, `D₄` is no conjugate of `G₀` (Dixon 9.8).

```agda
  opaque
    unfolding _∙ₛ_ ∣G₀ᵍ∩D₄ʰ∣
    -- (0 1) lies outside G₀ ...
    t₀₁∉G₀ : t₀₁ ∉ set ⟨ 𝔾₀ ⟩
    t₀₁∉G₀ = from-no (t₀₁ ∈? ⟨ 𝔾₀ ⟩)

  -- ... so S₄ ≠ G₀ G₀^(0 1) ...
  G₀G₁ : ¬ Factors (set ⟨ 𝔾₀ ⟩) (set (preimage t₀₁ ⟨ 𝔾₀ ⟩))
  G₀G₁ fac = t₀₁∉G₀ (factors-conjugate⇒whole ⟨ 𝔾₀ ⟩ t₀₁ fac t₀₁)

  opaque
    unfolding _∙ₛ_ t₀₁∉G₀
    -- ... as the decider says ...
    G₀G₁-decided : does (factors? ⟨ 𝔾₀ ⟩ (preimage t₀₁ ⟨ 𝔾₀ ⟩)) ≡ false
    G₀G₁-decided = refl

  opaque
    unfolding _∙ₛ_ G₀G₁-decided
    -- ... and so do the orders: |G₀| |G₁| = 36 is not |S₄| |G₀ ∩ G₁| = 48 ...
    G₀G₁-by-orders : ¬ Factors (set ⟨ 𝔾₀ ⟩) (set (preimage t₀₁ ⟨ 𝔾₀ ⟩))
    G₀G₁-by-orders fac =
      36≢48 (Equivalence.to (factors⇔orders ⟨ 𝔾₀ ⟩ (preimage t₀₁ ⟨ 𝔾₀ ⟩)) fac)
      where
      -- 36 is not 48.
      36≢48 : ¬ (36 ≡ 48)
      36≢48 ()

  opaque
    unfolding _∙ₛ_ G₀G₁-by-orders
    -- ... while |G₀| |G₁| ≤ |S₄| |G₀ ∩ G₁|, true of every pair, which Agda
    -- evaluates to 36 ≤ 48.
    G₀G₁-≤ : 36 ≤ 48
    G₀G₁-≤ = ∣A∣*∣B∣≤∣G∣*∣A∩B∣ ⟨ 𝔾₀ ⟩ (preimage t₀₁ ⟨ 𝔾₀ ⟩)

  -- D₄ is no conjugate of G₀.
  D₄≠G₀ᵍ : ∀ g → ¬ (set ⟨ 𝔻₄ ⟩ ≐ set (preimage g ⟨ 𝔾₀ ⟩))
  D₄≠G₀ᵍ = factors⇒¬conjugate ⟨ 𝔾₀ ⟩ ⟨ 𝔻₄ ⟩ G₀D₄ (t₀₁ , t₀₁∉G₀)
```

#### Overgroups of a factor

`S₄ = C₃ D₄`, and `C₃` lies in `A₄`, so `S₄ = A₄ D₄`, and `A₄ = C₃ (D₄ ∩ A₄)`
(Kurzweil and Stellmacher 1.1.11), where `D₄ ∩ A₄` is `V`, of order 4.

```agda
  opaque
    unfolding _∙ₛ_ G₀G₁-≤
    -- C₃ lies in A₄ ...
    C₃⊆A₄ : set ⟨ ℂ₃ ⟩ ⊆ set ⟨ 𝔸₄ ⟩
    C₃⊆A₄ {x} = from-yes (⟨ ℂ₃ ⟩ ⊆? ⟨ 𝔸₄ ⟩) {x}

  -- ... so S₄ = A₄ D₄ ...
  A₄D₄ : Factors (set ⟨ 𝔸₄ ⟩) (set ⟨ 𝔻₄ ⟩)
  A₄D₄ = factors-overgroup ⟨ ℂ₃ ⟩ ⟨ 𝔻₄ ⟩ ⟨ 𝔸₄ ⟩ C₃D₄ (λ {x} → C₃⊆A₄ {x})

  -- ... and A₄ = C₃ (D₄ ∩ A₄) ...
  A₄≐C₃[D₄∩A₄] : set ⟨ 𝔸₄ ⟩ ≐ DecSubset.set (⟨ ℂ₃ ⟩ ∙ᵈ (⟨ 𝔻₄ ⟩ ∩ᵈ ⟨ 𝔸₄ ⟩))
  A₄≐C₃[D₄∩A₄] =
    dedekind-identity ⟨ ℂ₃ ⟩ ⟨ 𝔻₄ ⟩ ⟨ 𝔸₄ ⟩ C₃D₄ (λ {x} → C₃⊆A₄ {x})

  opaque
    unfolding _∙ₛ_ C₃⊆A₄
    -- ... with |D₄ ∩ A₄| = 4.
    ∣D₄∩A₄∣ : ∣ ⟨ 𝔻₄ ⟩ ∩ᵈ ⟨ 𝔸₄ ⟩ ∣ ≡ 4
    ∣D₄∩A₄∣ = refl
```
