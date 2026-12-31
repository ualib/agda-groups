---
layout: default
file: "src/Groups/Permutations/Examples/Primitivity.lagda.md"
title: "Groups.Permutations.Examples.Primitivity module"
date: "2026-12-04"
author: "the agda-groups development team"
---

### S₄ on four points, evaluated

This is the `Groups.Permutations.Examples.Primitivity` module of the
agda-groups library.

It evaluates Cameron's Theorem 1.7 and Aschbacher (5.20) from
`Groups.Permutations.Primitivity` on `S₄ = Sym(4)` acting on the points 0 to 3
by `i · σ = σ⁻¹(i)` (`Groups.Permutations.Actions`' `natural`), which is
2-transitive (`Groups.Permutations.Examples.Pairs`).  Each check is a named
definition, so that `--profile=definitions` reports its time; a decision that a
theorem needs is supplied by its decider, through agda-stdlib's `from-yes`, as
in `Groups.Permutations.Examples.Pairs`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.Primitivity where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true ; false )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F )
open import Data.Fin.Properties          using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ )
open import Data.Sum.Base                using  ( [_,_]′ )
open import Data.Unit.Base               using  ( tt )
open import Data.Vec.Base                using  ()
                                         renaming  ( [] to []ᵛ
                                                   ; _∷_ to infixr 5 _∷ᵛ_ )
open import Function.Bundles             using  ( Equivalence ; _⇔_ )
open import Level                        using  ( 0ℓ ; lift )
                                         renaming ( suc to lsuc )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( does ; from-yes )
open import Relation.Nullary.Negation    using  ( ¬_ )
open import Relation.Unary               using  ( _∈_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Setoid           using  ( Finᶠ )
open import Groups.Finite.Subset           using  ( DecSubset )
open import Groups.Permutations.Actions    using  ( natural ; module Actions )
open import Groups.Permutations.Orbits     using  ( module OrbitsBy )
open import Groups.Permutations.Pairs      using  ( module Pairs )
open import Groups.Permutations.Primitivity
                                           using  ( module Primitivity )
open import Groups.Permutations.Symmetric  using  ( Perm ; images ; fromImages
                                                  ; Sym ; _∙ₛ_ )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Generated     using  ( module Generated )
open import Groups.Subgroups.Notions       using  ( module Notions )
```
-->

#### Primitivity

`S₄` is primitive, by Cameron's Theorem 1.7(a), at any level, so it is not
imprimitive.  `G₀` is maximal, by 1.7(c) (Aschbacher (5.19)), since `S₄` has a
point other than 0, and `(0 1)`, the element that carries 0 to 1, lies outside
it; and the whole group, between `G₀` and `S₄`, is `S₄`, not `G₀`.  Conversely,
the maximality of `G₀` gives primitivity again.

```agda
module S₄-primitive where
  open Pairs (natural 4) (Finᶠ 4) _≟ᶠ_
    using  ( 2-Transitive ; 2-transitive? ; 2-transitive⇒transitive )
  open OrbitsBy (natural 4) (Finᶠ 4) _≟ᶠ_  using  ( Transitive )
  open Primitivity (natural 4) (Finᶠ 4) _≟ᶠ_
    using  ( Primitive ; Imprimitive ; primitive⇔ ; primitive-relevel
           ; 2-transitive⇒primitive ; primitive⇒maximal ; maximal⇒primitive
           ; primitive⇔maximal )
  open OrbitsBy (natural 4) (Finᶠ 4) _≟ᶠ_  using  ( stabilizer )
  open Notions (Sym 4)                      using  ( Maximal )
  open Subgroups (Sym 4)                    using  ( whole )

  -- S₄ is 2-transitive, by the search ...
  t : 2-Transitive
  t = from-yes 2-transitive?

  -- ... so transitive ...
  tr : Transitive
  tr = 2-transitive⇒transitive t

  -- ... and primitive (Cameron's Theorem 1.7(a)) ...
  prim : Primitive 0ℓ
  prim = 2-transitive⇒primitive t

  -- ... at any level ...
  prim₁ : Primitive (lsuc 0ℓ)
  prim₁ = primitive-relevel prim

  -- ... so it is not imprimitive.
  not-imprimitive : ¬ Imprimitive 0ℓ
  not-imprimitive = proj₂ (Equivalence.to primitive⇔ prim)

  -- G₀ is maximal (Cameron's Theorem 1.7(c), Aschbacher (5.19)) ...
  G₀-maximal : Maximal 0ℓ (stabilizer 0F)
  G₀-maximal = primitive⇒maximal 0F prim (1F , λ ())

  opaque
    unfolding _∙ₛ_
    -- ... proper, (0 1), images 1, 0, 2, 3, lying outside it ...
    outside-G₀ : images (proj₁ (proj₁ G₀-maximal)) ≡ 1F ∷ᵛ 0F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ []ᵛ
    outside-G₀ = refl

  -- ... and the whole group, between G₀ and S₄, is S₄.
  whole-is-S₄ :  [ (λ _ → false) , (λ _ → true) ]′
                   (proj₂ G₀-maximal (whole 0ℓ) (λ {g} _ → lift tt)
                                                (λ {g} _ → lift tt))
                 ≡ true
  whole-is-S₄ = refl

  -- Maximality gives primitivity again ...
  prim′ : Primitive 0ℓ
  prim′ = maximal⇒primitive 0F tr G₀-maximal

  -- ... and the two are equivalent.
  prim⇔max : Primitive 0ℓ ⇔ Maximal 0ℓ (stabilizer 0F)
  prim⇔max = primitive⇔maximal 0F (1F , λ ()) tr
```

#### Normal and transitive subgroups

The Klein four-group `V = ⟨(0 1)(2 3), (0 2)(1 3)⟩` is normal in `S₄` (by
`Groups.Subgroups.Notions`' `normalGen?`), so its orbits are a congruence of
`S₄`, which relates 0 and 3; `S₄` is primitive, so `V` is transitive (Cameron's
Theorem 1.7(b)).  The cyclic group `⟨(0 1 2 3)⟩` is transitive, by a search, so
every element of `S₄` is `s c` with `s` in `G₀` and `c` in `⟨(0 1 2 3)⟩`
(Aschbacher (5.20)), as the decider of the set `G₀ ⟨(0 1 2 3)⟩` confirms for
`(0 1) = (1 2 3) (0 3 2 1)`, the product applying its right factor first;
conversely the factorization gives the transitivity again.  (Evaluating the
factor that the theorem's proof finds for `(0 1)` took 0.78 s, so the check asks
the decider instead.)

```agda
module S₄-subgroups where
  open S₄-primitive  using ( tr ; prim )
  open Primitivity (natural 4) (Finᶠ 4) _≟ᶠ_
    using  ( Congruence ; normalOrbits ; normal⇒fixes⊎transitive
           ; transitive⇔G≐GₓH )
  open Generated (Sym 4)  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Notions (Sym 4)    using  ( IsNormal ; normalGen? )
  open Subgroups (Sym 4)  using  ( set ; _∙ᵈ_ )
  open Actions (Sym 4)    using  ( restrict )
  open OrbitsBy (natural 4) (Finᶠ 4) _≟ᶠ_  using  ( stabilizer )

  -- (0 1 2 3), (0 1), (0 1)(2 3) and (0 2)(1 3).
  c₄ t₀₁ v₁ v₂ : Perm 4
  c₄   = fromImages (1F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ 0F ∷ᵛ []ᵛ) refl refl
  t₀₁  = fromImages (1F ∷ᵛ 0F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ []ᵛ) refl refl
  v₁   = fromImages (1F ∷ᵛ 0F ∷ᵛ 3F ∷ᵛ 2F ∷ᵛ []ᵛ) refl refl
  v₂   = fromImages (2F ∷ᵛ 3F ∷ᵛ 0F ∷ᵛ 1F ∷ᵛ []ᵛ) refl refl

  opaque
    unfolding _∙ₛ_
    -- V and ⟨(0 1 2 3)⟩, with their certificates checked here.
    𝕍 ℂ₄ : Generators
    𝕍   = mkGenerators (v₁ ∷ v₂ ∷ []) _
    ℂ₄  = mkGenerators (c₄ ∷ []) _

  opaque
    unfolding _∙ₛ_ 𝕍
    -- V is normal ...
    V⊴S₄ : IsNormal (set ⟨ 𝕍 ⟩)
    V⊴S₄ = from-yes (normalGen? 𝕍)

  opaque
    unfolding _∙ₛ_ V⊴S₄
    -- ... its orbits relate 0 and 3 ...
    0∼3 : Congruence._∼_ (normalOrbits ⟨ 𝕍 ⟩ V⊴S₄) 0F 3F
    0∼3 = from-yes (Congruence._∼?_ (normalOrbits ⟨ 𝕍 ⟩ V⊴S₄) 0F 3F)

  opaque
    unfolding _∙ₛ_ 0∼3
    -- ... and V is transitive (Cameron's Theorem 1.7(b)).
    V-transitive :  [ (λ _ → false) , (λ _ → true) ]′
                      (normal⇒fixes⊎transitive ⟨ 𝕍 ⟩ V⊴S₄ prim)
                    ≡ true
    V-transitive = refl

  open OrbitsBy (restrict ⟨ ℂ₄ ⟩ (natural 4)) (Finᶠ 4) _≟ᶠ_
    using () renaming  ( Transitive to Transitiveᶜ
                       ; transitive? to transitiveᶜ? )

  opaque
    unfolding _∙ₛ_ V-transitive
    -- ⟨(0 1 2 3)⟩ is transitive, by the search ...
    C-transitive : Transitiveᶜ
    C-transitive = from-yes (transitiveᶜ?)

  -- ... so every element is s c, s in G₀ and c in ⟨(0 1 2 3)⟩ ...
  factors : ∀ g → g ∈ DecSubset.set (stabilizer 0F ∙ᵈ ⟨ ℂ₄ ⟩)
  factors = Equivalence.to (transitive⇔G≐GₓH tr 0F ⟨ ℂ₄ ⟩) C-transitive

  opaque
    unfolding _∙ₛ_ C-transitive
    -- ... as the decider of G₀ ⟨(0 1 2 3)⟩ confirms for (0 1) ...
    t₀₁-factors : does (DecSubset.decide (stabilizer 0F ∙ᵈ ⟨ ℂ₄ ⟩) t₀₁) ≡ true
    t₀₁-factors = refl

  -- ... and the factorization gives the transitivity again.
  C-transitive′ : Transitiveᶜ
  C-transitive′ = Equivalence.from (transitive⇔G≐GₓH tr 0F ⟨ ℂ₄ ⟩) factors
```
