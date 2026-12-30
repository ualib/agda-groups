---
layout: default
file: "src/Groups/Permutations/Examples/Pairs.lagda.md"
title: "Groups.Permutations.Examples.Pairs module"
date: "2026-12-04"
author: "the agda-groups development team"
---

### S₄ on four points, evaluated

This is the `Groups.Permutations.Examples.Pairs` module of the
agda-groups library.

It evaluates `Groups.Permutations.Pairs` on `S₄ = Sym(4)` acting on the points 0
to 3 by `i · σ = σ⁻¹(i)` (`Groups.Permutations.Actions`' `natural`): its ordered
and unordered pairs of distinct points, the actions on them, 2-transitivity,
which a search decides, and the stabilizer of a pair.  Each check is a named
definition, so that `--profile=definitions` reports its time; a decision that a
theorem needs is supplied by its decider, through agda-stdlib's `from-yes`,
which checks in a fifth of the time of `toWitness` with `tt` (on `S₄`'s
2-transitivity, 0.22 s against 1.25 s, measured on 2026-12-04).

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.Pairs where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true ; false )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F )
open import Data.Fin.Properties          using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ )
open import Data.Vec.Base                using  ()
                                         renaming  ( [] to []ᵛ
                                                   ; _∷_ to infixr 5 _∷ᵛ_ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Binary.Structures   using  ( IsEquivalence )
open import Relation.Nullary.Decidable   using  ( does ; from-yes )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Setoid           using  ( FiniteSetoid ; Finᶠ )
open import Groups.Finite.Subset           using  ( DecSubset )
open import Groups.Permutations.Actions    using  ( Action ; natural )
open import Groups.Permutations.Orbits     using  ( module OrbitsBy )
open import Groups.Permutations.Pairs      using  ( module Pairs )
open import Groups.Permutations.Symmetric  using  ( Perm ; images ; fromImages
                                                  ; Sym ; _∙ₛ_ )
open import Groups.Subgroups.Basic         using  ( module Subgroups )

open FiniteSetoid using ( size )
```
-->

#### Pairs of points

`S₄` acts on the 12 ordered pairs of distinct points and on the 6 unordered
ones.  `(0, 1)` and `(1, 0)` differ as ordered pairs and are the same unordered
pair, and `(0 1 2 3)`, which sends each `i` to `i - 1`, carries `(0, 1)` to
`(3, 0)`.  `S₄` is 2-transitive, by the search of `2-transitive?`, so
2-homogeneous and transitive; the first permutation in the order of the
numbering that carries `(0, 1)` to `(2, 3)` has images 2, 3, 0, 1.  The
stabilizer of `{0, 1}` has order 4: it fixes or exchanges 0 and 1, and 2 and 3.

```agda
module S₄-pairs where
  open Pairs (natural 4) (Finᶠ 4) _≟ᶠ_
    using  ( distinct ; Pair ; pair ; orderedSetoid ; ordered ; _≟ᵒ_ ; _·ᵖ_
           ; orderedAction ; SamePair ; samePair-equivalence ; samePair?
           ; pairSetoid ; pairs ; unorderedAction ; 2-Transitive ; 2-transitive?
           ; 2-Homogeneous ; pairStabilizer ; 2-transitive⇒2-homogeneous
           ; 2-transitive⇒transitive )
  open OrbitsBy (natural 4) (Finᶠ 4) _≟ᶠ_  using  ( Transitive )
  open Subgroups (Sym 4)                    using  ( ∣_∣ )

  -- (0 1 2 3).
  c₄ : Perm 4
  c₄ = fromImages (1F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ 0F ∷ᵛ []ᵛ) refl refl

  -- The pairs (0, 1), (1, 0) and (2, 3).
  p₀₁ p₁₀ p₂₃ : Pair
  p₀₁ = pair 0F 1F (λ ())
  p₁₀ = pair 1F 0F (λ ())
  p₂₃ = pair 2F 3F (λ ())

  -- 12 ordered pairs, 6 unordered ones.
  sizes : size ordered ∷ size pairs ∷ [] ≡ 12 ∷ 6 ∷ []
  sizes = refl

  -- (0, 1) is a pair of distinct points, and differs from (1, 0) as an
  -- ordered pair ...
  ordered-decisions :  does (DecSubset.decide distinct (0F , 1F))
                       ∷ does (p₀₁ ≟ᵒ p₁₀) ∷ []
                    ≡  true ∷ false ∷ []
  ordered-decisions = refl

  -- ... but not as an unordered one ...
  same-pair : SamePair p₀₁ p₁₀
  same-pair = from-yes (samePair? p₀₁ p₁₀)

  -- ... and SamePair is symmetric.
  same-pair′ : SamePair p₁₀ p₀₁
  same-pair′ =
    IsEquivalence.sym (proj₂ samePair-equivalence) {p₀₁} {p₁₀} same-pair

  -- (0 1 2 3) carries (0, 1) to (3, 0), as an ordered pair ...
  c₄-on-pairs : proj₁ (p₀₁ ·ᵖ c₄) ≡ (3F , 0F)
  c₄-on-pairs = refl

  -- ... in the action on ordered pairs ...
  c₄-ordered : Setoid._≈_ orderedSetoid (Action._·_ orderedAction p₀₁ c₄)
                                        (pair 3F 0F (λ ()))
  c₄-ordered = refl , refl

  -- ... and in the action on unordered pairs, where it is {0, 3}.
  c₄-unordered : Setoid._≈_ pairSetoid (Action._·_ unorderedAction p₀₁ c₄)
                                       (pair 0F 3F (λ ()))
  c₄-unordered = from-yes (samePair? (p₀₁ ·ᵖ c₄) (pair 0F 3F (λ ())))

  -- S₄ is 2-transitive, by the search ...
  t : 2-Transitive
  t = from-yes (2-transitive?)

  -- ... so 2-homogeneous ...
  h : 2-Homogeneous
  h = 2-transitive⇒2-homogeneous t

  -- ... and transitive.
  tr : Transitive
  tr = 2-transitive⇒transitive t

  opaque
    unfolding _∙ₛ_
    -- (0, 1) goes to (2, 3) by the permutation with images 2, 3, 0, 1.
    to-23 : images (proj₁ (t p₀₁ p₂₃)) ≡ 2F ∷ᵛ 3F ∷ᵛ 0F ∷ᵛ 1F ∷ᵛ []ᵛ
    to-23 = refl

  -- The stabilizer of {0, 1} has order 4.
  order-G₀₁ : ∣ pairStabilizer 0F 1F (λ ()) ∣ ≡ 4
  order-G₀₁ = refl
```
