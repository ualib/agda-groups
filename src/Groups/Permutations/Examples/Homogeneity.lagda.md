---
layout: default
file: "src/Groups/Permutations/Examples/Homogeneity.lagda.md"
title: "Groups.Permutations.Examples.Homogeneity module"
date: "2026-12-04"
author: "the agda-groups development team"
---

### The criterion for 2-homogeneity, evaluated on S₄

This is the `Groups.Permutations.Examples.Homogeneity` module of the
agda-groups library.

It applies `Groups.Permutations.Homogeneity` to `S₄ = Sym(4)` on the points 0 to
3 (`Groups.Permutations.Actions`' `natural`), with `{a, b} = {0, 1}`.  The
stabilizer `G₀₁` of `{0, 1}` is transitive on `{2, 3}`, by a search, and `S₄` is
primitive (Cameron's Theorem 1.7(a)), so the lemma says that `S₄` is
2-homogeneous, with `H = G₀₁` and in its form with the stabilizer.  Here every
pair is an image of `{0, 1}`: the graph `Γ` is complete, every point has degree
3, and the point 2 outside `{0, 1}` is adjacent to both 0 and 1, the case
`t = 2`.  Each check is a named definition, so that `--profile=definitions`
reports its time.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.Homogeneity where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true ; false )
open import Data.Fin.Base                using  ( Fin )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F )
open import Data.Fin.Properties          using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Nat.Base                using  ( _≤_ ; z≤n ; s≤s )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ )
open import Data.Sum.Base                using  ( _⊎_ ; inj₁ ; inj₂ ; [_,_]′ )
open import Data.Vec.Base                using  ()
                                         renaming  ( [] to []ᵛ
                                                   ; _∷_ to infixr 5 _∷ᵛ_ )
open import Function.Bundles             using  ( Equivalence ; Inverse )
open import Level                        using  ( Level ; 0ℓ )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( does ; from-yes )
open import Relation.Nullary.Negation    using  ( ¬_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Subgroups
                                           using  ( DecSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Finite.Setoid           using  ( Finᶠ )
open import Groups.Finite.Subset           using  ( DecSubset )
open import Groups.Permutations.Actions    using  ( natural )
open import Groups.Permutations.Homogeneity
                                           using  ( module Homogeneity )
open import Groups.Permutations.Orbits     using  ( module OrbitsBy )
open import Groups.Permutations.Pairs      using  ( module Pairs )
open import Groups.Permutations.Primitivity
                                           using  ( module Primitivity )
open import Groups.Permutations.Symmetric  using  ( Perm ; images ; fromImages
                                                  ; Sym ; _∙ₛ_ )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
```
-->

#### S₄ and the pair {0, 1}

`S₄` is 2-transitive, by a search, so transitive and primitive.  `G₀₁` has order
4 and is transitive on `{2, 3}`, by a search; with `3 ≤ 4` points, the lemma
gives 2-homogeneity, in both forms.  The point outside `{0, 1}` that the search
finds is 2, which is adjacent to 0 and to 1, so the case is `t = 2` (read off
the sum that `adjacent-cases` computes), and every two distinct points are
adjacent.

```agda
module S₄-lemma where
  open Pairs (natural 4) (Finᶠ 4) _≟ᶠ_
    using  ( pair ; 2-Transitive ; 2-transitive? ; 2-Homogeneous
           ; pairStabilizer ; 2-transitive⇒transitive ; unorderedAction ; pairs
           ; samePair? )
  open Primitivity (natural 4) (Finᶠ 4) _≟ᶠ_
    using  ( Primitive ; 2-transitive⇒primitive )
  open OrbitsBy (natural 4) (Finᶠ 4) _≟ᶠ_  using  ( Transitive )
  open OrbitsBy unorderedAction pairs samePair?
                                           using  ( SameOrbit )
  open Homogeneity (natural 4) (Finᶠ 4) _≟ᶠ_
    using  ( Adjacent ; adjacent⇔ ; adjacent-ab ; adjacent-sym ; adjacent-≉
           ; adjacent-resp ; adjacent-· ; adjacent-cancel ; adjacent? ; pull
           ; neighbors ; degree ; neighbors↔ ; degree-regular ; Outside
           ; third-point ; TransitiveOutside ; transitiveOutside? ; BothAdjacent
           ; adjacent-cases ; all-adjacent ; bothAdjacent⇒2-homogeneous
           ; primitive⇒2-homogeneous ; pairStabilizer⇒2-homogeneous )
  open Subgroups (Sym 4)  using  ( ∣_∣ )

  private
    -- The right summand of a sum that a computation puts on the right.
    right : ∀ {a b} {P : Type a} {Q : Type b} (s : P ⊎ Q)
      → [ (λ _ → false) , (λ _ → true) ]′ s ≡ true → Q
    right (inj₁ _) ()
    right (inj₂ q) _ = q

  -- (0 1 2 3).
  c₄ : Perm 4
  c₄ = fromImages (1F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ 0F ∷ᵛ []ᵛ) refl refl

  -- 0 ≠ 1.
  0≉1 : ¬ _≡_ {A = Fin 4} 0F 1F
  0≉1 = λ ()

  -- S₄ is 2-transitive ...
  t : 2-Transitive
  t = from-yes 2-transitive?

  -- ... so transitive ...
  tr : Transitive
  tr = 2-transitive⇒transitive t

  -- ... and primitive.
  prim : Primitive 0ℓ
  prim = 2-transitive⇒primitive t

  -- G₀₁, of order 4 ...
  G₀₁ : DecSubgroup (FiniteGroup.group (Sym 4)) 0ℓ
  G₀₁ = pairStabilizer 0F 1F 0≉1

  -- ... is transitive outside {0, 1}, by the search.
  outside : TransitiveOutside 0F 1F 0≉1 G₀₁
  outside = from-yes (transitiveOutside? 0F 1F 0≉1 G₀₁)

  -- There are at least three points.
  three : 3 ≤ 4
  three = s≤s (s≤s (s≤s z≤n))

  -- The lemma: S₄ is 2-homogeneous ...
  h : 2-Homogeneous
  h = primitive⇒2-homogeneous 0F 1F 0≉1 prim three G₀₁ (λ {g} m → m) outside

  -- ... and so in the form with the stabilizer.
  h′ : 2-Homogeneous
  h′ = pairStabilizer⇒2-homogeneous 0F 1F 0≉1 prim three outside

  -- The point outside {0, 1} that the search finds is 2 ...
  third : proj₁ (third-point 0F 1F 0≉1 three) ≡ 2F
  third = refl

  -- ... which lies outside {0, 1}.
  out₂ : Outside 0F 1F 0≉1 2F
  out₂ = (λ ()) , (λ ())

  private
    -- The cases, at 2.
    cases = adjacent-cases 0F 1F 0≉1 G₀₁ (λ {g} m → m) outside 2F out₂

  -- The case is t = 2 ...
  case-t≡2 : [ (λ _ → 0) , [ (λ _ → 1) , (λ _ → 2) ]′ ]′ cases ≡ 2
  case-t≡2 = refl

  -- ... so every point outside {0, 1} is adjacent to both ...
  both : BothAdjacent 0F 1F 0≉1
  both = right (right cases refl) refl

  -- ... and every two distinct points are adjacent, 2 and 3 among them ...
  2~3 : Adjacent 0F 1F 0≉1 2F 3F
  2~3 = all-adjacent 0F 1F 0≉1 tr both 2F 3F (λ ())

  -- ... so that S₄ is 2-homogeneous by the third case.
  h″ : 2-Homogeneous
  h″ = bothAdjacent⇒2-homogeneous 0F 1F 0≉1 tr both
```

The graph `Γ` of `{0, 1}`: 0 has the three neighbors 1, 2, 3, as each point has,
by `degree-regular`; 0 and 1 are adjacent, so 1 and 0 are, and they are
distinct; `(0 1 2 3)` carries the edge `{0, 1}` to `{3, 0}`, and back; it maps
the neighbors of 0 onto those of 3, sending 1 to 0; and the edge `{2, 3}`, which
lies in the orbit of `{0, 1}` on unordered pairs, is carried onto `{0, 1}` by
the element that `pull` finds.

```agda
  -- 0 and 3 have degree 3 ...
  degrees : degree 0F 1F 0≉1 0F ∷ degree 0F 1F 0≉1 3F ∷ [] ≡ 3 ∷ 3 ∷ []
  degrees = refl

  -- ... as regularity says.
  regular : degree 0F 1F 0≉1 0F ≡ degree 0F 1F 0≉1 3F
  regular = degree-regular 0F 1F 0≉1 tr 0F 3F

  -- 2 and 3 are adjacent, by the search, and 1 is a neighbor of 0.
  decisions :  does (adjacent? 0F 1F 0≉1 2F 3F)
               ∷ does (DecSubset.decide (neighbors 0F 1F 0≉1 0F) 1F) ∷ []
            ≡  true ∷ true ∷ []
  decisions = refl

  -- 0 ~ 1 ...
  0~1 : Adjacent 0F 1F 0≉1 0F 1F
  0~1 = adjacent-ab 0F 1F 0≉1

  -- ... so 1 ~ 0 ...
  1~0 : Adjacent 0F 1F 0≉1 1F 0F
  1~0 = adjacent-sym 0F 1F 0≉1 0~1

  -- ... and they are distinct.
  0≉1′ : ¬ _≡_ {A = Fin 4} 0F 1F
  0≉1′ = adjacent-≉ 0F 1F 0≉1 0~1

  -- (0 1 2 3) carries {0, 1} to {3, 0} ...
  3~0 : Adjacent 0F 1F 0≉1 3F 0F
  3~0 = adjacent-· 0F 1F 0≉1 c₄ 0~1

  -- ... and back.
  0~1′ : Adjacent 0F 1F 0≉1 0F 1F
  0~1′ = adjacent-cancel 0F 1F 0≉1 {0F} {1F} c₄ 3~0

  -- Adjacency respects equality.
  0~1″ : Adjacent 0F 1F 0≉1 0F 1F
  0~1″ = adjacent-resp 0F 1F 0≉1 refl refl 0~1

  -- (0 1 2 3) maps the neighbors of 0 onto those of 3, sending 1 to 0.
  1↦0 : proj₁ (Inverse.to (neighbors↔ 0F 1F 0≉1 c₄ refl) (1F , 0~1)) ≡ 0F
  1↦0 = refl

  -- {2, 3} lies in the orbit of {0, 1} ...
  orbit-23 : SameOrbit (pair 0F 1F 0≉1) (pair 2F 3F (λ ()))
  orbit-23 = Equivalence.to (adjacent⇔ 0F 1F 0≉1 (λ ())) 2~3

  opaque
    unfolding _∙ₛ_
    -- ... and is carried onto it by the permutation with images 2, 3, 1, 0.
    pulled : images (proj₁ (pull 0F 1F 0≉1 2~3)) ≡ 2F ∷ᵛ 3F ∷ᵛ 1F ∷ᵛ 0F ∷ᵛ []ᵛ
    pulled = refl

```
