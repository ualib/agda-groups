---
layout: default
file: "src/Groups/Permutations/Examples/Matching.lagda.md"
title: "Groups.Permutations.Examples.Matching module"
date: "2026-12-04"
author: "the agda-groups development team"
---

### A diagonal of the square: the case t = 0, evaluated

This is the `Groups.Permutations.Examples.Matching` module of the
agda-groups library.

It evaluates the first case of `Groups.Permutations.Homogeneity`, `t = 0`, on
the dihedral group of order 8, `D₄ = ⟨(0 1 2 3), (0 2)⟩` in `Sym(4)`, acting on
the vertices 0, 1, 2, 3 of a square, in that cyclic order, with `{a, b}` the
diagonal `{0, 2}`.  Its stabilizer is transitive on the other two vertices, by a
search, so the lemma's hypotheses hold but for primitivity.  The images of
`{0, 2}` are the two diagonals, so the graph `Γ` is a perfect matching, every
vertex of degree 1, and the vertex 1 outside `{0, 2}` is adjacent to neither 0
nor 2; the congruence `matching`, "`x = y`, or `x` and `y` are adjacent", has
the two diagonals as its classes, so `D₄` is imprimitive, and, as a search
finds, not 2-homogeneous.  Each check is a named definition, so that
`--profile=definitions` reports its time.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.Matching where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true ; false )
open import Data.Fin.Base                using  ( Fin )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F )
open import Data.Fin.Properties          using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Product.Base            using  ( _,_ )
open import Data.Sum.Base                using  ( _⊎_ ; inj₁ ; inj₂ ; [_,_]′ )
open import Data.Vec.Base                using  ()
                                         renaming  ( [] to []ᵛ
                                                   ; _∷_ to infixr 5 _∷ᵛ_ )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( does ; from-yes )
open import Relation.Nullary.Negation    using  ( ¬_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Subgroups
                                           using  ( DecSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Finite.Setoid           using  ( FiniteSetoid ; Finᶠ )
open import Groups.Finite.Subset           using  ( module Counting )
open import Groups.Permutations.Actions    using  ( Action ; natural
                                                  ; module Actions )
open import Groups.Permutations.Homogeneity
                                           using  ( module Homogeneity )
open import Groups.Permutations.Orbits     using  ( module OrbitsBy )
open import Groups.Permutations.Pairs      using  ( module Pairs )
open import Groups.Permutations.Primitivity
                                           using  ( module Primitivity )
open import Groups.Permutations.Symmetric  using  ( Perm ; fromImages ; Sym
                                                  ; _∙ₛ_ )
open import Groups.Subgroups.Generated     using  ( module Generated )
open import Groups.Subgroups.Group         using  ( module AsGroup )

open FiniteSetoid using ( size )
```
-->

#### D₄ on the square

`D₄` is transitive on the vertices, by a search, and not 2-homogeneous: no
element carries a diagonal to a side.

```agda
module D₄-matching where
  open Generated (Sym 4)  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open AsGroup (Sym 4)    using  ( asFiniteGroup )
  open Actions (Sym 4)    using  ( restrict )

  -- (0 1 2 3) and (0 2).
  c₄ r : Perm 4
  c₄  = fromImages (1F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ 0F ∷ᵛ []ᵛ) refl refl
  r   = fromImages (2F ∷ᵛ 1F ∷ᵛ 0F ∷ᵛ 3F ∷ᵛ []ᵛ) refl refl

  opaque
    unfolding _∙ₛ_
    -- D₄ = ⟨(0 1 2 3), (0 2)⟩, with its certificate checked here.
    𝔻₄ : Generators
    𝔻₄ = mkGenerators (c₄ ∷ r ∷ []) _

  -- D₄ as a finite group ...
  D₄ : FiniteGroup 0ℓ 0ℓ
  D₄ = asFiniteGroup ⟨ 𝔻₄ ⟩

  -- ... acting on the vertices.
  A : Action D₄ _
  A = restrict ⟨ 𝔻₄ ⟩ (natural 4)

  open OrbitsBy A (Finᶠ 4) _≟ᶠ_  using  ( Transitive ; transitive? )
  open Pairs A (Finᶠ 4) _≟ᶠ_     using  ( 2-homogeneous? )

  opaque
    unfolding _∙ₛ_ 𝔻₄
    -- D₄ is transitive on the vertices ...
    tr : Transitive
    tr = from-yes transitive?

  opaque
    unfolding _∙ₛ_ tr
    -- ... and not 2-homogeneous.
    not-2-homogeneous : does 2-homogeneous? ≡ false
    not-2-homogeneous = refl
```

#### A diagonal: t = 0

The stabilizer of `{0, 2}` has order 4 and is transitive on `{1, 3}`; at the
vertex 1, the case is `t = 0`.  The perfect matching of the diagonals has every
vertex of degree 1, and its congruence has two classes of two vertices, so it is
nontrivial, as `trivial⊎nonTrivial`'s searches find.

```agda
module Diagonal where
  open D₄-matching  using ( D₄ ; A ; tr )
  open Pairs A (Finᶠ 4) _≟ᶠ_  using ( pairStabilizer )
  open Primitivity A (Finᶠ 4) _≟ᶠ_
    using  ( Congruence ; Imprimitive ; class ; classes ; trivial⊎nonTrivial )
  open Homogeneity A (Finᶠ 4) _≟ᶠ_
    using  ( degree ; Outside ; TransitiveOutside ; transitiveOutside?
           ; NoneAdjacent ; adjacent-cases ; matching
           ; noneAdjacent⇒imprimitive )
  open Counting (Finᶠ 4)  using () renaming ( ∣_∣ to ∣_∣ˢ )

  private
    -- The left summand of a sum that a computation puts on the left.
    left : ∀ {a b} {P : Type a} {Q : Type b} (s : P ⊎ Q)
      → [ (λ _ → true) , (λ _ → false) ]′ s ≡ true → P
    left (inj₁ p) _ = p
    left (inj₂ _) ()

  -- 0 ≠ 2.
  0≉2 : ¬ _≡_ {A = Fin 4} 0F 2F
  0≉2 = λ ()

  -- The stabilizer of {0, 2} ...
  G₀₂ : DecSubgroup (FiniteGroup.group D₄) 0ℓ
  G₀₂ = pairStabilizer 0F 2F 0≉2

  opaque
    unfolding _∙ₛ_ tr
    -- ... is transitive on {1, 3}, by the search.
    outside : TransitiveOutside 0F 2F 0≉2 G₀₂
    outside = from-yes (transitiveOutside? 0F 2F 0≉2 G₀₂)

  -- 1 lies outside {0, 2}.
  out₁ : Outside 0F 2F 0≉2 1F
  out₁ = (λ ()) , (λ ())

  private
    -- The cases, at 1.
    cases = adjacent-cases 0F 2F 0≉2 G₀₂ (λ {g} m → m) outside 1F out₁

  opaque
    unfolding _∙ₛ_ outside
    -- The case is t = 0: no vertex outside {0, 2} is adjacent to 0 or 2.
    none : NoneAdjacent 0F 2F 0≉2
    none = left cases refl

  opaque
    unfolding _∙ₛ_ none
    -- 1 has degree 1, as every vertex has.
    degree-1 : degree 0F 2F 0≉2 1F ≡ 1
    degree-1 = refl

  -- The congruence of the matching ...
  diagonals : Congruence 0ℓ
  diagonals = matching 0F 2F 0≉2 none

  opaque
    unfolding _∙ₛ_ degree-1
    -- ... has two classes, of two vertices each ...
    class-sizes : size (classes diagonals) ∷ ∣ class diagonals 0F ∣ˢ
                  ∷ ∣ class diagonals 1F ∣ˢ ∷ [] ≡ 2 ∷ 2 ∷ 2 ∷ []
    class-sizes = refl

  opaque
    unfolding _∙ₛ_ class-sizes
    -- ... so it is nontrivial, as the searches find ...
    nontrivial : [ (λ _ → false) , (λ _ → true) ]′
                   (trivial⊎nonTrivial diagonals)
                 ≡ true
    nontrivial = refl

  -- ... and D₄ is imprimitive.
  imprimitive : Imprimitive 0ℓ
  imprimitive = noneAdjacent⇒imprimitive 0F 2F 0≉2 none 1F out₁
```

