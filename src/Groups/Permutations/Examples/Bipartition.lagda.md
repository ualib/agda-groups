---
layout: default
file: "src/Groups/Permutations/Examples/Bipartition.lagda.md"
title: "Groups.Permutations.Examples.Bipartition module"
date: "2026-12-04"
author: "the agda-groups development team"
---

### A side of the square: the case t = 1, evaluated

This is the `Groups.Permutations.Examples.Bipartition` module of the
agda-groups library.

It evaluates the second case of `Groups.Permutations.Homogeneity`,
t = 1, on the dihedral group of order 8, D₄ = ⟨(0 1 2 3), (0 2)⟩ in
Sym(4), acting on the vertices 0, 1, 2, 3 of a square, in that cyclic
order, with {a, b} the side {0, 1}.  Its stabilizer is transitive on the
other two vertices, by a search, so the lemma's hypotheses hold but for
primitivity.  The images of {0, 1} are the four sides, so the graph Γ
is the square itself, the complete bipartite graph with parts {0, 2} and
{1, 3}, every vertex of degree 2, and the vertex 2 is adjacent to 1 and
not to 0; the congruence `bipartition`, "x = y, or x and y are not
adjacent", has the two diagonals as its classes, so D₄ is imprimitive.
Each check is a named definition, so that `--profile=definitions`
reports its time.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.Bipartition where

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

D₄ and its action are those of `Groups.Permutations.Examples.Matching`;
it is transitive on the vertices, by a search.

```agda
module D₄-bipartition where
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

  opaque
    unfolding _∙ₛ_ 𝔻₄
    -- D₄ is transitive on the vertices.
    tr : Transitive
    tr = from-yes transitive?
```

#### A side: t = 1

The stabilizer of {0, 1} has order 2 and is transitive on {2, 3}; at the
vertex 2, the case is t = 1.  The square has every vertex of degree 2;
0 and 2 are not adjacent, and 0 and 1 are; the congruence of the
bipartition has the two diagonals as its classes.

```agda
module Side where
  open D₄-bipartition  using ( D₄ ; A ; tr )
  open Pairs A (Finᶠ 4) _≟ᶠ_  using ( pairStabilizer )
  open Primitivity A (Finᶠ 4) _≟ᶠ_
    using  ( Congruence ; Imprimitive ; class ; classes )
  open Homogeneity A (Finᶠ 4) _≟ᶠ_
    using  ( degree ; Outside ; TransitiveOutside ; transitiveOutside?
           ; NoneAdjacent ; OneAdjacent ; BothAdjacent ; adjacent-cases
           ; NotAdjacent ; bipartition
           ; oneAdjacent⇒imprimitive )
  open Counting (Finᶠ 4)  using () renaming ( ∣_∣ to ∣_∣ˢ )

  private
    -- The left summand of a sum that a computation puts on the left.
    left : ∀ {a b} {P : Type a} {Q : Type b} (s : P ⊎ Q)
      → [ (λ _ → true) , (λ _ → false) ]′ s ≡ true → P
    left (inj₁ p) _ = p
    left (inj₂ _) ()

    -- The right summand of a sum that a computation puts on the right.
    right : ∀ {a b} {P : Type a} {Q : Type b} (s : P ⊎ Q)
      → [ (λ _ → false) , (λ _ → true) ]′ s ≡ true → Q
    right (inj₁ _) ()
    right (inj₂ q) _ = q

  -- 0 ≠ 1.
  0≉1 : ¬ _≡_ {A = Fin 4} 0F 1F
  0≉1 = λ ()

  -- The stabilizer of {0, 1} ...
  G₀₁ : DecSubgroup (FiniteGroup.group D₄) 0ℓ
  G₀₁ = pairStabilizer 0F 1F 0≉1

  opaque
    unfolding _∙ₛ_ tr
    -- ... is transitive on {2, 3}, by the search.
    outside : TransitiveOutside 0F 1F 0≉1 G₀₁
    outside = from-yes (transitiveOutside? 0F 1F 0≉1 G₀₁)

    -- 2 lies outside {0, 1}.
    out₂ : Outside 0F 1F 0≉1 2F
    out₂ = (λ ()) , (λ ())

    private
      -- The cases, at 2.
      cases : NoneAdjacent 0F 1F 0≉1 ⊎ OneAdjacent 0F 1F 0≉1
              ⊎ BothAdjacent 0F 1F 0≉1
      cases = adjacent-cases 0F 1F 0≉1 G₀₁ (λ {g} m → m) outside 2F out₂

    -- The case is t = 1: each vertex outside {0, 1} is adjacent to exactly
    -- one of them.
    one : OneAdjacent 0F 1F 0≉1
    one = left (right cases refl) refl

    -- 2 has degree 2, as every vertex has.
    degree-2 : degree 0F 1F 0≉1 2F ≡ 2
    degree-2 = refl

    -- The congruence of the bipartition ...
    parts : Congruence 0ℓ
    parts = bipartition 0F 1F 0≉1 tr one

    -- ... relates 0 and 2, which are not adjacent ...
    0-2 : NotAdjacent 0F 1F 0≉1 0F 2F
    0-2 = from-yes (Congruence._∼?_ parts 0F 2F)

    -- ... and has two classes, of two vertices each ...
    class-sizes : size (classes parts) ∷ ∣ class parts 0F ∣ˢ
                  ∷ ∣ class parts 1F ∣ˢ ∷ [] ≡ 2 ∷ 2 ∷ 2 ∷ []
    class-sizes = refl

  -- ... so D₄ is imprimitive.
  imprimitive : Imprimitive 0ℓ
  imprimitive = oneAdjacent⇒imprimitive 0F 1F 0≉1 tr one 2F out₂
```
