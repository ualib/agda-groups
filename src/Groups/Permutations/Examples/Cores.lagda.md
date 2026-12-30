---
layout: default
file: "src/Groups/Permutations/Examples/Cores.lagda.md"
title: "Groups.Permutations.Examples.Cores module"
date: "2026-12-23"
author: "the agda-groups development team"
---

### A kernel that is not trivial, evaluated

This is the `Groups.Permutations.Examples.Cores` module of the
agda-groups library.

It evaluates `Groups.Permutations.CosetRepresentations` where the action on the
cosets is not faithful: the dihedral group of order 8, `D₄ = ⟨(0 1 2 3), (0 2)⟩`
in `Sym(4)` (`Groups.Permutations.Examples.Blocks`' `D₄-on-square`), on the
right cosets of its center `Z = {1, (0 2)(1 3)}`.  The center is given by its
generator, `⟨(0 2)(1 3)⟩`, so that its decider is a lookup; a comparison with
`Groups.Subgroups.Normalizers`' `center`, whose decider tests every element of
`D₄`, says that it is the center.  `Z` is normal, so it is its own core: the
kernel of the action has the elements of `Z`, by the two inclusions of the
decided core (it lies in `Z`, and it holds every normal subgroup inside `Z`),
and so order 2.  The action is not faithful, since `(0 2)(1 3)` fixes every
coset and is not 1; and `|D₄| = |image| |kernel|` gives the image order 4, with
`D₄` modulo `Z` isomorphic to it.  What is evaluated is about `Z` and `D₄`
themselves (the order of each, that `Z` is the center and is normal, and that
its generator lies in it and is not 1); the kernel and the image are reached
through the theorems.

Each check is a named definition, so that `--profile=definitions` reports its
time; what computes through the operations of `Sym(4)` sits in an `opaque` block
that unfolds them, and a lemma applied here takes its own type, `_`, where a
statement written again would be compared by evaluation
(`Groups.Permutations.Examples.Representations` says why).  Counting the kernel
took 2.4 s, and the image is counted over `Sym(4)` with a search of `D₄` at each
permutation, so neither is evaluated.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.Cores where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Nat.Base                using  ( _*_ )
open import Data.Nat.Properties          using  ( *-cancelʳ-≡ )
open import Data.Product.Base            using  ( _,_ ; proj₂ )
open import Function.Base                using  ( id )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl ; sym ; trans
                                                ; cong )
open import Relation.Nullary.Decidable   using  ( does ; from-yes ; from-no )
open import Relation.Nullary.Negation    using  ( ¬_ )
open import Relation.Unary               using  ( _∈_ ; _≐_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic
                                     using  ( module Group-Op )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )
open import Classical.Structures.Group.Subgroups
                                     using  ( DecSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Finite.Setoid           using  ( FiniteSetoid )
open import Groups.Permutations.Actions    using  ( module Actions )
open import Groups.Permutations.CosetRepresentations
  using  ( module CosetRepresentations )
open import Groups.Permutations.Examples.Blocks
                                           using  ( module D₄-on-square )
open import Groups.Permutations.Representations
                                           using  ( module RepresentationBy )
open import Groups.Permutations.Symmetric  using  ( Sym ; _∙ₛ_ )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Cosets        using  ( module Cosets )
open import Groups.Subgroups.Generated     using  ( module Generated )
open import Groups.Subgroups.Normalizers   using  ( module Normalizers )
open import Groups.Subgroups.Notions       using  ( module Notions )

open FiniteSetoid using ( size )

-- The library's own names, each taking its group, or the action, its
-- finite structure and its decider, as arguments.
open Actions               using  ( cosetAction ; sameRightCoset? )
open Cosets                using  ( rightCosets )
open RepresentationBy      using  ( image ; Fixes ; Faithful )
open CosetRepresentations  using  ( coreᵈ ; coreᵈ⊆H ; coreᵈ-greatest
                                  ; ∣G∣≡∣image∣*∣core∣ ; quotient≅cosetImage )
```
-->

#### D₄ on the cosets of its center

```agda
module D₄-on-center-cosets where
  open D₄-on-square  using ( D₄ ; ρ² ; ρ∈ )
  open Generated D₄  using ( Generators ; mkGenerators ; ⟨_⟩ )
  open Group-Op (FiniteGroup.group D₄)  using ( ε )
  open Setoid (FiniteGroup.setoid D₄)   using ( _≈_ )

  opaque
    unfolding _∙ₛ_ ρ∈
    -- ⟨(0 2)(1 3)⟩, by its generator.
    ℤ : Generators
    ℤ = mkGenerators (ρ² ∷ []) _

  -- The center of D₄.
  Z : DecSubgroup (FiniteGroup.group D₄) 0ℓ
  Z = ⟨ ℤ ⟩

  opaque
    unfolding _∙ₛ_ ℤ
    -- It is the center, as the search of D₄ decides it.
    Z-is-center : does (Subgroups._≐?_ D₄ Z (Normalizers.center D₄)) ≡ true
    Z-is-center = refl

  opaque
    unfolding _∙ₛ_ Z-is-center
    -- It has order 2 ...
    order-Z : Subgroups.∣_∣ D₄ Z ≡ 2
    order-Z = refl

    -- ... and D₄ has order 8.
    order-D₄ : FiniteGroup.order D₄ ≡ 8
    order-D₄ = refl

  opaque
    unfolding _∙ₛ_ order-D₄
    -- (0 2)(1 3) lies in Z ...
    ρ²∈Z : ρ² ∈ Subgroups.set D₄ Z
    ρ²∈Z = from-yes (Subgroups._∈?_ D₄ ρ² Z)

    -- ... it is not 1 ...
    ρ²≉ε : ¬ (ρ² ≈ ε)
    ρ²≉ε = from-no (FiniteGroup._≟_ D₄ ρ² ε)

    -- ... and Z is normal, by its generator.
    Z-normal : Conjugate.IsNormal (FiniteGroup.group D₄) (Subgroups.set D₄ Z)
    Z-normal = from-yes (Notions.normalGen? D₄ ℤ)
```

The kernel is the center.  The decided core of `Z`, the kernel of the action,
lies in `Z`, and it holds `Z`, since `Z` is normal.  So `(0 2)(1 3)` fixes every
coset, and the action is not faithful; the kernel has the order of `Z`, 2; and
`|D₄| = |image| |kernel|` reads `8 = |image| · 2`, so the image has order 4.

```agda
  -- The kernel of the action, the decided core of Z, is Z.
  kernel≐Z : Subgroups.set D₄ (coreᵈ D₄ Z) ≐ Subgroups.set D₄ Z
  kernel≐Z =  (λ {g} → coreᵈ⊆H D₄ Z {g})
           ,  (λ {g} → coreᵈ-greatest D₄ Z (Subgroups.set D₄ Z) Z-normal id {g})

  -- So (0 2)(1 3) fixes every coset ...
  ρ²-fixes : ρ² ∈ Fixes  (cosetAction D₄ Z) (rightCosets D₄ Z)
                         (sameRightCoset? D₄ Z)
  ρ²-fixes = proj₂ kernel≐Z {ρ²} ρ²∈Z

  -- ... and the action is not faithful.
  not-faithful :
    ¬ Faithful (cosetAction D₄ Z) (rightCosets D₄ Z) (sameRightCoset? D₄ Z)
  not-faithful faithful = ρ²≉ε (faithful {ρ²} ρ²-fixes)

  -- The kernel has order 2 ...
  order-kernel : Subgroups.∣_∣ D₄ (coreᵈ D₄ Z) ≡ 2
  order-kernel =
    trans (Subgroups.H≐K⇒∣H∣≡∣K∣ D₄ (coreᵈ D₄ Z) Z kernel≐Z) order-Z

  -- ... and the image has order 4, since 8 = |image| · 2.
  order-image :
    Subgroups.∣_∣  (Sym (size (rightCosets D₄ Z)))
                   (image  (cosetAction D₄ Z) (rightCosets D₄ Z)
                           (sameRightCoset? D₄ Z))
    ≡ 4
  order-image =
    let m = Subgroups.∣_∣  (Sym (size (rightCosets D₄ Z)))
                           (image  (cosetAction D₄ Z) (rightCosets D₄ Z)
                                   (sameRightCoset? D₄ Z))
    in *-cancelʳ-≡ m 4 2
         (trans  (cong (m *_) (sym order-kernel))
                 (trans (sym (∣G∣≡∣image∣*∣core∣ D₄ Z)) order-D₄))

  -- D₄ modulo its center is isomorphic to the image.
  quotient : _
  quotient = quotient≅cosetImage D₄ Z
```
