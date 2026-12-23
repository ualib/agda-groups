---
layout: default
file: "src/Groups/Permutations/Examples/CosetRepresentations.lagda.md"
title: "Groups.Permutations.Examples.CosetRepresentations module"
date: "2026-12-23"
author: "the agda-groups development team"
---

### Representations on cosets, evaluated

This is the `Groups.Permutations.Examples.CosetRepresentations` module of
the agda-groups library.

It evaluates the first two parts of
`Groups.Permutations.CosetRepresentations` on the dihedral group of
order 8, D₄ = ⟨(0 1 2 3), (0 2)⟩ in Sym(4)
(`Groups.Permutations.Examples.Blocks`' `D₄-on-square`), acting on the
right cosets of G₀ = {1, (1 3)}, the stabilizer of the vertex 0: a
subgroup of order 2 that is not the center.  There are four cosets, and
G₀ is core-free, since its other element (1 3) is not central: the
action is faithful, which a search of D₄ decides, so D₄ is isomorphic to
the image, a transitive group of permutations of four positions, of
order 8, in which the stabilizer of the position of the coset G₀ is the
image of G₀.  `Groups.Permutations.Examples.Cores` has the cosets of
the center, where the action is not faithful.

Each check is a named definition, so that `--profile=definitions`
reports its time; what computes through the operations of Sym(4) sits in
an `opaque` block that unfolds them.  The action, the finite structure
of the coset space and its decider are written in the library's own
names, `cosetAction D₄ G₀`, `rightCosets D₄ G₀` and `sameRightCoset? D₄
G₀`, as `Groups.Permutations.CosetRepresentations` writes them, and a
lemma applied here takes its own type, `_`
(`Groups.Permutations.Examples.Representations` says why).  D₄ is a
subgroup of Sym(4) taken as a group, whose enumeration walks the 24
permutations, and its coset space finds first members by a search; so
the one decision over all of D₄ here, faithfulness, takes about 1.1 s,
and the order of the image, counted over Sym(4) with a search of D₄ at
each permutation, took 52 s and is left to the theorem.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.CosetRepresentations where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Patterns            using  ( 0F )
open import Data.Fin.Properties          using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ )
open import Function.Bundles             using  ( Func ; Equivalence )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( from-yes )
open import Relation.Unary               using  ( _∈_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Subgroups
                                     using  ( DecSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Finite.Setoid           using  ( FiniteSetoid ; Finᶠ )
open import Groups.Permutations.Actions    using  ( module Actions )
open import Groups.Permutations.CosetRepresentations
  using  ( module CosetRepresentations )
open import Groups.Permutations.Examples.Blocks
                                           using  ( module D₄-on-square )
open import Groups.Permutations.Orbits     using  ( module OrbitsBy )
open import Groups.Permutations.Representations
                                           using  ( module RepresentationBy )
open import Groups.Permutations.Symmetric  using  ( _∙ₛ_ )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Cosets        using  ( module Cosets )

open FiniteSetoid using ( size )
open Func using () renaming ( to to _⟨$⟩_ )

-- The library's own names, each taking its group, or the action, its
-- finite structure and its decider, as arguments.
open Actions               using  ( cosetAction ; sameRightCoset? )
open Cosets                using  ( rightCosets )
open RepresentationBy      using  ( toImage ; Faithful ; faithful?
                                  ; faithful⇒∣image∣≡∣G∣ )
open CosetRepresentations  using  ( coreᵈ ; coreᵈ-≐ ; coreᵈ-normal ; coreᵈ⊆H
                                  ; coreᵈ-greatest ; CoreFree
                                  ; coreFree⇔faithful ; ∣G∣≡∣image∣*∣core∣
                                  ; degree ; quotient≅cosetImage
                                  ; cosetImage-transitive
                                  ; cosetImage-stabilizer ; coreFree⇒≅ )
```
-->

#### D₄ on the cosets of a point stabilizer

```agda
module D₄-on-cosets where
  open D₄-on-square  using ( D₄ ; A ; τ ; ρ∈ )
  open Subgroups D₄  using ( _∈?_ ; set )

  -- G₀ = {1, (1 3)}, the stabilizer of the vertex 0.
  G₀ : DecSubgroup (FiniteGroup.group D₄) 0ℓ
  G₀ = OrbitsBy.stabilizer A (Finᶠ 4) _≟ᶠ_ 0F

  opaque
    unfolding _∙ₛ_ ρ∈
    -- There are four cosets.
    cosets : size (rightCosets D₄ G₀) ≡ 4
    cosets = refl

  opaque
    unfolding _∙ₛ_ cosets
    -- D₄ has order 8.
    order-D₄ : FiniteGroup.order D₄ ≡ 8
    order-D₄ = refl

  opaque
    unfolding _∙ₛ_ order-D₄
    -- The action is faithful: only 1 fixes every coset.
    faithful :
      Faithful (cosetAction D₄ G₀) (rightCosets D₄ G₀) (sameRightCoset? D₄ G₀)
    faithful {g} =
      from-yes (faithful?  (cosetAction D₄ G₀) (rightCosets D₄ G₀)
                           (sameRightCoset? D₄ G₀)) {g}
```

So G₀ is core-free, and the theorems give the rest: the image has the
order of D₄, 8; D₄ is isomorphic to the image; the image is transitive;
and the stabilizer of the position of the coset G₀ is the image of G₀,
which holds φ((1 3)).

```agda
  -- G₀ is core-free ...
  core-free : CoreFree D₄ G₀
  core-free {g} =
    Equivalence.from (coreFree⇔faithful D₄ G₀) (λ {h} → faithful {h}) {g}

  -- ... which gives the faithfulness back.
  faithful′ : _
  faithful′ = Equivalence.to (coreFree⇔faithful D₄ G₀) (λ {g} → core-free {g})

  -- The image has the order of D₄, which is 8.
  order-image : _
  order-image =
    faithful⇒∣image∣≡∣G∣  (cosetAction D₄ G₀) (rightCosets D₄ G₀)
                          (sameRightCoset? D₄ G₀) (λ {g} → faithful {g})

  -- D₄ is isomorphic to the image.
  isomorphism : _
  isomorphism = coreFree⇒≅ D₄ G₀ (λ {g} → core-free {g})

  -- The image is transitive on the four positions.
  transitive : _
  transitive = cosetImage-transitive D₄ G₀

  -- (1 3) lies in G₀ ...
  τ∈G₀ : τ ∈ set G₀
  τ∈G₀ = from-yes (τ ∈? G₀)

  -- ... so φ((1 3)) fixes the position of the coset G₀ ...
  φτ-fixes : _
  φτ-fixes =
    proj₂ (cosetImage-stabilizer D₄ G₀)
      {toImage  (cosetAction D₄ G₀) (rightCosets D₄ G₀)
                (sameRightCoset? D₄ G₀) ⟨$⟩ τ}
      (τ , τ∈G₀ , refl)

  -- ... and an element that fixes it is the image of one of G₀.
  from-G₀ : _
  from-G₀ =
    proj₁ (cosetImage-stabilizer D₄ G₀)
      {toImage  (cosetAction D₄ G₀) (rightCosets D₄ G₀)
                (sameRightCoset? D₄ G₀) ⟨$⟩ τ}
      φτ-fixes
```

The core, decided, is the kernel of this action.  It has the elements of
the library's core, it is normal, it lies in G₀, and it holds every
normal subgroup inside G₀; the
number of cosets is the index; |D₄| = |image| |core|; and D₄ modulo the
core is isomorphic to the image.

```agda
  -- The decided core of G₀.
  core : DecSubgroup (FiniteGroup.group D₄) 0ℓ
  core = coreᵈ D₄ G₀

  -- It has the elements of the core.
  core-≐ : _
  core-≐ = coreᵈ-≐ D₄ G₀

  -- It is normal ...
  core-normal : _
  core-normal = coreᵈ-normal D₄ G₀

  -- ... inside G₀ ...
  core⊆G₀ : _
  core⊆G₀ = λ {g} → coreᵈ⊆H D₄ G₀ {g}

  -- ... and it holds every normal subgroup inside G₀: itself, for one.
  greatest : _
  greatest = λ {g} →
    coreᵈ-greatest D₄ G₀ core (coreᵈ-normal D₄ G₀)
      (λ {h} → coreᵈ⊆H D₄ G₀ {h}) {g}

  -- The four cosets are |D₄ : G₀| ...
  index : _
  index = degree D₄ G₀

  -- ... |D₄| = |image| |core| ...
  lagrange : _
  lagrange = ∣G∣≡∣image∣*∣core∣ D₄ G₀

  -- ... and D₄ modulo the core is isomorphic to the image.
  quotient : _
  quotient = quotient≅cosetImage D₄ G₀
```
