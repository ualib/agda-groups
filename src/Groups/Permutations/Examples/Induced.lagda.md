---
layout: default
file: "src/Groups/Permutations/Examples/Induced.lagda.md"
title: "Groups.Permutations.Examples.Induced module"
date: "2026-12-23"
author: "the agda-groups development team"
---

### Induced groups, evaluated

This is the `Groups.Permutations.Examples.Induced` module of the
agda-groups library.

It evaluates `Groups.Permutations.Induced` on the dihedral group of
order 8, D₄ = ⟨(0 1 2 3), (0 2)⟩ in Sym(4), acting on the vertices 0, 1,
2, 3 of a square (`Groups.Permutations.Examples.Blocks`' `D₄-on-square`
and `Diagonals`).  The points are `Fin 4` with the identity enumeration,
so the index map is the identity, and the permutation that represents an
element of D₄ is that element: the induced group has the elements of
D₄.  The action of D₄ is equivalent to the natural action
of the induced group along g ↦ φ(g), so the induced group is transitive,
as D₄ is, and imprimitive, as D₄ is, with the diagonals carried across
as a congruence; and (1 3), which fixes 0, goes to an element that fixes
the position 0.

Each check is a named definition, so that `--profile=definitions`
reports its time; what computes through the operations of Sym(4) sits
in an `opaque` block that unfolds them.  A lemma applied at D₄ takes its
own type, `_`, wherever a statement written here would name an element
or a product through this module's opening of the group
(`Groups.Permutations.Examples.Representations` says why).

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.Induced where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F )
open import Data.Fin.Properties          using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ )
open import Function.Bundles             using  ( Func ; Inverse ; Equivalence )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( does ; from-yes )
open import Relation.Unary               using  ( _∈_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Finite.Setoid           using  ( Finᶠ )
open import Groups.Permutations.Actions    using  ( toRightAction-≃ )
open import Groups.Permutations.Examples.Blocks
                                           using  ( module D₄-on-square
                                                  ; module Diagonals )
open import Groups.Permutations.Induced    using  ( EquivalentAlong
                                                  ; equivalent⇒along
                                                  ; module Along
                                                  ; module InducedBy
                                                  ; module Induced )
open import Groups.Permutations.Orbits     using  ( module OrbitsBy )
open import Groups.Permutations.Primitivity
                                           using  ( module Primitivity )
open import Groups.Permutations.Representations
                                           using  ( module RepresentationBy )
open import Groups.Permutations.Symmetric  using  ( Sym ; _∙ₛ_ )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Generated     using  ( module Generated )

open Func using () renaming ( to to _⟨$⟩_ )

-- The library's own names, each taking the action, its finite structure
-- and its decider as arguments.
open RepresentationBy  using  ( image ; toImage ; toImage-onto ; Faithful
                              ; faithful? )
open InducedBy         using  ( inducedAction ; induced-≃
                              ; induced-transitive⇔ ; induced-stabilizer⇔
                              ; induced-stabilizer ; induced-primitive⇔
                              ; faithful⇒equivalent )
```
-->

#### The induced group of D₄ on the square

```agda
module D₄-induced where
  open D₄-on-square  using ( 𝔻₄ ; D₄ ; A ; ρ ; τ ; ρ∈ )
  open Diagonals     using ( tr ; diagonals ; 0∼2 ; not-primitive )
  open Subgroups D₄  using ( _∈?_ ; set )
  open OrbitsBy A (Finᶠ 4) _≟ᶠ_  using ( stabilizer )

  opaque
    unfolding _∙ₛ_ ρ∈
    -- The elements of the induced group are those of ⟨(0 1 2 3), (0 2)⟩.
    induced-is-D₄ :
      does (Subgroups._≐?_  (Sym 4) (image A (Finᶠ 4) _≟ᶠ_)
                            (Generated.⟨_⟩ (Sym 4) 𝔻₄))
      ≡ true
    induced-is-D₄ = refl

  opaque
    unfolding _∙ₛ_ induced-is-D₄
    -- D₄ acts faithfully on the vertices.
    faithful : Faithful A (Finᶠ 4) _≟ᶠ_
    faithful {g} = from-yes (faithful? A (Finᶠ 4) _≟ᶠ_) {g}
```

The equivalence of the two actions.  Its bijection is the index map of
`Fin 4`, the identity, and it sends 0 · ρ to 0 · φ(ρ); D₄ is transitive
(`Diagonals`' `tr`), so the induced group is; and D₄ is imprimitive,
with the diagonals as a congruence (`Diagonals`' `not-primitive`), so
the induced group is not primitive either.

```agda
  -- The index map of the vertices is the identity.
  index-map : Inverse.to (EquivalentAlong.bijection
                (induced-≃ A (Finᶠ 4) _≟ᶠ_)) 1F ≡ 1F
  index-map = refl

  -- It sends 0 · ρ to 0 · φ(ρ).
  equivariant : _
  equivariant = EquivalentAlong.equivariant (induced-≃ A (Finᶠ 4) _≟ᶠ_) 0F ρ

  -- The induced group is transitive on the positions ...
  transitive : _
  transitive = Equivalence.to (induced-transitive⇔ A (Finᶠ 4) _≟ᶠ_) tr

  -- ... which gives the transitivity of D₄ back ...
  transitive′ : _
  transitive′ =
    Equivalence.from (induced-transitive⇔ A (Finᶠ 4) _≟ᶠ_) transitive

  -- ... and it is not primitive, since D₄ is not.
  not-primitiveᴵ : _
  not-primitiveᴵ = λ prim → not-primitive
    (Equivalence.from (induced-primitive⇔ A (Finᶠ 4) _≟ᶠ_ {0ℓ}) prim)

  -- A primitive D₄ would give a primitive induced group.
  primitiveᴵ : _
  primitiveᴵ = Equivalence.to (induced-primitive⇔ A (Finᶠ 4) _≟ᶠ_ {0ℓ})
```

Stabilizers.  τ = (1 3) fixes the vertex 0, so φ(τ) fixes the position
0, and conversely; and the stabilizer of the position 0 in the induced
group is the image of G₀.

```agda
  -- τ fixes 0 ...
  τ-fixes : τ ∈ set (stabilizer 0F)
  τ-fixes = from-yes (τ ∈? stabilizer 0F)

  -- ... so φ(τ) fixes the position 0 ...
  φτ-fixes : _
  φτ-fixes =
    Equivalence.to (induced-stabilizer⇔ A (Finᶠ 4) _≟ᶠ_ 0F τ) τ-fixes

  -- ... and back ...
  τ-fixes′ : τ ∈ set (stabilizer 0F)
  τ-fixes′ =
    Equivalence.from (induced-stabilizer⇔ A (Finᶠ 4) _≟ᶠ_ 0F τ) φτ-fixes

  -- ... and φ(τ) is in the stabilizer of the position 0, as the image of
  -- an element of G₀.
  φτ-in-image : _
  φτ-in-image =
    proj₂ (induced-stabilizer A (Finᶠ 4) _≟ᶠ_ 0F)
      {toImage A (Finᶠ 4) _≟ᶠ_ ⟨$⟩ τ} (τ , τ-fixes , refl)

  -- An element of that stabilizer is the image of one of G₀.
  from-G₀ : _
  from-G₀ =
    proj₁ (induced-stabilizer A (Finᶠ 4) _≟ᶠ_ 0F)
      {toImage A (Finᶠ 4) _≟ᶠ_ ⟨$⟩ τ} φτ-fixes
```

The action is faithful, so the equivalence is along an isomorphism of
D₄ with the induced group (Rose 4.19).

```agda
  -- D₄ on the vertices and the induced group on the positions, equivalent
  -- along an isomorphism.
  along-isomorphism : _
  along-isomorphism =
    faithful⇒equivalent A (Finᶠ 4) _≟ᶠ_ (λ {g} → faithful {g})
```

The lemmas of `Along`, at this equivalence: 0 and 2 lie in one orbit of
D₄, so their positions lie in one orbit of the induced group, and
conversely; the diagonals are carried to a congruence of the induced
group, which relates the positions 0 and 2, and carried back.

```agda
  private
    module L = Along  (induced-≃ A (Finᶠ 4) _≟ᶠ_)
                      (λ {u} → toImage-onto A (Finᶠ 4) _≟ᶠ_ {u})
                      (Finᶠ 4) _≟ᶠ_ (Finᶠ 4) _≟ᶠ_

  -- The positions 0 and 2 lie in one orbit of the induced group ...
  one-orbit : _
  one-orbit = Equivalence.to (L.sameOrbit⇔ 0F 2F) (tr 0F 2F)

  -- ... so 0 and 2 lie in one orbit of D₄.
  one-orbit′ : _
  one-orbit′ = Equivalence.from (L.sameOrbit⇔ 0F 2F) one-orbit

  -- Transitivity, both ways.
  transitive″ : _
  transitive″ = Equivalence.from L.transitive⇔ (Equivalence.to L.transitive⇔ tr)

  -- φ(τ) fixes the position 0, by the lemma itself ...
  φτ-fixes′ : _
  φτ-fixes′ = Equivalence.to (L.stabilizer⇔ 0F τ) τ-fixes

  -- ... and lies in the image of G₀.
  φτ-in-image′ : _
  φτ-in-image′ =
    proj₂ (L.stabilizer-image 0F) {toImage A (Finᶠ 4) _≟ᶠ_ ⟨$⟩ τ}
      (τ , τ-fixes , refl)

  -- The diagonals, as a congruence of the induced group ...
  diagonalsᴵ : _
  diagonalsᴵ = L.carry diagonals

  -- ... which relates the positions 0 and 2 ...
  0∼2ᴵ : Primitivity.Congruence._∼_ diagonalsᴵ 0F 2F
  0∼2ᴵ = 0∼2

  -- ... and, carried back, relates 0 and 2.
  0∼2′ : Primitivity.Congruence._∼_ (L.carryBack diagonalsᴵ) 0F 2F
  0∼2′ = 0∼2

  -- Primitivity, both ways.
  primitive″ : _
  primitive″ = λ prim →
    Equivalence.from  (L.primitive⇔ {0ℓ})
                      (Equivalence.to (L.primitive⇔ {0ℓ}) prim)
```

An equivalence of two actions of one group is one along the identity:
the index map of the vertices, as an equivalence of D₄'s action with its
action on the positions (`Groups.Permutations.Actions`'
`toRightAction-≃`).  And the induced group with the equality that the
enumeration decides is `Induced`'s.

```agda
  -- The index map, as an equivalence along the identity of D₄.
  along-identity : _
  along-identity = equivalent⇒along (toRightAction-≃ A (Finᶠ 4))

  -- The induced group, with the enumeration's decider.
  inducedᵉ : FiniteGroup 0ℓ 0ℓ
  inducedᵉ = Induced.inducedGroup A (Finᶠ 4)

  -- Its action on the positions.
  actionᵉ : _
  actionᵉ = inducedAction A (Finᶠ 4) _≟ᶠ_
```
