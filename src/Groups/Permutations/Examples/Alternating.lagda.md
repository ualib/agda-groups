---
layout: default
file: "src/Groups/Permutations/Examples/Alternating.lagda.md"
title: "Groups.Permutations.Examples.Alternating module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### A₅ on the cosets of A₄, evaluated

This is the `Groups.Permutations.Examples.Alternating` module of the
agda-groups library.

It evaluates one action of `A₅` (`Groups.Examples.Small.Alternating5`): right
multiplication on the five right cosets of `A₄`, the stabilizer of the point 4
(`Groups.Subgroups.Examples.Basic`), as `Groups.Permutations.Orbits`' `OrbitsBy`
computes it, with the coset space's equality decided by `A₄`'s decider
(`sameRightCoset?`, one membership test a comparison).  The stabilizer of the
coset `A₄` has order 12 (it is `A₄`, by `OnCosets`' `stabilizer-coset`); and
`A₅` is transitive on the cosets, so there are `|A₅ : A₄| = 5` of them
(Aschbacher (5.11)).  Each check is a named definition, so that
`--profile=definitions` reports its time.  (The orbit-stabilizer theorem at the
coset `A₄`, `5 = |A₅ : A₄|`, took 265 to 325 ms more, and the inclusion of the
stabilizer in `A₄` 80 to 100 ms; both are applied to `S₃` in
`Groups.Permutations.Examples.Orbits`.)

Comparing two cosets through the coset space's enumeration (`FiniteSetoid`'s
`_≟_`, as `Orbits` does) finds the first member of a class each time, a search
of `A₅`'s sixty elements: measured on 2026-11-30, the order of the stabilizer
took 5.7 s that way and 12 to 19 ms with `A₄`'s decider, and the first members
of the orbits, which this module leaves out, 7.7 s and 1.4 s.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.Alternating where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Patterns  using  ( 0F )
open import Relation.Binary.PropositionalEquality
                               using  ( _≡_ ; refl )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Alternating5
                                        using  ( a5 )
open import Groups.Permutations.Actions using  ( module Actions )
open import Groups.Permutations.Orbits  using  ( module OrbitsBy
                                               ; module OnCosets )
open import Groups.Subgroups.Basic      using  ( module Subgroups )
open import Groups.Subgroups.Cosets     using  ( module Cosets )
open import Groups.Subgroups.Examples.Basic
                                        using  ( module A₅ )
open import Groups.Subgroups.Generated  using  ( module Generated )
```
-->

#### A₅ on the cosets of A₄

```agda
module A₅-on-cosets where
  open A₅            using  ( 𝔸₄ )
  open Generated a5  using  ( ⟨_⟩ )
  open Actions a5    using  ( cosetAction ; sameRightCoset? )
  open OnCosets a5   using  ( cosetAction-transitive )
  open Cosets a5     using  ( rightCosets )
  open Subgroups a5  using  ( ∣_∣ )
  open OrbitsBy  (cosetAction ⟨ 𝔸₄ ⟩) (rightCosets ⟨ 𝔸₄ ⟩)
                 (sameRightCoset? ⟨ 𝔸₄ ⟩)
    using  ( stabilizer ; transitive⇒size≡index )

  -- The stabilizer of the coset A₄ has order 12.
  order-12 : ∣ stabilizer 0F ∣ ≡ 12
  order-12 = refl

  -- A₅ is transitive on the five cosets: 5 = |A₅ : G_A₄| (Aschbacher (5.11)).
  five-cosets : 5 ≡ 5
  five-cosets = transitive⇒size≡index (cosetAction-transitive ⟨ 𝔸₄ ⟩) 0F
```
