---
layout: default
file: "src/Groups/Permutations/Examples/Conjugates.lagda.md"
title: "Groups.Permutations.Examples.Conjugates module"
date: "2026-12-07"
author: "the agda-groups development team"
---

### The number of conjugates, evaluated

This is the `Groups.Permutations.Examples.Conjugates` module of the
agda-groups library.

It evaluates the counts of `Groups.Permutations.Conjugates` on S₃
(`Groups.Examples.Small.Symmetric3`), each against the index it equals,
and applies each of the module's theorems.  Each check is a named
definition proved by `refl`, or by a theorem whose instance Agda reduces
to numbers, so that `--profile=definitions` reports its time.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.Conjugates where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F ; 4F ; 5F )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Product.Base            using  ( proj₁ ; proj₂ )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Unary               using  ( _⊆_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Symmetric3
                                            using  ( s3 )
open import Groups.Finite.Group             using  ( FiniteGroup )
open import Groups.Finite.Setoid            using  ( FiniteSetoid )
open import Groups.Finite.Subset            using  ( DecSubset
                                                   ; module Counting )
open import Groups.Permutations.Actions     using  ( module Actions )
open import Groups.Permutations.Conjugates  using  ( module Conjugates )
open import Groups.Permutations.Orbits      using  ( module Orbits )
open import Groups.Subgroups.Basic          using  ( module Subgroups )
open import Groups.Subgroups.Cosets         using  ( module Cosets )
open import Groups.Subgroups.Generated      using  ( module Generated )
open import Groups.Subgroups.Normalizers    using  ( module Normalizers )

open FiniteSetoid using ( size )
```
-->

#### S₃

In S₃, encoded as e, r, r², s, rs, r²s on 0 to 5, the conjugacy class of
r is {r, r²} and that of s is {s, rs, r²s}: 2 and 3 elements, the
indices |S₃ : C(r)| = |S₃ : ⟨r⟩| = 2 and |S₃ : C(s)| = |S₃ : ⟨s⟩| = 3.
⟨s⟩ has three conjugates, ⟨s⟩, ⟨rs⟩ and ⟨r²s⟩, and |S₃ : N(⟨s⟩)| =
|S₃ : ⟨s⟩| = 3; the normal subgroup A₃ = ⟨r⟩ has one, and N(A₃) = S₃.
The fixed points of conjugation are the center, {e}.

```agda
module S₃-conjugacy where
  open Generated s3   using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Subgroups s3   using  ( set ; normalizer )
  open Cosets s3      using  ( index )
  open Normalizers s3 using  ( centralizerᵉ ; center )
  open Actions s3     using  ( conjugation ; conjugates )
  open Orbits conjugation (FiniteGroup.finite s3)
                      using  ( orbit ; stabilizer ; fixedPoints )
  open Counting (FiniteGroup.finite s3)  using  ( ∣_∣ )
  open Conjugates s3  using  ( stabilizer≐centralizerᵉ ; ∣xᴳ∣≡index
                             ; center≐fixedPoints ; ∣Hᴳ∣≡index )

  -- ⟨s⟩ and A₃ = ⟨r⟩.
  𝕊 𝔸₃ : Generators
  𝕊   = mkGenerators (3F ∷ []) _
  𝔸₃  = mkGenerators (1F ∷ []) _

  -- The classes of r and s have 2 and 3 elements ...
  classes : ∣ orbit 1F ∣ ∷ ∣ orbit 3F ∣ ∷ [] ≡ 2 ∷ 3 ∷ []
  classes = refl

  -- ... the indices of their centralizers.
  centralizer-indices :  index (centralizerᵉ 1F) ∷ index (centralizerᵉ 3F) ∷ []
                        ≡ 2 ∷ 3 ∷ []
  centralizer-indices = refl

  -- |r^G| = |S₃ : C(r)| ...
  class-r : 2 ≡ 2
  class-r = ∣xᴳ∣≡index 1F

  -- ... and |s^G| = |S₃ : C(s)|.
  class-s : 3 ≡ 3
  class-s = ∣xᴳ∣≡index 3F

  -- ⟨s⟩ has three conjugates and A₃ one ...
  conjugates-of :  size (conjugates ⟨ 𝕊 ⟩) ∷ size (conjugates ⟨ 𝔸₃ ⟩) ∷ []
                  ≡ 3 ∷ 1 ∷ []
  conjugates-of = refl

  -- ... the indices of their normalizers.
  normalizer-indices :
    index (normalizer ⟨ 𝕊 ⟩) ∷ index (normalizer ⟨ 𝔸₃ ⟩) ∷ [] ≡ 3 ∷ 1 ∷ []
  normalizer-indices = refl

  -- |⟨s⟩^G| = |S₃ : N(⟨s⟩)| (Aschbacher (5.12)) ...
  conjugates-⟨s⟩ : 3 ≡ 3
  conjugates-⟨s⟩ = ∣Hᴳ∣≡index ⟨ 𝕊 ⟩

  -- ... and |A₃^G| = |S₃ : N(A₃)|.
  conjugates-A₃ : 1 ≡ 1
  conjugates-A₃ = ∣Hᴳ∣≡index ⟨ 𝔸₃ ⟩

  -- The stabilizer of s under conjugation is C(s).
  stabilizer-s : set (stabilizer 3F) ⊆ set (centralizerᵉ 3F)
  stabilizer-s {g} = stabilizer≐centralizerᵉ 3F .proj₁ {g}

  -- The fixed points of conjugation are e alone ...
  fixed : ∣ fixedPoints ∣ ≡ 1
  fixed = refl

  -- ... the center.
  center-fixed : set center ⊆ DecSubset.set fixedPoints
  center-fixed {x} = center≐fixedPoints .proj₁ {x}
```
