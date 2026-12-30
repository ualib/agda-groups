---
layout: default
file: "src/Groups/Subgroups/Examples/Indices.lagda.md"
title: "Groups.Subgroups.Examples.Indices module"
date: "2026-11-29"
author: "the agda-groups development team"
---

### The indices of subgroups of A₅, evaluated

This is the `Groups.Subgroups.Examples.Indices` module of the agda-groups
library.

It evaluates the index of `Groups.Subgroups.Cosets`, in each of its three forms,
and the index in a subgroup of `Groups.Subgroups.Tower`, on four subgroups of
`A₅` given by generators (`Groups.Subgroups.Examples.Basic`).  Each check is a
named definition proved by `refl`, or by the tower law, whose instance Agda
reduces to numbers, so that `--profile=definitions` reports its time.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Subgroups.Examples.Indices where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.List.Base              using  ( [] ; _∷_ )
open import Data.Nat.Base               using  ( _*_ )
open import Data.Unit.Base              using  ( tt )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable  using  ( toWitness )
open import Relation.Unary              using  ( _⊆_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Alternating5
                                        using  ( a5 ; a5-t ; a5-v₁ ; a5-v₂ )
open import Groups.Subgroups.Basic      using  ( module Subgroups )
open import Groups.Subgroups.Cosets     using  ( module Cosets )
open import Groups.Subgroups.Examples.Basic
                                        using  ( module A₅ )
open import Groups.Subgroups.Generated  using  ( module Generated )
open import Groups.Subgroups.Tower      using  ( module Tower )
```
-->

#### The indices of four subgroups of A₅

`A₅`'s Sylow 5-subgroup `⟨s⟩`, Sylow 3-subgroup `⟨t⟩`, Sylow 2-subgroup `V` and
the point stabilizer `A₄` (`Groups.Subgroups.Examples.Basic`), of orders 5, 3, 4
and 12, have indices 12, 20, 15 and 5, by each form.  In `A₄`, `V` has index 3
and `⟨t⟩` index 4, and the tower law for `V ⊆ A₄` says `15 = 5 · 3`; the
inclusions `V ⊆ A₄` and `⟨t⟩ ⊆ A₄` that `|A₄ : V|`, `|A₄ : ⟨t⟩|` and the tower
law take are decided by the generators (`gen⊆?`).

```agda
module A₅-indices where
  open A₅            using  ( 𝔾₅ ; 𝔾₃ ; 𝕍 ; 𝔸₄ )
  open Subgroups a5  using  ( set )
  open Generated a5  using  ( ⟨_⟩ ; gen⊆? )
  open Cosets a5     using  ( index ; indexᶜ ; index/ )
  open Tower a5      using  ( indexIn ; tower )

  -- V ⊆ A₄, decided by V's generators ...
  V⊆A₄ : set ⟨ 𝕍 ⟩ ⊆ set ⟨ 𝔸₄ ⟩
  V⊆A₄ = toWitness {a? = gen⊆? (a5-v₁ ∷ a5-v₂ ∷ []) ⟨ 𝔸₄ ⟩} tt

  -- ... and ⟨t⟩ ⊆ A₄, by t.
  ⟨t⟩⊆A₄ : set ⟨ 𝔾₃ ⟩ ⊆ set ⟨ 𝔸₄ ⟩
  ⟨t⟩⊆A₄ = toWitness {a? = gen⊆? (a5-t ∷ []) ⟨ 𝔸₄ ⟩} tt

  -- |A₅ : ⟨s⟩| = 12, by first members ...
  index-⟨s⟩ : index ⟨ 𝔾₅ ⟩ ≡ 12
  index-⟨s⟩ = refl

  -- ... |A₅ : ⟨t⟩| = 20 ...
  index-⟨t⟩ : index ⟨ 𝔾₃ ⟩ ≡ 20
  index-⟨t⟩ = refl

  -- ... |A₅ : V| = 15 ...
  index-V : index ⟨ 𝕍 ⟩ ≡ 15
  index-V = refl

  -- ... and |A₅ : A₄| = 5.
  index-A₄ : index ⟨ 𝔸₄ ⟩ ≡ 5
  index-A₄ = refl

  -- The same, by agda-algebras' coset space.
  indicesᶜ : indexᶜ ⟨ 𝔾₅ ⟩ ∷ indexᶜ ⟨ 𝔾₃ ⟩ ∷ indexᶜ ⟨ 𝕍 ⟩ ∷ indexᶜ ⟨ 𝔸₄ ⟩ ∷ []
           ≡ 12 ∷ 20 ∷ 15 ∷ 5 ∷ []
  indicesᶜ = refl

  -- The same, as |G|/|H|.
  indices/ : index/ ⟨ 𝔾₅ ⟩ ∷ index/ ⟨ 𝔾₃ ⟩ ∷ index/ ⟨ 𝕍 ⟩ ∷ index/ ⟨ 𝔸₄ ⟩ ∷ []
           ≡ 12 ∷ 20 ∷ 15 ∷ 5 ∷ []
  indices/ = refl

  -- In A₄, V has index 3 and ⟨t⟩ index 4.
  indices-in-A₄ : indexIn ⟨ 𝔸₄ ⟩ ⟨ 𝕍 ⟩ V⊆A₄ ∷ indexIn ⟨ 𝔸₄ ⟩ ⟨ 𝔾₃ ⟩ ⟨t⟩⊆A₄ ∷ []
                ≡ 3 ∷ 4 ∷ []
  indices-in-A₄ = refl

  -- The tower law for V ⊆ A₄: 15 = 5 · 3.
  tower-V⊆A₄ : 15 ≡ 5 * 3
  tower-V⊆A₄ = tower ⟨ 𝔸₄ ⟩ ⟨ 𝕍 ⟩ V⊆A₄
```
