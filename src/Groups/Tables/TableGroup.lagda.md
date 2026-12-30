---
layout: default
file: "src/Groups/Tables/TableGroup.lagda.md"
title: "Groups.Tables.TableGroup module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### Table groups, as finite groups

This is the `Groups.Tables.TableGroup` module of the agda-groups library.

The Agda Universal Algebra Library's `TableGroupBuilder` builds a group on
`Fin n` (`Groups.Tables.Basic`) from a table whose elements are given as
permutations of `Fin d` (vectors of images), with associativity from the
faithful action rather than from a cubic sweep of the table.
`TableGroup` wraps it, so that the group it builds is a finite group of
this library, and its Boolean subgroups (`boolSubgroup`, a subgroup given
by its characteristic vector) are already the library's subgroups,
decidable subgroups of the same group.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Tables.TableGroup where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base      using  ( Fin )
open import Data.Nat.Base      using  ( ℕ )
open import Data.Product.Base  using  ( proj₂ )
open import Data.Vec.Base      using  ( Vec )
open import Level              using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality
                               using  ( _≡_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.TableGroup
                                      using  ( _⨁_ ; module TableGroupBuilder )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group  using  ( FiniteGroup )
open import Groups.Tables.Basic  using  ( FinGroup )
```
-->

#### Table groups

The Agda Universal Algebra Library's `TableGroupBuilder n d elt mul inv e` takes
a table on `Fin n` whose element `i` is the permutation `elt i` of `Fin d`,
given as its vector of images, and decides two hypotheses: the action is
faithful (`elt-inj?`) and the table computes composition (`mul-hom?`,
`elt (mul i j) ≡ elt i ⨁ elt j`, where `u ⨁ v` applies `v` first).  Its `Build`
takes them with the four linear laws of the identity and the inverse, and builds
the group `theGroup`, whose associativity comes from the faithful action.
`TableGroup` takes the same arguments, re-exports the builder's names, and adds
the finite group.  A Boolean subgroup, `boolSubgroup chi c∙ cε c⁻¹`, is a
decidable subgroup of `theGroup`, and so of `FiniteGroup.group finiteGroup`, the
same group.

```agda
-- The Agda Universal Algebra Library's table groups, as finite groups.
module TableGroup
  (n d  : ℕ)
  (elt  : Fin n → Vec (Fin d) d)
  (mul  : Fin n → Fin n → Fin n)
  (inv  : Fin n → Fin n)
  (e    : Fin n)
  where
  open TableGroupBuilder n d elt mul inv e public using ( elt-inj? ; mul-hom? )

  module Build
    (inj   : ∀ i j → elt i ≡ elt j → i ≡ j)
    (hom   : ∀ i j → elt (mul i j) ≡ elt i ⨁ elt j)
    (idˡ   : ∀ a → mul e a ≡ a)
    (idʳ   : ∀ a → mul a e ≡ a)
    (invˡ  : ∀ a → mul (inv a) a ≡ e)
    (invʳ  : ∀ a → mul a (inv a) ≡ e)
    where
    open TableGroupBuilder.Build
      n d elt mul inv e inj hom idˡ idʳ invˡ invʳ public
      using  ( mul-assoc ; theGroup ; theGroup-FiniteAlgebra ; chiPred
             ; chi-∙? ; chi-ε? ; chi-⁻¹? ; boolSubgroup )

    -- The table group on Fin n.
    finGroup : FinGroup
    finGroup = record  { n = n ; mul = mul ; unit = e ; inv = inv
                       ; laws = proj₂ theGroup }

    -- The table group, as a finite group with the identity enumeration.
    finiteGroup : FiniteGroup 0ℓ 0ℓ
    finiteGroup = FinGroup.finiteGroup finGroup
```
