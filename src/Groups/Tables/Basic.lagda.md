---
layout: default
file: "src/Groups/Tables/Basic.lagda.md"
title: "Groups.Tables.Basic module"
date: "2026-11-27"
author: "the agda-groups development team"
---

### Groups on Fin n

This is the `Groups.Tables.Basic` module of the agda-groups library.

A **group on `Fin n`** is a group whose carrier is `Fin n` under propositional
equality: a multiplication table, an identity and an inverse map on `Fin n`,
with the group laws.  The groups of the Agda Universal Algebra Library's
`Examples.Classical.Groups` (the Klein four-group, `ℤ/2`, `ℤ/3`, `ℤ/6`, `S₃` and
`A₅`) are of this kind, built by that library's `eqsToGroup`, and so are the
groups its `TableGroupBuilder` builds.  Such a group is a finite group with the
**identity enumeration**, whose index map is the identity, so it normalizes no
proof (ADR 0001, § 1).  `FinGroup` is the record of the data, and
`FinGroup.finiteGroup` the finite group, of order `n` by definition.

Two constructions on groups on `Fin n` are in modules of their own, as
follows:

+  `Groups.Tables.Retabulation`: every finite group re-tabulated as a
   group on `Fin |G|`, through its enumeration, and isomorphic to it;
+  `Groups.Tables.TableGroup`: the Agda Universal Algebra Library's table
   groups, built from permutations, as finite groups.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Tables.Basic where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base      using  ( Fin )
open import Data.Nat.Base      using  ( ℕ )
open import Data.Product.Base  using  ( _,_ ; proj₁ ; proj₂ )
open import Function.Base      using  ( id )
open import Level              using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality
                               using  ( _≡_ ; refl )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic
                                      using  ( Group ; _⊨ᵍᵖ_ ; opsToBareGroup
                                             ; eqsToGroup )
open import Classical.Theories.Group  using  ( Th-Group )
open import Setoid.Algebras.Basic     using  ( Algebra )
open import Setoid.Algebras.Finite.Irredundant
                                      using  ( IrredundantEnumeration )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group  using  ( FiniteGroup )
```
-->

#### Groups on Fin n

A group on `Fin n` is given by its multiplication `mul`, its identity
`unit` and its inverse map `inv`, with the group laws in the form the
Agda Universal Algebra Library states them for its algebra
`opsToBareGroup mul unit inv` (`laws`).  That library's `eqsToGroup` and
its examples build exactly this algebra, so a group they build, as it
stands, gives a `FinGroup` whose group is the same group, and that
library's theorems about it apply unchanged.

```agda
-- A group on Fin n under propositional equality.
record FinGroup : Type where
  field
    n     : ℕ
    mul   : Fin n → Fin n → Fin n
    unit  : Fin n
    inv   : Fin n → Fin n
    laws  : opsToBareGroup mul unit inv ⊨ᵍᵖ Th-Group

  -- The group, as the Agda Universal Algebra Library's Group.
  group : Group 0ℓ 0ℓ
  group = opsToBareGroup mul unit inv , laws

  -- The algebra of the group.
  algebra : Algebra 0ℓ 0ℓ
  algebra = proj₁ group

  -- The identity enumeration of Fin n.
  irredundant : IrredundantEnumeration algebra
  irredundant = record  { icard = n
                        ; ienum[_] = id
                        ; ienum-sur = λ x → x , refl
                        ; ienum-inj = id }

  -- The finite group, with the identity enumeration.
  finiteGroup : FiniteGroup 0ℓ 0ℓ
  finiteGroup = record { group = group ; irredundant = irredundant }

  -- Its order is n, by definition.
  order≡n : FiniteGroup.order finiteGroup ≡ n
  order≡n = refl
```

A group that the Agda Universal Algebra Library builds on `Fin n`, with
`eqsToGroup`, is a finite group by its laws alone: their type names the
operations, so Agda finds them.  `onFin (proj₂ 𝒢)` is the finite group whose
group is `𝒢` itself, up to Agda's own equality of records, so that library's
theorems about `𝒢` apply to it unchanged.

```agda
-- A group built on Fin n, as a finite group with the identity enumeration,
-- from its laws.
onFin : {n : ℕ} {mul : Fin n → Fin n → Fin n} {unit : Fin n}
        {inv : Fin n → Fin n}
  → opsToBareGroup mul unit inv ⊨ᵍᵖ Th-Group → FiniteGroup 0ℓ 0ℓ
onFin {n} {mul} {unit} {inv} laws = FinGroup.finiteGroup record
  { n = n ; mul = mul ; unit = unit ; inv = inv ; laws = laws }
```

A group on `Fin n` is also given by its operations and the five group
laws as equations, the arguments of the Agda Universal Algebra Library's
`eqsToGroup`.

```agda
-- A group on Fin n from its operations and the five group laws.
fromEqs : (n : ℕ) (mul : Fin n → Fin n → Fin n) (unit : Fin n)
          (inv : Fin n → Fin n)
  → (∀ a b c → mul (mul a b) c ≡ mul a (mul b c))
  → (∀ a → mul unit a ≡ a) → (∀ a → mul a unit ≡ a)
  → (∀ a → mul (inv a) a ≡ unit) → (∀ a → mul a (inv a) ≡ unit)
  → FinGroup
fromEqs n mul unit inv assoc idˡ idʳ invˡ invʳ = record
  { n = n ; mul = mul ; unit = unit ; inv = inv
  ; laws = eqsToGroup mul unit inv assoc idˡ idʳ invˡ invʳ .proj₂ }
```
