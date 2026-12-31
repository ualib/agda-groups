---
layout: default
file: "src/Groups/Examples/Small/Cyclic3.lagda.md"
title: "Groups.Examples.Small.Cyclic3 module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### The cyclic group of order 3, as a finite group

This is the `Groups.Examples.Small.Cyclic3` module of the agda-groups library.

It makes the cyclic group `ℤ/3` of the Agda Universal Algebra Library's
`Examples.Classical.Groups.CyclicGroup3` a finite group of this library.  `ℤ/3`
is `Fin 3` under addition modulo 3, with 0 the identity, built by that library's
`eqsToGroup`; so `Groups.Tables.Basic`'s `onFin` gives it the identity
enumeration, whose index map is the identity (ADR 0001, § 1), and keeps the
group itself: `FiniteGroup.group z3` is `z3-group`.  `Groups.Tables.Cyclic`
gives the cyclic group `ℤ/n` of this library for every `n ≥ 1`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Examples.Small.Cyclic3 where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Product.Base  using  ( proj₂ )
open import Level              using  ( 0ℓ )

-- Imports from agda-algebras --------------------------------------------------
open import Examples.Classical.Groups.CyclicGroup3  using  ( z3-group )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group  using  ( FiniteGroup )
open import Groups.Tables.Basic  using  ( onFin )
```
-->

```agda
-- The cyclic group ℤ/3, of order 3.
z3 : FiniteGroup 0ℓ 0ℓ
z3 = onFin (proj₂ z3-group)
```
