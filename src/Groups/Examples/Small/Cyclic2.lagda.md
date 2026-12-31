---
layout: default
file: "src/Groups/Examples/Small/Cyclic2.lagda.md"
title: "Groups.Examples.Small.Cyclic2 module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### The cyclic group of order 2, as a finite group

This is the `Groups.Examples.Small.Cyclic2` module of the agda-groups library.

It makes the cyclic group `ℤ/2` of the Agda Universal Algebra Library's
`Examples.Classical.Groups.CyclicGroup6`, which defines it beside `ℤ/6`, a
finite group of this library.  `ℤ/2` is `Fin 2` under addition modulo 2, with 0
the identity, built by that library's `eqsToGroup`; so `Groups.Tables.Basic`'s
`onFin` gives it the identity enumeration, whose index map is the identity (ADR
0001, § 1), and keeps the group itself: `FiniteGroup.group z2` is `z2-group`.
`Groups.Tables.Cyclic` gives the cyclic group `ℤ/n` of this library for every
`n ≥ 1`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Examples.Small.Cyclic2 where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Product.Base  using  ( proj₂ )
open import Level              using  ( 0ℓ )

-- Imports from agda-algebras --------------------------------------------------
open import Examples.Classical.Groups.CyclicGroup6  using  ( z2-group )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group  using  ( FiniteGroup )
open import Groups.Tables.Basic  using  ( onFin )
```
-->

```agda
-- The cyclic group ℤ/2, of order 2.
z2 : FiniteGroup 0ℓ 0ℓ
z2 = onFin (proj₂ z2-group)
```
