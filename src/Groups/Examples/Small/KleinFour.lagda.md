---
layout: default
file: "src/Groups/Examples/Small/KleinFour.lagda.md"
title: "Groups.Examples.Small.KleinFour module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### The Klein four-group, as a finite group

This is the `Groups.Examples.Small.KleinFour` module of the agda-groups library.

It makes the Klein four-group `V₄` of the Agda Universal Algebra Library's
`Examples.Classical.Groups.KleinFourGroup` a finite group of this library.  `V₄`
is the group of `Fin 4` under the bitwise exclusive or of the two-bit codes,
with 0 the identity, built by that library's `eqsToGroup`; so
`Groups.Tables.Basic`'s `onFin` gives it the identity enumeration, whose index
map is the identity (ADR 0001, § 1), and keeps the group itself:
`FiniteGroup.group v4` is `v4-group`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Examples.Small.KleinFour where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Product.Base  using  ( proj₂ )
open import Level              using  ( 0ℓ )

-- Imports from agda-algebras --------------------------------------------------
open import Examples.Classical.Groups.KleinFourGroup  using  ( v4-group )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group  using  ( FiniteGroup )
open import Groups.Tables.Basic  using  ( onFin )
```
-->

```agda
-- The Klein four-group, of order 4.
v4 : FiniteGroup 0ℓ 0ℓ
v4 = onFin (proj₂ v4-group)
```
