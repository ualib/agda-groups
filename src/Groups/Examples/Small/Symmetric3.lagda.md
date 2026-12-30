---
layout: default
file: "src/Groups/Examples/Small/Symmetric3.lagda.md"
title: "Groups.Examples.Small.Symmetric3 module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### The symmetric group S₃, as a finite group

This is the `Groups.Examples.Small.Symmetric3` module of the agda-groups
library.

It makes the symmetric group `S₃` of the Agda Universal Algebra Library's
`Examples.Classical.Groups.SymmetricGroup3` a finite group of this library.
`S₃` is encoded as `e`, `r`, `r²`, `s`, `rs`, `r²s` on 0 to 5, with 0 the
identity, and built by that library's `eqsToGroup`; so `Groups.Tables.Basic`'s
`onFin` gives it the identity enumeration, whose index map is the identity (ADR
0001, § 1), and keeps the group itself: `FiniteGroup.group s3` is `s3-group`.
`Groups.Permutations.Symmetric` gives the symmetric group `Sym(n)` for every
`n`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Examples.Small.Symmetric3 where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Product.Base  using  ( proj₂ )
open import Level              using  ( 0ℓ )

-- Imports from agda-algebras --------------------------------------------------
open import Examples.Classical.Groups.SymmetricGroup3  using  ( s3-group )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group  using  ( FiniteGroup )
open import Groups.Tables.Basic  using  ( onFin )
```
-->

```agda
-- The symmetric group S₃, of order 6.
s3 : FiniteGroup 0ℓ 0ℓ
s3 = onFin (proj₂ s3-group)
```
