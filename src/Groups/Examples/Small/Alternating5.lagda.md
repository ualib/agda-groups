---
layout: default
file: "src/Groups/Examples/Small/Alternating5.lagda.md"
title: "Groups.Examples.Small.Alternating5 module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### The alternating group A₅, as a finite group

This is the `Groups.Examples.Small.Alternating5` module of the agda-groups
library.

It makes the alternating group `A₅` of the Agda Universal Algebra Library's
`Examples.Classical.Groups.AlternatingGroup5` a finite group of this library,
and names four of its elements.  `A₅` is the group of the even permutations of
five points, on `Fin 60`, with 0 the identity, built by that library's
`eqsToGroup`; so `Groups.Tables.Basic`'s `onFin` gives it the identity
enumeration, whose index map is the identity (ADR 0001, § 1), and keeps the
group itself: `FiniteGroup.group a5` is `a5-group`, and that library's theorems
about it (`A₅` is simple, say) apply unchanged.  That library marks its `A₅` and
`A₅`'s tables slow to check, so a module that needs a small group other than
`A₅` imports that group's module, not this one.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Examples.Small.Alternating5 where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin           using  ( #_ )
open import Data.Fin.Base      using  ( Fin )
open import Data.Product.Base  using  ( proj₂ )
open import Level              using  ( 0ℓ )

-- Imports from agda-algebras --------------------------------------------------
open import Examples.Classical.Groups.AlternatingGroup5  using  ( a5-group )
open import Examples.Classical.Groups.AlternatingGroup5.Tables
                                                         using  ( a5-gen-s
                                                                ; a5-gen-t )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group  using  ( FiniteGroup )
open import Groups.Tables.Basic  using  ( onFin )
```
-->

#### The group

```agda
-- The alternating group A₅, of order 60.
a5 : FiniteGroup 0ℓ 0ℓ
a5 = onFin (proj₂ a5-group)
```

#### Elements of A₅

The Agda Universal Algebra Library's generators of `A₅`, `s = (0 1 2 3 4)` and
`t = (0 1 2)`, and two double transpositions that fix the point 4, which with 1
and their product form a Klein four-group in `A₅`, a Sylow 2-subgroup.

```agda
-- The generators s = (0 1 2 3 4) and t = (0 1 2) of A₅.
a5-s a5-t : Fin 60
a5-s = a5-gen-s
a5-t = a5-gen-t

-- Two double transpositions that fix the point 4.
a5-v₁ a5-v₂ : Fin 60
a5-v₁ = # 13
a5-v₂ = # 30
```
