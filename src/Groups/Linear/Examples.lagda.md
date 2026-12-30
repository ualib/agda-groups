---
layout: default
file: "src/Groups/Linear/Examples.lagda.md"
title: "Groups.Linear.Examples module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### The general linear groups, evaluated

This is the `Groups.Linear.Examples` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the
examples modules under `Groups/Linear/Examples/`, which evaluate the
modules of `Groups.Linear`.  They are two modules, as follows:

+  `Groups.Linear.Examples.Orders`: `|GL₂(2)| = 6`, `|GL₂(3)| = 48` and
   `|GL₃(2)| = 168`, the order formula's product, the counts of the invertible
   matrices by the determinant, `|SL₂(3)| = 24`, `|GL₂(3) : SL₂(3)| = 2`,
   `|Z(GL₂(3))| = 2`, and the seven points of `F₂³`;
+  `Groups.Linear.Examples.Isomorphism`: `GL₂(2) ≅ S₃`, by a table that is
   decided to be the action on the nonzero vectors of `F₂²`.

Like the examples modules it re-exports, it is imported by no barrel.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Linear.Examples where

open import Groups.Linear.Examples.Orders       public
open import Groups.Linear.Examples.Isomorphism  public
```
