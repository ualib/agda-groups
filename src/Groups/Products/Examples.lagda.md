---
layout: default
file: "src/Groups/Products/Examples.lagda.md"
title: "Groups.Products.Examples module"
date: "2026-12-23"
author: "the agda-groups development team"
---

### Examples of direct products and powers

This is the `Groups.Products.Examples` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the
examples modules under `Groups/Products/Examples/`, which evaluate the
modules of `Groups.Products`.  They are two modules, each under three
seconds, rather than one, as follows:

+  `Groups.Products.Examples.Direct`: `ℤ/2 × S₃` and `ℤ/2 × ℤ/3`, with their
   orders, whether each is abelian, the coordinates, the factors as subgroups
   and the internal direct product;
+  `Groups.Products.Examples.Powers`: `(ℤ/2)²`, `(ℤ/3)²`, the product of the
   family `ℤ/2`, `ℤ/3` and `(ℤ/3)^Bool`, with their orders, the index map of
   `(ℤ/3)²`, whether each is abelian and elementary abelian, the coordinates,
   and `S₃²` nonabelian since `S₃` is.

Like the examples modules it re-exports, it is imported by no barrel.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Products.Examples where

open import Groups.Products.Examples.Direct public
open import Groups.Products.Examples.Powers public
```
