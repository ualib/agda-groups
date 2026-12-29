---
layout: default
file: "src/Groups/Products.lagda.md"
title: "Groups.Products module"
date: "2026-12-23"
author: "the agda-groups development team"
---

### Direct products and powers

This is the `Groups.Products` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the
modules under `Groups/Products/`.  They make the Agda Universal Algebra
Library's direct products and powers of groups finite groups of this
library, each with an enumeration computed from those of its factors.
The internal direct product of two subgroups is
`Groups.Subgroups.Products`'.  The modules are the following:

+  `Groups.Products.Direct`: the direct product `G × K` of two finite groups, of
   order `|G| |K|`; its projections and inclusions; the factors `G × 1` and
   `1 × K` as decidable subgroups, of orders `|G|` and `|K|` and isomorphic to
   `G` and `K`; `G × K` as the internal direct product of its factors, and an
   internal direct product as the direct product of its factors as finite
   groups; and `G × K` abelian exactly when `G` and `K` are;
+  `Groups.Products.Powers`: the direct product of a family of finite groups, of
   order the product of their orders, and the power `Gᵏ`, its constant case, of
   order `|G|ᵏ`, with their projections, inclusions and factors, as for `G × K`,
   and each abelian exactly when its factors are (for `Gᵏ`, when `k ≥ 1`); and
   the power `Gᴵ` over a finite set `I`, of order `|G|^|I|`, with its
   projections, abelian when `G` is.

Their examples are in `Groups.Products.Examples`, a barrel over the
modules under `Groups/Products/Examples/`, which no barrel imports.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Products where

open import Groups.Products.Direct  public
open import Groups.Products.Powers  public
```
