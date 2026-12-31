---
layout: default
file: "src/Groups/Homomorphisms.lagda.md"
title: "Groups.Homomorphisms module"
date: "2026-11-28"
author: "the agda-groups development team"
---

### Homomorphisms

This is the `Groups.Homomorphisms` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the
modules under `Groups/Homomorphisms/`.  A homomorphism of groups is the
Agda Universal Algebra Library's homomorphism of algebras, `hom`, built
from a map that preserves the product.  The modules are the following:

+  `Groups.Homomorphisms.Basic`: homomorphisms, monomorphisms and
   isomorphisms of groups, each built from a map of the setoids that
   preserves the product (`groupHom`, `groupMon`, `groupIso`);
+  `Groups.Homomorphisms.Quotients`: the quotient group `G/N` by a normal
   subgroup, on `G`'s carrier under the congruence of `N`, a finite group of
   order `|G : N|`, with the projection onto it and its kernel; images and
   preimages of subgroups; and the correspondence theorem;
+  `Groups.Homomorphisms.SecondIsomorphism`: the second isomorphism theorem,
   `HN/N ≅ H/(H ∩ N)`, and `|HN : N| = |H : H ∩ N|`.

Their examples are in `Groups.Homomorphisms.Examples`, a barrel over the
modules under `Groups/Homomorphisms/Examples/`, which no barrel imports.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Homomorphisms where

open import Groups.Homomorphisms.Basic              public
open import Groups.Homomorphisms.Quotients          public
open import Groups.Homomorphisms.SecondIsomorphism  public
```
