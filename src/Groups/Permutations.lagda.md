---
layout: default
file: "src/Groups/Permutations.lagda.md"
title: "Groups.Permutations module"
date: "2026-11-28"
author: "the agda-groups development team"
---

### Permutation groups

This is the `Groups.Permutations` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the
modules under `Groups/Permutations/`, which hold the symmetric groups and
the representation of a group by permutations (Aschbacher, Chapter 2).
The modules are the following:

+  `Groups.Permutations.Symmetric`: the symmetric group Sym(n) on
   `Fin n`, of order n!, with permutations stored as vectors of images
   and enumerated by a factorial numbering;
+  `Groups.Permutations.Cayley`: Cayley's theorem, that every finite
   group G is isomorphic to a subgroup of Sym(|G|), by the left regular
   representation.

The modules under `Groups/Permutations/Examples/` evaluate these:
`Groups.Permutations.Examples.Symmetric` the symmetric groups and groups
of permutations given by generators, and
`Groups.Permutations.Examples.Cayley` the left regular representations
of V₄, S₃ and A₅.  No barrel imports them, so a module that imports this
one neither checks the examples nor takes their names.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations where

open import Groups.Permutations.Symmetric  public
open import Groups.Permutations.Cayley     public
```
