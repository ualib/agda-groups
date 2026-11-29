---
layout: default
file: "src/Groups/Permutations/Examples.lagda.md"
title: "Groups.Permutations.Examples module"
date: "2026-11-28"
author: "the agda-groups development team"
---

### Permutation groups, evaluated

This is the `Groups.Permutations.Examples` module of the agda-groups
library.

It is a barrel module: it declares nothing of its own and re-exports the
examples modules under `Groups/Permutations/Examples/`, which evaluate
the modules of `Groups.Permutations`.  They are two modules, each under
three seconds, rather than one, as follows:

+  `Groups.Permutations.Examples.Symmetric`: the orders of Sym(3), Sym(4)
   and Sym(5), the factorial numbering, and groups of permutations given
   by generators in Sym(4) and Sym(5);
+  `Groups.Permutations.Examples.Cayley`: the left regular
   representations of V₄, S₃ and A₅, in Sym(4), Sym(6) and Sym(60).

Like the examples modules it re-exports, it is imported by no barrel.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples where

open import Groups.Permutations.Examples.Symmetric  public
open import Groups.Permutations.Examples.Cayley     public
```
