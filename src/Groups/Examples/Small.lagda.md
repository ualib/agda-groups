---
layout: default
file: "src/Groups/Examples/Small.lagda.md"
title: "Groups.Examples.Small module"
date: "2026-11-27"
author: "the agda-groups development team"
---

### Small groups, as finite groups

This is the `Groups.Examples.Small` module of the agda-groups library.

It makes the groups of the Agda Universal Algebra Library's
`Examples.Classical.Groups` finite groups of this library: the Klein four-group
`V₄`, the cyclic groups `ℤ/2`, `ℤ/3` and `ℤ/6`, the symmetric group `S₃` and the
alternating group `A₅`.  Each is a group on `Fin n` under propositional
equality, with 0 the identity, built by that library's `eqsToGroup`, so
`Groups.Tables.Basic`'s `onFin` gives it the identity enumeration, whose index
map is the identity (ADR 0001, § 1), and keeps the group itself:
`FiniteGroup.group a5` is `a5-group`, and that library's theorems about it (`A₅`
is simple, say) apply unchanged.

It is a barrel module: it declares nothing of its own and re-exports the
modules under `Groups/Examples/Small/`, one for each group, as follows:

+  `Groups.Examples.Small.KleinFour`: the Klein four-group `V₄` (`v4`), the
   group of `Fin 4` under the bitwise exclusive or of the two-bit codes;
+  `Groups.Examples.Small.Cyclic2`, `Groups.Examples.Small.Cyclic3` and
   `Groups.Examples.Small.Cyclic6`: the cyclic groups `ℤ/2`, `ℤ/3` and `ℤ/6`
   (`z2`, `z3`, `z6`), `Fin n` under addition modulo `n`;
+  `Groups.Examples.Small.Symmetric3`: the symmetric group `S₃` (`s3`), encoded
   as `e`, `r`, `r²`, `s`, `rs`, `r²s` on 0 to 5;
+  `Groups.Examples.Small.Alternating5`: the alternating group `A₅` (`a5`), the
   group of the even permutations of five points, on `Fin 60`; and its
   generators `s = (0 1 2 3 4)` and `t = (0 1 2)` (`a5-s`, `a5-t`), with two
   double transpositions that fix the point 4 (`a5-v₁`, `a5-v₂`), which with 1
   and their product form a Klein four-group in `A₅`, a Sylow 2-subgroup.

A module of the library imports the module of the group it uses, never this one,
so that a module that needs `S₃` does not check `A₅`, which the Agda Universal
Algebra Library marks slow to check.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Examples.Small where

open import Groups.Examples.Small.Alternating5  public
open import Groups.Examples.Small.Cyclic2       public
open import Groups.Examples.Small.Cyclic3       public
open import Groups.Examples.Small.Cyclic6       public
open import Groups.Examples.Small.KleinFour     public
open import Groups.Examples.Small.Symmetric3    public
```
