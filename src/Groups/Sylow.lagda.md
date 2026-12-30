---
layout: default
file: "src/Groups/Sylow.lagda.md"
title: "Groups.Sylow module"
date: "2026-12-08"
author: "the agda-groups development team"
---

### p-groups and Sylow's theorems

This is the `Groups.Sylow` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the
modules under `Groups/Sylow/`, which hold the theory of p-groups and the
count of the fixed points of a p-group acting on a finite setoid, the
step that Cauchy's theorem and Sylow's three theorems apply to four
actions (Aschbacher, §§ 5 and 6; Kurzweil and Stellmacher, §§ 3.1 and
3.2).  The modules are the following:

+  `Groups.Sylow.PrimePowers`: for a prime `p`, the divisors of `pᵏ` are the
   powers `pʲ` with `j ≤ k`, so a divisor of a power of `p` is one, and `p`
   divides every power of `p` other than 1; being a power of `p` is decided by
   one test of divisibility, and a number `X > p` that `p²` does not divide is
   not a power of `p`;
+  `Groups.Sylow.PGroups`: p-groups and p-subgroups, each decided; subgroups and
   quotients of p-groups are p-groups; the orbits of a p-group have powers of
   `p` as their sizes, and `|X| ≡ |Fix(P)| (mod p)` for a p-group `P` acting on
   a finite setoid `X`, in the forms Cauchy's and Sylow's theorems apply, for a
   p-group and for a p-subgroup acting by restriction; and a normal subgroup
   `N ≠ 1` of a p-group `P` meets the center `Z(P)` in an element other than 1,
   so `Z(P) ≠ 1` when `P ≠ 1`;
+  `Groups.Sylow.Cauchy`: Cauchy's theorem, that a finite group whose order a
   prime `p` divides has an element of order `p` (Kurzweil and Stellmacher
   3.2.1), by McKay's proof: `ℤ/p` acts by rotation on the p-tuples whose
   product is 1, a set of `|G|ᵖ⁻¹` elements whose fixed points are the constant
   tuples `(x, ..., x)` with `xᵖ = 1`.  Its corollaries: a finite group is a
   p-group exactly when the order of each of its elements is a power of `p`; a
   subgroup with `xᵖ = 1` for every `x`, and so an elementary abelian subgroup,
   is a p-subgroup; and a primitive prime divisor of `aⁿ − 1` that divides `|G|`
   is the order of an element.

The modules under `Groups/Sylow/Examples/` evaluate these:
`Groups.Sylow.Examples.PrimePowers` the powers of 2 and 3 and their divisors,
`Groups.Sylow.Examples.PGroups` `V₄` as a 2-group, `⟨r⟩` acting on `S₃` by
conjugation, and `⟨s⟩` acting on the cosets of `⟨s⟩` in `S₃`, and
`Groups.Sylow.Examples.Cauchy` the elements of prime order that Cauchy's theorem
returns in `S₃`, `V₄` and `ℤ/6`.  No barrel imports them, so a module that
imports this one neither checks the examples nor takes their names.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Sylow where

open import Groups.Sylow.PrimePowers  public
open import Groups.Sylow.PGroups      public
open import Groups.Sylow.Cauchy       public
```
