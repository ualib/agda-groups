---
layout: default
file: "src/Groups/Arithmetic/Examples.lagda.md"
title: "Groups.Arithmetic.Examples module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### The arithmetic of group orders, evaluated

This is the `Groups.Arithmetic.Examples` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the
examples modules under `Groups/Arithmetic/Examples/`, which evaluate the
modules of `Groups.Arithmetic`, and `Groups.Tables.Units` and
`Groups.Tables.PrimeFieldUnits`.  They are two modules, each under three
seconds, as follows:

+  `Groups.Arithmetic.Examples.Fermat`: the order of 2 modulo 7, given and
   found; the group of units `U(ℤ/7)`, the inverse of 3 and the powers of 3;
   Fermat's little theorem for 7, with the order of 3 modulo 7 as the order of
   `[3]` in `U(ℤ/7)`, and every public name of `Groups.Arithmetic.Basic` and
   `Groups.Arithmetic.Fermat` applied; and `U(ℤ/7)` isomorphic to the units of
   the field `ℤ/7`;
+  `Groups.Arithmetic.Examples.PrimitiveDivisors`: the primitive prime divisors
   of `2ⁿ − 1` for `n ≤ 12` and of `3ⁿ − 1` for `n ≤ 7`, listed by the decision;
   the exceptions `2¹ − 1`, `3² − 1`, `7² − 1` and `2⁶ − 1`, which have none;
   and the small exponents, with every public name of
   `Groups.Arithmetic.PrimitiveDivisors` and `Groups.Arithmetic.SmallExponents`
   applied.

Like the examples modules it re-exports, it is imported by no barrel.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Arithmetic.Examples where

open import Groups.Arithmetic.Examples.Fermat             public
open import Groups.Arithmetic.Examples.PrimitiveDivisors  public
```
