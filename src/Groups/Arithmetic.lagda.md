---
layout: default
file: "src/Groups/Arithmetic.lagda.md"
title: "Groups.Arithmetic module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### The arithmetic of group orders

This is the `Groups.Arithmetic` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the
modules under `Groups/Arithmetic/`, which hold the number theory that
arguments about the orders of finite groups run on, all of it on
agda-stdlib's natural numbers.  The modules are the following:

+  `Groups.Arithmetic.Basic`: prime divisors, and a prime divisor other
   than p of a number that is not a power of p; the identity
   aᵐ⁺ᵏ − 1 = aᵏ (aᵐ − 1) + (aᵏ − 1) and its consequences; and the order
   of a modulo m, with the multiples of the order;
+  `Groups.Arithmetic.Fermat`: Fermat's little theorem, by Lagrange's
   theorem in the group of units U(ℤ/p) (`Groups.Tables.Units`), and the
   order of a modulo a prime p, which divides p − 1;
+  `Groups.Arithmetic.PrimitiveDivisors`: primitive prime divisors of
   aⁿ − 1, decided and listed; such a prime is one modulo which a has
   order n, so it divides aʲ − 1 exactly when n divides j, and it is
   congruent to 1 modulo n;
+  `Groups.Arithmetic.SmallExponents`: Zsigmondy's theorem for the
   exponents 1, 2, 3, 4 and 6, by the factors of aⁿ − 1, with its
   exceptions.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Arithmetic where

open import Groups.Arithmetic.Basic              public
open import Groups.Arithmetic.Fermat             public
open import Groups.Arithmetic.PrimitiveDivisors  public
open import Groups.Arithmetic.SmallExponents     public
```
