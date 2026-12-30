---
layout: default
file: "src/Groups/Sylow/Examples.lagda.md"
title: "Groups.Sylow.Examples module"
date: "2026-12-08"
author: "the agda-groups development team"
---

### p-groups and Sylow's theorems, evaluated

This is the `Groups.Sylow.Examples` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the
examples modules under `Groups/Sylow/Examples/`, which evaluate the
modules of `Groups.Sylow`.  They are three modules, each under three
seconds, as follows:

+  `Groups.Sylow.Examples.PrimePowers`: the powers of 2 and 3, decided, a number
   shown not to be a power of 3, and the exponents of divisors of `2³` and `3³`,
   with every lemma of `Groups.Sylow.PrimePowers` applied;
+  `Groups.Sylow.Examples.PGroups`: `V₄` as a 2-group whose center is all of it,
   the subgroup `⟨r⟩` of order 3 of `S₃` acting on `S₃` by conjugation, with
   `|S₃| ≡ |Fix(⟨r⟩)| (mod 3)`, and the subgroup `⟨s⟩` of order 2 acting on the
   three cosets of `⟨s⟩`, with the coset that it fixes, with every theorem of
   `Groups.Sylow.PGroups` applied;
+  `Groups.Sylow.Examples.Cauchy`: the triples of `S₃` whose product is 1,
   counted and rotated; the element of order `p` that Cauchy's theorem returns
   in `S₃`, `V₄` and `ℤ/6`, for each prime `p` that divides the order; `S₃`
   shown not to be a 2-group by an element of order 3, and `V₄` shown to be one
   by the orders of its elements, with every theorem of `Groups.Sylow.Cauchy`
   applied.

Like the examples modules it re-exports, it is imported by no barrel.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Sylow.Examples where

open import Groups.Sylow.Examples.PrimePowers  public
open import Groups.Sylow.Examples.PGroups      public
open import Groups.Sylow.Examples.Cauchy       public
```
