---
layout: default
file: "src/Groups/Homomorphisms/Examples.lagda.md"
title: "Groups.Homomorphisms.Examples module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### Homomorphisms, evaluated

This is the `Groups.Homomorphisms.Examples` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the
examples modules under `Groups/Homomorphisms/Examples/`, which evaluate
the modules of `Groups.Homomorphisms`.  They are two modules, each under
three seconds, rather than one, as follows:

+  `Groups.Homomorphisms.Examples.Quotients`: `S₃` by `A₃` as a group of order
   2, the subgroups of `S₃/A₃` and every theorem of
   `Groups.Homomorphisms.Quotients` applied there, and quotients of `ℤ/6` and
   `V₄`;
+  `Groups.Homomorphisms.Examples.SecondIsomorphism`: the second isomorphism
   theorem in `S₃`, for `⟨s⟩` and `A₃`, with every theorem of
   `Groups.Homomorphisms.SecondIsomorphism` applied.

Like the examples modules it re-exports, it is imported by no barrel.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Homomorphisms.Examples where

open import Groups.Homomorphisms.Examples.Quotients          public
open import Groups.Homomorphisms.Examples.SecondIsomorphism  public
```
