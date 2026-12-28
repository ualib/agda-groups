---
layout: default
file: "src/Groups/Subgroups/Examples.lagda.md"
title: "Groups.Subgroups.Examples module"
date: "2026-11-29"
author: "the agda-groups development team"
---

### Subgroups, evaluated

This is the `Groups.Subgroups.Examples` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the
examples modules under `Groups/Subgroups/Examples/`, which evaluate the
modules of `Groups.Subgroups`.  They are nine modules, each under three
seconds, rather than one, as follows:

+  `Groups.Subgroups.Examples.Basic`: the orders of V₄, S₃ and A₅ and of
   their subgroups, among them four subgroups of A₅ given by generators,
   and the decisions of `Groups.Subgroups.Basic`,
   `Groups.Subgroups.Generated`, `Groups.Subgroups.Group` and
   `Groups.Subgroups.Notions`;
+  `Groups.Subgroups.Examples.Cosets`: the cosets and indices of the
   subgroups of S₃, in each form, with every theorem of
   `Groups.Subgroups.Cosets` and `Groups.Subgroups.Tower` applied;
+  `Groups.Subgroups.Examples.Indices`: the indices of the four subgroups
   of A₅, in each form, and the tower law in A₄;
+  `Groups.Subgroups.Examples.Products`: products of subgroups of S₃,
   with every theorem of `Groups.Subgroups.Products` applied, among them
   to two sets ⟨s⟩⟨rs⟩ and ⟨rs⟩⟨s⟩ that are not subgroups and to the
   complements to A₃; V₄ and ℤ/6 as internal direct products; and
   translates of a decidable subset of S₃;
+  `Groups.Subgroups.Examples.Permuting`: two subgroups of A₅, neither
   normal, one normalized by the other, whose product is A₄;
+  `Groups.Subgroups.Examples.Normalizers`: the center of S₃ and of V₄,
   the centralizers of the elements of S₃, and the normalizers decided
   by one inclusion, with every theorem of
   `Groups.Subgroups.Normalizers` applied;
+  `Groups.Subgroups.Examples.Closure`: subgroups of S₃ and A₅ generated
   by lists and by a decidable subset, decided by their closures beside
   the certified decider, with every theorem of
   `Groups.Subgroups.Closure` applied;
+  `Groups.Subgroups.Examples.Cyclic`: the orders of the elements of S₃
   and of three elements of A₅, with every theorem of
   `Groups.Subgroups.Cyclic` applied;
+  `Groups.Subgroups.Examples.Sealed`: lemmas on cosets applied at
   `A₄ ≤ A₅` taken as a group through its sealed view, where each
   exhausts the heap in the group itself with its elements left to
   Agda, one of them brought back to the group, and every name of
   `Groups.Finite.Sealed` and `Groups.Subgroups.Sealed` applied.

Like the examples modules it re-exports, it is imported by no barrel.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Subgroups.Examples where

open import Groups.Subgroups.Examples.Basic        public
open import Groups.Subgroups.Examples.Cosets       public
open import Groups.Subgroups.Examples.Indices      public
open import Groups.Subgroups.Examples.Products     public
open import Groups.Subgroups.Examples.Permuting    public
open import Groups.Subgroups.Examples.Normalizers  public
open import Groups.Subgroups.Examples.Closure      public
open import Groups.Subgroups.Examples.Cyclic       public
open import Groups.Subgroups.Examples.Sealed       public
```
