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
modules of `Groups.Subgroups`.  They are three modules, each under three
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
   of A₅, in each form, and the tower law in A₄.

Like the examples modules it re-exports, it is imported by no barrel.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Subgroups.Examples where

open import Groups.Subgroups.Examples.Basic    public
open import Groups.Subgroups.Examples.Cosets   public
open import Groups.Subgroups.Examples.Indices  public
```
