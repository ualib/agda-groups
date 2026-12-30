---
layout: default
file: "src/Groups/Linear.lagda.md"
title: "Groups.Linear module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### The general and special linear groups

This is the `Groups.Linear` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the modules
under `Groups/Linear/`, the general linear groups `GL_n(F)` over a finite field
and their subgroups (Rotman, Chapter 8; Wilson, § 3.3; Aschbacher, § 13).  The
modules are the following:

+  `Groups.Linear.Basic`: `GL_n(F)`, its elements held with their inverses, as a
   finite group enumerated by ordered bases;
+  `Groups.Linear.GL`: the order formula (Rotman, Theorem 8.5) and the
   textbook's count of the invertible matrices, the regular action on
   ordered bases, and the transitive actions on the nonzero vectors and
   on the points, with the orders of their stabilizers;
+  `Groups.Linear.SL`: the determinant as a homomorphism onto `F^×`, `SL_n(F)`
   as its kernel, normal of index `q − 1`, and the center of `GL_n(F)`, the
   `q − 1` scalar matrices.

The modules under `Groups/Linear/Examples/` evaluate these:
`Groups.Linear.Examples.Orders` the orders of `GL₂(2)`, `GL₂(3)` and `GL₃(2)`,
the textbook's counts, `|SL₂(3)|`, `|Z(GL₂(3))|` and the seven points of `F₂³`,
and `Groups.Linear.Examples.Isomorphism` `GL₂(2) ≅ S₃`.  No barrel imports them,
so a module that imports this one neither checks the examples nor takes their
names.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Linear where

open import Groups.Linear.Basic  public
open import Groups.Linear.GL     public
open import Groups.Linear.SL     public
```
