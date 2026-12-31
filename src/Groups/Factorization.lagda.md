---
layout: default
file: "src/Groups/Factorization.lagda.md"
title: "Groups.Factorization module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Factorizations of a finite group

This is the `Groups.Factorization` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the modules
under `Groups/Factorization/`, which hold the elementary facts about a finite
group `G = AB`, the product of two subgroups `A` and `B` (Dixon, *Problems in
Group Theory*, Chapter 9; Kurzweil and Stellmacher, § 1.1).  The modules are the
following:

+  `Groups.Factorization.Basic`: `G = AB`, the Agda Universal Algebra Library's
   `Factors`, decided; the order criterion, `|A| |B| ≤ |G| |A ∩ B|` with
   equality exactly when `G = AB`; `G = A^g B^h` for all `g` and `h`, with
   `A^g ∩ B^h` a conjugate of `A ∩ B`; `G = A A^g` only when `G = A`, so that a
   proper subgroup is not conjugate to a subgroup that it factorizes `G` with;
   and, for `A ⊆ C`, `G = CB` and `C = A (B ∩ C)`, the Dedekind identity;
+  `Groups.Factorization.Transitivity`: `A` acting on the right cosets of `B` by
   right multiplication; it is transitive exactly when `G = AB`, and so is `B`
   on the cosets of `A`; the stabilizer in `A` of the coset `B` is `A ∩ B`; and
   `|A : A ∩ B| ≤ |G : B|`, with equality exactly when `G = AB`;
+  `Groups.Factorization.Frattini`: the Frattini argument after Aschbacher
   (6.3), for subgroups `X` and `H`, with none of his hypotheses on `H`:
   `G = N_G(X) H` exactly when every conjugate of `X` is a conjugate by an
   element of `H`.

The modules under `Groups/Factorization/Examples/` evaluate these on `S₄`:
`Groups.Factorization.Examples.Basic` five factorizations of `S₄` by two proper
subgroups with the order criterion, `Groups.Factorization.Examples.Conjugates`
the conjugates and the overgroups of the factors and a pair of conjugate
subgroups that does not factorize `S₄`,
`Groups.Factorization.Examples.Transitivity` the transitive subgroups, the
stabilizer and the index, and `Groups.Factorization.Examples.Frattini` the
Frattini argument.  No barrel imports them, so a module that imports this one
neither checks the examples nor takes their names.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Factorization where

open import Groups.Factorization.Basic         public
open import Groups.Factorization.Transitivity  public
open import Groups.Factorization.Frattini      public
```
