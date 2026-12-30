---
layout: default
file: "src/Groups/Factorization/Examples.lagda.md"
title: "Groups.Factorization.Examples module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Factorizations of S₄, evaluated

This is the `Groups.Factorization.Examples` module of the agda-groups
library.

It is a barrel module: it declares nothing of its own and re-exports the
examples modules under `Groups/Factorization/Examples/`, which evaluate the
modules of `Groups.Factorization` on `S₄ = Sym(4)`.  They are four modules, each
under three seconds, as follows:

+  `Groups.Factorization.Examples.Basic`:
   `S₄ = G₀ C₄ = G₀ V = G₀ D₄ = A₄ T = C₃ D₄`, for the stabilizer `G₀` of a
   point and subgroups `C₄`, `C₃` and `T` cyclic, `V` the Klein four-group, `D₄`
   dihedral and `A₄` alternating, each decided, with the order criterion;
+  `Groups.Factorization.Examples.Conjugates`: `S₄ = G₀^(0 1) D₄^(0 1 2)`, with
   the meet of the conjugates of order 2; `S₄ ≠ G₀ G₀^(0 1)`; and `S₄ = A₄ D₄`
   and `A₄ = C₃ (D₄ ∩ A₄)`, from `S₄ = C₃ D₄`;
+  `Groups.Factorization.Examples.Transitivity`: `G₀` transitive on the cosets
   of `C₄` and `C₄` on the cosets of `G₀`, with the stabilizer and
   `|C₄ : C₄ ∩ G₀| = |S₄ : G₀|`; and `|C₃ : C₃ ∩ G₀| = 3 < 4 = |S₄ : G₀|`, where
   `S₄ ≠ C₃ G₀`;
+  `Groups.Factorization.Examples.Frattini`: the Frattini argument for `C₃` and
   `A₄`, and `S₄ ≠ N(C₄) V`.

The operations of the group `Sym(n)` are opaque
(`Groups.Permutations.Symmetric`), so a definition that computes through them
(an order by `refl`, a decision by `from-yes`, the certificate of a subgroup
given by generators) sits in an `opaque` block that unfolds `_∙ₛ_`, and a block
after the first names the nearest block before it, so that by transitivity it
may read every earlier one; `CONTRIBUTING.md` gives the rule, and ADR 0001,
§ 10, the reason.

Like the examples modules it re-exports, it is imported by no barrel.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Factorization.Examples where

open import Groups.Factorization.Examples.Basic         public
open import Groups.Factorization.Examples.Conjugates    public
open import Groups.Factorization.Examples.Transitivity  public
open import Groups.Factorization.Examples.Frattini      public
```
