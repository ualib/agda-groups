---
layout: default
file: "src/Groups.lagda.md"
title: "Groups module"
date: "2026-11-25"
author: "the agda-groups development team"
---

### Groups

This is the `Groups` module of the agda-groups library: finite group theory
in Agda, on the group theory of the [Agda Universal Algebra Library][].

It is a barrel module: it declares nothing of its own and re-exports the
barrels of the directories under `Groups/`, each of which lists and
re-exports the modules of its directory, as follows:

+  `Groups.Finite`: finite setoids, decidable subsets and their sizes,
   sums and partitions, and finite groups with their orders;
+  `Groups.Subgroups`: the subgroups of a finite group, decided and
   counted, the subgroups given by generators, a subgroup as a finite
   group, the notions about subgroups that later modules state, cosets
   and the index, and products of subgroups;
+  `Groups.Homomorphisms`: homomorphisms, monomorphisms and isomorphisms
   of groups, from maps that preserve the product;
+  `Groups.Products`: the direct product of two finite groups and of a family of
   them, and the powers `Gᵏ` and `Gᴵ`, as finite groups, with their coordinates
   (for `Gᴵ`, its projections) and the factors of `G × K`, of a family and of
   `Gᵏ` as subgroups;
+  `Groups.Tables`: groups on `Fin n`, every finite group re-tabulated as one,
   the Agda Universal Algebra Library's table groups, the cyclic groups `ℤ/n`,
   and the groups of units `U(ℤ/p)`;
+  `Groups.Permutations`: the symmetric groups `Sym(n)` and Cayley's theorem;
+  `Groups.Sylow`: the divisors of a power of a prime, p-groups and p-subgroups,
   the count of the fixed points of a p-group acting on a finite setoid modulo
   `p`, the center of a p-group, and Cauchy's theorem;
+  `Groups.Factorization`: a finite group `G = AB` as the product of two
   subgroups: the order criterion, the conjugates and the overgroups of the
   factors, the transitive actions of one factor on the cosets of the other, and
   the Frattini argument;
+  `Groups.Arithmetic`: the order of `a` modulo `m`, Fermat's little theorem,
   primitive prime divisors of `aⁿ − 1` and their properties, and Zsigmondy's
   theorem for the exponents 1, 2, 3, 4 and 6;
+  `Groups.Linear`: the general linear groups `GL_n(F)` over a finite field,
   their order, their actions on ordered bases, vectors and points, the special
   linear groups and the center (over the fields of `Fields` and the linear
   algebra of `LinearAlgebra`, two namespaces of this library beside `Groups`,
   to become libraries of their own);
+  `Groups.Examples`: the small groups `V₄`, `ℤ/2`, `ℤ/3`, `ℤ/6`, `S₃` and `A₅`
   as finite groups.

The examples modules of each directory, which evaluate its lemmas, are
listed in its barrel and imported by none.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups where

open import Groups.Finite         public
open import Groups.Subgroups      public
open import Groups.Homomorphisms  public
open import Groups.Products       public
open import Groups.Tables         public
open import Groups.Permutations   public
open import Groups.Sylow          public
open import Groups.Factorization  public
open import Groups.Arithmetic     public
open import Groups.Linear         public
open import Groups.Examples       public
```

[Agda Universal Algebra Library]: https://github.com/ualib/agda-algebras
