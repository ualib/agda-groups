---
layout: default
file: "src/Groups/Permutations/Examples.lagda.md"
title: "Groups.Permutations.Examples module"
date: "2026-11-28"
author: "the agda-groups development team"
---

### Permutation groups, evaluated

This is the `Groups.Permutations.Examples` module of the agda-groups
library.

It is a barrel module: it declares nothing of its own and re-exports the
examples modules under `Groups/Permutations/Examples/`, which evaluate
the modules of `Groups.Permutations`.  They are eighteen modules, rather
than one, each under three seconds on a quiet machine but three: the
one on the induced group, which takes a little over three, and the two
on the cosets of the dihedral group of order 8, which take three and a
half to four, as follows:

+  `Groups.Permutations.Examples.Symmetric`: the orders of `Sym(3)`, `Sym(4)`
   and `Sym(5)`, the factorial numbering, and groups of permutations given by
   generators in `Sym(4)` and `Sym(5)`;
+  `Groups.Permutations.Examples.Cayley`: the left regular representations of
   `V₄`, `S₃` and `A₅`, in `Sym(4)`, `Sym(6)` and `Sym(60)`;
+  `Groups.Permutations.Examples.Actions`: the actions of `Sym(3)` on three
   points, and of `S₃` on itself, on the cosets, the conjugates and the subsets,
   with each law and theorem of `Groups.Permutations.Actions` applied;
+  `Groups.Permutations.Examples.Orbits`: the orbits and stabilizers of `Sym(3)`
   and `⟨(0 1)⟩` on three points, and of `S₃` on the cosets of `⟨s⟩`, on itself
   by conjugation and on the conjugates of `⟨s⟩`, and the stabilizer of a subset
   of `S₃`, with each theorem of `Groups.Permutations.Orbits` applied;
+  `Groups.Permutations.Examples.Alternating`: `A₅` on the five cosets of `A₄`,
   by the orbit-stabilizer theorem;
+  `Groups.Permutations.Examples.Conjugates`: the numbers of conjugates of the
   elements and of two subgroups of `S₃`, against the indices of their
   centralizers and normalizers, and the center of `S₃` as the fixed points of
   conjugation, with each theorem of `Groups.Permutations.Conjugates` applied;
+  `Groups.Permutations.Examples.ClassEquation`: the conjugacy classes of `S₃`
   and `V₄`, their sizes, and their class equations, `6 = 1 + 2 + 3` and
   `4 = 4 + 0`, with each theorem of `Groups.Permutations.ClassEquation`
   applied;
+  `Groups.Permutations.Examples.Pairs`: the ordered and unordered pairs of
   points of `S₄` on four points, the actions on them, its 2-transitivity and
   the stabilizer of a pair;
+  `Groups.Permutations.Examples.Primitivity`: `S₄` on four points is primitive
   and its point stabilizer maximal (Cameron's Theorem 1.7(a) and (c)), the
   Klein four-group is transitive (1.7(b)), and `S₄ = G₀ ⟨(0 1 2 3)⟩`
   (Aschbacher (5.20));
+  `Groups.Permutations.Examples.Blocks`: the diagonals of a square as a block
   system of the dihedral group `D₄`, through the stabilizer of a diagonal
   (Aschbacher (5.18)), so that `D₄` is imprimitive;
+  `Groups.Permutations.Examples.Homogeneity`: the criterion for 2-homogeneity
   of `Groups.Permutations.Homogeneity` applied to `S₄` with the stabilizer of
   `{0, 1}`;
+  `Groups.Permutations.Examples.Matching` and
   `Groups.Permutations.Examples.Bipartition`: its first two cases on `D₄`, with
   the stabilizer of a diagonal (a perfect matching) and of a side (the square,
   a complete bipartite graph), each giving the diagonals as a congruence;
+  `Groups.Permutations.Examples.Representations`: `Sym(3)` on the three cosets
   of `⟨(0 1)⟩`, a faithful action whose image is all of `Sym(3)`, with each
   lemma of `Groups.Permutations.Representations` applied;
+  `Groups.Permutations.Examples.Induced`: `D₄` on the square is its own induced
   group, transitive and imprimitive, with each lemma of
   `Groups.Permutations.Induced` applied; `Sym(4)` is transitive on four points
   because its subgroup `D₄` is; and the induced group of `Sym(4)`, which is
   primitive, is primitive;
+  `Groups.Permutations.Examples.CosetRepresentations`: `D₄` on the four cosets
   of a point stabilizer, a core-free subgroup of order 2: a faithful action,
   whose image is a transitive group of order 8 isomorphic to `D₄`, with the
   quotient by the core stated three ways;
+  `Groups.Permutations.Examples.Cores`: `D₄` on the cosets of its center, where
   the kernel is the center and the image has order 4;
+  `Groups.Permutations.Examples.Regular`: the right and the left regular
   representations of `S₃` and of `V₄`, conjugate by the inversion of the
   points, and equal for `V₄` alone.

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

module Groups.Permutations.Examples where

open import Groups.Permutations.Examples.Symmetric      public
open import Groups.Permutations.Examples.Cayley         public
open import Groups.Permutations.Examples.Actions        public
open import Groups.Permutations.Examples.Orbits         public
open import Groups.Permutations.Examples.Alternating    public
open import Groups.Permutations.Examples.Conjugates     public
open import Groups.Permutations.Examples.ClassEquation  public
open import Groups.Permutations.Examples.Pairs          public
open import Groups.Permutations.Examples.Primitivity    public
open import Groups.Permutations.Examples.Blocks         public
open import Groups.Permutations.Examples.Homogeneity    public
open import Groups.Permutations.Examples.Matching       public
open import Groups.Permutations.Examples.Bipartition    public
open import Groups.Permutations.Examples.Representations
                                                        public
open import Groups.Permutations.Examples.Induced        public
open import Groups.Permutations.Examples.CosetRepresentations
                                                        public
open import Groups.Permutations.Examples.Cores          public
open import Groups.Permutations.Examples.Regular        public
```
