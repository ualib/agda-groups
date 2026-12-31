---
layout: default
file: "src/Groups/Permutations.lagda.md"
title: "Groups.Permutations module"
date: "2026-11-28"
author: "the agda-groups development team"
---

### Permutation groups

This is the `Groups.Permutations` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the
modules under `Groups/Permutations/`, which hold the symmetric groups,
the representation of a group by permutations (Aschbacher, Chapter 2),
and the blocks and primitivity of actions (Cameron, *Permutation
Groups*, Chapter 1).  The modules are the following:

+  `Groups.Permutations.Symmetric`: the symmetric group `Sym(n)` on `Fin n`, of
   order `n!`, with permutations stored as vectors of images and enumerated by a
   factorial numbering;
+  `Groups.Permutations.Cayley`: Cayley's theorem, that every finite group `G`
   is isomorphic to a subgroup of `Sym(|G|)`, by the left regular
   representation;
+  `Groups.Permutations.Actions`: actions of a finite group on a setoid,
   on the right, as Aschbacher writes them (§ 5), with equivalence of
   actions, the passage to and from the Agda Universal Algebra Library's
   right actions, the action of a subgroup, and the actions on points,
   on the group itself, on cosets, on the conjugates of a subgroup, on
   decidable subsets and on an invariant subset, such as a normal
   subgroup acted on by conjugation;
+  `Groups.Permutations.Orbits`: stabilizers, fixed points and orbits,
   each decided; transitive and regular actions; the orbit-stabilizer
   theorem and the orbit equation, with the orbits of one point counted
   as the fixed points; transitive actions as coset actions; and the
   stabilizer of a subset of the group;
+  `Groups.Permutations.Conjugates`: the number of conjugates of an element,
   `|G : C_G(x)|`, and of a subgroup, `|G : N_G(H)|`, by the orbit-stabilizer
   theorem, and the center as the fixed points of conjugation;
+  `Groups.Permutations.ClassEquation`: the conjugacy classes, as the orbits of
   conjugation, of `|G : C_G(x)|` elements, one exactly when `x` is central; and
   the class equation, `|G| = |Z(G)| + Σᵢ |G : C_G(xᵢ)|`, the sum over the first
   members of the classes of more than one element;
+  `Groups.Permutations.Pairs`: the ordered and the unordered pairs of
   distinct points, as finite setoids with the actions on them;
   2-transitivity and 2-homogeneity, each decided; and the setwise
   stabilizer of a pair;
+  `Groups.Permutations.Primitivity`: congruences and blocks of an
   action, primitivity, Cameron's Theorem 1.7 (a 2-transitive group is
   primitive; a normal subgroup of a primitive group fixes every point
   or is transitive; a transitive group is primitive exactly when a
   point stabilizer is maximal), the correspondence of Aschbacher
   (5.18), and Aschbacher (5.20);
+  `Groups.Permutations.Homogeneity`: a criterion for 2-homogeneity: a primitive
   group on at least 3 points, with a subgroup that maps a pair `{a, b}` to
   itself and is transitive on the other points, is 2-homogeneous;
+  `Groups.Permutations.Representations`: the permutation representation of an
   action on a finite setoid with `n` points, a homomorphism into `Sym(n)`; its
   image, a decidable subgroup of `Sym(n)`; its kernel, a normal decidable
   subgroup, the intersection of the point stabilizers;
   `|G| = |image| |kernel|`; `G` modulo the kernel, or any normal decidable
   subgroup with its elements, isomorphic to the image; and faithful actions,
   for which `G` is isomorphic to the image;
+  `Groups.Permutations.Induced`: the same action of two groups, an equivalence
   of two actions along a map of their groups, with the transitivity, the point
   stabilizers and the primitivity that it carries, from the first group to the
   second along any map and both ways along a map onto; and the induced group,
   the image as a finite group with its natural action, to which the action of
   `G` is so equivalent;
+  `Groups.Permutations.CosetRepresentations`: `G` on the cosets of a subgroup
   `H`: the kernel is the core of `H`, decided; the action is faithful exactly
   when `H` is core-free, and then `G` is isomorphic to a transitive group of
   permutations of `|G : H|` points whose point stabilizer is the image of `H`;
   and Cayley's theorem again, by right and by left translations, whose two
   images are conjugate in `Sym(|G|)`.

The modules under `Groups/Permutations/Examples/` evaluate these:
`Groups.Permutations.Examples.Symmetric` the symmetric groups and groups of
permutations given by generators, `Groups.Permutations.Examples.Cayley` the left
regular representations of `V₄`, `S₃` and `A₅`,
`Groups.Permutations.Examples.Actions` and `Groups.Permutations.Examples.Orbits`
actions of `S₃` and their orbits and stabilizers,
`Groups.Permutations.Examples.Alternating` `A₅` on the cosets of `A₄`,
`Groups.Permutations.Examples.Conjugates` the conjugates of the elements and
subgroups of `S₃`, `Groups.Permutations.Examples.ClassEquation` the class
equations of `S₃` and `V₄`, `Groups.Permutations.Examples.Pairs` and
`Groups.Permutations.Examples.Primitivity` `S₄` on four points, its pairs and
primitivity, `Groups.Permutations.Examples.Blocks` the blocks of the square's
symmetries, `Groups.Permutations.Examples.Homogeneity`,
`Groups.Permutations.Examples.Matching` and
`Groups.Permutations.Examples.Bipartition` the criterion for 2-homogeneity and
its cases, `Groups.Permutations.Examples.Representations` `Sym(3)` on the cosets
of `⟨(0 1)⟩`, `Groups.Permutations.Examples.Induced` the induced group of the
square's symmetries, `Groups.Permutations.Examples.CosetRepresentations` and
`Groups.Permutations.Examples.Cores` the dihedral group of order 8 on the cosets
of a point stabilizer and of its center, and
`Groups.Permutations.Examples.Regular` the two regular representations of `S₃`
and `V₄`.  No barrel imports them, so a module that imports this one neither
checks the examples nor takes their names.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations where

open import Groups.Permutations.Symmetric      public
open import Groups.Permutations.Cayley         public
open import Groups.Permutations.Actions        public
open import Groups.Permutations.Orbits         public
open import Groups.Permutations.Conjugates     public
open import Groups.Permutations.ClassEquation  public
open import Groups.Permutations.Pairs          public
open import Groups.Permutations.Primitivity    public
open import Groups.Permutations.Homogeneity    public
open import Groups.Permutations.Representations
                                               public
open import Groups.Permutations.Induced        public
open import Groups.Permutations.CosetRepresentations
                                               public
```
