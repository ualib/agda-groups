---
layout: default
file: "src/LinearAlgebra.lagda.md"
title: "LinearAlgebra module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Linear algebra over a finite field

This is the `LinearAlgebra` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the
modules under `LinearAlgebra/`, the linear algebra over a field of
`Fields` that the general linear groups rest on (`Groups.Linear`).  The
modules are the following:

+  `LinearAlgebra.Basic`: vectors as data, with the laws of a vector space,
   combinations, and the vectors over a finite setoid as a finite setoid,
   numbered in base `q`;
+  `LinearAlgebra.Matrices`: matrices as data and as functions, the
   bridge between the two, the product with its laws, the matrices as a
   finite setoid, and the scalar matrices, which commute with every
   matrix;
+  `LinearAlgebra.Span`: spans and linear independence, each decided; the span
   of `k` independent vectors has `qᵏ` elements; independence one vector at a
   time; `n` independent vectors span `Fⁿ`;
+  `LinearAlgebra.Bases`: the k-frames, enumerated by pairs of a `(k − 1)`-frame
   and a vector outside its span, so that there are `(qⁿ − 1) ⋯ (qⁿ − q^(k−1))`
   of them, and the textbook's count of the independent k-tuples;
+  `LinearAlgebra.Determinant`: alternating multilinear forms, the determinant
   by expansion along the first row, its uniqueness (Hungerford, Theorem
   VII.3.5(i)) and multiplicativity (Theorem VII.3.5(iii)), the invertible
   matrices, which are those of nonzero determinant (Proposition VII.3.7), and
   the transvections `I + E_ij`, of determinant 1.

The examples module `LinearAlgebra.Examples` applies the lemmas whose matrices
or rows must be named to a `3 × 3` matrix over `ℤ/3` and its inverse.  No barrel
imports it, so a module that imports this one neither checks the examples nor
takes their names.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module LinearAlgebra where

open import LinearAlgebra.Basic        public
open import LinearAlgebra.Matrices     public
open import LinearAlgebra.Span         public
open import LinearAlgebra.Bases        public
open import LinearAlgebra.Determinant  public
```
