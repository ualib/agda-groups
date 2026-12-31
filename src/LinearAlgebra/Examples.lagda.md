---
layout: default
file: "src/LinearAlgebra/Examples.lagda.md"
title: "LinearAlgebra.Examples module"
date: "2026-12-20"
author: "the agda-groups development team"
---

### Examples: a 3 × 3 matrix over ℤ/3 and its inverse

This is the `LinearAlgebra.Examples` module of the agda-groups library.

It applies the lemmas of `LinearAlgebra.Determinant` that take matrices or rows
a type cannot determine to one concrete matrix over `ℤ/3`, the matrix `A` with
rows `(1, 1, 0)`, `(0, 1, 1)` and `(0, 0, 1)`, and its inverse `B`, with rows
`(1, 2, 1)`, `(0, 1, 2)` and `(0, 0, 1)`, as follows:

+  **`A B = I` and `B A = I`**, by `refl` and by `rightInverse⇒leftInverse`;
+  **the rows of `A` are independent**, by `rightInverse⇒independent`;
+  **the determinant of `A` is 1**, by `refl`, and exchanging its first two rows
   negates it, by `Forms.swap`.

At a concrete matrix the product computes, so Agda cannot read a matrix back
from an equation such as `A B = I`: these lemmas take their matrices and rows
explicitly, and each instance below names them.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module LinearAlgebra.Examples where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base                      using  ( Fin ; zero ; suc )
open import Data.Nat.Primality                 using  ( prime? )
open import Data.Vec.Base                      using  ( [] ; _∷_ )
open import Relation.Binary.PropositionalEquality
                                               using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable         using  ( from-yes )

-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic                       using  ( FinField )
open import Fields.PrimeField                  using  ( primeField )
open import LinearAlgebra.Determinant          using  ( module Determinant )
open import LinearAlgebra.Matrices             using  ( module Matrices )
open import LinearAlgebra.Span                 using  ( module Span )
```
-->

#### The matrix and its inverse

```agda
-- ℤ/3.
𝔽₃ : FinField
𝔽₃ = primeField 3 (from-yes (prime? 3))

open FinField 𝔽₃ using ( -_ )
open Matrices 𝔽₃ using ( Matrix ; _·_ ; I ; entries )
open Determinant 𝔽₃
  using ( det ; detᶠ ; swapRows ; isAlternatingMultilinear ; module Forms
        ; rightInverse⇒independent ; rightInverse⇒leftInverse )
open Span 𝔽₃ using ( Independent )

private
  -- The elements 0, 1 and 2 of ℤ/3.
  o i ii : Fin 3
  o   = zero
  i   = suc zero
  ii  = suc (suc zero)

-- A, with rows (1, 1, 0), (0, 1, 1) and (0, 0, 1) ...
A : Matrix 3
A = (i ∷ i ∷ o ∷ []) ∷ (o ∷ i ∷ i ∷ []) ∷ (o ∷ o ∷ i ∷ []) ∷ []

-- ... and B, with rows (1, 2, 1), (0, 1, 2) and (0, 0, 1).
B : Matrix 3
B = (i ∷ ii ∷ i ∷ []) ∷ (o ∷ i ∷ ii ∷ []) ∷ (o ∷ o ∷ i ∷ []) ∷ []
```

#### The lemmas, each at A

```agda
-- A B = I, by evaluation ...
AB≡I : A · B ≡ I
AB≡I = refl

-- ... so B A = I ...
BA≡I : B · A ≡ I
BA≡I = rightInverse⇒leftInverse A B AB≡I

-- ... and the rows of A are independent.
A-independent : Independent A
A-independent = rightInverse⇒independent A B AB≡I

-- The determinant of A is 1 ...
detA≡1 : det A ≡ i
detA≡1 = refl

-- ... and exchanging its first two rows negates it.
swap-A : detᶠ (swapRows zero (suc zero) (entries A)) ≡ - detᶠ (entries A)
swap-A = Forms.swap detᶠ isAlternatingMultilinear (entries A) zero (suc zero)
                    (λ ())
```
