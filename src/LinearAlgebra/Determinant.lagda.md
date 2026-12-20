---
layout: default
file: "src/LinearAlgebra/Determinant.lagda.md"
title: "LinearAlgebra.Determinant module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### The determinant

This is the `LinearAlgebra.Determinant` module of the agda-groups library.

The determinant is given in two forms (William, 2026-12-19), the
textbook's first, with the theorem that they agree, as ADR 0001's § 5
asks, as follows:

+  **The textbook's**: Hungerford's (§ VII.3).  A function f of n × n
   matrices, a function of their rows, is *multilinear* when it is linear
   in each row (Definition VII.3.1: "f(b₁, …, b_{i−1}, rb + sb′, b_{i+1},
   …, bₙ) = r f(b₁, …, b_{i−1}, b, b_{i+1}, …, bₙ) + s f(b₁, …, b_{i−1},
   b′, b_{i+1}, …, bₙ)"), and *alternating* when "f(b₁, …, bₙ) = 0
   whenever bᵢ = bⱼ for some i ≠ j" (the text after Definition VII.3.1);
   and "the unique alternating R-multilinear form d : Mat_n R → R such
   that d(Iₙ) = 1_R is called the determinant function" (Definition
   VII.3.4).  `IsDeterminant D` says that D is such a form.
+  **The computed**: the expansion along the first row, det A = ∑ⱼ (−1)ʲ
   a₀ⱼ det A₀ⱼ, where A₀ⱼ is A without its first row and its j-th column,
   called here the minor of the entry (0, j) (Hungerford's minor is its
   determinant, |A₀ⱼ|): `detᶠ`, on matrices as functions, and `det` on
   matrices as data, through the bridge of `LinearAlgebra.Matrices`.
   Hungerford's Proposition VII.3.6 is the expansion along every row and
   every column; the module proves the case of the first row.

The theorems are as follows:

+  **the expansion is a determinant** (`detᶠ-isDeterminant`): it is
   linear in each row, by induction on n through the minors; it is 1 at
   I; and it vanishes on two equal rows.  Two equal rows below the first
   make every minor vanish, by induction.  Rows 0 and 1 equal are the one
   case that needs more: expanding twice, the terms of the two orders of
   each pair of columns cancel, since they carry opposite signs and the
   same minor, and that pairing holds in every characteristic, 2
   included.  Rows 0 and s ≥ 2 equal reduce to rows 0 and 1 by
   exchanging rows 1 and s, which negates every minor;
+  **every alternating multilinear form is a multiple of it**
   (`uniqueness`, Hungerford, Theorem VII.3.5(i)): D(A) = det(A) D(I).  By
   induction on n, as follows: D is linear in the first row, which is
   ∑ⱼ a₀ⱼ eⱼ; with eⱼ as its first row, adding multiples of it to the
   other rows clears column j and changes nothing; the matrix left is eⱼ
   above the minor A₀ⱼ with a column of zeros put back, on which D is an
   alternating multilinear form of the minor, so the induction gives
   det(A₀ⱼ) times its value at I; and that value is (−1)ʲ D(I), since
   the rows eⱼ, e₀, …, ê_j, … are I's rows after j exchanges.  No sign
   of a permutation is needed.  So the expansion is the only determinant
   (`determinant-unique`);
+  **the determinant is multiplicative** (Hungerford, Theorem
   VII.3.5(iii): "|AB| = |A||B|"), proved as Hungerford proves it: A ↦
   det(A B) is alternating and multilinear, so it is det(A) det(I B) =
   det(A) det(B).

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module LinearAlgebra.Determinant where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Algebra.Bundles              using  () renaming
                                         ( CommutativeRing to CommutativeRingˢ )
open import Data.Bool.Base               using  ( Bool ; true ; false
                                                ; if_then_else_ )
open import Data.Empty                   using  ( ⊥-elim )
open import Data.Fin.Base                using  ( Fin ; zero ; suc ; toℕ
                                                ; punchIn ; punchOut ; inject₁
                                                ; fromℕ< )
open import Data.Fin.Properties          using  ( punchOut-punchIn
                                                ; punchIn-punchOut ; punchInᵢ≢i
                                                ; toℕ-inject₁ ; suc-injective
                                                ; punchOut-cong ; toℕ-fromℕ<
                                                ; toℕ-injective ; toℕ<n )
                                         renaming ( _≟_ to _≟ᶠ_ )
open import Data.Nat.Base                using  ( ℕ ; zero ; suc ; _<_ )
open import Data.Nat.Properties          using  ( ≤∧≢⇒< ; ≤-pred ; m<n⇒m<1+n
                                                ; ≤-reflexive ; <-irrefl )
open import Data.Product.Base            using  ( _×_ ; _,_
                                                ; ∃-syntax )
open import Data.Vec.Base                using  ( lookup ; tabulate ; map )
open import Data.Vec.Properties          using  ( lookup∘tabulate
                                                ; tabulate-cong ; tabulate-∘
                                                ; ≡-dec ; lookup-replicate
                                                ; tabulate∘lookup )
open import Function.Bundles             using  ( _⇔_ ; mk⇔ ; Equivalence )
open import Relation.Unary               using  ( Pred )
open import Function.Base                using  ( _∘_ ; flip )
open import Data.Vec.Functional          using  ( updateAt )
open import Data.Vec.Functional.Properties
                                         using  ( updateAt-updates
                                                ; updateAt-minimal
                                                ; updateAt-id-local
                                                ; updateAt-updateAt
                                                ; updateAt-commutes )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.Definitions  using  ( Decidable )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; _≢_ ; refl ; sym ; trans
                                                ; cong ; cong₂ ; subst
                                                ; module ≡-Reasoning )
                                         renaming ( setoid to ≡-setoid )
open import Relation.Nullary.Decidable   using  ( Dec ; yes ; no ; does
                                                ; dec-true ; dec-false ; map′
                                                ; ¬? ; does-⇔ )

import Data.Nat.Properties as Nat
import Data.Fin.Properties as Finₚ

-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic             using  ( FinField )
open import LinearAlgebra.Basic      using  ( module Vectors )
open import LinearAlgebra.Matrices   using  ( module Matrices )
open import LinearAlgebra.Span       using  ( module Span )
open import Groups.Finite.Setoid     using  ( FiniteSetoid )
open import Groups.Finite.Subset     using  ( DecSubset )

open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; step-≡-⟨ ; step-≡-∣ ; _∎ )
```
-->

Everything below is over one field 𝔽, the parameter of the module
`Determinant`.

```agda
module Determinant (𝔽 : FinField) where
  open FinField 𝔽
    using ( _+_ ; _*_ ; -_ ; 0# ; 1# ; _≟_ ; 0≢1 ; +-assoc ; +-comm
          ; +-identityˡ ; +-identityʳ ; +-inverseˡ ; *-assoc ; *-comm
          ; *-identityˡ ; *-identityʳ ; distribˡ ; distribʳ ; zeroˡ ; zeroʳ
          ; +-idem⇒0 ; +≡0⇒≡- ; -‿involutive ; -‿distribˡ-* ; -‿distribʳ-*
          ; cancel-≢0 ; commutativeRingˢ )
  open Vectors 𝔽   using ( F ; e )
  open Matrices 𝔽  using ( Matrix ; Matrixᶠ ; Vectorᶠ ; _·_ ; I ; Iᶠ ; _·ᶠ_
                         ; entries ; entries-· ; sum ; sum-syntax ; sum-cong-≗ )

  open import Algebra.Properties.Semiring.Sum
      (CommutativeRingˢ.semiring commutativeRingˢ)
    using ( ∑-distrib-+ ; *-distribˡ-sum ; *-distribʳ-sum ; sum-replicate-zero
          ; ∑-comm )
  open import Algebra.Properties.Ring (CommutativeRingˢ.ring commutativeRingˢ)
    using ( [-x][-y]≈xy )
  open import Algebra.Properties.CommutativeSemigroup
      (CommutativeRingˢ.*-commutativeSemigroup commutativeRingˢ)
    using ( x∙yz≈y∙xz )
```

#### Matrices as functions, and their rows

Two matrices as functions are equal when their entries are, `_≈ᴹ_`.  The
matrix A with its r-th row replaced by v is `A [ r ]≔ v`, and exchanging
the rows r and s is replacing each by the other.

```agda
  infix 4 _≈ᴹ_

  -- Equality of matrices as functions, entry by entry.
  _≈ᴹ_ : ∀ {n} → Matrixᶠ n → Matrixᶠ n → Type
  A ≈ᴹ B = ∀ i j → A i j ≡ B i j

  infixl 9 _[_]≔_

  -- A with its r-th row replaced by v: agda-stdlib's `updateAt`.
  _[_]≔_ : ∀ {n} → Matrixᶠ n → Fin n → Vectorᶠ n → Matrixᶠ n
  A [ r ]≔ v = updateAt A r (λ _ → v)

  -- A with its rows r and s exchanged.
  swapRows : ∀ {n} → Fin n → Fin n → Matrixᶠ n → Matrixᶠ n
  swapRows r s A = A [ r ]≔ A s [ s ]≔ A r
```

The laws of replacing rows, entry by entry.

```agda
  -- The replaced row is the new one ...
  ≔-at : ∀ {n} (A : Matrixᶠ n) r v j → (A [ r ]≔ v) r j ≡ v j
  ≔-at A r v j = cong (λ w → w j) (updateAt-updates r A)

  -- ... and the others are as they were.
  ≔-other : ∀ {n} (A : Matrixᶠ n) {r} v {i} → i ≢ r
    → ∀ j → (A [ r ]≔ v) i j ≡ A i j
  ≔-other A {r} v {i} i≢r j = cong (λ w → w j) (updateAt-minimal i r A i≢r)

  -- Replacing a row by itself changes nothing ...
  ≔-self : ∀ {n} (A : Matrixᶠ n) r → A [ r ]≔ A r ≈ᴹ A
  ≔-self A r i j = cong (λ w → w j) (updateAt-id-local r A refl i)

  -- ... a second replacement of a row undoes the first ...
  ≔-≔ : ∀ {n} (A : Matrixᶠ n) r u v → A [ r ]≔ u [ r ]≔ v ≈ᴹ A [ r ]≔ v
  ≔-≔ A r u v i j = cong (λ w → w j) (updateAt-updateAt r A i)

  -- ... replacements of two rows commute ...
  ≔-comm : ∀ {n} (A : Matrixᶠ n) {r s} → r ≢ s → ∀ u v
    → A [ r ]≔ u [ s ]≔ v ≈ᴹ A [ s ]≔ v [ r ]≔ u
  ≔-comm A {r} {s} r≢s u v i j =
    cong (λ w → w j) (updateAt-commutes s r (r≢s ∘ sym) A i)

  -- ... and replacing respects equality.
  ≔-cong : ∀ {n} {A B : Matrixᶠ n} r {u v : Vectorᶠ n} → A ≈ᴹ B
    → (∀ j → u j ≡ v j)
    → A [ r ]≔ u ≈ᴹ B [ r ]≔ v
  ≔-cong {A = A} {B} r {u} {v} A≈B u≈v i j with i ≟ᶠ r
  ... | yes refl  = trans (≔-at A i u j) (trans (u≈v j) (sym (≔-at B i v j)))
  ... | no i≢r    = trans  (≔-other A u i≢r j)
                           (trans (A≈B i j) (sym (≔-other B v i≢r j)))
```

#### Alternating multilinear forms

```agda
  -- An alternating multilinear form on n × n matrices (Hungerford, § VII.3).
  record IsAlternatingMultilinear {n} (D : Matrixᶠ n → F) : Type where
    field
      D-cong       : ∀ {A B} → A ≈ᴹ B → D A ≡ D B
      linear       : ∀ A r c u v → D (A [ r ]≔ (λ j → c * u j + v j))
                                   ≡ c * D (A [ r ]≔ u) + D (A [ r ]≔ v)
      alternating  : ∀ A {r s} → r ≢ s → (∀ j → A r j ≡ A s j) → D A ≡ 0#

  -- A determinant: an alternating multilinear form with value 1 at I.
  IsDeterminant : ∀ {n} → (Matrixᶠ n → F) → Type
  IsDeterminant D = IsAlternatingMultilinear D × D Iᶠ ≡ 1#
```

From the two laws: a form vanishes on a row of zeros, is additive and
homogeneous in each row, and so linear over a sum of rows; it does not
change when a multiple of one row is added to another; and it changes
sign when two rows are exchanged.  The exchange: with u and v the rows r
and s, D vanishes on the matrix with u + v at both, and expanding both
rows leaves D at (u, v) plus D at (v, u).

```agda
  module Forms {n} (D : Matrixᶠ n → F) (am : IsAlternatingMultilinear D) where
    open IsAlternatingMultilinear am using ( D-cong ; linear ; alternating )

    -- A form vanishes on a row of zeros ...
    zero-row : ∀ A r → D (A [ r ]≔ (λ _ → 0#)) ≡ 0#
    zero-row A r = +-idem⇒0 _ (sym (begin
      D (A [ r ]≔ (λ _ → 0#))
        ≡⟨ D-cong (≔-cong r (λ _ _ → refl) (λ _ →
             trans (+-identityʳ _) (zeroʳ 1#))) ⟨
      D (A [ r ]≔ (λ j → 1# * 0# + 0#))
        ≡⟨ linear A r 1# (λ _ → 0#) (λ _ → 0#) ⟩
      1# * D (A [ r ]≔ (λ _ → 0#)) + D (A [ r ]≔ (λ _ → 0#))
        ≡⟨ cong (_+ D (A [ r ]≔ (λ _ → 0#))) (*-identityˡ _) ⟩
      D (A [ r ]≔ (λ _ → 0#)) + D (A [ r ]≔ (λ _ → 0#))  ∎))

    -- ... is additive in a row ...
    additive : ∀ A r u v → D (A [ r ]≔ (λ j → u j + v j))
                           ≡ D (A [ r ]≔ u) + D (A [ r ]≔ v)
    additive A r u v = begin
      D (A [ r ]≔ (λ j → u j + v j))
        ≡⟨ D-cong (≔-cong r (λ _ _ → refl) (λ j →
             cong (_+ v j) (*-identityˡ (u j)))) ⟨
      D (A [ r ]≔ (λ j → 1# * u j + v j))
        ≡⟨ linear A r 1# u v ⟩
      1# * D (A [ r ]≔ u) + D (A [ r ]≔ v)
        ≡⟨ cong (_+ D (A [ r ]≔ v)) (*-identityˡ _) ⟩
      D (A [ r ]≔ u) + D (A [ r ]≔ v)  ∎

    -- ... and homogeneous.
    homogeneous : ∀ A r c u → D (A [ r ]≔ (λ j → c * u j)) ≡ c * D (A [ r ]≔ u)
    homogeneous A r c u = begin
      D (A [ r ]≔ (λ j → c * u j))
        ≡⟨ D-cong (≔-cong r (λ _ _ → refl) (λ j → +-identityʳ (c * u j))) ⟨
      D (A [ r ]≔ (λ j → c * u j + 0#))
        ≡⟨ linear A r c u (λ _ → 0#) ⟩
      c * D (A [ r ]≔ u) + D (A [ r ]≔ (λ _ → 0#))
        ≡⟨ cong (c * D (A [ r ]≔ u) +_) (zero-row A r) ⟩
      c * D (A [ r ]≔ u) + 0#
        ≡⟨ +-identityʳ _ ⟩
      c * D (A [ r ]≔ u)  ∎

    -- It is linear over a sum of rows.
    linear-∑ : ∀ {m} A r (c : Fin m → F) (w : Fin m → Vectorᶠ n)
      → D (A [ r ]≔ (λ k → ∑[ j < m ] (c j * w j k)))
        ≡ ∑[ j < m ] (c j * D (A [ r ]≔ w j))
    linear-∑ {zero}   A r c w = zero-row A r
    linear-∑ {suc m}  A r c w = begin
      D (A [ r ]≔ (λ k → c zero * w zero k
                         + ∑[ j < m ] (c (suc j) * w (suc j) k)))
        ≡⟨ linear A r (c zero) (w zero) _ ⟩
      c zero * D (A [ r ]≔ w zero)
        + D (A [ r ]≔ (λ k → ∑[ j < m ] (c (suc j) * w (suc j) k)))
        ≡⟨ cong (c zero * D (A [ r ]≔ w zero) +_)
                (linear-∑ A r (c ∘ suc) (w ∘ suc)) ⟩
      c zero * D (A [ r ]≔ w zero)
        + ∑[ j < m ] (c (suc j) * D (A [ r ]≔ w (suc j)))  ∎

    -- Adding a multiple of another row changes nothing.
    shear : ∀ A {r z} → r ≢ z → ∀ c
      → D (A [ r ]≔ (λ j → c * A z j + A r j)) ≡ D A
    shear A {r} {z} r≢z c = begin
      D (A [ r ]≔ (λ j → c * A z j + A r j))
        ≡⟨ linear A r c (A z) (A r) ⟩
      c * D (A [ r ]≔ A z) + D (A [ r ]≔ A r)
        ≡⟨ cong₂ (λ x y → c * x + y)
             (alternating (A [ r ]≔ A z) r≢z
               (λ j → trans (≔-at A r (A z) j)
                            (sym (≔-other A (A z) (r≢z ∘ sym) j))))
             (D-cong (≔-self A r)) ⟩
      c * 0# + D A
        ≡⟨ cong (_+ D A) (zeroʳ c) ⟩
      0# + D A
        ≡⟨ +-identityˡ (D A) ⟩
      D A  ∎
```

The exchange of two rows, through the function f(x, y) of the rows r and
s that D gives, which is additive in each and vanishes when they are
equal.

```agda
    -- Exchanging two rows negates the form.
    swap : ∀ A r s → r ≢ s → D (swapRows r s A) ≡ - D A
    swap A r s r≢s = trans (+≡0⇒≡- (f v u) (f u v) (begin
      f v u + f u v                  ≡⟨ +-comm (f v u) (f u v) ⟩
      f u v + f v u                  ≡⟨ +-identityˡ _ ⟨
      0# + (f u v + f v u)           ≡⟨ cong (_+ (f u v + f v u)) (diag u) ⟨
      f u u + (f u v + f v u)        ≡⟨ +-assoc (f u u) (f u v) (f v u) ⟨
      (f u u + f u v) + f v u        ≡⟨ cong (_+ f v u) (addʳ u u v) ⟨
      f u (u ⊕ v) + f v u            ≡⟨ +-identityʳ _ ⟨
      (f u (u ⊕ v) + f v u) + 0#     ≡⟨ cong ((f u (u ⊕ v) + f v u) +_)
                                             (diag v) ⟨
      (f u (u ⊕ v) + f v u) + f v v  ≡⟨ +-assoc (f u (u ⊕ v)) (f v u) (f v v) ⟩
      f u (u ⊕ v) + (f v u + f v v)  ≡⟨ cong (f u (u ⊕ v) +_) (addʳ v u v) ⟨
      f u (u ⊕ v) + f v (u ⊕ v)      ≡⟨ addˡ u v (u ⊕ v) ⟨
      f (u ⊕ v) (u ⊕ v)              ≡⟨ diag (u ⊕ v) ⟩
      0#                             ∎)) (cong -_ fuv)
      where
      u = A r
      v = A s

      -- The sum of two rows.
      _⊕_ : Vectorᶠ n → Vectorᶠ n → Vectorᶠ n
      (x ⊕ y) j = x j + y j

      -- D as a function of the rows r and s.
      f : Vectorᶠ n → Vectorᶠ n → F
      f x y = D (A [ r ]≔ x [ s ]≔ y)

      -- It vanishes when they are equal ...
      diag : ∀ x → f x x ≡ 0#
      diag x = alternating (A [ r ]≔ x [ s ]≔ x) r≢s (λ j → begin
        (A [ r ]≔ x [ s ]≔ x) r j  ≡⟨ ≔-other (A [ r ]≔ x) x r≢s j ⟩
        (A [ r ]≔ x) r j           ≡⟨ ≔-at A r x j ⟩
        x j                        ≡⟨ ≔-at (A [ r ]≔ x) s x j ⟨
        (A [ r ]≔ x [ s ]≔ x) s j  ∎)

      -- ... it is additive in the row s ...
      addʳ : ∀ x y z → f x (y ⊕ z) ≡ f x y + f x z
      addʳ x y z = additive (A [ r ]≔ x) s y z

      -- ... and in the row r.
      addˡ : ∀ x y z → f (x ⊕ y) z ≡ f x z + f y z
      addˡ x y z = begin
        D (A [ r ]≔ (x ⊕ y) [ s ]≔ z)  ≡⟨ D-cong (≔-comm A r≢s (x ⊕ y) z) ⟩
        D (A [ s ]≔ z [ r ]≔ (x ⊕ y))  ≡⟨ additive (A [ s ]≔ z) r x y ⟩
        D (A [ s ]≔ z [ r ]≔ x) + D (A [ s ]≔ z [ r ]≔ y)
          ≡⟨ cong₂ _+_ (D-cong (≔-comm A (r≢s ∘ sym) z x))
                       (D-cong (≔-comm A (r≢s ∘ sym) z y)) ⟩
        f x z + f y z  ∎

      -- f (u, v) is D A; f (v, u) is D of the exchange, by definition.
      fuv : f u v ≡ D A
      fuv = D-cong (λ i j → trans (≔-cong s (≔-self A r) (λ _ → refl) i j)
                                  (≔-self A s i j))
```

#### Sums

A sum is linear, and negation passes through it.

```agda
  -- ∑ (c xⱼ + yⱼ) = c ∑ xⱼ + ∑ yⱼ.
  ∑-linear : ∀ {m} c (x y : Fin m → F)
    → ∑[ j < m ] (c * x j + y j) ≡ c * ∑[ j < m ] x j + ∑[ j < m ] y j
  ∑-linear c x y =
    trans  (∑-distrib-+ (λ j → c * x j) y)
           (cong (_+ sum y) (sym (*-distribˡ-sum c x)))

  -- A sum of zeros is zero.
  ∑-zero : ∀ {m} (x : Fin m → F) → (∀ j → x j ≡ 0#) → ∑[ j < m ] x j ≡ 0#
  ∑-zero {m} x z = trans (sum-cong-≗ z) (sum-replicate-zero m)

  -- ∑ (− xⱼ) = − ∑ xⱼ.
  ∑-neg : ∀ {m} (x : Fin m → F) → ∑[ j < m ] (- x j) ≡ - ∑[ j < m ] x j
  ∑-neg {m} x = +≡0⇒≡- _ _
    (trans  (sym (∑-distrib-+ (λ j → - x j) x))
            (∑-zero _ (λ j → +-inverseˡ (x j))))
```

#### The expansion along the first row

```agda
  -- A without its first row and its j-th column, the minor of the entry
  -- (0, j) here (Hungerford's minor is its determinant).
  minor : ∀ {n} → Fin (suc n) → Matrixᶠ (suc n) → Matrixᶠ n
  minor j A i k = A (suc i) (punchIn j k)

  -- (−1)ʲ.
  sign : ℕ → F
  sign zero           = 1#
  sign (suc zero)     = - 1#
  sign (suc (suc j))  = sign j

  -- The sign alternates.
  sign-suc : ∀ j → sign (suc j) ≡ - sign j
  sign-suc zero     = refl
  sign-suc (suc j)  = trans  (sym (-‿involutive (sign j)))
                             (cong -_ (sym (sign-suc j)))

  -- The determinant, by expansion along the first row ...
  detᶠ : ∀ {n} → Matrixᶠ n → F
  detᶠ {zero}   A = 1#
  detᶠ {suc n}  A =
    ∑[ j < suc n ] (sign (toℕ j) * (A zero j * detᶠ (minor j A)))

  -- ... and of a matrix as data, through the bridge.
  det : ∀ {n} → Matrix n → F
  det A = detᶠ (entries A)

  -- Matrices with the same entries have the same determinant.
  detᶠ-cong : ∀ {n} {A B : Matrixᶠ n} → A ≈ᴹ B → detᶠ A ≡ detᶠ B
  detᶠ-cong {zero}   _ = refl
  detᶠ-cong {suc n}  e = sum-cong-≗ (λ j →
    cong₂ (λ x y → sign (toℕ j) * (x * y)) (e zero j)
          (detᶠ-cong (λ i k → e (suc i) (punchIn j k))))
```

The identities of the field that the expansion's proofs use, each by
associativity and commutativity.

```agda
  private
    -- s (c x) = c (s x), agda-stdlib's `x∙yz≈y∙xz`.
    swap-front : ∀ s c x → s * (c * x) ≡ c * (s * x)
    swap-front = x∙yz≈y∙xz

    -- s ((c u + v) d) = c (s (u d)) + s (v d).
    term-linear : ∀ s c u v d
      → s * ((c * u + v) * d) ≡ c * (s * (u * d)) + s * (v * d)
    term-linear s c u v d = begin
      s * ((c * u + v) * d)            ≡⟨ cong (s *_) (distribʳ d (c * u) v) ⟩
      s * ((c * u) * d + v * d)        ≡⟨ distribˡ s ((c * u) * d) (v * d) ⟩
      s * ((c * u) * d) + s * (v * d)
        ≡⟨ cong (_+ s * (v * d))
                (trans  (cong (s *_) (*-assoc c u d))
                        (swap-front s c (u * d))) ⟩
      c * (s * (u * d)) + s * (v * d)  ∎

    -- s (a (c x + y)) = c (s (a x)) + s (a y).
    term-linear′ : ∀ s a c x y
      → s * (a * (c * x + y)) ≡ c * (s * (a * x)) + s * (a * y)
    term-linear′ s a c x y = begin
      s * (a * (c * x + y))            ≡⟨ cong (s *_) (distribˡ a (c * x) y) ⟩
      s * (a * (c * x) + a * y)        ≡⟨ distribˡ s (a * (c * x)) (a * y) ⟩
      s * (a * (c * x)) + s * (a * y)
        ≡⟨ cong (_+ s * (a * y))
                (trans  (cong (s *_) (swap-front a c x))
                        (swap-front s c (a * x))) ⟩
      c * (s * (a * x)) + s * (a * y)  ∎

    -- (c u + v) b = c (u b) + v b.
    product-linear : ∀ c u v b → (c * u + v) * b ≡ c * (u * b) + v * b
    product-linear c u v b =
      trans (distribʳ b (c * u) v) (cong (_+ v * b) (*-assoc c u b))

    -- s (x (t (y m))) = (s t) ((x y) m).
    regroup : ∀ s x t y m → s * (x * (t * (y * m))) ≡ (s * t) * ((x * y) * m)
    regroup s x t y m = begin
      s * (x * (t * (y * m)))  ≡⟨ cong (s *_) (swap-front x t (y * m)) ⟩
      s * (t * (x * (y * m)))  ≡⟨ *-assoc s t (x * (y * m)) ⟨
      (s * t) * (x * (y * m))  ≡⟨ cong ((s * t) *_) (*-assoc x y m) ⟨
      (s * t) * ((x * y) * m)  ∎

    -- a (d (s x)) = (s (a d)) x.
    regroup′ : ∀ a d s x → a * (d * (s * x)) ≡ (s * (a * d)) * x
    regroup′ a d s x = begin
      a * (d * (s * x))  ≡⟨ cong (a *_) (swap-front d s x) ⟩
      a * (s * (d * x))  ≡⟨ swap-front a s (d * x) ⟩
      s * (a * (d * x))  ≡⟨ cong (s *_) (*-assoc a d x) ⟨
      s * ((a * d) * x)  ≡⟨ *-assoc s (a * d) x ⟨
      (s * (a * d)) * x  ∎

    -- A product with a zero factor at the end is zero.
    zero-term : ∀ s a → s * (a * 0#) ≡ 0#
    zero-term s a = trans (cong (s *_) (zeroʳ a)) (zeroʳ s)
```

#### Linearity

Replacing a row below the first replaces a row of every minor.

```agda
  private
    -- An application of a conditional.
    if-app : ∀ {n} (b : Bool) (u v : Vectorᶠ n) k
      → (if b then u else v) k ≡ (if b then u k else v k)
    if-app true   u v k = refl
    if-app false  u v k = refl

  -- A minor of A with the row r + 1 replaced.
  minor-≔ : ∀ {n} j (A : Matrixᶠ (suc n)) r (v : Vectorᶠ (suc n))
    → minor j (A [ suc r ]≔ v) ≈ᴹ minor j A [ r ]≔ (v ∘ punchIn j)
  minor-≔ j A r v i k with i ≟ᶠ r
  ... | yes refl  = trans  (≔-at A (suc i) v (punchIn j k))
                           (sym (≔-at (minor j A) i (v ∘ punchIn j) k))
  ... | no i≢r    = trans  (≔-other A v (i≢r ∘ suc-injective) (punchIn j k))
                           (sym (≔-other (minor j A) (v ∘ punchIn j) i≢r k))

  -- The expansion is linear in each row.
  detᶠ-linear : ∀ {n} (A : Matrixᶠ n) r c (u v : Vectorᶠ n)
    → detᶠ (A [ r ]≔ (λ j → c * u j + v j))
      ≡ c * detᶠ (A [ r ]≔ u) + detᶠ (A [ r ]≔ v)
  detᶠ-linear {suc n} A zero c u v = begin
    ∑[ j < suc n ] (sign (toℕ j) * ((c * u j + v j) * detᶠ (minor j A)))
      ≡⟨ sum-cong-≗ (λ j →
           term-linear (sign (toℕ j)) c (u j) (v j) (detᶠ (minor j A))) ⟩
    ∑[ j < suc n ] (c * (sign (toℕ j) * (u j * detᶠ (minor j A)))
                   + sign (toℕ j) * (v j * detᶠ (minor j A)))
      ≡⟨ ∑-linear c (λ j → sign (toℕ j) * (u j * detᶠ (minor j A)))
                    (λ j → sign (toℕ j) * (v j * detᶠ (minor j A))) ⟩
    c * detᶠ (A [ zero ]≔ u) + detᶠ (A [ zero ]≔ v)  ∎
  detᶠ-linear {suc n} A (suc r) c u v = begin
    ∑[ j < suc n ] (sign (toℕ j) * (A zero j * detᶠ (minor j (A [ suc r ]≔ w))))
      ≡⟨ sum-cong-≗ (λ j → cong (λ x → sign (toℕ j) * (A zero j * x)) (begin
           detᶠ (minor j (A [ suc r ]≔ w))
             ≡⟨ detᶠ-cong (minor-≔ j A r w) ⟩
           detᶠ (minor j A [ r ]≔ (w ∘ punchIn j))
             ≡⟨ detᶠ-linear (minor j A) r c (u ∘ punchIn j) (v ∘ punchIn j) ⟩
           c * detᶠ (minor j A [ r ]≔ (u ∘ punchIn j))
             + detᶠ (minor j A [ r ]≔ (v ∘ punchIn j))
             ≡⟨ cong₂ (λ x y → c * x + y) (detᶠ-cong (minor-≔ j A r u))
                                          (detᶠ-cong (minor-≔ j A r v)) ⟨
           c * detᶠ (minor j (A [ suc r ]≔ u))
             + detᶠ (minor j (A [ suc r ]≔ v))  ∎)) ⟩
    ∑[ j < suc n ] (sign (toℕ j) * (A zero j
                   * (c * detᶠ (minor j (A [ suc r ]≔ u))
                     + detᶠ (minor j (A [ suc r ]≔ v)))))
      ≡⟨ sum-cong-≗ (λ j →
           term-linear′ (sign (toℕ j)) (A zero j) c (X j) (Y j)) ⟩
    ∑[ j < suc n ] (c * (sign (toℕ j) * (A zero j * X j))
                   + sign (toℕ j) * (A zero j * Y j))
      ≡⟨ ∑-linear c (λ j → sign (toℕ j) * (A zero j * X j))
                    (λ j → sign (toℕ j) * (A zero j * Y j)) ⟩
    c * detᶠ (A [ suc r ]≔ u) + detᶠ (A [ suc r ]≔ v)  ∎
    where
    w : Vectorᶠ (suc n)
    w j = c * u j + v j

    X Y : Fin (suc n) → F
    X j = detᶠ (minor j (A [ suc r ]≔ u))
    Y j = detᶠ (minor j (A [ suc r ]≔ v))
```

#### The value at I

The minor of I at (0, 0) is the smaller I, and the other entries of I's
first row are 0.

```agda
  -- det I = 1.
  detᶠ-I : ∀ {n} → detᶠ (Iᶠ {n}) ≡ 1#
  detᶠ-I {zero}   = refl
  detᶠ-I {suc n}  = begin
    1# * (1# * detᶠ (Iᶠ {n}))
      + ∑[ j < n ] (sign (toℕ (suc j)) * (0# * detᶠ (minor (suc j) Iᶠ)))
      ≡⟨ cong₂ _+_ (trans (*-identityˡ _) (trans (*-identityˡ _) (detᶠ-I {n})))
                   (∑-zero {n} _ (λ j →
                     trans (cong (sign (toℕ (suc j)) *_) (zeroˡ _))
                           (zeroʳ _))) ⟩
    1# + 0#  ≡⟨ +-identityʳ 1# ⟩
    1#       ∎
```

#### Two equal rows

**The pairing.**  A sum over the ordered pairs of distinct columns, j and
punchIn j l, of a function g with g a b = − g b a, is 0: the pairs that
hold column 0 cancel two by two, and the others are the same kind of sum
over the columns above 0.  This holds in every characteristic, since it
pairs terms rather than doubling a sum.

```agda
  -- A sum of an antisymmetric function over the ordered pairs of distinct
  -- columns is 0.
  pairs : ∀ {m} (g : Fin (suc m) → Fin (suc m) → F)
    → (∀ a b → a ≢ b → g a b ≡ - g b a)
    → ∑[ j < suc m ] ∑[ l < m ] g j (punchIn j l) ≡ 0#
  pairs {zero}   g anti = +-identityʳ 0#
  pairs {suc m}  g anti = begin
    ∑[ l < suc m ] g zero (suc l)
      + ∑[ j < suc m ] (g (suc j) zero
                       + ∑[ l < m ] g (suc j) (suc (punchIn j l)))
      ≡⟨ cong (∑[ l < suc m ] g zero (suc l) +_)
              (∑-distrib-+ (λ j → g (suc j) zero)
                           (λ j → ∑[ l < m ] g (suc j) (suc (punchIn j l)))) ⟩
    ∑[ l < suc m ] g zero (suc l)
      + (∑[ j < suc m ] g (suc j) zero
         + ∑[ j < suc m ] ∑[ l < m ] g (suc j) (suc (punchIn j l)))
      ≡⟨ +-assoc _ _ _ ⟨
    (∑[ l < suc m ] g zero (suc l) + ∑[ j < suc m ] g (suc j) zero)
      + ∑[ j < suc m ] ∑[ l < m ] g (suc j) (suc (punchIn j l))
      ≡⟨ cong₂ _+_
           (trans (sym (∑-distrib-+ (λ l → g zero (suc l))
                                    (λ l → g (suc l) zero)))
                  (∑-zero _ (λ l → trans (cong (_+ g (suc l) zero)
                                               (anti zero (suc l) (λ ())))
                                         (+-inverseˡ (g (suc l) zero)))))
           (pairs (λ a b → g (suc a) (suc b))
                  (λ a b a≢b → anti (suc a) (suc b) (a≢b ∘ suc-injective))) ⟩
    0# + 0#  ≡⟨ +-identityʳ 0# ⟩
    0#       ∎
```

**The minors of a pair of columns.**  Removing the columns a and b in
either order leaves the same minor, and the two orders carry opposite
signs: (−1)^a (−1)^(b′) = − (−1)^b (−1)^(a′), where b′ is b's place once a
is removed, and a′ is a's once b is.

```agda
  -- Removing two columns in either order leaves the same columns.
  punchIn-comm :
    ∀ {m} (a b : Fin (suc (suc m))) (a≢b : a ≢ b) (b≢a : b ≢ a) (k : Fin m)
    → punchIn a (punchIn (punchOut a≢b) k)
      ≡ punchIn b (punchIn (punchOut b≢a) k)
  punchIn-comm zero     zero     a≢b _ k       = ⊥-elim (a≢b refl)
  punchIn-comm zero     (suc b)  _   _ k       = refl
  punchIn-comm (suc a)  zero     _   _ k       = refl
  punchIn-comm {suc m} (suc a) (suc b) _ _ zero  = refl
  punchIn-comm {suc m} (suc a) (suc b) a≢b b≢a (suc k) =
    cong suc (punchIn-comm a b (a≢b ∘ cong suc) (b≢a ∘ cong suc) k)

  private
    -- (− x) (− y) = x y, agda-stdlib's `[-x][-y]≈xy`.
    neg-neg : ∀ x y → (- x) * (- y) ≡ x * y
    neg-neg = [-x][-y]≈xy

  -- The two orders of removing a pair of columns carry opposite signs.
  sign-pair : ∀ {m} (a b : Fin (suc (suc m))) (a≢b : a ≢ b) (b≢a : b ≢ a)
    → sign (toℕ a) * sign (toℕ (punchOut a≢b))
      ≡ - (sign (toℕ b) * sign (toℕ (punchOut b≢a)))
  sign-pair zero     zero     a≢b _  = ⊥-elim (a≢b refl)
  sign-pair zero     (suc b)  _   _  = begin
    1# * sign (toℕ b)                  ≡⟨ *-identityˡ _ ⟩
    sign (toℕ b)                       ≡⟨ -‿involutive _ ⟨
    - (- sign (toℕ b))                 ≡⟨ cong -_ (sign-suc (toℕ b)) ⟨
    - sign (suc (toℕ b))               ≡⟨ cong -_ (*-identityʳ _) ⟨
    - (sign (suc (toℕ b)) * 1#)        ∎
  sign-pair (suc a)  zero     _   _  = begin
    sign (suc (toℕ a)) * 1#            ≡⟨ *-identityʳ _ ⟩
    sign (suc (toℕ a))                 ≡⟨ sign-suc (toℕ a) ⟩
    - sign (toℕ a)                     ≡⟨ cong -_ (*-identityˡ _) ⟨
    - (1# * sign (toℕ a))              ∎
  sign-pair {zero}  (suc zero) (suc zero) a≢b _ = ⊥-elim (a≢b refl)
  sign-pair {suc m} (suc a) (suc b) a≢b b≢a = begin
    sign (suc (toℕ a)) * sign (suc (toℕ l))
      ≡⟨ cong₂ _*_ (sign-suc (toℕ a)) (sign-suc (toℕ l)) ⟩
    (- sign (toℕ a)) * (- sign (toℕ l))
      ≡⟨ neg-neg _ _ ⟩
    sign (toℕ a) * sign (toℕ l)
      ≡⟨ sign-pair a b (a≢b ∘ cong suc) (b≢a ∘ cong suc) ⟩
    - (sign (toℕ b) * sign (toℕ l′))
      ≡⟨ cong -_ (neg-neg _ _) ⟨
    - ((- sign (toℕ b)) * (- sign (toℕ l′)))
      ≡⟨ cong -_ (cong₂ _*_ (sign-suc (toℕ b)) (sign-suc (toℕ l′))) ⟨
    - (sign (suc (toℕ b)) * sign (suc (toℕ l′)))  ∎
    where
    l  = punchOut (a≢b ∘ cong suc)
    l′ = punchOut (b≢a ∘ cong suc)
```

**Rows 0 and 1.**  Expanding along row 0 and then along the first row of
each minor, which is row 1, gives a sum over the ordered pairs of distinct
columns, whose term for (a, b) is the term for (b, a) negated when rows 0
and 1 are equal: the same minor, the same product of entries, and
opposite signs.  So the sum is 0 by the pairing.

```agda
  -- A matrix whose rows 0 and 1 are equal has determinant 0.
  rows01 : ∀ {n} (A : Matrixᶠ (suc (suc n))) → (∀ j → A zero j ≡ A (suc zero) j)
    → detᶠ A ≡ 0#
  rows01 {n} A eq = begin
    ∑[ j < suc (suc n) ] (s j * (A zero j * ∑[ l < suc n ] T j l))
      ≡⟨ sum-cong-≗ (λ j →
           trans (cong (s j *_) (*-distribˡ-sum (A zero j) (T j)))
                 (*-distribˡ-sum (s j) (λ l → A zero j * T j l))) ⟩
    ∑[ j < suc (suc n) ] ∑[ l < suc n ] G j l
      ≡⟨ sum-cong-≗ (λ j → sum-cong-≗ (λ l → sym (g-punchIn j l))) ⟩
    ∑[ j < suc (suc n) ] ∑[ l < suc n ] g j (punchIn j l)
      ≡⟨ pairs g anti ⟩
    0#  ∎
    where
    s : Fin (suc (suc n)) → F
    s j = sign (toℕ j)

    -- The minor of the columns a and l, after the column a.
    M : Fin (suc (suc n)) → Fin (suc n) → F
    M a l = detᶠ (minor l (minor a A))

    -- The terms of the double expansion ...
    T : Fin (suc (suc n)) → Fin (suc n) → F
    T a l = sign (toℕ l) * (A (suc zero) (punchIn a l) * M a l)

    G : Fin (suc (suc n)) → Fin (suc n) → F
    G a l = s a * (A zero a * T a l)

    -- ... as a function of the two columns.
    gᵈ : (a b : Fin (suc (suc n))) → Dec (a ≡ b) → F
    gᵈ a b (yes _)    = 0#
    gᵈ a b (no a≢b)   = G a (punchOut a≢b)

    g : Fin (suc (suc n)) → Fin (suc (suc n)) → F
    g a b = gᵈ a b (a ≟ᶠ b)

    g-punchIn : ∀ j l → g j (punchIn j l) ≡ G j l
    g-punchIn j l with j ≟ᶠ punchIn j l
    ... | yes e  = ⊥-elim (punchInᵢ≢i j l (sym e))
    ... | no j≢  = cong (G j) (trans (punchOut-cong j refl)
                                      (punchOut-punchIn j))

    -- The term of (a, b) is the term of (b, a) negated.
    G-anti : ∀ a b (a≢b : a ≢ b) (b≢a : b ≢ a)
      → G a (punchOut a≢b) ≡ - G b (punchOut b≢a)
    G-anti a b a≢b b≢a = begin
      s a * (A zero a
            * (sign (toℕ la) * (A (suc zero) (punchIn a la) * M a la)))
        ≡⟨ regroup (s a) (A zero a) (sign (toℕ la)) _ (M a la) ⟩
      (s a * sign (toℕ la))
        * ((A zero a * A (suc zero) (punchIn a la)) * M a la)
        ≡⟨ cong₂ (λ x y → x * (y * M a la)) (sign-pair a b a≢b b≢a) entries≡ ⟩
      (- (s b * sign (toℕ lb)))
        * ((A zero b * A (suc zero) (punchIn b lb)) * M a la)
        ≡⟨ cong (λ x → (- (s b * sign (toℕ lb)))
                       * ((A zero b * A (suc zero) (punchIn b lb)) * x))
                minors≡ ⟩
      (- (s b * sign (toℕ lb)))
        * ((A zero b * A (suc zero) (punchIn b lb)) * M b lb)
        ≡⟨ -‿distribˡ-* _ _ ⟨
      - ((s b * sign (toℕ lb))
         * ((A zero b * A (suc zero) (punchIn b lb)) * M b lb))
        ≡⟨ cong -_ (regroup (s b) (A zero b) (sign (toℕ lb)) _ (M b lb)) ⟨
      - (s b * (A zero b
               * (sign (toℕ lb) * (A (suc zero) (punchIn b lb) * M b lb))))  ∎
      where
      la = punchOut a≢b
      lb = punchOut b≢a

      entries≡ : A zero a * A (suc zero) (punchIn a la)
        ≡ A zero b * A (suc zero) (punchIn b lb)
      entries≡ = begin
        A zero a * A (suc zero) (punchIn a la)
          ≡⟨ cong (A zero a *_) (cong (A (suc zero)) (punchIn-punchOut a≢b)) ⟩
        A zero a * A (suc zero) b
          ≡⟨ cong₂ _*_ (eq a) (sym (eq b)) ⟩
        A (suc zero) a * A zero b
          ≡⟨ *-comm _ _ ⟩
        A zero b * A (suc zero) a
          ≡⟨ cong (A zero b *_) (cong (A (suc zero)) (punchIn-punchOut b≢a)) ⟨
        A zero b * A (suc zero) (punchIn b lb)  ∎

      minors≡ : M a la ≡ M b lb
      minors≡ =
        detᶠ-cong (λ i k → cong (A (suc (suc i))) (punchIn-comm a b a≢b b≢a k))

    -- So g is antisymmetric.
    anti : ∀ a b → a ≢ b → g a b ≡ - g b a
    anti a b a≢b with a ≟ᶠ b | b ≟ᶠ a
    ... | yes a≡b  | _        = ⊥-elim (a≢b a≡b)
    ... | no _     | yes b≡a  = ⊥-elim (a≢b (sym b≡a))
    ... | no a≢b′  | no b≢a   = G-anti a b a≢b′ b≢a
```

**Exchanging two rows below the first** exchanges two rows of every
minor, so it negates the determinant when the smaller determinant is an
alternating multilinear form.

```agda
  -- A minor of A with the rows r + 1 and s + 1 exchanged.
  minor-swap : ∀ {n} j (A : Matrixᶠ (suc n)) r s
    → minor j (swapRows (suc r) (suc s) A) ≈ᴹ swapRows r s (minor j A)
  minor-swap j A r s i k =
    trans  (minor-≔ j (A [ suc r ]≔ A (suc s)) s (A (suc r)) i k)
           (≔-cong s (minor-≔ j A r (A (suc s))) (λ _ → refl) i k)

  -- The determinant at every size is an alternating multilinear form ...
  isAlternatingMultilinear : ∀ {n} → IsAlternatingMultilinear (detᶠ {n})

  -- ... since it vanishes on two equal rows.
  detᶠ-alternating : ∀ {n} (A : Matrixᶠ n) {r s} → r ≢ s → (∀ j → A r j ≡ A s j)
    → detᶠ A ≡ 0#

  isAlternatingMultilinear = record
    { D-cong = detᶠ-cong ; linear = detᶠ-linear
    ; alternating = detᶠ-alternating }

  -- Exchanging the rows r + 1 and s + 1 negates the determinant.
  detᶠ-swap₁ : ∀ {n} (A : Matrixᶠ (suc n)) r s → r ≢ s
    → detᶠ (swapRows (suc r) (suc s) A) ≡ - detᶠ A
  detᶠ-swap₁ {n} A r s r≢s = begin
    ∑[ j < suc n ] (sign (toℕ j) * (A zero j
                   * detᶠ (minor j (swapRows (suc r) (suc s) A))))
      ≡⟨ sum-cong-≗ (λ j → cong (λ x → sign (toℕ j) * (A zero j * x)) (begin
           detᶠ (minor j (swapRows (suc r) (suc s) A))
             ≡⟨ detᶠ-cong (minor-swap j A r s) ⟩
           detᶠ (swapRows r s (minor j A))
             ≡⟨ Forms.swap (detᶠ {n}) isAlternatingMultilinear (minor j A)
                          r s r≢s ⟩
           - detᶠ (minor j A)  ∎)) ⟩
    ∑[ j < suc n ] (sign (toℕ j) * (A zero j * - detᶠ (minor j A)))
      ≡⟨ sum-cong-≗ (λ j →
           trans (cong (sign (toℕ j) *_)
                       (sym (-‿distribʳ-* (A zero j) (d j))))
                 (sym (-‿distribʳ-* (sign (toℕ j)) (A zero j * d j)))) ⟩
    ∑[ j < suc n ] (- (sign (toℕ j) * (A zero j * detᶠ (minor j A))))
      ≡⟨ ∑-neg (λ j → sign (toℕ j) * (A zero j * d j)) ⟩
    - detᶠ A  ∎
    where
    d : Fin (suc n) → F
    d j = detᶠ (minor j A)
```

**The induction.**  Two equal rows below the first make every minor
vanish; rows 0 and 1 are `rows01`; and rows 0 and s ≥ 2 become rows 0 and
1 when rows 1 and s are exchanged, which negates the determinant.

```agda
  private
    -- Rows 0 and s + 1 equal.
    row0 : ∀ {n} (A : Matrixᶠ (suc n)) (s : Fin n)
      → (∀ j → A zero j ≡ A (suc s) j)
      → detᶠ A ≡ 0#
    row0 {suc n} A zero      eq = rows01 A eq
    row0 {suc n} A (suc s)   eq = begin
      detᶠ A                           ≡⟨ -‿involutive _ ⟨
      - (- detᶠ A)
        ≡⟨ cong -_ (detᶠ-swap₁ A zero (suc s) zero≢) ⟨
      - detᶠ A′
        ≡⟨ cong -_ (rows01 A′ (λ j → trans (eq j) (sym (swapped j)))) ⟩
      - 0#                             ≡⟨ +≡0⇒≡- 0# 0# (+-identityˡ 0#) ⟨
      0#                               ∎
      where
      A′ = swapRows (suc zero) (suc (suc s)) A
      -- Row 0 is not row s + 1 ...
      zero≢ : zero ≢ suc s
      zero≢ ()
      -- ... and row 1 of A′ is row s + 2 of A.
      swapped : ∀ j → A′ (suc zero) j ≡ A (suc (suc s)) j
      swapped j = trans (≔-other (A [ suc zero ]≔ A (suc (suc s))) {suc (suc s)}
                                 (A (suc zero)) {suc zero} (λ ()) j)
                        (≔-at A (suc zero) (A (suc (suc s))) j)

  detᶠ-alternating {zero}   A {()}
  detᶠ-alternating {suc n}  A {zero}   {zero}   r≢s eq = ⊥-elim (r≢s refl)
  detᶠ-alternating {suc n}  A {zero}   {suc s}  r≢s eq = row0 A s eq
  detᶠ-alternating {suc n}  A {suc r}  {zero}   r≢s eq =
    row0 A r (λ j → sym (eq j))
  detᶠ-alternating {suc n}  A {suc r}  {suc s}  r≢s eq =
    ∑-zero _ (λ j → trans
      (cong (λ x → sign (toℕ j) * (A zero j * x))
            (detᶠ-alternating (minor j A) (r≢s ∘ cong suc)
                              (λ k → eq (punchIn j k))))
      (zero-term _ _))
```

#### Uniqueness

Sums against a row or a column of I pick out one term.

```agda
  -- ∑ⱼ f j δ_jk = f k ...
  ∑-δʳ : ∀ {m} (f : Fin m → F) k → ∑[ j < m ] (f j * Iᶠ j k) ≡ f k
  ∑-δʳ {suc m} f zero     =
    trans  (cong₂ _+_ (*-identityʳ (f zero))
                      (∑-zero _ (λ j → zeroʳ (f (suc j)))))
           (+-identityʳ (f zero))
  ∑-δʳ {suc m} f (suc k)  =
    trans (cong₂ _+_ (zeroʳ (f zero)) (∑-δʳ (f ∘ suc) k)) (+-identityˡ _)

  -- ... and ∑ₖ δ_ik f k = f i.
  ∑-δˡ : ∀ {m} i (f : Fin m → F) → ∑[ k < m ] (Iᶠ i k * f k) ≡ f i
  ∑-δˡ {suc m} zero     f =
    trans  (cong₂ _+_ (*-identityˡ (f zero))
                      (∑-zero _ (λ k → zeroˡ (f (suc k)))))
           (+-identityʳ (f zero))
  ∑-δˡ {suc m} (suc i)  f =
    trans (cong₂ _+_ (zeroˡ (f zero)) (∑-δˡ i (f ∘ suc))) (+-identityˡ _)
```

**Clearing a column.**  Adding multiples of row 0 to the rows below it
changes no alternating multilinear form: the rows are changed one at a
time, the first m of them at step m.

```agda
  module Shears {n} (D : Matrixᶠ (suc n) → F)
                (am : IsAlternatingMultilinear D) where
    open IsAlternatingMultilinear am using ( D-cong )
    open Forms D am using ( shear )

    -- B with t i times row 0 added to the row i + 1.
    sheared : Matrixᶠ (suc n) → (Fin n → F) → Matrixᶠ (suc n)
    sheared B t zero     = B zero
    sheared B t (suc i) k = t i * B zero k + B (suc i) k

    private
      -- Equivalent propositions have the same decision (agda-stdlib's
      -- `does-⇔`).
      does-cong : ∀ {A B : Type} → (A → B) → (B → A) → (d : Dec A) (e : Dec B)
        → does d ≡ does e
      does-cong f g = does-⇔ (mk⇔ f g)

      -- t on the first m rows, 0 below them.
      upto : ℕ → (Fin n → F) → Fin n → F
      upto m t i = if does (toℕ i Nat.<? m) then t i else 0#

      -- Below row m + 1, upto (m + 1) is upto m.
      upto-suc : ∀ m t i → toℕ i ≢ m → upto (suc m) t i ≡ upto m t i
      upto-suc m t i i≢m = cong (λ b → if b then t i else 0#)
        (does-cong
          (λ i<sm → ≤∧≢⇒< (≤-pred i<sm) i≢m)
          m<n⇒m<1+n
          (toℕ i Nat.<? suc m) (toℕ i Nat.<? m))

      -- Shearing by upto m changes nothing.
      step : ∀ B t m → D (sheared B (upto m t)) ≡ D B
      step B t zero = D-cong λ
        { zero     k → refl
        ; (suc i)  k → trans (cong (λ x → x * B zero k + B (suc i) k)
                                   (cong (λ b → if b then t i else 0#)
                                         (dec-false
                                           (toℕ i Nat.<? 0) (λ ()))))
                             (trans (cong (_+ B (suc i) k) (zeroˡ (B zero k)))
                                    (+-identityˡ _)) }
      step B t (suc m) with m Nat.<? n
      ... | yes m<n = begin
        D (sheared B (upto (suc m) t))
          ≡⟨ D-cong pointwise ⟩
        D (S [ suc r ]≔ (λ k → t r * S zero k + S (suc r) k))
          ≡⟨ shear S {suc r} {zero} (λ ()) (t r) ⟩
        D S
          ≡⟨ step B t m ⟩
        D B  ∎
        where
        S = sheared B (upto m t)
        r = fromℕ< m<n

        toℕr : toℕ r ≡ m
        toℕr = toℕ-fromℕ< m<n

        pointwise : sheared B (upto (suc m) t)
          ≈ᴹ S [ suc r ]≔ (λ k → t r * S zero k + S (suc r) k)
        pointwise zero     k = refl
        pointwise (suc i)  k with i ≟ᶠ r
        ... | yes refl = flip trans (sym (≔-at S (suc i) _ k)) (begin
          upto (suc m) t i * B zero k + B (suc i) k
            ≡⟨ cong (λ x → x * B zero k + B (suc i) k)
                 (cong (λ b → if b then t i else 0#)
                   (dec-true (toℕ i Nat.<? suc m)
                     (≤-reflexive (cong suc toℕr)))) ⟩
          t i * B zero k + B (suc i) k
            ≡⟨ cong (t i * B zero k +_) (trans (sym (+-identityˡ _))
                 (cong (_+ B (suc i) k) (sym (zeroˡ (B zero k))))) ⟩
          t i * B zero k + (0# * B zero k + B (suc i) k)
            ≡⟨ cong (λ x → t i * B zero k + (x * B zero k + B (suc i) k))
                 (cong (λ b → if b then t i else 0#)
                   (dec-false (toℕ i Nat.<? m)
                     (λ i<m → <-irrefl toℕr i<m))) ⟨
          t i * B zero k + (upto m t i * B zero k + B (suc i) k)  ∎)
        ... | no i≢r = trans
          (cong (λ x → x * B zero k + B (suc i) k)
                (upto-suc m t i (λ e → i≢r (toℕ-injective
                                               (trans e (sym toℕr))))))
          (sym (≔-other S _ (i≢r ∘ suc-injective) k))
      ... | no m≮n = trans (D-cong λ
        { zero     k → refl
        ; (suc i)  k → cong (λ x → x * B zero k + B (suc i) k)
                         (upto-suc m t i
                                   (λ e → m≮n (subst (_< n) e (toℕ<n i)))) })
        (step B t m)

    -- Shearing changes nothing.
    shears : ∀ B t → D (sheared B t) ≡ D B
    shears B t = trans (D-cong λ
      { zero     k → refl
      ; (suc i)  k → cong (λ x → x * B zero k + B (suc i) k)
                       (sym (cong (λ b → if b then t i else 0#)
                         (dec-true (toℕ i Nat.<? n)
                           (toℕ<n i)))) })
      (step B t n)
```

**A column of zeros put back.**  The vector v with 0 inserted at column j,
and the matrix with eⱼ as its first row above the rows of M, each with 0
at column j.  On it, an alternating multilinear form of the larger matrices
is one of M.

```agda
  -- v with 0 put in at column j: agda-stdlib's `insertAt v j 0#`, given
  -- by the decision of j ≟ k, on which the proofs below case.
  insert0 : ∀ {n} → Fin (suc n) → Vectorᶠ n → Vectorᶠ (suc n)
  insert0 j v k = insertᵈ (j ≟ᶠ k)
    where
    insertᵈ : Dec (j ≡ k) → F
    insertᵈ (yes _)   = 0#
    insertᵈ (no j≢k)  = v (punchOut j≢k)

  -- eⱼ above the rows of M, with 0 at column j.
  lift : ∀ {n} → Fin (suc n) → Matrixᶠ n → Matrixᶠ (suc n)
  lift j M zero     = Iᶠ j
  lift j M (suc i)  = insert0 j (M i)

  -- Inserting respects equality ...
  insert0-cong : ∀ {n} j {u v : Vectorᶠ n} → (∀ k → u k ≡ v k)
    → ∀ k → insert0 j u k ≡ insert0 j v k
  insert0-cong j e k with j ≟ᶠ k
  ... | yes _    = refl
  ... | no j≢k   = e (punchOut j≢k)

  -- ... and is linear.
  insert0-linear : ∀ {n} j c (u v : Vectorᶠ n) k
    → insert0 j (λ l → c * u l + v l) k ≡ c * insert0 j u k + insert0 j v k
  insert0-linear j c u v k with j ≟ᶠ k
  ... | yes _  = sym (trans (+-identityʳ (c * 0#)) (zeroʳ c))
  ... | no _   = refl

  -- A row of I with 0 put back is a row of I.
  insert0-I : ∀ {n} j (i : Fin n) k → insert0 j (Iᶠ i) k ≡ Iᶠ (punchIn j i) k
  insert0-I j i k with j ≟ᶠ k
  ... | yes refl  = sym (cong (λ b → if b then 1# else 0#)
                          (dec-false (punchIn j i ≟ᶠ j) (punchInᵢ≢i j i)))
  ... | no j≢k    = cong (λ b → if b then 1# else 0#)
                         (same (i ≟ᶠ punchOut j≢k) (punchIn j i ≟ᶠ k))
    where
    same : (d : Dec (i ≡ punchOut j≢k)) (d′ : Dec (punchIn j i ≡ k))
      → does d ≡ does d′
    same (yes _)  (yes _)  = refl
    same (no _)   (no _)   = refl
    same (yes e)  (no ¬e)  =
      ⊥-elim (¬e (trans (cong (punchIn j) e) (punchIn-punchOut j≢k)))
    same (no ¬e)  (yes e)  =
      ⊥-elim (¬e (trans (sym (punchOut-punchIn j)) (punchOut-cong j e)))

  -- A form of the larger matrices, read on lift j, is a form of M.
  lift-isAM : ∀ {n} (D : Matrixᶠ (suc n) → F) → IsAlternatingMultilinear D
    → ∀ j → IsAlternatingMultilinear (λ M → D (lift j M))
  lift-isAM D am j = record
    { D-cong = λ e → D-cong λ { zero k → refl
                              ; (suc i) k → insert0-cong j (e i) k }
    ; linear = λ M r c u v → begin
        D (lift j (M [ r ]≔ (λ l → c * u l + v l)))
          ≡⟨ D-cong (lifted M r (λ l → c * u l + v l)) ⟩
        D (lift j M [ suc r ]≔ insert0 j (λ l → c * u l + v l))
          ≡⟨ D-cong (≔-cong (suc r) (λ _ _ → refl) (insert0-linear j c u v)) ⟩
        D (lift j M [ suc r ]≔ (λ k → c * insert0 j u k + insert0 j v k))
          ≡⟨ linear (lift j M) (suc r) c (insert0 j u) (insert0 j v) ⟩
        c * D (lift j M [ suc r ]≔ insert0 j u)
          + D (lift j M [ suc r ]≔ insert0 j v)
          ≡⟨ cong₂ (λ x y → c * x + y)
               (D-cong (λ i k → sym (lifted M r u i k)))
               (D-cong (λ i k → sym (lifted M r v i k))) ⟩
        c * D (lift j (M [ r ]≔ u)) + D (lift j (M [ r ]≔ v))  ∎
    ; alternating = λ M {r} {s} r≢s e →
        alternating (lift j M) {suc r} {suc s} (r≢s ∘ suc-injective)
                    (insert0-cong j e)
    }
    where
    open IsAlternatingMultilinear am using ( D-cong ; linear ; alternating )

    lifted : ∀ M r w → lift j (M [ r ]≔ w) ≈ᴹ lift j M [ suc r ]≔ insert0 j w
    lifted M r w zero     k = refl
    lifted M r w (suc i)  k with i ≟ᶠ r
    ... | yes refl  =
      trans  (cong (λ v → insert0 j v k) (updateAt-updates i M))
             (sym (≔-at (lift j M) (suc i) (insert0 j w) k))
    ... | no i≢r    =
      trans  (cong (λ v → insert0 j v k) (updateAt-minimal i r M i≢r))
             (sym (≔-other (lift j M) (insert0 j w) (i≢r ∘ suc-injective) k))
```

**The sign of lift j I.**  Its rows are eⱼ, e₀, …, ê_j, …, which are I's
rows after j exchanges, so a form's value on it is (−1)ʲ times its value
at I.  The rows of lift (j + 1) I are those of lift j I with rows 0 and j
+ 1 exchanged.

```agda
  private
    -- Where j's neighbours land when j or j + 1 is removed.
    punchIn-inject₁ : ∀ {n} (j : Fin n) → punchIn (inject₁ j) j ≡ suc j
    punchIn-inject₁ zero     = refl
    punchIn-inject₁ (suc j)  = cong suc (punchIn-inject₁ j)

    -- Removing j + 1 puts j at its own place ...
    punchIn-suc : ∀ {n} (j : Fin n) → punchIn (suc j) j ≡ inject₁ j
    punchIn-suc zero     = refl
    punchIn-suc (suc j)  = cong suc (punchIn-suc j)

    -- ... and elsewhere removing j or j + 1 places alike.
    punchIn-other : ∀ {n} (i j : Fin n) → i ≢ j
      → punchIn (inject₁ j) i ≡ punchIn (suc j) i
    punchIn-other zero     zero     i≢j = ⊥-elim (i≢j refl)
    punchIn-other zero     (suc j)  _   = refl
    punchIn-other (suc i)  zero     _   = refl
    punchIn-other (suc i)  (suc j)  i≢j =
      cong suc (punchIn-other i j (i≢j ∘ cong suc))

  module Signs {n} (D : Matrixᶠ (suc n) → F)
               (am : IsAlternatingMultilinear D) where
    open IsAlternatingMultilinear am using ( D-cong )
    open Forms D am using ( swap )

    -- lift 0 I is I ...
    lift0 : lift {n} zero Iᶠ ≈ᴹ Iᶠ
    lift0 zero     k = refl
    lift0 (suc i)  k = insert0-I zero i k

    -- ... and lift (j + 1) I is lift j I with rows 0 and j + 1 exchanged.
    lift-suc : ∀ (j : Fin n)
      → lift (suc j) Iᶠ ≈ᴹ swapRows zero (suc j) (lift (inject₁ j) Iᶠ)
    lift-suc j zero k = sym (trans (insert0-I (inject₁ j) j k)
                                   (cong (λ x → Iᶠ x k) (punchIn-inject₁ j)))
    lift-suc j (suc i) k with i ≟ᶠ j
    ... | yes refl = trans (insert0-I (suc i) i k)
                       (trans (cong (λ x → Iᶠ x k) (punchIn-suc i))
                              (sym (≔-at (L [ zero ]≔ L (suc i)) (suc i)
                                         (L zero) k)))
      where L = lift (inject₁ i) Iᶠ
    ... | no i≢j   = trans (insert0-I (suc j) i k)
                       (trans (cong (λ x → Iᶠ x k)
                                    (sym (punchIn-other i j i≢j)))
                              (trans (sym (insert0-I (inject₁ j) i k))
                                     (sym (≔-other (L [ zero ]≔ L (suc j))
                                                   (L zero)
                                                   (i≢j ∘ suc-injective) k))))
      where L = lift (inject₁ j) Iᶠ

    -- A form's value on lift j I is (−1)ʲ times its value at I.
    lift-sign : ∀ (j : Fin (suc n)) → D (lift j Iᶠ) ≡ sign (toℕ j) * D Iᶠ
    lift-sign j = go (toℕ j) j refl
      where
      go : ∀ m (j : Fin (suc n)) → toℕ j ≡ m → D (lift j Iᶠ) ≡ sign m * D Iᶠ
      go zero     zero     _ = trans (D-cong lift0) (sym (*-identityˡ (D Iᶠ)))
      go (suc m)  (suc j)  e = begin
        D (lift (suc j) Iᶠ)  ≡⟨ D-cong (lift-suc j) ⟩
        D (swapRows zero (suc j) (lift (inject₁ j) Iᶠ))
          ≡⟨ swap _ zero (suc j) (λ ()) ⟩
        - D (lift (inject₁ j) Iᶠ)
          ≡⟨ cong -_ (go m (inject₁ j) (trans (toℕ-inject₁ j)
                                              (Nat.suc-injective e))) ⟩
        - (sign m * D Iᶠ)    ≡⟨ -‿distribˡ-* (sign m) (D Iᶠ) ⟩
        (- sign m) * D Iᶠ    ≡⟨ cong (_* D Iᶠ) (sign-suc m) ⟨
        sign (suc m) * D Iᶠ  ∎
```

**The theorem.**

```agda
  -- Every alternating multilinear form is a multiple of the determinant
  -- (Hungerford, Theorem VII.3.5(i)).
  uniqueness : ∀ {n} (D : Matrixᶠ n → F) → IsAlternatingMultilinear D
    → ∀ A → D A ≡ detᶠ A * D Iᶠ
  uniqueness {zero}   D am A =
    trans  (IsAlternatingMultilinear.D-cong am (λ ()))
           (sym (*-identityˡ _))
  uniqueness {suc n}  D am A = begin
    D A
      ≡⟨ D-cong first-row ⟩
    D (A [ zero ]≔ (λ k → ∑[ j < suc n ] (A zero j * Iᶠ j k)))
      ≡⟨ linear-∑ A zero (A zero) Iᶠ ⟩
    ∑[ j < suc n ] (A zero j * D (A [ zero ]≔ Iᶠ j))
      ≡⟨ sum-cong-≗ (λ j → cong (A zero j *_) (column j)) ⟩
    ∑[ j < suc n ] (A zero j * (detᶠ (minor j A) * (sign (toℕ j) * D Iᶠ)))
      ≡⟨ sum-cong-≗ (λ j →
           regroup′ (A zero j) (detᶠ (minor j A)) (sign (toℕ j)) (D Iᶠ)) ⟩
    ∑[ j < suc n ] ((sign (toℕ j) * (A zero j * detᶠ (minor j A))) * D Iᶠ)
      ≡⟨ *-distribʳ-sum (D Iᶠ)
                        (λ j → sign (toℕ j) * (A zero j * detᶠ (minor j A))) ⟨
    detᶠ A * D Iᶠ  ∎
    where
    open IsAlternatingMultilinear am using ( D-cong )
    open Forms D am using ( linear-∑ )
    open Shears D am using ( sheared ; shears )
    open Signs D am using ( lift-sign )

    -- The first row is a combination of the rows of I.
    first-row : A ≈ᴹ A [ zero ]≔ (λ k → ∑[ j < suc n ] (A zero j * Iᶠ j k))
    first-row zero     k = sym (∑-δʳ (A zero) k)
    first-row (suc i)  k = refl

    -- Clearing column j below eⱼ leaves the minor with a zero column put back.
    cleared : ∀ j
      → sheared (A [ zero ]≔ Iᶠ j) (λ i → - A (suc i) j) ≈ᴹ lift j (minor j A)
    cleared j zero     k = refl
    cleared j (suc i)  k with j ≟ᶠ k
    ... | yes refl  = trans (cong (_+ A (suc i) j)
                                  (*-identityʳ (- A (suc i) j)))
                            (+-inverseˡ (A (suc i) j))
    ... | no j≢k    = trans (cong (_+ A (suc i) k) (zeroʳ (- A (suc i) j)))
                            (trans (+-identityˡ (A (suc i) k))
                                   (cong (A (suc i))
                                         (sym (punchIn-punchOut j≢k))))

    -- The term of the column j.
    column : ∀ j
      → D (A [ zero ]≔ Iᶠ j) ≡ detᶠ (minor j A) * (sign (toℕ j) * D Iᶠ)
    column j = begin
      D (A [ zero ]≔ Iᶠ j)
        ≡⟨ shears (A [ zero ]≔ Iᶠ j) (λ i → - A (suc i) j) ⟨
      D (sheared (A [ zero ]≔ Iᶠ j) (λ i → - A (suc i) j))
        ≡⟨ D-cong (cleared j) ⟩
      D (lift j (minor j A))
        ≡⟨ uniqueness (λ M → D (lift j M)) (lift-isAM D am j) (minor j A) ⟩
      detᶠ (minor j A) * D (lift j Iᶠ)
        ≡⟨ cong (detᶠ (minor j A) *_) (lift-sign j) ⟩
      detᶠ (minor j A) * (sign (toℕ j) * D Iᶠ)  ∎

  -- The expansion is a determinant ...
  detᶠ-isDeterminant : ∀ {n} → IsDeterminant (detᶠ {n})
  detᶠ-isDeterminant {n} = isAlternatingMultilinear , detᶠ-I {n}

  -- ... and the only one (Hungerford, Definition VII.3.4).
  determinant-unique : ∀ {n} (D : Matrixᶠ n → F) → IsDeterminant D
    → ∀ A → D A ≡ detᶠ A
  determinant-unique D (am , DI≡1) A =
    trans  (uniqueness D am A)
           (trans (cong (detᶠ A *_) DI≡1) (*-identityʳ (detᶠ A)))
```

#### Multiplicativity

A ↦ det(A B) is alternating and multilinear: the i-th row of A B is the
i-th row of A times B, which is linear in it, and equal rows of A give
equal rows of A B.  So det(A B) = det(A) det(I B) = det(A) det(B), as
Hungerford proves his Theorem VII.3.5(iii).

```agda
  -- The row u times B.
  rowTimes : ∀ {n} → Vectorᶠ n → Matrixᶠ n → Vectorᶠ n
  rowTimes u B j = ∑[ k < _ ] (u k * B k j)

  -- Replacing a row of A replaces the row of A B.
  ·ᶠ-≔ : ∀ {n} (A : Matrixᶠ n) r u (B : Matrixᶠ n)
    → (A [ r ]≔ u) ·ᶠ B ≈ᴹ (A ·ᶠ B) [ r ]≔ rowTimes u B
  ·ᶠ-≔ A r u B i j with i ≟ᶠ r
  ... | yes refl  =
    trans  (sum-cong-≗ (λ k → cong (_* B k j) (≔-at A i u k)))
           (sym (≔-at (A ·ᶠ B) i (rowTimes u B) j))
  ... | no i≢r    =
    trans  (sum-cong-≗ (λ k → cong (_* B k j) (≔-other A u i≢r k)))
           (sym (≔-other (A ·ᶠ B) (rowTimes u B) i≢r j))

  -- A ↦ det (A B) is an alternating multilinear form.
  product-isAM : ∀ {n} (B : Matrixᶠ n)
    → IsAlternatingMultilinear (λ A → detᶠ (A ·ᶠ B))
  product-isAM B = record
    { D-cong = λ e →
        detᶠ-cong (λ i j → sum-cong-≗ (λ k → cong (_* B k j) (e i k)))
    ; linear = λ A r c u v → begin
        detᶠ ((A [ r ]≔ (λ j → c * u j + v j)) ·ᶠ B)
          ≡⟨ detᶠ-cong (·ᶠ-≔ A r (λ j → c * u j + v j) B) ⟩
        detᶠ ((A ·ᶠ B) [ r ]≔ rowTimes (λ j → c * u j + v j) B)
          ≡⟨ detᶠ-cong (≔-cong r (λ _ _ → refl) (λ j → trans
               (sum-cong-≗ (λ k → product-linear c (u k) (v k) (B k j)))
               (∑-linear c (λ k → u k * B k j) (λ k → v k * B k j)))) ⟩
        detᶠ ((A ·ᶠ B) [ r ]≔ (λ j → c * rowTimes u B j + rowTimes v B j))
          ≡⟨ detᶠ-linear (A ·ᶠ B) r c (rowTimes u B) (rowTimes v B) ⟩
        c * detᶠ ((A ·ᶠ B) [ r ]≔ rowTimes u B)
          + detᶠ ((A ·ᶠ B) [ r ]≔ rowTimes v B)
          ≡⟨ cong₂ (λ x y → c * x + y)
               (detᶠ-cong (λ i j → sym (·ᶠ-≔ A r u B i j)))
               (detᶠ-cong (λ i j → sym (·ᶠ-≔ A r v B i j))) ⟩
        c * detᶠ ((A [ r ]≔ u) ·ᶠ B) + detᶠ ((A [ r ]≔ v) ·ᶠ B)  ∎
    ; alternating = λ A r≢s e →
        detᶠ-alternating (A ·ᶠ B) r≢s
                         (λ j → sum-cong-≗ (λ k → cong (_* B k j) (e k)))
    }

  -- The determinant is multiplicative, on functions ...
  detᶠ-· : ∀ {n} (A B : Matrixᶠ n) → detᶠ (A ·ᶠ B) ≡ detᶠ A * detᶠ B
  detᶠ-· A B = trans  (uniqueness (λ C → detᶠ (C ·ᶠ B)) (product-isAM B) A)
                      (cong (detᶠ A *_)
                            (detᶠ-cong (λ i j → ∑-δˡ i (λ k → B k j))))

  -- ... and on matrices as data (Hungerford, Theorem VII.3.5(iii)) ...
  det-· : ∀ {n} (A B : Matrix n) → det (A · B) ≡ det A * det B
  det-· A B = trans (detᶠ-cong (entries-· A B)) (detᶠ-· (entries A) (entries B))

  -- ... with det I = 1.
  det-I : ∀ {n} → det {n} I ≡ 1#
  det-I {n} = trans (detᶠ-cong {n} {entries I} {Iᶠ} (λ i j →
                      trans  (cong (λ r → lookup r j) (lookup∘tabulate e i))
                             (lookup∘tabulate
                                (λ k → if does (i ≟ᶠ k) then 1# else 0#) j)))
                    (detᶠ-I {n})
```

#### Invertible matrices

A matrix is **invertible** when it has a two-sided inverse.  Its rows are
then independent: c A = 0 gives c = c (A A⁻¹) = (c A) A⁻¹ = 0.
Conversely, n independent rows span Fⁿ (`LinearAlgebra.Span`'s `spans`),
so each eᵢ is a combination of them, and the matrix B of those
coefficients has B A = I.  A left inverse is a right inverse: B A = I
makes B's rows independent, so B has a left inverse C, and C = C (B A) =
(C B) A = A.  And A is invertible exactly when det A ≠ 0 (Hungerford,
Proposition VII.3.7: "A is invertible in Mat_n R if and only if |A| is a
unit in R"): det A det A⁻¹ = det I = 1 one way; the other way, a
combination c A = 0 with c_r ≠ 0 gives c_r det A = 0, since replacing row
r by ∑ cᵢ Aᵢ gives the zero row, and the determinant is linear in it and
vanishes on the terms with two equal rows.

```agda
  open Vectors 𝔽 using ( Vector ; 0ᵛ ; _≟ᵛ_ ; combination ; combination-0ᵛ
                       ; vectors )
  open Matrices 𝔽 using ( _*ᵥ_ ; *ᵥ-· ; *ᵥ-I ; ·-assoc ; ·-identityˡ
                        ; ·-identityʳ ; lookup-combination )
  open Span 𝔽 using ( Independent ; InSpan ; inSpan? ; spans )

  infix 4 _≟ᴹ_

  -- Equality of matrices is decided.
  _≟ᴹ_ : ∀ {n} → Decidable {A = Matrix n} _≡_
  _≟ᴹ_ = ≡-dec _≟ᵛ_

  -- A is invertible: it has a two-sided inverse.
  Invertible : ∀ {n} → Pred (Matrix n) 0ℓ
  Invertible A = ∃[ B ] (A · B ≡ I × B · A ≡ I)

  -- A matrix with a right inverse has independent rows.
  rightInverse⇒independent : ∀ {n} (A B : Matrix n) → A · B ≡ I
    → Independent A
  rightInverse⇒independent A B AB c cA≡0 = begin
    c                ≡⟨ *ᵥ-I c ⟨
    c *ᵥ I           ≡⟨ cong (c *ᵥ_) AB ⟨
    c *ᵥ (A · B)     ≡⟨ *ᵥ-· c A B ⟨
    (c *ᵥ A) *ᵥ B    ≡⟨ cong (_*ᵥ B) cA≡0 ⟩
    0ᵛ *ᵥ B          ≡⟨ combination-0ᵛ B ⟩
    0ᵛ               ∎

  private
    -- The witness of a search for coordinates, or 0ᵛ.
    pick : ∀ {n} (A : Matrix n) (v : Vector n) → Dec (InSpan A v) → Vector n
    pick A v (yes (c , _))  = c
    pick A v (no _)         = 0ᵛ

    -- When the coordinates exist, the search finds them.
    pick-spec : ∀ {n} (A : Matrix n) v (d : Dec (InSpan A v)) → InSpan A v
      → pick A v d *ᵥ A ≡ v
    pick-spec A v (yes (c , e))  _ = e
    pick-spec A v (no ∉)         ∈ = ⊥-elim (∉ ∈)

  -- The coordinates of v in the rows of A, found by a search.
  coordinates : ∀ {n} → Matrix n → Vector n → Vector n
  coordinates A v = pick A v (inSpan? A v)

  -- When the rows are independent, they are v's coordinates.
  coordinates-spec : ∀ {n} (A : Matrix n) → Independent A → ∀ v
    → coordinates A v *ᵥ A ≡ v
  coordinates-spec A ind v = pick-spec A v (inSpan? A v) (spans A ind v)

  -- The matrix of the coordinates of the eᵢ ...
  leftInverse : ∀ {n} → Matrix n → Matrix n
  leftInverse A = tabulate (λ i → coordinates A (e i))

  -- ... is a left inverse of a matrix with independent rows.
  leftInverse-· : ∀ {n} (A : Matrix n) → Independent A → leftInverse A · A ≡ I
  leftInverse-· A ind = begin
    map (_*ᵥ A) (tabulate (λ i → coordinates A (e i)))
      ≡⟨ tabulate-∘ (_*ᵥ A) (λ i → coordinates A (e i)) ⟨
    tabulate (λ i → coordinates A (e i) *ᵥ A)
      ≡⟨ tabulate-cong (λ i → coordinates-spec A ind (e i)) ⟩
    I  ∎

  private
    -- A left inverse is a right inverse ...
    left⇒right : ∀ {n} (A B : Matrix n) → B · A ≡ I → A · B ≡ I
    left⇒right A B BA = trans (cong (_· B) (sym C≡A)) CB
      where
      C = leftInverse B
      CB = leftInverse-· B (rightInverse⇒independent B A BA)

      C≡A : C ≡ A
      C≡A = begin
        C              ≡⟨ ·-identityʳ C ⟨
        C · I          ≡⟨ cong (C ·_) BA ⟨
        C · (B · A)    ≡⟨ ·-assoc C B A ⟨
        (C · B) · A    ≡⟨ cong (_· A) CB ⟩
        I · A          ≡⟨ ·-identityˡ A ⟩
        A              ∎

  -- ... and so a one-sided inverse is two-sided.
  rightInverse⇒leftInverse : ∀ {n} (A B : Matrix n) → A · B ≡ I → B · A ≡ I
  rightInverse⇒leftInverse A B = left⇒right B A

  -- A matrix is invertible exactly when its rows are independent.
  invertible⇔independent : ∀ {n} (A : Matrix n) → Invertible A ⇔ Independent A
  invertible⇔independent A = mk⇔
    (λ (B , AB , _) → rightInverse⇒independent A B AB)
    (λ ind → leftInverse A ,
             left⇒right A (leftInverse A) (leftInverse-· A ind) ,
             leftInverse-· A ind)
```

The determinant's half.  A combination c A = 0 with c ≠ 0 has some c_r ≠
0, found by a search of the entries.

```agda
  private
    -- A vector whose every entry is 0 is 0ᵛ.
    entries≡0 : ∀ {n} (c : Vector n) → (∀ r → lookup c r ≡ 0#) → c ≡ 0ᵛ
    entries≡0 c z = trans (sym (tabulate∘lookup c))
      (trans (tabulate-cong z) (Vectors.tabulate-const 𝔽 0#))

  -- Replacing row r by a combination of the rows multiplies the
  -- determinant by the coefficient of row r.
  detᶠ-combination : ∀ {n} (A : Matrixᶠ n) r (c : Vectorᶠ n)
    → detᶠ (A [ r ]≔ (λ k → ∑[ i < n ] (c i * A i k))) ≡ c r * detᶠ A
  detᶠ-combination {n} A r c = begin
    detᶠ (A [ r ]≔ (λ k → ∑[ i < n ] (c i * A i k)))
      ≡⟨ linear-∑ A r c A ⟩
    ∑[ i < n ] (c i * detᶠ (A [ r ]≔ A i))
      ≡⟨ sum-cong-≗ (λ i →
           trans (cong (c i *_) (sym (term i))) (sym (*-assoc _ _ _))) ⟩
    ∑[ i < n ] ((c i * Iᶠ i r) * detᶠ A)
      ≡⟨ *-distribʳ-sum (detᶠ A) (λ i → c i * Iᶠ i r) ⟨
    ∑[ i < n ] (c i * Iᶠ i r) * detᶠ A
      ≡⟨ cong (_* detᶠ A) (∑-δʳ c r) ⟩
    c r * detᶠ A  ∎
    where
    open Forms (detᶠ {n}) isAlternatingMultilinear using ( linear-∑ )

    -- δ_ir det A is det A with row r replaced by row i.
    term : ∀ i → Iᶠ i r * detᶠ A ≡ detᶠ (A [ r ]≔ A i)
    term i with i ≟ᶠ r
    ... | yes refl = trans (*-identityˡ _) (sym (detᶠ-cong (≔-self A i)))
    ... | no i≢r   = trans (zeroˡ _) (sym (detᶠ-alternating (A [ r ]≔ A i) i≢r
                       (λ j → trans (≔-other A (A i) i≢r j)
                                    (sym (≔-at A r (A i) j)))))

  -- I with row r replaced by c has determinant c r.
  detᶠ-I≔ : ∀ {n} (r : Fin n) (c : Vectorᶠ n) → detᶠ (Iᶠ [ r ]≔ c) ≡ c r
  detᶠ-I≔ {n} r c = begin
    detᶠ (Iᶠ [ r ]≔ c)
      ≡⟨ detᶠ-cong (≔-cong r (λ _ _ → refl) (λ k → sym (∑-δʳ c k))) ⟩
    detᶠ (Iᶠ [ r ]≔ (λ k → ∑[ i < n ] (c i * Iᶠ i k)))
      ≡⟨ detᶠ-combination Iᶠ r c ⟩
    c r * detᶠ (Iᶠ {n})
      ≡⟨ cong (c r *_) (detᶠ-I {n}) ⟩
    c r * 1#
      ≡⟨ *-identityʳ (c r) ⟩
    c r  ∎

  -- A vector other than 0ᵛ has an entry other than 0.
  nonzero-entry : ∀ {n} (c : Vector n) → c ≢ 0ᵛ → ∃[ r ] lookup c r ≢ 0#
  nonzero-entry {n} c c≢0 = Finₚ.¬∀⇒∃¬ n (λ r → lookup c r ≡ 0#)
                                       (λ r → lookup c r ≟ 0#)
                                       (λ zeros → c≢0 (entries≡0 c zeros))

  -- Dependent rows give determinant 0.
  dependent⇒det≡0 : ∀ {n} (A : Matrix n) (c : Vector n) → c ≢ 0ᵛ → c *ᵥ A ≡ 0ᵛ
    → det A ≡ 0#
  dependent⇒det≡0 {n} A c c≢0 cA≡0 with nonzero-entry c c≢0
  ... | r , cr≢0 = cancel-≢0 (lookup c r) (det A) cr≢0 (begin
    lookup c r * detᶠ Aᶠ
      ≡⟨ detᶠ-combination Aᶠ r (lookup c) ⟨
    detᶠ (Aᶠ [ r ]≔ (λ k → ∑[ i < n ] (lookup c i * Aᶠ i k)))
      ≡⟨ detᶠ-cong (≔-cong r (λ _ _ → refl) row≡0) ⟩
    detᶠ (Aᶠ [ r ]≔ (λ _ → 0#))
      ≡⟨ zero-row Aᶠ r ⟩
    0#  ∎)
    where
    Aᶠ = entries A
    open Forms (detᶠ {n}) isAlternatingMultilinear using ( zero-row )

    -- The combination of the rows is 0.
    row≡0 : ∀ k → ∑[ i < n ] (lookup c i * Aᶠ i k) ≡ 0#
    row≡0 k = trans (sym (lookup-combination c A k))
                    (trans (cong (λ v → lookup v k) cA≡0)
                           (lookup-replicate k 0#))

  -- A matrix is invertible exactly when its determinant is not 0
  -- (Hungerford, Proposition VII.3.7).
  invertible⇔det≢0 : ∀ {n} (A : Matrix n) → Invertible A ⇔ det A ≢ 0#
  invertible⇔det≢0 {n} A = mk⇔ to from
    where
    to : Invertible A → det A ≢ 0#
    to (B , AB , _) detA≡0 = 0≢1 (begin
      0#                ≡⟨ zeroˡ (det B) ⟨
      0# * det B        ≡⟨ cong (_* det B) detA≡0 ⟨
      det A * det B     ≡⟨ det-· A B ⟨
      det (A · B)       ≡⟨ cong (det {n}) AB ⟩
      det {n} I         ≡⟨ det-I {n} ⟩
      1#                ∎)

    -- No nonzero combination of the rows is 0, by a search of Fⁿ.
    from : det A ≢ 0# → Invertible A
    from detA≢0 = Equivalence.from (invertible⇔independent A) independent
      where
      independent : Independent A
      independent c cA≡0 with c ≟ᵛ 0ᵛ
      ... | yes c≡0  = c≡0
      ... | no c≢0   = ⊥-elim (detA≢0 (dependent⇒det≡0 A c c≢0 cA≡0))

  -- The invertible matrices, decided by the determinant.
  invertible : ∀ n → DecSubset (≡-setoid (Matrix n)) 0ℓ
  invertible n = record
    { set       = Invertible
    ; respects  = λ { refl x → x }
    ; decide    = λ A → map′  (Equivalence.from (invertible⇔det≢0 A))
                              (Equivalence.to (invertible⇔det≢0 A))
                              (¬? (det A ≟ 0#)) }
```

#### Transvections

The transvection I + E_ij is I with row i replaced by eᵢ + eⱼ; for i ≠ j
its determinant is 1.  Entry by entry, (Z T)_kl = z_kl + z_ki δ_jl and
(T Z)_kl = z_kl + δ_ki z_jl, so a matrix Z that commutes with it
satisfies z_ki δ_jl = δ_ki z_jl for all k and l.

```agda
  open Matrices 𝔽 using ( toMatrix ; entries-toMatrix ; Iᶠ-diag ; Iᶠ-off )
  open import Algebra.Properties.Group
      (CommutativeRingˢ.+-group commutativeRingˢ)
    using ( ∙-cancelˡ )

  private
    -- The transvection I + E_ij, as a function.
    Tᶠ : ∀ {n} → Fin n → Fin n → Matrixᶠ n
    Tᶠ i j = Iᶠ [ i ]≔ (λ l → Iᶠ i l + Iᶠ j l)

    -- Its entries are δ_ml + δ_mi δ_jl.
    Tᶠ-entries : ∀ {n} (i j m l : Fin n)
      → Tᶠ i j m l ≡ Iᶠ m l + Iᶠ m i * Iᶠ j l
    Tᶠ-entries i j m l with m ≟ᶠ i
    ... | yes refl  = trans  (≔-at Iᶠ m (λ l → Iᶠ m l + Iᶠ j l) l)
                             (cong (Iᶠ m l +_) (sym (*-identityˡ (Iᶠ j l))))
    ... | no m≢i    = trans  (≔-other Iᶠ (λ l → Iᶠ i l + Iᶠ j l) m≢i l)
                             (sym (trans  (cong (Iᶠ m l +_) (zeroˡ (Iᶠ j l)))
                                          (+-identityʳ _)))

  -- The transvection I + E_ij.
  transvectionᴹ : ∀ {n} → Fin n → Fin n → Matrix n
  transvectionᴹ i j = toMatrix (Tᶠ i j)

  -- For i ≠ j, its determinant is 1.
  det-transvectionᴹ : ∀ {n} (i j : Fin n) → i ≢ j
    → det (transvectionᴹ i j) ≡ 1#
  det-transvectionᴹ i j i≢j = begin
    det (transvectionᴹ i j)  ≡⟨ detᶠ-cong (entries-toMatrix (Tᶠ i j)) ⟩
    detᶠ (Tᶠ i j)            ≡⟨ detᶠ-I≔ i (λ l → Iᶠ i l + Iᶠ j l) ⟩
    Iᶠ i i + Iᶠ j i
      ≡⟨ cong₂ _+_ (Iᶠ-diag i) (Iᶠ-off (λ j≡i → i≢j (sym j≡i))) ⟩
    1# + 0#                  ≡⟨ +-identityʳ 1# ⟩
    1#                       ∎

  -- A matrix that commutes with I + E_ij satisfies z_ki δ_jl = δ_ki z_jl.
  transvectionᴹ-commutes : ∀ {n} (Z : Matrix n) (i j : Fin n)
    → Z · transvectionᴹ i j ≡ transvectionᴹ i j · Z
    → ∀ k l → entries Z k i * Iᶠ j l ≡ Iᶠ k i * entries Z j l
  transvectionᴹ-commutes {n} Z i j c k l =
    ∙-cancelˡ (entries Z k l) _ _ (begin
    z k l + z k i * Iᶠ j l
      ≡⟨ cong₂ _+_ (∑-δʳ (z k) l) (cong (_* Iᶠ j l) (∑-δʳ (z k) i)) ⟨
    ∑[ m < n ] (z k m * Iᶠ m l) + ∑[ m < n ] (z k m * Iᶠ m i) * Iᶠ j l
      ≡⟨ cong (∑[ m < n ] (z k m * Iᶠ m l) +_)
              (*-distribʳ-sum (Iᶠ j l) (λ m → z k m * Iᶠ m i)) ⟩
    ∑[ m < n ] (z k m * Iᶠ m l) + ∑[ m < n ] ((z k m * Iᶠ m i) * Iᶠ j l)
      ≡⟨ ∑-distrib-+  (λ m → z k m * Iᶠ m l)
                      (λ m → (z k m * Iᶠ m i) * Iᶠ j l) ⟨
    ∑[ m < n ] (z k m * Iᶠ m l + (z k m * Iᶠ m i) * Iᶠ j l)
      ≡⟨ sum-cong-≗ (λ m →
           trans (cong (z k m * Iᶠ m l +_) (*-assoc _ _ _))
                 (sym (trans (cong (z k m *_)
                                   (trans (entries-toMatrix (Tᶠ i j) m l)
                                          (Tᶠ-entries i j m l)))
                             (FinField.distribˡ 𝔽 _ _ _)))) ⟩
    ∑[ m < n ] (z k m * t m l)
      ≡⟨ entries-· Z T k l ⟨
    entries (Z · T) k l
      ≡⟨ cong (λ M → entries M k l) c ⟩
    entries (T · Z) k l
      ≡⟨ entries-· T Z k l ⟩
    ∑[ m < n ] (t k m * z m l)
      ≡⟨ sum-cong-≗ (λ m →
           trans (cong (_* z m l) (trans (entries-toMatrix (Tᶠ i j) k m)
                                         (Tᶠ-entries i j k m)))
                 (FinField.distribʳ 𝔽 _ _ _)) ⟩
    ∑[ m < n ] (Iᶠ k m * z m l + (Iᶠ k i * Iᶠ j m) * z m l)
      ≡⟨ ∑-distrib-+  (λ m → Iᶠ k m * z m l)
                      (λ m → (Iᶠ k i * Iᶠ j m) * z m l) ⟩
    ∑[ m < n ] (Iᶠ k m * z m l) + ∑[ m < n ] ((Iᶠ k i * Iᶠ j m) * z m l)
      ≡⟨ cong (∑[ m < n ] (Iᶠ k m * z m l) +_)
              (trans
                (sum-cong-≗ {n} (λ m → *-assoc (Iᶠ k i) (Iᶠ j m) (z m l)))
                (sym (*-distribˡ-sum {n} (Iᶠ k i) (λ m → Iᶠ j m * z m l)))) ⟩
    ∑[ m < n ] (Iᶠ k m * z m l) + Iᶠ k i * ∑[ m < n ] (Iᶠ j m * z m l)
      ≡⟨ cong₂  (λ x y → x + Iᶠ k i * y)
                (∑-δˡ k (λ m → z m l))
                (∑-δˡ j (λ m → z m l)) ⟩
    z k l + Iᶠ k i * z j l  ∎)
    where
    T = transvectionᴹ i j
    z = entries Z
    t = entries T
```
