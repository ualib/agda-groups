---
layout: default
file: "src/Groups/Linear/Basic.lagda.md"
title: "Groups.Linear.Basic module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### The general linear groups

This is the `Groups.Linear.Basic` module of the agda-groups library.

The **general linear group** `GL_n(F)` of a field `F` is the group of the
invertible `n × n` matrices over `F` under multiplication (Rotman, p. 219: "the
general linear group `GL(V)` is the group of all nonsingular linear
transformations on `V`"; for matrices, his p. 13).  Here `F` is a field on
`Fin q` (`Fields.Basic`), and an element of `GL_n(F)` is a matrix held with its
inverse, as `Groups.Permutations.Symmetric` holds a permutation with its inverse
(ADR 0003): two elements are equal when their matrices are, the product of `g`
and `h` is `g h` with inverse `h⁻¹ g⁻¹`, and the group laws are those of the
product of matrices (`LinearAlgebra.Matrices`).  The two laws `g g⁻¹ = I` and
`g⁻¹ g = I` are irrelevant fields, so that Agda never compares them when it
compares two products; where a proof is needed, it is given back by
agda-stdlib's `recompute` from the decided equality of matrices.

`GL_n(F)` is a finite group in the sense of ADR 0001, enumerated by its rows:
the rows of an invertible matrix are an ordered basis of `Fⁿ`
(`LinearAlgebra.Determinant`'s `rightInverse⇒independent`), and the matrix whose
rows are an ordered basis is invertible, its inverse the coordinates of the
standard basis in its rows (`leftInverse`).  So the group is in bijection with
the ordered bases, whose enumeration (`LinearAlgebra.Bases`' `frames`) numbers
them by the positions of each row among the vectors outside the span of the rows
after it.  The order of `GL_n(F)` is then the number of ordered bases,
`(qⁿ − 1)(qⁿ − q) ⋯ (qⁿ − qⁿ⁻¹)`, as `Groups.Linear.GL` states.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Linear.Basic where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Nat.Base               using  ( ℕ )
open import Data.Product.Base           using  ( _,_ )
open import Function.Bundles            using  ( Inverse )
open import Level                       using  ( 0ℓ )
open import Relation.Binary.Bundles     using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; cong
                                               ; cong₂ ; module ≡-Reasoning )
                                        renaming ( setoid to ≡-setoid )
open import Relation.Nullary.Decidable  using  ( recompute )

import Relation.Binary.Construct.On as On

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic  using  ( Group
                                                     ; setoidEqsToGroup )

-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic                using  ( FinField )
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Finite.Setoid        using  ( FiniteSetoid ; transport
                                               ; toIrredundant )
open import LinearAlgebra.Bases         using  ( module Bases )
open import LinearAlgebra.Determinant   using  ( module Determinant )
open import LinearAlgebra.Matrices      using  ( module Matrices )

open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; step-≡-⟨ ; step-≡-∣ ; _∎ )
```
-->

Everything below is over one field `𝔽`, the parameter of the module
`GeneralLinear`.

```agda
module GeneralLinear (𝔽 : FinField) where
  open Matrices 𝔽     using  ( Matrix ; _·_ ; I ; ·-assoc ; ·-identityˡ
                             ; ·-identityʳ )
  open Determinant 𝔽  using  ( _≟ᴹ_ ; rightInverse⇒independent ; leftInverse
                             ; leftInverse-· ; rightInverse⇒leftInverse )
  open Bases 𝔽        using  ( Frame ; frameSetoid ; frames )
```

#### The elements

```agda
  -- An element of GL_n(F): a matrix, its inverse, and the two laws.
  record GLElement (n : ℕ) : Type where
    constructor glElement
    field
      matrix     : Matrix n
      inverse    : Matrix n
      .inverseʳ  : matrix · inverse ≡ I
      .inverseˡ  : inverse · matrix ≡ I

  open GLElement public using ( matrix ; inverse )

  module _ {n : ℕ} where

    -- g g⁻¹ = I, given back from the decided equality of matrices, by a
    -- match on the constructor, since an irrelevant field's projection
    -- may not be used where a proof is needed ...
    matrix·inverse : (g : GLElement n) → matrix g · inverse g ≡ I
    matrix·inverse (glElement A B AB _) = recompute (A · B ≟ᴹ I) AB

    -- ... and g⁻¹ g = I.
    inverse·matrix : (g : GLElement n) → inverse g · matrix g ≡ I
    inverse·matrix (glElement A B _ BA) = recompute (B · A ≟ᴹ I) BA

    -- Two elements are equal when their matrices are.
    glSetoid : Setoid 0ℓ 0ℓ
    glSetoid = On.setoid (≡-setoid (Matrix n)) matrix
```

The product of `g` and `h` has the inverse `h⁻¹ g⁻¹`, since
`(A B)(B′ A′) = A (B B′) A′`; the identity is `I`, with itself as inverse; and
the inverse of `g` exchanges its two matrices.

```agda
    -- If A A′ = I and B B′ = I, then (A B)(B′ A′) = I.
    product-inverse : ∀ {A A′ B B′ : Matrix n} → A · A′ ≡ I → B · B′ ≡ I
      → (A · B) · (B′ · A′) ≡ I
    product-inverse {A} {A′} {B} {B′} AA′ BB′ = begin
      (A · B) · (B′ · A′)    ≡⟨ ·-assoc A B (B′ · A′) ⟩
      A · (B · (B′ · A′))    ≡⟨ cong (A ·_) (·-assoc B B′ A′) ⟨
      A · ((B · B′) · A′)    ≡⟨ cong (λ C → A · (C · A′)) BB′ ⟩
      A · (I · A′)           ≡⟨ cong (A ·_) (·-identityˡ A′) ⟩
      A · A′                 ≡⟨ AA′ ⟩
      I                      ∎

    infixl 7 _∙_

    -- The product of GL_n(F) ...
    _∙_ : GLElement n → GLElement n → GLElement n
    g ∙ h = glElement  (matrix g · matrix h) (inverse h · inverse g)
                       (product-inverse (matrix·inverse g) (matrix·inverse h))
                       (product-inverse (inverse·matrix h) (inverse·matrix g))

    -- ... its identity ...
    ε : GLElement n
    ε = glElement I I (·-identityˡ I) (·-identityˡ I)

    -- ... and its inverse.
    _⁻¹ : GLElement n → GLElement n
    g ⁻¹ = glElement  (inverse g) (matrix g)
                      (inverse·matrix g)
                      (matrix·inverse g)

    -- Equal matrices have equal inverses.
    inverse-cong : ∀ {g h} → matrix g ≡ matrix h → inverse g ≡ inverse h
    inverse-cong {g} {h} e = begin
      inverse g                            ≡⟨ ·-identityʳ (inverse g) ⟨
      inverse g · I
        ≡⟨ cong (inverse g ·_) (matrix·inverse h) ⟨
      inverse g · (matrix h · inverse h)
        ≡⟨ ·-assoc (inverse g) (matrix h) (inverse h) ⟨
      (inverse g · matrix h) · inverse h
        ≡⟨ cong (λ A → (inverse g · A) · inverse h) e ⟨
      (inverse g · matrix g) · inverse h
        ≡⟨ cong (_· inverse h) (inverse·matrix g) ⟩
      I · inverse h                        ≡⟨ ·-identityˡ (inverse h) ⟩
      inverse h                            ∎
```

#### The group

```agda
  -- The group GL_n(F).
  glGroup : ℕ → Group 0ℓ 0ℓ
  glGroup n = setoidEqsToGroup (glSetoid {n}) _∙_ ε _⁻¹
    (cong₂ _·_) (λ {g} {h} → inverse-cong {n} {g} {h})
    (λ g h k → ·-assoc (matrix g) (matrix h) (matrix k))
    (λ g → ·-identityˡ (matrix g)) (λ g → ·-identityʳ (matrix g))
    inverse·matrix matrix·inverse
```

#### The enumeration by ordered bases

```agda
  module _ {n : ℕ} where

    -- An element's rows are an ordered basis ...
    toFrame : GLElement n → Frame n n
    toFrame g = matrix g , rightInverse⇒independent (matrix g) (inverse g)
                                                     (matrix·inverse g)

    -- ... and the matrix of an ordered basis is invertible.
    fromFrame : Frame n n → GLElement n
    fromFrame (A , ind) =
      glElement A (leftInverse A)
                (rightInverse⇒leftInverse  (leftInverse A) A
                                           (leftInverse-· A ind))
                (leftInverse-· A ind)

    -- The ordered bases and GL_n(F) are in bijection.
    bases↔GL : Inverse (frameSetoid n n) (glSetoid {n})
    bases↔GL = record
      { to         = fromFrame
      ; from       = toFrame
      ; to-cong    = λ e → e
      ; from-cong  = λ e → e
      ; inverse    = (λ e → e) , (λ e → e)
      }

  -- The elements of GL_n(F), enumerated by the ordered bases.
  glFinite : (n : ℕ) → FiniteSetoid (glSetoid {n})
  glFinite n = transport bases↔GL (frames n n)

  -- GL_n(F) as a finite group.
  GL : ℕ → FiniteGroup 0ℓ 0ℓ
  GL n = record { group = glGroup n ; irredundant = toIrredundant (glFinite n) }
```
