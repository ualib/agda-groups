---
layout: default
file: "src/Groups/Tables/PrimeFieldUnits.lagda.md"
title: "Groups.Tables.PrimeFieldUnits module"
date: "2026-12-24"
author: "the agda-groups development team"
---

### The two groups of units modulo a prime

This is the `Groups.Tables.PrimeFieldUnits` module of the agda-groups library.

For a prime `p`, a book has one group of units `U(ℤ/p)`, the nonzero
residues modulo `p` under multiplication.  The library builds it twice, as
follows:

+  **`Units.U pr`** (`Groups.Tables.Units`), on `Fin (p − 1)`, whose
   element `i` stands for the residue `i + 1`.  Fermat's little theorem is
   proved in this one (`Groups.Arithmetic.Fermat`).
+  **`FinField.units (primeField p pr)`** (`Fields.PrimeField`), the
   multiplicative group of the field `ℤ/p`, on the nonzero elements of
   `Fin p`.  The general linear groups use this one, as `F^×`
   (`Groups.Linear.SL`).

This module proves that the two are isomorphic (`U≅units`): the map
`i ↦ i + 1` (`toUnit`) preserves the product, and `x ↦ x − 1` (`fromUnit`)
is its inverse.  Both groups multiply by `_*ₘ_`, multiplication modulo `p`
on `Fin p` (`Groups.Tables.Cyclic`), the field directly and `U(ℤ/p)`
through `i ↦ i + 1`.  That `toUnit` preserves the product (`toUnit-∙`) is
then the law of the product of `U(ℤ/p)`.

The module imports both groups, so that neither has to import the other:
the arithmetic of `Groups.Arithmetic` loads no field.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Tables.PrimeFieldUnits where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base        using  ( Fin ; toℕ )
open import Data.Fin.Properties  using  ( toℕ<n ; toℕ-injective )
open import Data.Nat.Base        using  ( ℕ ; _∸_ ; _<_ ; NonZero )
open import Data.Nat.Primality   using  ( Prime ; prime⇒nonZero )
open import Data.Nat.Properties  using  ( 1+n≢0 ; n≢0⇒n>0 )
open import Data.Product.Base    using  ( _,_ ; proj₁ ; proj₂ )
open import Function.Base        using  ( _∘_ )
open import Function.Bundles     using  ( Func )
open import Relation.Binary.PropositionalEquality
                                 using  ( _≡_ ; _≢_ ; refl ; sym ; trans
                                        ; cong )

-- Imports from agda-algebras --------------------------------------------------
open import Setoid.Homomorphisms.Basic         using  ( IsHom )
open import Setoid.Homomorphisms.Isomorphisms  using  ( _≅_ ; mkiso )

-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic                using  ( FinField )
open import Fields.PrimeField           using  ( primeField )
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Homomorphisms.Basic  using  ( module Homomorphisms
                                               ; module Isomorphisms )
open import Groups.Tables.Cyclic        using  ( 0ₘ ; toℕ-0ₘ ; toℕ≡0⇒≡0ₘ )
open import Groups.Tables.Units         using  ( module Units )
```
-->

#### The two maps

The element `i` of `U(ℤ/p)` goes to the residue `i + 1` in `Fin p`, which
is not 0; and a nonzero element `x` of `Fin p` goes to the element of
`U(ℤ/p)` whose residue is the value of `x`, which lies between 0 and `p`.
An element of the field's group is a pair of an element of `Fin p` and a
proof that it is not 0, compared by the first alone.

<!--
```agda
module _ {p : ℕ} (pr : Prime p) where
  open Units pr  using  ( residue-injective ; fromResidue ; residue-fromResidue
                        ; residueₘ ; toℕ-residueₘ ; residueₘ-·ᵤ )

  private
    instance
      -- p is not 0.
      p≢0 : NonZero p
      p≢0 = prime⇒nonZero pr

    -- A nonzero element of Fin p has a positive value.
    0<toℕ : (x : Fin p) → x ≢ 0ₘ → 0 < toℕ x
    0<toℕ x x≢0 = n≢0⇒n>0 (x≢0 ∘ toℕ≡0⇒≡0ₘ x)
```
-->

```agda
  -- From U(ℤ/p) to the units of the field ℤ/p: i ↦ i + 1.
  toUnit : Fin (p ∸ 1) → FinField.Unit (primeField p pr)
  toUnit i =
    residueₘ i ,
    λ e → 1+n≢0 (trans (sym (toℕ-residueₘ i)) (trans (cong toℕ e) toℕ-0ₘ))

  -- The value of the image of i is the residue of i.
  toℕ-toUnit : ∀ i → toℕ (proj₁ (toUnit i)) ≡ Units.residue pr i
  toℕ-toUnit = toℕ-residueₘ

  -- From the units of the field ℤ/p to U(ℤ/p): x ↦ x − 1.
  fromUnit : FinField.Unit (primeField p pr) → Fin (p ∸ 1)
  fromUnit (x , x≢0) = fromResidue (toℕ x) (0<toℕ x x≢0) (toℕ<n x)

  -- The residue of the image of x is the value of x.
  residue-fromUnit : ∀ x → Units.residue pr (fromUnit x) ≡ toℕ (proj₁ x)
  residue-fromUnit (x , x≢0) =
    residue-fromResidue (toℕ x) (0<toℕ x x≢0) (toℕ<n x)
```

They are inverse to each other, since an element is determined by its
value, and by its residue.

```agda
  -- x − 1 + 1 = x in the field ...
  toUnit-fromUnit : ∀ x → proj₁ (toUnit (fromUnit x)) ≡ proj₁ x
  toUnit-fromUnit x =
    toℕ-injective (trans (toℕ-toUnit (fromUnit x)) (residue-fromUnit x))

  -- ... and i + 1 − 1 = i in U(ℤ/p).
  fromUnit-toUnit : ∀ i → fromUnit (toUnit i) ≡ i
  fromUnit-toUnit i =
    residue-injective (trans (residue-fromUnit (toUnit i)) (toℕ-toUnit i))
```

#### The isomorphism

As maps of the groups' setoids, the two respect equality, and the first
preserves the product, by the law of the product of `U(ℤ/p)`.

```agda
  -- i ↦ i + 1 as a map of setoids.
  toUnitᶠ : Func  (FiniteGroup.setoid (Units.U pr))
                  (FiniteGroup.setoid (FinField.units (primeField p pr)))
  toUnitᶠ = record { to = toUnit ; cong = λ { refl → refl } }

  -- x ↦ x − 1 as a map of setoids.
  fromUnitᶠ : Func  (FiniteGroup.setoid (FinField.units (primeField p pr)))
                    (FiniteGroup.setoid (Units.U pr))
  fromUnitᶠ = record
    { to    = fromUnit
    ; cong  = λ {x} {y} x≡y → residue-injective
        (trans  (residue-fromUnit x)
                (trans (cong toℕ x≡y) (sym (residue-fromUnit y)))) }

  -- i ↦ i + 1 preserves the product.
  toUnit-∙ : Homomorphisms.PreservesProduct
    (FiniteGroup.group (Units.U pr))
    (FiniteGroup.group (FinField.units (primeField p pr))) toUnitᶠ
  toUnit-∙ = residueₘ-·ᵤ
```

So each map is a homomorphism, and the two groups are isomorphic, for every
prime `p`.  The proofs that the maps are homomorphisms are `opaque`: they
are built from the two groups with the proofs of their laws, and a `with`
over `U≅units` that unfolded them would exhaust a 4 GB heap at `p = 7`.
The maps themselves compute.

<!--
```agda
  private
    -- U(ℤ/p) ...
    𝒢 = FiniteGroup.group (Units.U pr)

    -- ... and the units of the field ℤ/p.
    ℋ = FiniteGroup.group (FinField.units (primeField p pr))
```
-->

```agda
  opaque
    -- i ↦ i + 1 is a homomorphism ...
    toUnit-isHom : IsHom
      (FiniteGroup.algebra (Units.U pr))
      (FiniteGroup.algebra (FinField.units (primeField p pr))) toUnitᶠ
    toUnit-isHom = proj₂ (Homomorphisms.groupHom 𝒢 ℋ toUnitᶠ toUnit-∙)

    -- ... and so is x ↦ x − 1.
    fromUnit-isHom : IsHom
      (FiniteGroup.algebra (FinField.units (primeField p pr)))
      (FiniteGroup.algebra (Units.U pr)) fromUnitᶠ
    fromUnit-isHom = proj₂ (Homomorphisms.groupHom ℋ 𝒢 fromUnitᶠ
      (Isomorphisms.inverse-∙ 𝒢 ℋ toUnitᶠ fromUnitᶠ toUnit-∙
        toUnit-fromUnit fromUnit-toUnit))

-- U(ℤ/p) is the multiplicative group of the field ℤ/p.
U≅units : {p : ℕ} (pr : Prime p)
  → FiniteGroup.algebra (Units.U pr)
    ≅ FiniteGroup.algebra (FinField.units (primeField p pr))
U≅units pr = mkiso  (toUnitᶠ pr , toUnit-isHom pr)
                    (fromUnitᶠ pr , fromUnit-isHom pr)
                    (toUnit-fromUnit pr) (fromUnit-toUnit pr)
```
