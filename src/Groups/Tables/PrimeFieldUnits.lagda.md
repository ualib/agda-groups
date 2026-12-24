---
layout: default
file: "src/Groups/Tables/PrimeFieldUnits.lagda.md"
title: "Groups.Tables.PrimeFieldUnits module"
date: "2026-12-24"
author: "the agda-groups development team"
---

### The two groups of units modulo a prime

This is the `Groups.Tables.PrimeFieldUnits` module of the agda-groups library.

For a prime p, a book has one group of units U(ℤ/p), the nonzero residues
modulo p under multiplication.  The library builds it twice, as follows:

+  **`Units.U pr`** (`Groups.Tables.Units`), on `Fin (p − 1)`, whose
   element i stands for the residue i + 1.  Fermat's little theorem is
   proved in this one (`Groups.Arithmetic.Fermat`).
+  **`FinField.units (primeField p pr)`** (`Fields.PrimeField`), the
   multiplicative group of the field ℤ/p, on the nonzero elements of
   `Fin p`.  The general linear groups use this one, as F^×
   (`Groups.Linear.SL`).

This module proves that the two are isomorphic (`U≅units`): the map
i ↦ i + 1 (`toUnit`) preserves the product, and x ↦ x − 1 (`fromUnit`) is
its inverse.

Each group keeps its own product.  The field's is `_*ₘ_`, multiplication
modulo p on `Fin p` (`Groups.Tables.Cyclic`); U(ℤ/p)'s is `_·ᵤ_`, the
class of the product of two residues.  That `toUnit` preserves the
product (`toUnit-∙`) is the theorem that the two agree: `_·ᵤ_` is `_*ₘ_`
read through the residues.

The module imports both groups, so that neither has to import the other:
the arithmetic of `Groups.Arithmetic` loads no field.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Tables.PrimeFieldUnits where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base        using  ( Fin ; toℕ ; fromℕ< )
open import Data.Fin.Properties  using  ( toℕ<n ; toℕ-fromℕ< ; toℕ-injective )
open import Data.Nat.Base        using  ( ℕ ; _*_ ; _∸_ ; _%_ ; _<_ ; NonZero )
open import Data.Nat.Primality   using  ( Prime ; prime⇒nonZero )
open import Data.Nat.Properties  using  ( 1+n≢0 ; n≢0⇒n>0 )
open import Data.Product.Base    using  ( _,_ ; proj₁ )
open import Function.Bundles     using  ( Func )
open import Relation.Binary.PropositionalEquality
                                 using  ( _≡_ ; _≢_ ; refl ; sym ; trans ; cong
                                        ; cong₂ ; module ≡-Reasoning )

-- Imports from agda-algebras --------------------------------------------------
open import Setoid.Homomorphisms.Isomorphisms  using  ( _≅_ )

-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic                using  ( FinField )
open import Fields.PrimeField           using  ( primeField )
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Homomorphisms.Basic  using  ( module Homomorphisms
                                               ; module Isomorphisms )
open import Groups.Tables.Cyclic        using  ( 0ₘ ; _*ₘ_ ; toℕ-0ₘ ; toℕ-mod )
open import Groups.Tables.Units         using  ( module Units )

open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; step-≡-⟨ ; _∎ )
```
-->

#### The two maps

The element i of U(ℤ/p) goes to the element of `Fin p` whose value is the
residue i + 1, which is not 0; and a nonzero element a of `Fin p` goes to
the element of U(ℤ/p) whose residue is the value of a, which lies between
0 and p.  An element of the field's group is a pair of an element of
`Fin p` and a proof that it is not 0, compared by the first alone.

<!--
```agda
module _ {p : ℕ} (pr : Prime p) where
  open Units pr  using  ( residue<p ; residue-injective ; fromResidue
                        ; residue-fromResidue ; _·ᵤ_ ; residue-·ᵤ )

  private
    instance
      -- p is not 0.
      p≢0 : NonZero p
      p≢0 = prime⇒nonZero pr

    -- A nonzero element of Fin p has a positive value.
    0<toℕ : (a : Fin p) → a ≢ 0ₘ → 0 < toℕ a
    0<toℕ a a≢0 = n≢0⇒n>0 λ e → a≢0 (toℕ-injective (trans e (sym toℕ-0ₘ)))
```
-->

```agda
  -- From U(ℤ/p) to the units of the field ℤ/p: i ↦ i + 1.
  toUnit : Fin (p ∸ 1) → FinField.Unit (primeField p pr)
  toUnit i =
    fromℕ< (residue<p i) ,
    λ e → 1+n≢0 (trans  (sym (toℕ-fromℕ< (residue<p i)))
                        (trans (cong toℕ e) toℕ-0ₘ))

  -- The value of the image of i is the residue of i.
  toℕ-toUnit : ∀ i → toℕ (proj₁ (toUnit i)) ≡ Units.residue pr i
  toℕ-toUnit i = toℕ-fromℕ< (residue<p i)

  -- From the units of the field ℤ/p to U(ℤ/p): x ↦ x − 1.
  fromUnit : FinField.Unit (primeField p pr) → Fin (p ∸ 1)
  fromUnit (a , a≢0) = fromResidue (toℕ a) (0<toℕ a a≢0) (toℕ<n a)

  -- The residue of the image of x is the value of x.
  residue-fromUnit : ∀ x → Units.residue pr (fromUnit x) ≡ toℕ (proj₁ x)
  residue-fromUnit (a , a≢0) =
    residue-fromResidue (toℕ a) (0<toℕ a a≢0) (toℕ<n a)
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
preserves the product: the residue of i · j, and the value of the product
of the images of i and j, are both the remainder of the product of the
residues of i and j on division by p.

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

  -- i ↦ i + 1 preserves the product: _·ᵤ_ is _*ₘ_ read through the residues.
  toUnit-∙ : Homomorphisms.PreservesProduct
    (FiniteGroup.group (Units.U pr))
    (FiniteGroup.group (FinField.units (primeField p pr))) toUnitᶠ
  toUnit-∙ i j = toℕ-injective (begin
    toℕ (proj₁ (toUnit (i ·ᵤ j)))  ≡⟨ toℕ-toUnit (i ·ᵤ j) ⟩
    Units.residue pr (i ·ᵤ j)      ≡⟨ residue-·ᵤ i j ⟩
    (Units.residue pr i * Units.residue pr j) % p
      ≡⟨ cong₂ (λ x y → (x * y) % p) (toℕ-toUnit i) (toℕ-toUnit j) ⟨
    (toℕ i+1 * toℕ j+1) % p        ≡⟨ toℕ-mod (toℕ i+1 * toℕ j+1) ⟨
    toℕ (i+1 *ₘ j+1)               ∎)
    where
    i+1 = proj₁ (toUnit i)
    j+1 = proj₁ (toUnit j)
```

So the two groups are isomorphic, for every prime p.

```agda
-- U(ℤ/p) is the multiplicative group of the field ℤ/p.
U≅units : {p : ℕ} (pr : Prime p)
  → FiniteGroup.algebra (Units.U pr)
    ≅ FiniteGroup.algebra (FinField.units (primeField p pr))
U≅units {p} pr = Isomorphisms.groupIso
  (FiniteGroup.group (Units.U pr))
  (FiniteGroup.group (FinField.units (primeField p pr)))
  (toUnitᶠ pr) (fromUnitᶠ pr) (toUnit-∙ pr)
  (toUnit-fromUnit pr) (fromUnit-toUnit pr)
```
