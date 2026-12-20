---
layout: default
file: "src/Fields/Basic.lagda.md"
title: "Fields.Basic module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Finite fields on Fin q

This is the `Fields.Basic` module of the agda-groups library.

A **field** is a commutative ring with identity 1 ≠ 0 in which every
nonzero element is a unit (Hungerford, Definition III.1.5: "A ring D with
identity 1_D ≠ 0 in which every nonzero element is a unit is called a
division ring.  A field is a commutative division ring.").  A field of q
elements is given here on `Fin q`, under propositional equality, as a
group on `Fin n` is given by `Groups.Tables.Basic`'s `FinGroup`: the
record `FinField` holds its operations, the laws of a commutative ring
stated with `≡`, the law 0 ≠ 1, and an inverse map with a⁻¹ a = 1 for
every a ≠ 0.  The inverse is data, a map, so that computing with it
normalizes no proof; the textbook's form, that every nonzero element is
a unit, is the theorem `nonzero⇒unit`.

From the record come the following:

+  **the other laws** of a commutative ring (the identities and inverses
   on the right, distributivity on the right, a 0 = 0), and those of a
   field: a field has no zero divisors (Hungerford, Remark (iii) after
   Definition III.1.5), the inverse of a nonzero element is nonzero, and
   a a⁻¹ = 1;
+  **the field as a commutative ring** in the two libraries this one
   builds on: agda-stdlib's `CommutativeRing`, whose sums the linear
   algebra uses (`Algebra.Properties.Semiring.Sum`), and the Agda
   Universal Algebra Library's `CommutativeRing`, built by its
   `eqsToCommutativeRing` from the same laws;
+  **the multiplicative group** F^× of the nonzero elements, a finite
   group in the sense of ADR 0001 of order q − 1 (Hungerford, Remark
   (ii) after Definition III.1.5: "A ring R with identity is a division
   ring if and only if the nonzero elements of R form a group under
   multiplication").

The field ℤ/p, for p prime, is `Fields.PrimeField`'s; nothing here is
particular to a prime, so a field of prime power order is one more value
of the record.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Fields.Basic where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Algebra.Bundles              using  () renaming
                                         ( CommutativeRing to CommutativeRingˢ )
open import Algebra.Structures           using  ( IsCommutativeRing )
open import Data.Empty                   using  ( ⊥-elim )
open import Data.Fin.Base                using  ( Fin )
open import Data.Fin.Properties          using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.Nat.Base                using  ( ℕ ; _∸_ )
open import Data.Product.Base            using  ( Σ ; _,_ ; proj₁ ; _×_
                                                ; ∃-syntax )
open import Data.Sum.Base                using  ( _⊎_ ; inj₁ ; inj₂ )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.Definitions  using  ( Decidable )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; _≢_ ; refl ; sym ; trans
                                                ; cong ; cong₂ ; isEquivalence
                                                ; module ≡-Reasoning )
                                         renaming ( setoid to ≡-setoid )
open import Relation.Nullary.Decidable   using  ( yes ; no )

import Relation.Binary.Construct.On as On

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.CommutativeRing using  ( CommutativeRing
                                                        ; eqsToCommutativeRing )
open import Classical.Structures.Group.Basic     using  ( Group
                                                        ; setoidEqsToGroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group   using  ( FiniteGroup )
open import Groups.Finite.Setoid  using  ( Finᶠ ; toIrredundant )
open import Groups.Finite.Subset  using  ( DecSubset ; ∁ ; module Counting )
open import Groups.Finite.Sum     using  ( ∣P∣≡∑ ; ∑-unique )

open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; step-≡-⟨ ; _∎ )
```
-->

#### The record

```agda
-- A field on Fin q under propositional equality.
record FinField : Type where
  infixl 6 _+_
  infixl 7 _*_
  infix  8 -_
  infix  9 _⁻¹
  field
    q            : ℕ
    _+_ _*_      : Fin q → Fin q → Fin q
    -_ _⁻¹       : Fin q → Fin q
    0# 1#        : Fin q
    +-assoc      : ∀ a b c → (a + b) + c ≡ a + (b + c)
    +-comm       : ∀ a b → a + b ≡ b + a
    +-identityˡ  : ∀ a → 0# + a ≡ a
    +-inverseˡ   : ∀ a → - a + a ≡ 0#
    *-assoc      : ∀ a b c → (a * b) * c ≡ a * (b * c)
    *-comm       : ∀ a b → a * b ≡ b * a
    *-identityˡ  : ∀ a → 1# * a ≡ a
    distribˡ     : ∀ a b c → a * (b + c) ≡ a * b + a * c
    0≢1          : 0# ≢ 1#
    ⁻¹-inverseˡ  : ∀ a → a ≢ 0# → a ⁻¹ * a ≡ 1#
```

The elements are compared by agda-stdlib's decided equality of `Fin q`.

```agda
  infix 4 _≟_

  -- Equality of the field's elements is decided.
  _≟_ : Decidable {A = Fin q} _≡_
  _≟_ = _≟ᶠ_
```

#### The other laws of a commutative ring

Each law on the right is the law on the left read through commutativity.

```agda
  -- Zero is an identity on the right ...
  +-identityʳ : ∀ a → a + 0# ≡ a
  +-identityʳ a = trans (+-comm a 0#) (+-identityˡ a)

  -- ... negation an inverse on the right ...
  +-inverseʳ : ∀ a → a + - a ≡ 0#
  +-inverseʳ a = trans (+-comm a (- a)) (+-inverseˡ a)

  -- ... one an identity on the right ...
  *-identityʳ : ∀ a → a * 1# ≡ a
  *-identityʳ a = trans (*-comm a 1#) (*-identityˡ a)

  -- ... and multiplication distributes on the right.
  distribʳ : ∀ a b c → (b + c) * a ≡ b * a + c * a
  distribʳ a b c =
    trans  (*-comm (b + c) a)
           (trans (distribˡ a b c) (cong₂ _+_ (*-comm a b) (*-comm a c)))
```

#### The field as agda-stdlib's commutative ring

agda-stdlib's `CommutativeRing` of the field, whose equality is `≡` and
whose operations are the record's, so that an identity agda-stdlib proves
of it is an identity of the field as it stands.  (agda-stdlib's ring
solver does not serve here: over a field whose operations do not compute,
its normal forms keep coefficients such as 1 · 1 that do not reduce to
1.)

```agda
  -- The laws as agda-stdlib's structure of a commutative ring.
  isCommutativeRing : IsCommutativeRing _≡_ _+_ _*_ -_ 0# 1#
  isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record { isEquivalence = isEquivalence
                                 ; ∙-cong = cong₂ _+_ }
              ; assoc = +-assoc }
            ; identity = +-identityˡ , +-identityʳ }
          ; inverse = +-inverseˡ , +-inverseʳ
          ; ⁻¹-cong = cong -_ }
        ; comm = +-comm }
      ; *-cong = cong₂ _*_
      ; *-assoc = *-assoc
      ; *-identity = *-identityˡ , *-identityʳ
      ; distrib = distribˡ , distribʳ }
    ; *-comm = *-comm }

  -- The field as agda-stdlib's commutative ring.
  commutativeRingˢ : CommutativeRingˢ 0ℓ 0ℓ
  commutativeRingˢ = record { isCommutativeRing = isCommutativeRing }

  -- The field as the Agda Universal Algebra Library's commutative ring.
  commutativeRing : CommutativeRing 0ℓ 0ℓ
  commutativeRing =
    eqsToCommutativeRing  (Fin q) _+_ 0# -_ _*_ 1#
                          +-assoc +-identityˡ +-identityʳ +-inverseˡ +-inverseʳ
                          +-comm *-assoc *-identityˡ *-identityʳ *-comm
                          distribˡ distribʳ
```

#### Zero, and the inverses

A product with 0 is 0: a 0 = a (0 + 0) = a 0 + a 0, and adding − (a 0)
to both sides leaves 0 = a 0.

```agda
  -- x + x ≡ x only for x = 0.
  +-idem⇒0 : ∀ x → x + x ≡ x → x ≡ 0#
  +-idem⇒0 x e = begin
    x              ≡⟨ +-identityˡ x ⟨
    0# + x         ≡⟨ cong (_+ x) (+-inverseˡ x) ⟨
    (- x + x) + x  ≡⟨ +-assoc (- x) x x ⟩
    - x + (x + x)  ≡⟨ cong (- x +_) e ⟩
    - x + x        ≡⟨ +-inverseˡ x ⟩
    0#             ∎

  -- A product with 0 on the right is 0 ...
  zeroʳ : ∀ a → a * 0# ≡ 0#
  zeroʳ a = +-idem⇒0 (a * 0#)
    (trans (sym (distribˡ a 0# 0#)) (cong (a *_) (+-identityˡ 0#)))

  -- ... and on the left.
  zeroˡ : ∀ a → 0# * a ≡ 0#
  zeroˡ a = trans (*-comm 0# a) (zeroʳ a)
```

Negatives are unique, so − (− a) = a and (−1) a = − a.

```agda
  -- If x + a = 0, then x = − a.
  +≡0⇒≡- : ∀ x a → x + a ≡ 0# → x ≡ - a
  +≡0⇒≡- x a e = begin
    x                ≡⟨ +-identityʳ x ⟨
    x + 0#           ≡⟨ cong (x +_) (+-inverseʳ a) ⟨
    x + (a + - a)    ≡⟨ +-assoc x a (- a) ⟨
    (x + a) + - a    ≡⟨ cong (_+ - a) e ⟩
    0# + - a         ≡⟨ +-identityˡ (- a) ⟩
    - a              ∎

  -- Negation is an involution ...
  -‿involutive : ∀ a → - (- a) ≡ a
  -‿involutive a = sym (+≡0⇒≡- a (- a) (+-inverseʳ a))

  -- ... and − a = (−1) a.
  -‿*  : ∀ a → - a ≡ (- 1#) * a
  -‿* a = sym (+≡0⇒≡- ((- 1#) * a) a (begin
    (- 1#) * a + a       ≡⟨ cong ((- 1#) * a +_) (*-identityˡ a) ⟨
    (- 1#) * a + 1# * a  ≡⟨ distribʳ a (- 1#) 1# ⟨
    (- 1# + 1#) * a      ≡⟨ cong (_* a) (+-inverseˡ 1#) ⟩
    0# * a               ≡⟨ zeroˡ a ⟩
    0#                   ∎))
```

A negative factor may be taken out of a product, on either side.

```agda
  -- (− x) y = − (x y) ...
  -‿distribˡ-* : ∀ x y → (- x) * y ≡ - (x * y)
  -‿distribˡ-* x y = begin
    (- x) * y          ≡⟨ cong (_* y) (-‿* x) ⟩
    ((- 1#) * x) * y   ≡⟨ *-assoc (- 1#) x y ⟩
    (- 1#) * (x * y)   ≡⟨ -‿* (x * y) ⟨
    - (x * y)          ∎

  -- ... and x (− y) = − (x y).
  -‿distribʳ-* : ∀ x y → x * (- y) ≡ - (x * y)
  -‿distribʳ-* x y =
    trans (*-comm x (- y)) (trans (-‿distribˡ-* y x) (cong -_ (*-comm y x)))
```

The inverse of a nonzero element is an inverse on both sides, and is
nonzero itself; a product of nonzero elements is nonzero, so a field has
no zero divisors, and a product is 0 only when one of its factors is.

```agda
  -- a a⁻¹ = 1 for a ≠ 0.
  ⁻¹-inverseʳ : ∀ a → a ≢ 0# → a * a ⁻¹ ≡ 1#
  ⁻¹-inverseʳ a a≢0 = trans (*-comm a (a ⁻¹)) (⁻¹-inverseˡ a a≢0)

  -- The inverse of a nonzero element is nonzero.
  ⁻¹-≢0 : ∀ a → a ≢ 0# → a ⁻¹ ≢ 0#
  ⁻¹-≢0 a a≢0 e =
    0≢1 (trans  (sym (zeroˡ a))
                (trans (cong (_* a) (sym e)) (⁻¹-inverseˡ a a≢0)))

  -- If a b = 0 and a ≠ 0, then b = 0 ...
  cancel-≢0 : ∀ a b → a ≢ 0# → a * b ≡ 0# → b ≡ 0#
  cancel-≢0 a b a≢0 ab≡0 = begin
    b                ≡⟨ *-identityˡ b ⟨
    1# * b           ≡⟨ cong (_* b) (⁻¹-inverseˡ a a≢0) ⟨
    (a ⁻¹ * a) * b   ≡⟨ *-assoc (a ⁻¹) a b ⟩
    a ⁻¹ * (a * b)   ≡⟨ cong (a ⁻¹ *_) ab≡0 ⟩
    a ⁻¹ * 0#        ≡⟨ zeroʳ (a ⁻¹) ⟩
    0#               ∎

  -- ... so a product of nonzero elements is nonzero ...
  *-≢0 : ∀ a b → a ≢ 0# → b ≢ 0# → a * b ≢ 0#
  *-≢0 a b a≢0 b≢0 ab≡0 = b≢0 (cancel-≢0 a b a≢0 ab≡0)

  -- ... and a product is 0 only when a factor is.
  zero-product : ∀ a b → a * b ≡ 0# → a ≡ 0# ⊎ b ≡ 0#
  zero-product a b ab≡0 with a ≟ 0#
  ... | yes a≡0  = inj₁ a≡0
  ... | no a≢0   = inj₂ (cancel-≢0 a b a≢0 ab≡0)

  -- One is not zero.
  1≢0 : 1# ≢ 0#
  1≢0 e = 0≢1 (sym e)
```

The textbook's form of the field law: every nonzero element is a unit.

```agda
  -- Every nonzero element is a unit (Hungerford, Definition III.1.5).
  nonzero⇒unit : ∀ a → a ≢ 0# → ∃[ b ] (b * a ≡ 1# × a * b ≡ 1#)
  nonzero⇒unit a a≢0 = a ⁻¹ , ⁻¹-inverseˡ a a≢0 , ⁻¹-inverseʳ a a≢0
```

#### The multiplicative group

The nonzero elements, compared by their values, form a group under
multiplication: the product of two is nonzero, 1 is nonzero, and so is
an inverse.  They are the decidable subset of `Fin q` that is the
complement of {0}, so `Counting`'s enumeration of a subset makes them a
finite group, of order q − 1.

```agda
  -- The nonzero elements ...
  Unit : Type
  Unit = Σ (Fin q) (λ a → a ≢ 0#)

  -- ... compared by their values.
  unitSetoid : Setoid 0ℓ 0ℓ
  unitSetoid = On.setoid (≡-setoid (Fin q)) (λ (u : Unit) → proj₁ u)

  -- The subset {0} of Fin q ...
  zeroᵈ : DecSubset (≡-setoid (Fin q)) 0ℓ
  zeroᵈ = record  { set = _≡ 0# ; respects = λ { refl e → e }
                  ; decide = _≟ 0# }

  -- ... and its complement, the nonzero elements.
  nonzeroᵈ : DecSubset (≡-setoid (Fin q)) 0ℓ
  nonzeroᵈ = ∁ zeroᵈ

  private
    -- The product, the identity and the inverse of F^×.
    _∙_ : Unit → Unit → Unit
    (a , a≢0) ∙ (b , b≢0) = a * b , *-≢0 a b a≢0 b≢0

    ε : Unit
    ε = 1# , 1≢0

    inv : Unit → Unit
    inv (a , a≢0) = a ⁻¹ , ⁻¹-≢0 a a≢0

  -- The multiplicative group F^× of the nonzero elements ...
  unitGroup : Group 0ℓ 0ℓ
  unitGroup = setoidEqsToGroup unitSetoid _∙_ ε inv
    (cong₂ _*_) (cong _⁻¹)
    (λ (a , _) (b , _) (c , _) → *-assoc a b c)
    (λ (a , _) → *-identityˡ a) (λ (a , _) → *-identityʳ a)
    (λ (a , a≢0) → ⁻¹-inverseˡ a a≢0) (λ (a , a≢0) → ⁻¹-inverseʳ a a≢0)

  -- ... as a finite group, enumerated by the nonzero elements of Fin q.
  units : FiniteGroup 0ℓ 0ℓ
  units = record
    { group = unitGroup
    ; irredundant = toIrredundant (Counting.finite (Finᶠ q) nonzeroᵈ) }

  -- It has q − 1 elements.
  ∣units∣ : FiniteGroup.order units ≡ q ∸ 1
  ∣units∣ = begin
    ∣ nonzeroᵈ ∣  ≡⟨ ∣∁P∣≡n∸∣P∣ zeroᵈ ⟩
    q ∸ ∣ zeroᵈ ∣  ≡⟨ cong (q ∸_) one ⟩
    q ∸ 1          ∎
    where
    open Counting (Finᶠ q) using ( ∣_∣ ; ∣∁P∣≡n∸∣P∣ )

    one : ∣ zeroᵈ ∣ ≡ 1
    one = trans  (∣P∣≡∑ (Finᶠ q) zeroᵈ)
                 (∑-unique (Finᶠ q) 0# (λ i → i ≟ 0#))
```
