---
layout: default
file: "src/Fields/PrimeField.lagda.md"
title: "Fields.PrimeField module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### The prime fields ℤ/p

This is the `Fields.PrimeField` module of the agda-groups library.

For a prime p, the integers modulo p form a field (Rotman, Corollary
VI.6(i): "If p is a prime, then ℤ_p = ℤ/(p) is a field"; Hungerford, p.
116: "If p is prime, then ℤ_p is a field by Exercise I.1.7", whose
Exercise I.1.7 reads "If p is prime, then the nonzero elements of ℤ_p
form a group of order p − 1 under multiplication").  Here the field is
`Fin p` with the operations of `Groups.Tables.Cyclic`: addition, negation
and multiplication modulo p, whose laws, those of a commutative ring, are
proved there modulo every n ≥ 1.  What is left for a prime p is that
0 ≠ 1 and that every nonzero element has an inverse.

The inverse of a is found by a search, the first x with x a = 1, and the
search succeeds when a ≠ 0, which is where p is prime: the map x ↦ x a
of `Fin p` to itself is one to one, since x a = y a gives p ∣ (x − y) a,
and Euclid's lemma (agda-stdlib's `euclidsLemma`) gives p ∣ x − y or p ∣
a, so x = y as both values are below p; and a one-to-one map of `Fin p`
to itself is onto (`Groups.Finite.Setoid`'s `injective⇒onto-Fin`), so some
x has x a = 1.

The field's multiplicative group, `FinField.units (primeField p pr)`, is
the group of units U(ℤ/p), on the nonzero elements of `Fin p`; it is the
one the general linear groups use, as F^× (`Groups.Linear.SL`).
`Groups.Tables.Units` builds U(ℤ/p) too, on `Fin (p − 1)`, with the
inverse from Bézout's identity, for Fermat's little theorem.  The two are
not yet related: issue 65 shares the product modulo n between the two
modules and proves the groups isomorphic.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Fields.PrimeField where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Empty                  using  ( ⊥-elim )
open import Data.Fin.Base               using  ( Fin ; toℕ )
open import Data.Fin.Properties         using  ( toℕ-injective ; toℕ<n ; any? )
                                        renaming ( _≟_ to _≟ᶠ_ )
open import Data.Nat.Base               using  ( ℕ ; zero ; suc ; _*_ ; _%_
                                               ; _<_ ; NonZero
                                               ; nonTrivial⇒n>1 )
open import Data.Nat.Divisibility       using  ( _∣_ ; ∣⇒≤ ; m%n≡0⇒n∣m )
open import Data.Nat.DivMod             using  ( m<n⇒m%n≡m )
open import Data.Nat.Primality          using  ( Prime ; euclidsLemma
                                               ; prime⇒nonZero
                                               ; prime⇒nonTrivial )
open import Data.Nat.Properties         using  ( <⇒≱ )
open import Data.Product.Base           using  ( _,_ ; ∃-syntax )
open import Data.Sum.Base               using  ( inj₁ ; inj₂ )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; _≢_ ; refl ; sym ; trans
                                               ; cong ; module ≡-Reasoning )
open import Relation.Nullary.Decidable  using  ( Dec ; yes ; no )
open import Relation.Nullary.Negation   using  ( contradiction )

-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic          using  ( FinField )
open import Groups.Finite.Setoid  using  ( injective⇒onto-Fin )
open import Groups.Tables.Cyclic  using  ( _+ₘ_ ; -ₘ_ ; 0ₘ ; 1ₘ ; toℕ-mod
                                         ; toℕ-0ₘ ; +ₘ-assoc ; +ₘ-comm
                                         ; +ₘ-identityˡ ; +ₘ-identityʳ
                                         ; +ₘ-inverseˡ ; +ₘ-inverseʳ
                                         ; _*ₘ_ ; *ₘ-assoc ; *ₘ-comm
                                         ; *ₘ-distribˡ ; *ₘ-distribʳ
                                         ; *ₘ-zeroˡ ; *ₘ-identityˡ )

open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; step-≡-⟨ ; _∎ )
```
-->

#### The prime field

For a prime p, 1 has the value 1, since p ≥ 2, so 0 ≠ 1.

```agda
module _ (p : ℕ) (pr : Prime p) where
  private instance
    -- p ≥ 1, as the operations modulo p ask.
    p≢0 : NonZero p
    p≢0 = prime⇒nonZero pr

  private
    -- p ≥ 2.
    1<p : 1 < p
    1<p = nonTrivial⇒n>1 p {{prime⇒nonTrivial pr}}

    -- The value of 1 is 1.
    toℕ-1ₘ : toℕ (1ₘ {p}) ≡ 1
    toℕ-1ₘ = trans (toℕ-mod 1) (m<n⇒m%n≡m 1<p)

  -- 0 ≠ 1 modulo p.
  0≢1ₘ : 0ₘ {p} ≢ 1ₘ
  0≢1ₘ e with trans (sym toℕ-0ₘ) (trans (cong toℕ e) toℕ-1ₘ)
  ... | ()
```

A value below p that p divides is 0, so x ↦ x a is one to one for a ≠ 0,
by Euclid's lemma.

```agda
  private
    -- p divides no positive value below it.
    ∣⇒0 : ∀ {m} → m < p → p ∣ m → m ≡ 0
    ∣⇒0 {zero}   _    _    = refl
    ∣⇒0 {suc m}  m<p  p∣m  = contradiction (∣⇒≤ p∣m) (<⇒≱ m<p)

    -- An element with value 0 is 0.
    toℕ≡0⇒≡0ₘ : (a : Fin p) → toℕ a ≡ 0 → a ≡ 0ₘ
    toℕ≡0⇒≡0ₘ a e = toℕ-injective (trans e (sym toℕ-0ₘ))

    -- If x a = y a, then (x − y) a = 0.
    difference : (a x y : Fin p) → x *ₘ a ≡ y *ₘ a → (x +ₘ -ₘ y) *ₘ a ≡ 0ₘ
    difference a x y e = begin
      (x +ₘ -ₘ y) *ₘ a      ≡⟨ *ₘ-distribʳ a x (-ₘ y) ⟩
      x *ₘ a +ₘ -ₘ y *ₘ a   ≡⟨ cong (_+ₘ (-ₘ y *ₘ a)) e ⟩
      y *ₘ a +ₘ -ₘ y *ₘ a   ≡⟨ *ₘ-distribʳ a y (-ₘ y) ⟨
      (y +ₘ -ₘ y) *ₘ a      ≡⟨ cong (_*ₘ a) (+ₘ-inverseʳ y) ⟩
      0ₘ *ₘ a               ≡⟨ *ₘ-zeroˡ a ⟩
      0ₘ                    ∎

    -- If x − y = 0, then x = y.
    difference≡0 : (x y : Fin p) → x +ₘ -ₘ y ≡ 0ₘ → x ≡ y
    difference≡0 x y e = begin
      x                     ≡⟨ +ₘ-identityʳ x ⟨
      x +ₘ 0ₘ               ≡⟨ cong (x +ₘ_) (+ₘ-inverseˡ y) ⟨
      x +ₘ (-ₘ y +ₘ y)      ≡⟨ +ₘ-assoc x (-ₘ y) y ⟨
      (x +ₘ -ₘ y) +ₘ y      ≡⟨ cong (_+ₘ y) e ⟩
      0ₘ +ₘ y               ≡⟨ +ₘ-identityˡ y ⟩
      y                     ∎

  -- For a ≠ 0, x ↦ x a is one to one.
  *ₘ-injective : (a : Fin p) → a ≢ 0ₘ → ∀ {x y} → x *ₘ a ≡ y *ₘ a → x ≡ y
  *ₘ-injective a a≢0 {x} {y} e
    with euclidsLemma (toℕ d) (toℕ a) pr (m%n≡0⇒n∣m (toℕ d * toℕ a) p d·a)
    where
    d = x +ₘ -ₘ y
    d·a : (toℕ d * toℕ a) % p ≡ 0
    d·a = trans  (sym (toℕ-mod (toℕ d * toℕ a)))
                 (trans (cong toℕ (difference a x y e)) toℕ-0ₘ)
  ... | inj₁ p∣d  = difference≡0 x y (toℕ≡0⇒≡0ₘ _ (∣⇒0 (toℕ<n _) p∣d))
  ... | inj₂ p∣a  = ⊥-elim (a≢0 (toℕ≡0⇒≡0ₘ a (∣⇒0 (toℕ<n a) p∣a)))
```

The inverse is the first x with x a = 1, found by agda-stdlib's `any?`,
and 0 where there is none, which happens only for a = 0.

```agda
  private
    -- The witness of a search, or 0.
    pick : (a : Fin p) → Dec (∃[ x ] x *ₘ a ≡ 1ₘ) → Fin p
    pick a (yes (x , _))  = x
    pick a (no _)         = 0ₘ

    -- When an inverse exists, the search's witness is one.
    pick-spec : (a : Fin p) (d : Dec (∃[ x ] x *ₘ a ≡ 1ₘ))
      → ∃[ x ] x *ₘ a ≡ 1ₘ → pick a d *ₘ a ≡ 1ₘ
    pick-spec a (yes (x , e))  _  = e
    pick-spec a (no none)      ex = ⊥-elim (none ex)

  -- The inverse modulo p, by a search.
  _⁻¹ₘ : Fin p → Fin p
  a ⁻¹ₘ = pick a (any? (λ x → x *ₘ a ≟ᶠ 1ₘ))

  -- It is an inverse of every nonzero element.
  ⁻¹ₘ-inverseˡ : (a : Fin p) → a ≢ 0ₘ → a ⁻¹ₘ *ₘ a ≡ 1ₘ
  ⁻¹ₘ-inverseˡ a a≢0 =
    pick-spec a (any? (λ x → x *ₘ a ≟ᶠ 1ₘ))
                (injective⇒onto-Fin (_*ₘ a) (*ₘ-injective a a≢0) 1ₘ)

  -- ℤ/p is a field (Rotman, Corollary VI.6(i)).
  primeField : FinField
  primeField = record
    { q = p ; _+_ = _+ₘ_ ; _*_ = _*ₘ_ ; -_ = -ₘ_ ; _⁻¹ = _⁻¹ₘ
    ; 0# = 0ₘ ; 1# = 1ₘ
    ; +-assoc = +ₘ-assoc ; +-comm = +ₘ-comm ; +-identityˡ = +ₘ-identityˡ
    ; +-inverseˡ = +ₘ-inverseˡ
    ; *-assoc = *ₘ-assoc ; *-comm = *ₘ-comm ; *-identityˡ = *ₘ-identityˡ
    ; distribˡ = *ₘ-distribˡ
    ; 0≢1 = 0≢1ₘ ; ⁻¹-inverseˡ = ⁻¹ₘ-inverseˡ }

  -- It has p elements, by definition.
  ∣primeField∣ : FinField.q primeField ≡ p
  ∣primeField∣ = refl
```
