---
layout: default
file: "src/Groups/Tables/Units.lagda.md"
title: "Groups.Tables.Units module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### The group of units modulo a prime

This is the `Groups.Tables.Units` module of the agda-groups library.

For a prime p, the nonzero residues 1, 2, ..., p − 1 modulo p form a
group under multiplication modulo p, the **group of units** U(ℤ/p), of
order p − 1 (Rotman, the proof of 2.14, which writes U(ℤ_p)).  The module
builds it as a group on `Fin (p − 1)` (`Groups.Tables.Basic`), whose
element i stands for the residue i + 1, as follows:

+  **The product** of two residues x and y is the remainder of x y on
   division by p, which is not 0: p divides neither x nor y, so it does
   not divide x y, by Euclid's lemma (agda-stdlib's `euclidsLemma`).
+  **The inverse** of a residue x comes from Bézout's identity: p does
   not divide x, so x is prime to p (`Groups.Sylow.PrimePowers`'
   `∤⇒coprime`), and agda-stdlib's `coprime-Bézout` gives numbers u and
   v with 1 + v p = u x, so that u is an inverse of x, or with
   1 + u x = v p, so that (p − 1) u is one, since
   (p − 1) u x + v p = 1 + u x p.
+  **The group laws** are proved by comparing residues, which determine
   the elements, as `Groups.Tables.Cyclic` proves those of ℤ/n.

The class [a] of a number a that p does not divide is the element whose
residue is the remainder of a, and the residue of its power [a]ᵏ is the
remainder of aᵏ.  So the theorem g^|G| = 1 for the element [a] of U(ℤ/p)
says that aᵖ⁻¹ leaves the remainder 1, which is Fermat's little theorem
(`Groups.Arithmetic.Fermat`).

The field ℤ/p of `Fields.PrimeField` has U(ℤ/p) as its multiplicative
group too, `FinField.units (primeField p pr)`, on the nonzero elements of
`Fin p`, which the general linear groups use.  This one, on `Fin (p −
1)`, is the one the arithmetic of `Groups.Arithmetic` uses.  The two are
not yet related: issue 65 shares the product modulo p between the two
modules and proves the groups isomorphic.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Tables.Units where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base               using  ( Fin ; toℕ ; fromℕ< )
open import Data.Fin.Properties         using  ( toℕ<n ; toℕ-fromℕ<
                                               ; toℕ-injective )
open import Data.Nat.Base               using  ( ℕ ; zero ; suc ; _+_ ; _*_
                                               ; _∸_ ; _^_ ; _%_ ; _<_ ; pred
                                               ; z<s ; s<s ; s<s⁻¹ ; NonZero
                                               ; nonTrivial⇒n>1 )
open import Data.Nat.Coprimality        using  ( coprime-Bézout )
open import Data.Nat.Divisibility       using  ( _∤_ ; ∣⇒≤
                                               ; m%n≡0⇒n∣m ; ∣m⇒∣m*n
                                               ; n∣m⇒m%n≡0 )
open import Data.Nat.DivMod             using  ( m%n<n ; %-distribˡ-*
                                               ; m%n%n≡m%n ; [m+kn]%n≡m%n
                                               ; m<n⇒m%n≡m )
open import Data.Nat.GCD                using  ( module Bézout )
open import Data.Nat.Primality          using  ( Prime ; euclidsLemma
                                               ; prime⇒nonZero
                                               ; prime⇒nonTrivial )
open import Data.Nat.Properties         using  ( suc-pred ; suc-injective ; <⇒≱
                                               ; +-comm ; +-suc ; *-comm
                                               ; *-assoc ; *-suc
                                               ; *-identityˡ )
open import Data.Product.Base           using  ( _,_ ; proj₁ ; proj₂
                                               ; ∃-syntax )
open import Data.Sum.Base               using  ( inj₁ ; inj₂ )
open import Function.Base               using  ( _∘_ )
open import Level                       using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; refl ; sym ; trans ; cong
                                               ; cong₂ ; subst
                                               ; module ≡-Reasoning )
open import Relation.Nullary.Negation   using  ( contradiction )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group       using  ( FiniteGroup )
open import Groups.Subgroups.Notions  using  ( module Notions )
open import Groups.Sylow.PrimePowers  using  ( ∤⇒coprime )
open import Groups.Tables.Basic       using  ( FinGroup ; fromEqs )

open Bézout.Identity using ( +- ; -+ )
open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; step-≡-⟨ ; _∎ )
```
-->

Everything below is about one prime p, the parameter of the module
`Units`.

```agda
module Units {p : ℕ} (pr : Prime p) where
```

<!--
```agda
  private
    instance
      -- p is not 0.
      p≢0 : NonZero p
      p≢0 = prime⇒nonZero pr

    -- p > 1.
    1<p : 1 < p
    1<p = nonTrivial⇒n>1 p ⦃ prime⇒nonTrivial pr ⦄

    -- 1 % p is 1.
    1%p : 1 % p ≡ 1
    1%p = m<n⇒m%n≡m 1<p
```
-->

#### Residues

The element i of `Fin (p − 1)` is the residue i + 1, which lies between
1 and p − 1, so p does not divide it; and a number x with 0 < x < p is
the residue of one element.

```agda
  -- The residue of an element: i in Fin (p − 1) is the residue i + 1.
  residue : Fin (p ∸ 1) → ℕ
  residue i = suc (toℕ i)

  -- A residue is less than p ...
  residue<p : ∀ i → residue i < p
  residue<p i = subst (residue i <_) (suc-pred p) (s<s (toℕ<n i))

  -- ... so p does not divide it ...
  p∤residue : ∀ i → p ∤ residue i
  p∤residue i p∣ = <⇒≱ (residue<p i) (∣⇒≤ p∣)

  -- ... and an element is determined by its residue.
  residue-injective : ∀ {i j} → residue i ≡ residue j → i ≡ j
  residue-injective = toℕ-injective ∘ suc-injective

  -- The element whose residue is x, for 0 < x < p.
  fromResidue : (x : ℕ) → 0 < x → x < p → Fin (p ∸ 1)
  fromResidue zero    ()  _
  fromResidue (suc y) _   y<p =
    fromℕ< (s<s⁻¹ (subst (suc y <_) (sym (suc-pred p)) y<p))

  -- Its residue is x.
  residue-fromResidue : ∀ x (0<x : 0 < x) (x<p : x < p)
    → residue (fromResidue x 0<x x<p) ≡ x
  residue-fromResidue zero     ()  _
  residue-fromResidue (suc y)  _   y<p = cong suc (toℕ-fromℕ< _)
```

The class [a] of a number a that p does not divide is the element whose
residue is the remainder of a, which is not 0.

<!--
```agda
  private
    -- The remainder of a number p does not divide is positive.
    0<% : ∀ {a} → p ∤ a → 0 < a % p
    0<% {a} p∤a with a % p in eq
    ... | zero   = contradiction (m%n≡0⇒n∣m a p eq) p∤a
    ... | suc _  = z<s
```
-->

```agda
  -- The class of a number a that p does not divide.
  [_]ᵤ : (a : ℕ) → p ∤ a → Fin (p ∸ 1)
  [ a ]ᵤ p∤a = fromResidue (a % p) (0<% p∤a) (m%n<n a p)

  -- The residue of the class of a is a % p.
  residue-[]ᵤ : (a : ℕ) (p∤a : p ∤ a) → residue ([ a ]ᵤ p∤a) ≡ a % p
  residue-[]ᵤ a p∤a = residue-fromResidue (a % p) (0<% p∤a) (m%n<n a p)
```

#### The operations

The product of two elements is the class of the product of their
residues, which p does not divide, by Euclid's lemma.

<!--
```agda
  private
    -- p divides no product of two numbers it does not divide.
    ∤* : ∀ {x y} → p ∤ x → p ∤ y → p ∤ x * y
    ∤* {x} {y} p∤x p∤y p∣xy with euclidsLemma x y pr p∣xy
    ... | inj₁ p∣x  = p∤x p∣x
    ... | inj₂ p∣y  = p∤y p∣y

    -- A remainder may be taken inside a product, on the left ...
    %-*ˡ : ∀ x y → ((x % p) * y) % p ≡ (x * y) % p
    %-*ˡ x y =
      trans  (%-distribˡ-* (x % p) y p)
             (trans  (cong (λ z → (z * (y % p)) % p) (m%n%n≡m%n x p))
                     (sym (%-distribˡ-* x y p)))

    -- ... and on the right.
    %-*ʳ : ∀ x y → (x * (y % p)) % p ≡ (x * y) % p
    %-*ʳ x y =
      trans  (%-distribˡ-* x (y % p) p)
             (trans  (cong (λ z → ((x % p) * z) % p) (m%n%n≡m%n y p))
                     (sym (%-distribˡ-* x y p)))
```
-->

```agda
  infixl 7 _·ᵤ_

  -- Multiplication modulo p.
  _·ᵤ_ : Fin (p ∸ 1) → Fin (p ∸ 1) → Fin (p ∸ 1)
  x ·ᵤ y = [ residue x * residue y ]ᵤ (∤* (p∤residue x) (p∤residue y))

  -- The residue of a product is the remainder of the product of residues.
  residue-·ᵤ : ∀ x y → residue (x ·ᵤ y) ≡ (residue x * residue y) % p
  residue-·ᵤ x y = residue-[]ᵤ _ _

  -- The residue 1.
  1ᵤ : Fin (p ∸ 1)
  1ᵤ = fromResidue 1 z<s 1<p

  -- Its residue is 1.
  residue-1ᵤ : residue 1ᵤ ≡ 1
  residue-1ᵤ = residue-fromResidue 1 z<s 1<p
```

A number m that p does not divide has an inverse u modulo p, with u m
leaving the remainder 1, by Bézout's identity, in either of its two
forms.

<!--
```agda
  private
    -- q w + v (q + 1) = 1 + w (q + 1) when v (q + 1) = 1 + w.
    bézout-step : ∀ q w v → v * suc q ≡ suc w
      → q * w + v * suc q ≡ suc (w * suc q)
    bézout-step q w v eq = begin
      q * w + v * suc q    ≡⟨ cong (q * w +_) eq ⟩
      q * w + suc w        ≡⟨ +-suc (q * w) w ⟩
      suc (q * w + w)      ≡⟨ cong suc (+-comm (q * w) w) ⟩
      suc (w + q * w)      ≡⟨ cong (λ z → suc (w + z)) (*-comm q w) ⟩
      suc (w + w * q)      ≡⟨ cong suc (*-suc w q) ⟨
      suc (w * suc q)      ∎
```
-->

```agda
  -- A number m that p does not divide has an inverse modulo p.
  ∃inverse : ∀ m → p ∤ m → ∃[ u ] (u * m) % p ≡ 1
  ∃inverse m p∤m with coprime-Bézout (∤⇒coprime pr p∤m)
  ... | +- u v eq = u , (begin
    (u * m) % p          ≡⟨ cong (_% p) eq ⟨
    (1 + v * p) % p      ≡⟨ [m+kn]%n≡m%n 1 v p ⟩
    1 % p                ≡⟨ 1%p ⟩
    1                    ∎)
  ... | -+ u v eq = pred p * u , (begin
    (pred p * u * m) % p              ≡⟨ cong (_% p) (*-assoc (pred p) u m) ⟩
    (pred p * w) % p                  ≡⟨ [m+kn]%n≡m%n (pred p * w) v p ⟨
    (pred p * w + v * p) % p          ≡⟨ cong (_% p) step ⟩
    (1 + w * p) % p                   ≡⟨ [m+kn]%n≡m%n 1 w p ⟩
    1 % p                             ≡⟨ 1%p ⟩
    1                                 ∎)
    where
    w : ℕ
    w = u * m

    step : pred p * w + v * p ≡ 1 + w * p
    step =
      subst  (λ q → pred p * w + v * q ≡ 1 + w * q)
             (suc-pred p)
             (bézout-step (pred p) w v
               (trans (cong (v *_) (suc-pred p)) (sym eq)))
```

The inverse of an element is the class of the inverse of its residue,
which p does not divide, since their product leaves the remainder 1.

<!--
```agda
  private
    -- p does not divide an inverse.
    p∤inverse : ∀ {u m} → (u * m) % p ≡ 1 → p ∤ u
    p∤inverse {u} {m} eq p∣u =
      contradiction (trans (sym (n∣m⇒m%n≡0 (u * m) p (∣m⇒∣m*n m p∣u))) eq)
                    (λ ())
```
-->

```agda
  -- The inverse modulo p.
  _⁻¹ᵤ : Fin (p ∸ 1) → Fin (p ∸ 1)
  x ⁻¹ᵤ = [ u ]ᵤ (p∤inverse eq)
    where
    u = ∃inverse (residue x) (p∤residue x) .proj₁
    eq = ∃inverse (residue x) (p∤residue x) .proj₂
```

#### The group U(ℤ/p)

Each law holds of the residues of its two sides, by the rules for
remainders of products.

```agda
  -- Multiplication is associative ...
  ·ᵤ-assoc : ∀ x y z → (x ·ᵤ y) ·ᵤ z ≡ x ·ᵤ (y ·ᵤ z)
  ·ᵤ-assoc x y z = residue-injective (begin
    residue ((x ·ᵤ y) ·ᵤ z)          ≡⟨ residue-·ᵤ (x ·ᵤ y) z ⟩
    (residue (x ·ᵤ y) * z′) % p      ≡⟨ cong (λ w → (w * z′) % p)
                                          (residue-·ᵤ x y) ⟩
    (((x′ * y′) % p) * z′) % p       ≡⟨ %-*ˡ (x′ * y′) z′ ⟩
    (x′ * y′ * z′) % p               ≡⟨ cong (_% p) (*-assoc x′ y′ z′) ⟩
    (x′ * (y′ * z′)) % p             ≡⟨ %-*ʳ x′ (y′ * z′) ⟨
    (x′ * ((y′ * z′) % p)) % p       ≡⟨ cong (λ w → (x′ * w) % p)
                                          (residue-·ᵤ y z) ⟨
    (x′ * residue (y ·ᵤ z)) % p      ≡⟨ residue-·ᵤ x (y ·ᵤ z) ⟨
    residue (x ·ᵤ (y ·ᵤ z))          ∎)
    where
    x′ = residue x
    y′ = residue y
    z′ = residue z

  -- ... and commutative.
  ·ᵤ-comm : ∀ x y → x ·ᵤ y ≡ y ·ᵤ x
  ·ᵤ-comm x y = residue-injective (begin
    residue (x ·ᵤ y)                 ≡⟨ residue-·ᵤ x y ⟩
    (residue x * residue y) % p      ≡⟨ cong (_% p) (*-comm (residue x) _) ⟩
    (residue y * residue x) % p      ≡⟨ residue-·ᵤ y x ⟨
    residue (y ·ᵤ x)                 ∎)

  -- 1 is an identity on the left ...
  ·ᵤ-identityˡ : ∀ x → 1ᵤ ·ᵤ x ≡ x
  ·ᵤ-identityˡ x = residue-injective (begin
    residue (1ᵤ ·ᵤ x)                ≡⟨ residue-·ᵤ 1ᵤ x ⟩
    (residue 1ᵤ * residue x) % p     ≡⟨ cong (λ w → (w * residue x) % p)
                                          residue-1ᵤ ⟩
    (1 * residue x) % p              ≡⟨ cong (_% p) (*-identityˡ (residue x)) ⟩
    residue x % p                    ≡⟨ m<n⇒m%n≡m (residue<p x) ⟩
    residue x                        ∎)

  -- ... and on the right.
  ·ᵤ-identityʳ : ∀ x → x ·ᵤ 1ᵤ ≡ x
  ·ᵤ-identityʳ x = trans (·ᵤ-comm x 1ᵤ) (·ᵤ-identityˡ x)

  -- The inverse is an inverse on the left ...
  ·ᵤ-inverseˡ : ∀ x → x ⁻¹ᵤ ·ᵤ x ≡ 1ᵤ
  ·ᵤ-inverseˡ x = residue-injective (begin
    residue (x ⁻¹ᵤ ·ᵤ x)              ≡⟨ residue-·ᵤ (x ⁻¹ᵤ) x ⟩
    (residue (x ⁻¹ᵤ) * residue x) % p ≡⟨ cong (λ w → (w * residue x) % p)
                                           (residue-[]ᵤ u _) ⟩
    ((u % p) * residue x) % p         ≡⟨ %-*ˡ u (residue x) ⟩
    (u * residue x) % p               ≡⟨ eq ⟩
    1                                 ≡⟨ residue-1ᵤ ⟨
    residue 1ᵤ                        ∎)
    where
    u = ∃inverse (residue x) (p∤residue x) .proj₁
    eq = ∃inverse (residue x) (p∤residue x) .proj₂

  -- ... and on the right.
  ·ᵤ-inverseʳ : ∀ x → x ·ᵤ x ⁻¹ᵤ ≡ 1ᵤ
  ·ᵤ-inverseʳ x = trans (·ᵤ-comm x (x ⁻¹ᵤ)) (·ᵤ-inverseˡ x)

  -- U(ℤ/p), the nonzero residues modulo p under multiplication, as a group
  -- on Fin (p − 1).
  units : FinGroup
  units = fromEqs  (p ∸ 1) _·ᵤ_ 1ᵤ _⁻¹ᵤ
                   ·ᵤ-assoc ·ᵤ-identityˡ ·ᵤ-identityʳ ·ᵤ-inverseˡ ·ᵤ-inverseʳ

  -- U(ℤ/p) as a finite group ...
  U : FiniteGroup 0ℓ 0ℓ
  U = FinGroup.finiteGroup units

  -- ... of order p − 1.
  ∣U∣≡p∸1 : FiniteGroup.order U ≡ p ∸ 1
  ∣U∣≡p∸1 = refl
```

#### Powers

The power [a]ᵏ, the product of k copies of [a] (`Groups.Subgroups.Notions`),
has the residue aᵏ % p, by induction on k.

<!--
```agda
  open Notions U using ( _^ⁿ_ )
```
-->

```agda
  -- The residue of the power [a]ᵏ is aᵏ % p.
  residue-^ⁿ : (a : ℕ) (p∤a : p ∤ a) (k : ℕ)
    → residue ([ a ]ᵤ p∤a ^ⁿ k) ≡ a ^ k % p
  residue-^ⁿ a p∤a zero     = trans residue-1ᵤ (sym 1%p)
  residue-^ⁿ a p∤a (suc k)  = begin
    residue (g ·ᵤ g ^ⁿ k)             ≡⟨ residue-·ᵤ g (g ^ⁿ k) ⟩
    (residue g * residue (g ^ⁿ k)) % p
                                      ≡⟨ cong₂ (λ x y → (x * y) % p)
                                           (residue-[]ᵤ a p∤a)
                                           (residue-^ⁿ a p∤a k) ⟩
    ((a % p) * (a ^ k % p)) % p       ≡⟨ %-distribˡ-* a (a ^ k) p ⟨
    (a * a ^ k) % p                   ∎
    where
    g = [ a ]ᵤ p∤a
```
