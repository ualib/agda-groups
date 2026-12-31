---
layout: default
file: "src/Groups/Tables/Units.lagda.md"
title: "Groups.Tables.Units module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### The group of units modulo a prime

This is the `Groups.Tables.Units` module of the agda-groups library.

For a prime `p`, the nonzero residues `1, 2, ..., p − 1` modulo `p` form a group
under multiplication modulo `p`, the **group of units** `U(ℤ/p)`, of order
`p − 1` (Rotman, the proof of 2.14, which writes `U(ℤ_p)`).  The module builds
it as a group on `Fin (p − 1)` (`Groups.Tables.Basic`), whose element `i` stands
for the residue `i + 1`, as follows:

+  **The product** is multiplication modulo `p` on `Fin p`, `_*ₘ_`
   (`Groups.Tables.Cyclic`), of the two residues `x` and `y`.  It is not
   0: `p` divides neither `x` nor `y`, so it does not divide `x y`, by
   Euclid's lemma (agda-stdlib's `euclidsLemma`).
+  **The inverse** of a residue `x` comes from Bézout's identity: `p` does not
   divide `x`, so `x` is prime to `p` (`Groups.Sylow.PrimePowers`' `∤⇒coprime`),
   and agda-stdlib's `coprime-Bézout` gives numbers `u` and `v` with
   `1 + v p = u x`, so that `u` is an inverse of `x`, or with `1 + u x = v p`,
   so that `(p − 1) u` is one, since `(p − 1) u x + v p = 1 + u x p`.
+  **The group laws** are proved by comparing residues, which determine
   the elements.  Associativity, commutativity and the identity law are
   those of `_*ₘ_`, which `Groups.Tables.Cyclic` proves modulo every
   `n ≥ 1`.

The class `[a]` of a number `a` that `p` does not divide is the element whose
residue is the remainder of `a`, and the residue of its power `[a]ᵏ` is the
remainder of `aᵏ`.  So the theorem `g^|G| = 1` for the element `[a]` of `U(ℤ/p)`
says that `aᵖ⁻¹` leaves the remainder 1, which is Fermat's little theorem
(`Groups.Arithmetic.Fermat`).

The field `ℤ/p` of `Fields.PrimeField` has `U(ℤ/p)` as its multiplicative
group too, `FinField.units (primeField p pr)`, on the nonzero elements of
`Fin p`, which the general linear groups use.  This one, on `Fin (p − 1)`,
is the one the arithmetic of `Groups.Arithmetic` uses.  Its product is the
field's, read through `i ↦ i + 1`, and that map is an isomorphism of the
two groups (`Groups.Tables.PrimeFieldUnits`' `U≅units`).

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
                                               ; [m+kn]%n≡m%n ; m<n⇒m%n≡m )
open import Data.Nat.GCD                using  ( module Bézout )
open import Data.Nat.Primality          using  ( Prime ; euclidsLemma
                                               ; prime⇒nonZero
                                               ; prime⇒nonTrivial )
open import Data.Nat.Properties         using  ( suc-pred ; suc-injective ; <⇒≱
                                               ; +-comm ; +-suc ; *-comm
                                               ; *-assoc ; *-suc )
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
open import Groups.Tables.Cyclic      using  ( _*ₘ_ ; 1ₘ ; toℕ-mod ; %-*ˡ
                                             ; *ₘ-assoc ; *ₘ-comm
                                             ; *ₘ-identityˡ )

open Bézout.Identity using ( +- ; -+ )
open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; step-≡-⟨ ; _∎ )
```
-->

Everything below is about one prime `p`, the parameter of the module `Units`.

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

The element `i` of `Fin (p − 1)` is the residue `i + 1`, which lies between 1
and `p − 1`, so `p` does not divide it; and a number `x` with `0 < x < p` is the
residue of one element.  `fromResidue` gives that element.  The proofs of
`0 < x` and `x < p` are **irrelevant** arguments of it (a dot before the type),
as the proof is that agda-stdlib's `fromℕ<` takes: the element does not depend
on them, so Agda does not compare them when it compares two elements.  An
element that is a product of products would otherwise carry a proof about each,
and comparing two such elements in a subgroup would take seconds (ADR 0003,
§ 2).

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
  fromResidue : (x : ℕ) → .(0 < x) → .(x < p) → Fin (p ∸ 1)
  fromResidue zero    ()  _
  fromResidue (suc y) _   y<p =
    fromℕ< (s<s⁻¹ (subst (suc y <_) (sym (suc-pred p)) y<p))

  -- Its residue is x.
  residue-fromResidue : ∀ x .(0<x : 0 < x) .(x<p : x < p)
    → residue (fromResidue x 0<x x<p) ≡ x
  residue-fromResidue zero     ()  _
  residue-fromResidue (suc y)  _   y<p = cong suc (toℕ-fromℕ< _)
```

The residue is an element of `Fin p` as well, `residueₘ i`, whose value is
`i + 1`: this is the map `i ↦ i + 1` from `U(ℤ/p)` to the field `ℤ/p`.

```agda
  -- The residue of an element, in Fin p.
  residueₘ : Fin (p ∸ 1) → Fin p
  residueₘ i = fromℕ< (residue<p i)

  -- Its value is the residue ...
  toℕ-residueₘ : ∀ i → toℕ (residueₘ i) ≡ residue i
  toℕ-residueₘ i = toℕ-fromℕ< (residue<p i)

  -- ... so it determines the element too.
  residueₘ-injective : ∀ {i j} → residueₘ i ≡ residueₘ j → i ≡ j
  residueₘ-injective {i} {j} e = residue-injective
    (trans (sym (toℕ-residueₘ i)) (trans (cong toℕ e) (toℕ-residueₘ j)))
```

The class `[a]` of a number `a` that `p` does not divide is the element whose
residue is the remainder of `a`, which is not 0.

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

The product of two elements is the element whose residue is the product
modulo `p` of their residues, `_*ₘ_` on `Fin p`.  Its value is the
remainder of the product of the two numbers, which is not 0, since `p` does
not divide that product, by Euclid's lemma.

<!--
```agda
  private
    -- p divides no product of two numbers it does not divide.
    ∤* : ∀ {x y} → p ∤ x → p ∤ y → p ∤ x * y
    ∤* {x} {y} p∤x p∤y p∣xy with euclidsLemma x y pr p∣xy
    ... | inj₁ p∣x  = p∤x p∣x
    ... | inj₂ p∣y  = p∤y p∣y
```
-->

<!--
```agda
  private
    -- The value of the product modulo p of two residues ...
    toℕ-*ₘ : ∀ x y
      → toℕ (residueₘ x *ₘ residueₘ y) ≡ (residue x * residue y) % p
    toℕ-*ₘ x y = trans
      (toℕ-mod (toℕ (residueₘ x) * toℕ (residueₘ y)))
      (cong₂ (λ u v → (u * v) % p) (toℕ-residueₘ x) (toℕ-residueₘ y))

    -- ... is positive.
    0<*ₘ : ∀ x y → 0 < toℕ (residueₘ x *ₘ residueₘ y)
    0<*ₘ x y = subst  (0 <_) (sym (toℕ-*ₘ x y))
                      (0<% (∤* (p∤residue x) (p∤residue y)))
```
-->

```agda
  infixl 7 _·ᵤ_

  -- Multiplication modulo p.
  _·ᵤ_ : Fin (p ∸ 1) → Fin (p ∸ 1) → Fin (p ∸ 1)
  x ·ᵤ y = fromResidue (toℕ z) (0<*ₘ x y) (toℕ<n z)
    where
    z = residueₘ x *ₘ residueₘ y

  -- The residue of a product is the product modulo p of the residues ...
  residueₘ-·ᵤ : ∀ x y → residueₘ (x ·ᵤ y) ≡ residueₘ x *ₘ residueₘ y
  residueₘ-·ᵤ x y = toℕ-injective (trans (toℕ-residueₘ (x ·ᵤ y))
    (residue-fromResidue (toℕ z) (0<*ₘ x y) (toℕ<n z)))
    where
    z = residueₘ x *ₘ residueₘ y

  -- ... the remainder of the product of the two numbers.
  residue-·ᵤ : ∀ x y → residue (x ·ᵤ y) ≡ (residue x * residue y) % p
  residue-·ᵤ x y = trans  (sym (toℕ-residueₘ (x ·ᵤ y)))
                          (trans (cong toℕ (residueₘ-·ᵤ x y)) (toℕ-*ₘ x y))

  -- The residue 1.
  1ᵤ : Fin (p ∸ 1)
  1ᵤ = fromResidue 1 z<s 1<p

  -- Its residue is 1.
  residue-1ᵤ : residue 1ᵤ ≡ 1
  residue-1ᵤ = residue-fromResidue 1 z<s 1<p

  private
    -- In Fin p it is 1.
    residueₘ-1ᵤ : residueₘ 1ᵤ ≡ 1ₘ
    residueₘ-1ᵤ = toℕ-injective
      (trans (toℕ-residueₘ 1ᵤ) (trans residue-1ᵤ (sym (trans (toℕ-mod 1) 1%p))))
```

A number `m` that `p` does not divide has an inverse `u` modulo `p`, with `u m`
leaving the remainder 1, by Bézout's identity, in either of its two forms.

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

The inverse of an element is the class of the inverse of its residue, which `p`
does not divide, since their product leaves the remainder 1.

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

Each law holds of the residues of its two sides, the first three by the
same law of `_*ₘ_`, and the inverse by the choice of `u`.  The proofs are
`opaque`: each is a proof of an equation in `Fin (p − 1)`, so nothing
computes by it, and a `with` over the group, or over a law, would normalize
them.  The product and the inverse still compute; a `with` or a `rewrite`
over a product of several elements normalizes it, which takes seconds or
does not finish (ADR 0003, § 2), where applying a law to it does not.

```agda
  opaque
    -- Multiplication is associative ...
    ·ᵤ-assoc : ∀ x y z → (x ·ᵤ y) ·ᵤ z ≡ x ·ᵤ (y ·ᵤ z)
    ·ᵤ-assoc x y z = residueₘ-injective (begin
      residueₘ ((x ·ᵤ y) ·ᵤ z)     ≡⟨ residueₘ-·ᵤ (x ·ᵤ y) z ⟩
      residueₘ (x ·ᵤ y) *ₘ z′      ≡⟨ cong (_*ₘ z′) (residueₘ-·ᵤ x y) ⟩
      (x′ *ₘ y′) *ₘ z′             ≡⟨ *ₘ-assoc x′ y′ z′ ⟩
      x′ *ₘ (y′ *ₘ z′)             ≡⟨ cong (x′ *ₘ_) (residueₘ-·ᵤ y z) ⟨
      x′ *ₘ residueₘ (y ·ᵤ z)      ≡⟨ residueₘ-·ᵤ x (y ·ᵤ z) ⟨
      residueₘ (x ·ᵤ (y ·ᵤ z))     ∎)
      where
      -- The residues of x, y and z in Fin p.
      x′ y′ z′ : Fin p
      x′ = residueₘ x
      y′ = residueₘ y
      z′ = residueₘ z

    -- ... and commutative.
    ·ᵤ-comm : ∀ x y → x ·ᵤ y ≡ y ·ᵤ x
    ·ᵤ-comm x y = residueₘ-injective
      (trans  (residueₘ-·ᵤ x y)
              (trans  (*ₘ-comm (residueₘ x) (residueₘ y))
                      (sym (residueₘ-·ᵤ y x))))

    -- 1 is an identity on the left ...
    ·ᵤ-identityˡ : ∀ x → 1ᵤ ·ᵤ x ≡ x
    ·ᵤ-identityˡ x = residueₘ-injective
      (trans  (residueₘ-·ᵤ 1ᵤ x)
              (trans  (cong (_*ₘ residueₘ x) residueₘ-1ᵤ)
                      (*ₘ-identityˡ (residueₘ x))))

    -- ... and on the right.
    ·ᵤ-identityʳ : ∀ x → x ·ᵤ 1ᵤ ≡ x
    ·ᵤ-identityʳ x = trans (·ᵤ-comm x 1ᵤ) (·ᵤ-identityˡ x)

    -- The inverse is an inverse on the left ...
    ·ᵤ-inverseˡ : ∀ x → x ⁻¹ᵤ ·ᵤ x ≡ 1ᵤ
    ·ᵤ-inverseˡ x = residue-injective (begin
      residue (x ⁻¹ᵤ ·ᵤ x)              ≡⟨ residue-·ᵤ (x ⁻¹ᵤ) x ⟩
      (residue (x ⁻¹ᵤ) * residue x) % p ≡⟨ cong (λ w → (w * residue x) % p)
                                             (residue-[]ᵤ u (p∤inverse eq)) ⟩
      ((u % p) * residue x) % p         ≡⟨ %-*ˡ u (residue x) ⟩
      (u * residue x) % p               ≡⟨ eq ⟩
      1                                 ≡⟨ residue-1ᵤ ⟨
      residue 1ᵤ                        ∎)
      where
      u : ℕ
      u = ∃inverse (residue x) (p∤residue x) .proj₁

      eq : (u * residue x) % p ≡ 1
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

The power `[a]ᵏ`, the product of `k` copies of `[a]`
(`Groups.Subgroups.Notions`), has the residue `aᵏ % p`, by induction on `k`.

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
