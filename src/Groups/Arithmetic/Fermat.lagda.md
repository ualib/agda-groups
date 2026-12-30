---
layout: default
file: "src/Groups/Arithmetic/Fermat.lagda.md"
title: "Groups.Arithmetic.Fermat module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Fermat's little theorem

This is the `Groups.Arithmetic.Fermat` module of the agda-groups library.

**Fermat's little theorem** (Rotman 2.14) says that `aᵖ ≡ a (mod p)` for a prime
`p` and every `a`.  Rotman proves it in the group of units `U(ℤ/p)`, of order
`p − 1`: if `p` does not divide `a`, the class `[a]` lies in `U(ℤ/p)`, so
`[a]ᵖ⁻¹ = 1` by Rotman 2.12, the corollary of Lagrange's theorem that the order
of an element divides the order of the group, and that says that
`aᵖ⁻¹ ≡ 1 (mod p)`; and if `p` divides `a`, both sides are 0 modulo `p`.  The
module follows that proof, with `Groups.Tables.Units`' `U(ℤ/p)` and
`Groups.Subgroups.Cyclic`'s `^∣G∣≈ε`, `g^|G| = 1`.  It states each congruence as
a divisibility: `aᵖ ≡ a (mod p)` is `p ∣ aᵖ − a`, which is a product, where
agda-stdlib's `_≡%[_]_` compares remainders.

Three consequences for the order of `a` modulo `p` (`Groups.Arithmetic.Basic`)
follow: `a` has an order modulo `p` when `p` does not divide `a`, since `p`
divides `aᵖ⁻¹ − 1`; that order divides `p − 1`, since it divides every `j` with
`p ∣ aʲ − 1`; and it is the order of `[a]` in `U(ℤ/p)`,
`Groups.Subgroups.Cyclic`'s `ord`, since `p` divides `aᵏ − 1` exactly when
`[a]ᵏ = 1`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Arithmetic.Fermat where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Nat.Base               using  ( zero ; suc ; _+_ ; _*_
                                               ; _∸_ ; _^_ ; _%_ ; _/_ ; _<_
                                               ; pred ; z<s ; s<s ; NonZero
                                               ; >-nonZero ; nonTrivial⇒n>1 )
open import Data.Nat.Divisibility       using  ( _∣_ ; _∤_ ; divides ; _∣?_
                                               ; _∣0 ; 1∣_ ; ∣1⇒≡1 ; ∣m⇒∣m*n
                                               ; ∣n⇒∣m*n ; ∣m+n∣m⇒∣n )
open import Data.Nat.DivMod             using  ( m≡m%n+[m/n]*n ; [m+kn]%n≡m%n
                                               ; m<n⇒m%n≡m )
open import Data.Nat.Primality          using  ( Prime ; ¬prime[1]
                                               ; prime⇒nonZero
                                               ; prime⇒nonTrivial )
open import Data.Nat.Properties         using  ( suc-pred ; m<n⇒0<n∸m
                                               ; *-distribˡ-∸ ; *-identityʳ
                                               ; m^n>0 ; m∸n+n≡m ; +-comm
                                               ; <⇒≱ )
open import Data.Product.Base           using  ( ∃-syntax )
open import Function.Bundles            using  ( Equivalence )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; sym ; trans ; cong
                                               ; subst ; module ≡-Reasoning )
open import Relation.Nullary.Decidable  using  ( yes ; no )
open import Relation.Nullary.Negation   using  ( contradiction )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Arithmetic.Basic   using  ( OrderModulo ; order-∣⇔
                                             ; ∣⇒∃order )
open import Groups.Subgroups.Cyclic   using  ( module Cyclic )
open import Groups.Subgroups.Notions  using  ( module Notions )
open import Groups.Tables.Units       using  ( module Units )

open Equivalence using ( to )
open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; _∎ )
```
-->

#### The theorem

If `p` does not divide `a`, the class `g = [a]` lies in `U(ℤ/p)`, of order
`p − 1`, so `gᵖ⁻¹ = 1` (`^∣G∣≈ε`); the residue of `gᵖ⁻¹` is `aᵖ⁻¹ % p` and that
of 1 is 1, so `aᵖ⁻¹` leaves the remainder 1, and `p` divides `aᵖ⁻¹ − 1`.

<!--
```agda
private
  -- A number x that leaves the remainder 1 on division by p satisfies
  -- p ∣ x − 1.
  %≡1⇒∣∸1 : ∀ {x p} .{{_ : NonZero p}} → x % p ≡ 1 → p ∣ x ∸ 1
  %≡1⇒∣∸1 {x} {p} eq =
    divides (x / p) (cong (_∸ 1) (trans  (m≡m%n+[m/n]*n x p)
                                         (cong (_+ x / p * p) eq)))

  -- Conversely, for p > 1, a number x ≥ 1 with p ∣ x − 1 leaves the
  -- remainder 1.
  ∣∸1⇒%≡1 : ∀ {x p} .{{_ : NonZero p}} → 1 < p → 0 < x → p ∣ x ∸ 1
    → x % p ≡ 1
  ∣∸1⇒%≡1 {x} {p} 1<p 0<x (divides q eq) = begin
    x % p            ≡⟨ cong (_% p) x≡ ⟩
    (1 + q * p) % p  ≡⟨ [m+kn]%n≡m%n 1 q p ⟩
    1 % p            ≡⟨ m<n⇒m%n≡m 1<p ⟩
    1                ∎
    where
    x≡ : x ≡ 1 + q * p
    x≡ = trans  (sym (m∸n+n≡m 0<x))
                (trans (+-comm (x ∸ 1) 1) (cong (1 +_) eq))
```
-->

```agda
-- Its form for p ∤ a, which the proof gives: aᵖ⁻¹ ≡ 1 (mod p).
fermat-∤ : ∀ {p a} → Prime p → p ∤ a → p ∣ a ^ (p ∸ 1) ∸ 1
fermat-∤ {p} {a} pr p∤a = %≡1⇒∣∸1 a^[p-1]%p≡1
  where
  instance
    _ : NonZero p
    _ = prime⇒nonZero pr

  open Units pr  using  ( U ; [_]ᵤ ; residue ; residue-1ᵤ ; residue-^ⁿ )
  open Cyclic U  using  ( ^∣G∣≈ε )

  a^[p-1]%p≡1 : a ^ (p ∸ 1) % p ≡ 1
  a^[p-1]%p≡1 =
    trans  (sym (residue-^ⁿ a p∤a (p ∸ 1)))
           (trans (cong residue (^∣G∣≈ε ([ a ]ᵤ p∤a))) residue-1ᵤ)
```

For every `a`, `aᵖ − a = a (aᵖ⁻¹ − 1)`, and `p` divides the second factor when
it does not divide the first.

```agda
-- Fermat's little theorem (Rotman 2.14): aᵖ ≡ a (mod p) for a prime p.
fermat : ∀ {p} a → Prime p → p ∣ a ^ p ∸ a
fermat {p} a pr = subst (p ∣_) a[a^[p-1]-1]≡a^p-a p∣a[a^[p-1]-1]
  where
  instance
    _ : NonZero p
    _ = prime⇒nonZero pr

  a[a^[p-1]-1]≡a^p-a : a * (a ^ pred p ∸ 1) ≡ a ^ p ∸ a
  a[a^[p-1]-1]≡a^p-a = begin
    a * (a ^ pred p ∸ 1)      ≡⟨ *-distribˡ-∸ a (a ^ pred p) 1 ⟩
    a * a ^ pred p ∸ a * 1    ≡⟨ cong (a * a ^ pred p ∸_) (*-identityʳ a) ⟩
    a ^ suc (pred p) ∸ a      ≡⟨ cong (λ q → a ^ q ∸ a) (suc-pred p) ⟩
    a ^ p ∸ a                 ∎

  p∣a[a^[p-1]-1] : p ∣ a * (a ^ pred p ∸ 1)
  p∣a[a^[p-1]-1] with p ∣? a
  ... | yes p∣a  = ∣m⇒∣m*n (a ^ pred p ∸ 1) p∣a
  ... | no p∤a   = ∣n⇒∣m*n a (fermat-∤ pr p∤a)
```

#### The order of a modulo p

```agda
-- If p ∤ a, then a has an order modulo p ...
∃order : ∀ {p a} → Prime p → p ∤ a → ∃[ n ] OrderModulo a n p
∃order {p} pr p∤a =
  ∣⇒∃order (m<n⇒0<n∸m (nonTrivial⇒n>1 p ⦃ prime⇒nonTrivial pr ⦄))
           (fermat-∤ pr p∤a)
```

If `a` has order `n` modulo `p`, then `p` does not divide `a` unless `a = 0`,
when `n = 1`: `p` divides `0ⁱ − 1 = 0` for every `i`, so no `i` with `1 ≤ i < n`
exists.  Otherwise `p` divides `aᵖ⁻¹ − 1`, and `n` divides `p − 1`.

<!--
```agda
private
  -- A prime p that divides aⁿ − 1, n ≥ 1, does not divide a ≥ 1.
  ∣^∸1⇒∤ : ∀ {p a n} → Prime p → .{{_ : NonZero a}} → 0 < n
    → p ∣ a ^ n ∸ 1 → p ∤ a
  ∣^∸1⇒∤ {n = zero}        pr ()  _   _
  ∣^∸1⇒∤ {p} {a} {suc n}  pr _   p∣  p∣a =
    ¬prime[1] (subst Prime (∣1⇒≡1 p∣1) pr)
    where
    -- p divides (aⁿ − 1) + 1 = aⁿ and aⁿ − 1, so it divides 1.
    p∣1 : p ∣ 1
    p∣1 = ∣m+n∣m⇒∣n  (subst (p ∣_) (sym (m∸n+n≡m (m^n>0 a (suc n))))
                            (∣m⇒∣m*n (a ^ n) p∣a))
                     p∣
```
-->

```agda
-- ... and the order of a modulo a prime p divides p − 1.
order∣p∸1 : ∀ {p a n} → Prime p → OrderModulo a n p → n ∣ p ∸ 1
order∣p∸1 {p} {zero}     {zero}         pr o =
  contradiction (OrderModulo.positive o) (λ ())
order∣p∸1 {p} {zero}     {suc zero}     pr o = 1∣ (p ∸ 1)
order∣p∸1 {p} {zero}     {suc (suc n)}  pr o =
  contradiction (p ∣0) (OrderModulo.least o z<s (s<s z<s))
order∣p∸1 {p} {a@(suc _)} {n}           pr o =
  (order-∣⇔ o (p ∸ 1)) .to
    (fermat-∤ pr (∣^∸1⇒∤ pr (OrderModulo.positive o) (OrderModulo.divisor o)))
```

#### The order of a modulo p and the order of [a] in U(ℤ/p)

For a prime `p` that does not divide `a`, the class `g = [a]` lies in `U(ℤ/p)`,
and the residue of `gᵏ` is `aᵏ % p` (`residue-^ⁿ`).  Since `a ≥ 1`, `aᵏ ≥ 1`, so
`p` divides `aᵏ − 1` exactly when `aᵏ` leaves the remainder 1, that is, when the
residue of `gᵏ` is that of 1, which, residues being injective, is when `gᵏ = 1`.
So the three clauses of the order of `a` modulo `p` are those of the order of
`g`, `Groups.Subgroups.Cyclic`'s `ord g`: it is positive, `gᵒʳᵈ ᵍ = 1`, and no
smaller positive power of `g` is 1.  With `order-unique`, every order of `a`
modulo `p` is then `ord g`.

<!--
```agda
private
  -- A number that p does not divide is positive.
  ∤⇒0< : ∀ {p a} → p ∤ a → 0 < a
  ∤⇒0< {a = zero}   p∤0  = contradiction (_ ∣0) p∤0
  ∤⇒0< {a = suc _}  _    = z<s

module _ {p} (pr : Prime p) where
  open Units pr     using  ( U ; [_]ᵤ ; residue ; residue-injective
                           ; 1ᵤ ; residue-1ᵤ ; residue-^ⁿ )
  open Cyclic U     using  ( ord ; 0<ord ; ^ord≈ε ; ord-least )
  open Notions U    using  ( _^ⁿ_ )

  private
    instance
      -- p is not 0.
      p≢0 : NonZero p
      p≢0 = prime⇒nonZero pr
```
-->

```agda
  -- For p ∤ a, the order of [a] in U(ℤ/p) is the order of a modulo p.
  orderModulo-ord : ∀ {a} (p∤a : p ∤ a) → OrderModulo a (ord ([ a ]ᵤ p∤a)) p
  orderModulo-ord {a} p∤a = record
    { positive  = 0<ord g
    ; divisor   = %≡1⇒∣∸1 (trans  (sym (residue-^ⁿ a p∤a (ord g)))
                                  (trans  (cong residue (^ord≈ε g))
                                          residue-1ᵤ))
    ; least     = λ {i} 0<i i<n p∣ → <⇒≱ i<n (ord-least g 0<i (gⁱ≡1 {i} p∣))
    }
    where
    g = [ a ]ᵤ p∤a

    -- If p divides aⁱ − 1, then gⁱ = 1.
    gⁱ≡1 : ∀ {i} → p ∣ a ^ i ∸ 1 → g ^ⁿ i ≡ 1ᵤ
    gⁱ≡1 {i} p∣ =
      residue-injective
        (trans  (residue-^ⁿ a p∤a i)
                (trans  (∣∸1⇒%≡1  (nonTrivial⇒n>1 p ⦃ prime⇒nonTrivial pr ⦄)
                                  (m^n>0 a ⦃ >-nonZero (∤⇒0< p∤a) ⦄ i) p∣)
                        (sym residue-1ᵤ)))
```
