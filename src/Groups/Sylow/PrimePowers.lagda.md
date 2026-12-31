---
layout: default
file: "src/Groups/Sylow/PrimePowers.lagda.md"
title: "Groups.Sylow.PrimePowers module"
date: "2026-12-08"
author: "the agda-groups development team"
---

### Powers of a prime

This is the `Groups.Sylow.PrimePowers` module of the agda-groups library.

It holds the arithmetic that the theory of p-groups needs and agda-stdlib 2.4.1
lacks: for a prime `p`, the divisors of `pᵏ` are the powers `pʲ` with `j ≤ k`,
so a divisor of a power of `p` is a power of `p`, and `p` divides every power of
`p` other than 1.  A p-group is a group whose order is a power of `p`
(Aschbacher, § 1, p. 5), so these give that subgroups and quotients of p-groups
are p-groups, and that an orbit of a p-group has either one point or a multiple
of `p`.

The divisors of `pᵏ` are a consequence of unique factorization, which the books
use without a number; Mathlib states them as `Nat.dvd_prime_pow`.  agda-stdlib
2.4.1 has no such lemma (a search of `Data.Nat` on 2026-12-08 found none), nor
one that a number `p` does not divide is prime to `p` (its `prime⇒coprime` asks
`n < p`), so the module proves both.  The proof is an induction on `k`: if `p`
divides `d`, then `d = d′ p` with `d′` a divisor of `pᵏ⁻¹`, by cancelling `p`
(agda-stdlib's `*-cancelˡ-∣`); if not, `d` is prime to `p` and divides `p pᵏ⁻¹`,
so it divides `pᵏ⁻¹` (`coprime-divisor` of `Data.Nat.Coprimality`).  Which case
holds is decided by `_∣?_`.

Being a power of `p` is decidable: `n` is a power of `p` exactly when `n`
divides `pⁿ`, since `pᵏ = n` gives `k < n`, and a divisor of `pⁿ` is a power of
`p`.  So one test of divisibility decides it, where a search over the exponents
`k ≤ n` would test `n + 1` of them.  And for every `p ≥ 1`, a number `X > p`
that `p²` does not divide is not a power of `p`, which shows a number of unknown
size not to be one.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Sylow.PrimePowers where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Empty                  using  ( ⊥-elim )
open import Data.Nat.Base               using  ( ℕ ; zero ; suc ; _*_ ; _^_
                                               ; _<_ ; _≤_ ; z≤n ; s≤s ; z<s
                                               ; NonZero ; nonTrivial⇒n>1
                                               ; >-nonZero⁻¹ )
open import Data.Nat.Coprimality        using  ( Coprime ; coprime-divisor )
open import Data.Nat.Divisibility       using  ( _∣_ ; _∤_ ; divides ; _∣?_
                                               ; ∣1⇒≡1 ; *-cancelˡ-∣ ; m∣m*n
                                               ; n≤o⇒m^n∣m^o )
open import Data.Nat.Primality          using  ( Prime ; prime⇒irreducible
                                               ; prime⇒nonZero
                                               ; prime⇒nonTrivial )
open import Data.Nat.Properties         using  ( *-comm ; ≤-<-trans ; <⇒≤
                                               ; m≤n⇒m≤1+n ; ^-monoʳ-<
                                               ; n<1+n ; *-assoc ; *-identityʳ
                                               ; <⇒≱ ; <-irrefl )
open import Data.Product.Base           using  ( _,_ ; _×_ ; ∃-syntax ; map
                                               ; map₁ ; map₂ )
open import Data.Sum.Base               using  ( inj₁ ; inj₂ )
open import Function.Bundles            using  ( _⇔_ ; mk⇔ ; Equivalence )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; _≢_ ; trans ; cong
                                               ; subst ; sym )
open import Relation.Nullary.Decidable  using  ( Dec ; yes ; no ; map′ )
open import Relation.Nullary.Negation   using  ( ¬_ )
```
-->

#### Powers of p

`n` is a power of `p` when `n = pᵏ` for some `k`.

```agda
-- n is a power of p: n = pᵏ for some k.
PowerOf : ℕ → ℕ → Type
PowerOf p n = ∃[ k ] n ≡ p ^ k
```

A number `X > p` that `p²` does not divide is not a power of `p`, for every
`p ≥ 1`: `p⁰ = 1` and `p¹ = p` are at most `p`, and `p²` divides every other
power.

```agda
-- A number X > p ≥ 1 that p² does not divide is not a power of p.
¬powerOf : ∀ {p X} .{{_ : NonZero p}} → p < X → p * p ∤ X → ¬ PowerOf p X
¬powerOf {p} p<X _ (zero , X≡1) =
  <⇒≱ (subst (p <_) X≡1 p<X) (>-nonZero⁻¹ p)
¬powerOf {p} p<X _ (suc zero , X≡p) =
  <-irrefl (sym (trans X≡p (*-identityʳ p))) p<X
¬powerOf {p} _ p²∤X (suc (suc k) , X≡) =
  p²∤X (divides (p ^ k) (trans X≡ (trans  (sym (*-assoc p p (p ^ k)))
                                          (*-comm (p * p) (p ^ k)))))
```

Everything below is about one prime `p`, the parameter of the anonymous module
that follows; `p` is not 0, which `_%_`, `_/_` and agda-stdlib's cancellation
ask as an instance, and `p > 1`.

<!--
```agda
module _ {p : ℕ} (pr : Prime p) where
  private
    instance
      -- p is not 0.
      p≢0 : NonZero p
      p≢0 = prime⇒nonZero pr

    -- p > 1.
    1<p : 1 < p
    1<p = nonTrivial⇒n>1 p ⦃ prime⇒nonTrivial pr ⦄

    -- k < pᵏ, by induction on k.
    k<p^k : ∀ k → k < p ^ k
    k<p^k zero     = z<s
    k<p^k (suc k)  = ≤-<-trans (k<p^k k) (^-monoʳ-< p 1<p (n<1+n k))
```
-->

#### The divisors of pᵏ

A number `d` that `p` does not divide is prime to `p`: a common divisor of `d`
and `p` is 1 or `p`, since `p` is irreducible (agda-stdlib's
`prime⇒irreducible`), and it is not `p`, which does not divide `d`.

```agda
  -- A number p does not divide is prime to p.
  ∤⇒coprime : ∀ {d} → p ∤ d → Coprime d p
  ∤⇒coprime p∤d (i∣d , i∣p) with prime⇒irreducible pr i∣p
  ... | inj₁ i≡1  = i≡1
  ... | inj₂ i≡p  = ⊥-elim (p∤d (subst (_∣ _) i≡p i∣d))
```

A divisor `d` of `pᵏ` is `pʲ` for some `j ≤ k`, by induction on `k`.  For
`k = 0`, `d` divides 1, so it is 1.  For `k + 1`, either `p` divides `d`, and
`d = d′ p` with `d′ ∣ pᵏ`, so `d′ = pʲ` and `d = pʲ⁺¹`; or `p` does not, and
`d`, prime to `p`, divides `pᵏ`.

```agda
  -- A divisor of pᵏ is pʲ for some j ≤ k.
  ∣p^k⇒≡p^j : ∀ k {d} → d ∣ p ^ k → ∃[ j ] (j ≤ k × d ≡ p ^ j)
  ∣p^k⇒≡p^j zero     d∣1  = zero , z≤n , ∣1⇒≡1 d∣1
  ∣p^k⇒≡p^j (suc k)  {d} d∣p^k+1 with p ∣? d
  ... | yes (divides q d≡qp) = map suc step (∣p^k⇒≡p^j k q∣p^k)
    where
    q∣p^k : q ∣ p ^ k
    q∣p^k = *-cancelˡ-∣ p
      (subst (_∣ p * p ^ k) (trans d≡qp (*-comm q p)) d∣p^k+1)

    step : ∀ {j} → j ≤ k × q ≡ p ^ j → suc j ≤ suc k × d ≡ p ^ suc j
    step {j} (j≤k , q≡p^j) =
      s≤s j≤k , trans d≡qp (trans (cong (_* p) q≡p^j) (*-comm (p ^ j) p))
  ... | no p∤d =
    map₂  (map₁ m≤n⇒m≤1+n)
          (∣p^k⇒≡p^j k (coprime-divisor (∤⇒coprime p∤d) d∣p^k+1))
```

Conversely `pʲ` divides `pᵏ` when `j ≤ k` (agda-stdlib's `n≤o⇒m^n∣m^o`), so the
divisors of `pᵏ` are exactly the `pʲ` with `j ≤ k`, the form of Mathlib's
`Nat.dvd_prime_pow`.

```agda
  -- The divisors of pᵏ are the pʲ with j ≤ k.
  ∣p^k⇔≡p^j : ∀ k {d} → d ∣ p ^ k ⇔ (∃[ j ] (j ≤ k × d ≡ p ^ j))
  ∣p^k⇔≡p^j k = mk⇔  (∣p^k⇒≡p^j k)
                     (λ (j , j≤k , d≡p^j)
                        → subst (_∣ p ^ k) (sym d≡p^j) (n≤o⇒m^n∣m^o p j≤k))
```

So a divisor of a power of `p` is a power of `p`, and `p` divides every power of
`p` other than `p⁰ = 1`.

```agda
  -- A divisor of a power of p is a power of p.
  ∣-powerOf : ∀ {d n} → PowerOf p n → d ∣ n → PowerOf p d
  ∣-powerOf {d} (k , n≡p^k) d∣n
    with ∣p^k⇒≡p^j k (subst (d ∣_) n≡p^k d∣n)
  ... | j , _ , d≡p^j = j , d≡p^j

  -- p divides every power of p other than 1.
  powerOf∧≢1⇒p∣ : ∀ {n} → PowerOf p n → n ≢ 1 → p ∣ n
  powerOf∧≢1⇒p∣ (zero   , n≡1)     n≢1 = ⊥-elim (n≢1 n≡1)
  powerOf∧≢1⇒p∣ (suc k  , n≡p^k+1) _   =
    subst (p ∣_) (sym n≡p^k+1) (m∣m*n (p ^ k))
```

#### Deciding whether n is a power of p

If `n = pᵏ`, then `k < n`, so `n = pᵏ` divides `pⁿ`; and if `n` divides `pⁿ`,
then `n` is a power of `p`.  So one test of divisibility decides whether `n` is
a power of `p`.

```agda
  -- n is a power of p exactly when n divides pⁿ ...
  powerOf⇔∣p^n : ∀ n → PowerOf p n ⇔ n ∣ p ^ n
  powerOf⇔∣p^n n = mk⇔ to from
    where
    to : PowerOf p n → n ∣ p ^ n
    to (k , n≡p^k) =
      subst (λ m → m ∣ p ^ m) (sym n≡p^k) (n≤o⇒m^n∣m^o p (<⇒≤ (k<p^k k)))

    from : n ∣ p ^ n → PowerOf p n
    from n∣p^n with ∣p^k⇒≡p^j n n∣p^n
    ... | j , _ , n≡p^j = j , n≡p^j

  -- ... so being a power of p is decidable.
  powerOf? : ∀ n → Dec (PowerOf p n)
  powerOf? n = map′  (Equivalence.from (powerOf⇔∣p^n n))
                     (Equivalence.to (powerOf⇔∣p^n n))
                     (n ∣? p ^ n)
```
