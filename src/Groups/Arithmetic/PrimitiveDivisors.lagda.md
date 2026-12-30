---
layout: default
file: "src/Groups/Arithmetic/PrimitiveDivisors.lagda.md"
title: "Groups.Arithmetic.PrimitiveDivisors module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Primitive prime divisors

This is the `Groups.Arithmetic.PrimitiveDivisors` module of the agda-groups
library.

The orders of the finite groups of Lie type are products of a power of `q` and
of factors `qⁱ ± 1`, and many arguments of finite group theory are arguments
about which primes divide such an order.  They run on primitive prime divisors.
For `a ≥ 2` and `n ≥ 1`, a **primitive prime divisor** of `aⁿ − 1` is a prime
`r` that divides `aⁿ − 1` and divides no `aⁱ − 1` with `1 ≤ i < n` (Kleidman and
Liebeck, *The Subgroup Structure of the Finite Classical Groups*, the definition
after 5.2.14; Huppert and Blackburn, *Finite Groups II*, IX.8.3(1) and (2)).
The module gives the definition, for every `a` and `n`, and the following:

+  **Its decisions**: whether `r` is a primitive prime divisor of `aⁿ − 1`, for
   every `a`, `n` and `r`, and, for `a ≥ 2` and `n ≥ 1`, whether `aⁿ − 1` has
   one, by a search of the `r < aⁿ`, since a divisor of `aⁿ − 1 ≥ 1` is at most
   `aⁿ − 1`; and the list of them, the computed form of the definition, with the
   theorem that they agree.
+  **The order of `a` modulo `r`**: a prime `r` is a primitive prime divisor of
   `aⁿ − 1`, `n ≥ 1`, exactly when `a` has order `n` modulo `r` (Huppert and
   Blackburn IX.8.3, "In particular, `n` is the order of `a` modulo `q`"), so
   `Groups.Arithmetic.Basic` and `Groups.Arithmetic.Fermat` give the two
   properties of Kleidman and Liebeck's 5.2.15: `r` divides `aʲ − 1` exactly
   when `n` divides `j` (5.2.15(i), as an equivalence), and `r ≡ 1 (mod n)`
   (5.2.15(ii)), stated as `n ∣ r − 1`; and so `r` does not divide `n` (Huppert
   and Blackburn IX.8.3(3)).  Kleidman and Liebeck assume `q ≥ 2`, `n ≥ 3` and
   `(q, n) ≠ (2, 6)` in 5.2.15, the conditions of 5.2.14 under which a primitive
   prime divisor exists; the properties hold of every primitive prime divisor,
   and the module assumes only `n ≥ 1`.
+  **A test by the divisors of `n`**: a prime that divides `aⁿ − 1` and no
   `aᵈ − 1` for a proper divisor `d` of `n` is primitive, since the order of `a`
   modulo `r` divides `n`.  `Groups.Arithmetic.SmallExponents` applies it.

For natural numbers, `aⁿ − 1` is `a ^ n ∸ 1`, the integer `aⁿ − 1` for `a ≥ 1`.
For `a = 0` or `a = 1` every prime divides `a¹ − 1 = 0`, so the definition makes
every prime a primitive prime divisor of `a¹ − 1`, and none of `aⁿ − 1` for
`n ≥ 2`.  For `n = 0`, `a⁰ − 1 = 0` and no `i` satisfies `1 ≤ i < 0`, so the
definition makes every prime a primitive prime divisor of `a⁰ − 1` for every
`a`, while the list `ppds a 0` is empty.  The books take `a ≥ 2` and `n ≥ 1`,
and so do the search `∃ppd?` and the theorem `∈ppds⇔` on the list; the
properties assume `n ≥ 1`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Arithmetic.PrimitiveDivisors where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.List.Base              using  ( List ; filter ; downFrom
                                               ; reverse )
open import Data.List.Membership.Propositional
                                        using  ( _∈_ )
open import Data.List.Membership.Propositional.Properties
                                        using  ( ∈-filter⁺ ; ∈-filter⁻
                                               ; ∈-downFrom⁺ )
open import Data.List.Relation.Unary.Any.Properties
                                        using  ( reverse⁺ ; reverse⁻ )
open import Data.Nat.Base               using  ( ℕ ; suc ; _∸_ ; _^_ ; _<_
                                               ; pred ; z<s ; NonZero
                                               ; NonTrivial ; >-nonZero
                                               ; nonTrivial⇒n>1
                                               ; nonTrivial⇒nonZero )
open import Data.Nat.Divisibility       using  ( _∣_ ; _∤_ ; _∣?_ ; ∣⇒≤ )
open import Data.Nat.Primality          using  ( Prime ; prime? ; prime⇒nonZero
                                               ; prime⇒nonTrivial )
open import Data.Nat.Properties         using  ( _<?_ ; allUpTo? ; anyUpTo?
                                               ; <-trans ; ≤-<-trans ; <-≤-trans
                                               ; <⇒≱
                                               ; m<n⇒0<n∸m ; suc-pred ; n<1+n
                                               ; m≤m*n ; m^n≢0 )
open import Data.Product.Base           using  ( _,_ ; proj₂ ; _×_
                                               ; ∃-syntax )
open import Function.Bundles            using  ( _⇔_ ; mk⇔ ; Equivalence )
open import Relation.Binary.PropositionalEquality
                                        using  ( subst )
open import Relation.Nullary.Decidable  using  ( Dec ; map′ ; ¬? ; _×?_
                                               ; _→?_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Arithmetic.Basic   using  ( OrderModulo ; order-∣⇔
                                             ; ∣⇒∃order )
open import Groups.Arithmetic.Fermat  using  ( order∣p∸1 )

open Equivalence using ( to )
```
-->

#### The definition, and its decisions

```agda
-- r is a primitive prime divisor of aⁿ − 1: a prime that divides aⁿ − 1
-- and no aⁱ − 1 with 1 ≤ i < n.
PrimitivePrimeDivisor : ℕ → ℕ → ℕ → Type
PrimitivePrimeDivisor a n r =
  Prime r × r ∣ a ^ n ∸ 1 × (∀ {i} → 0 < i → i < n → r ∤ a ^ i ∸ 1)
```

The decision asks the cheap questions first: whether `r` divides `aⁿ − 1`, one
remainder, then whether `r` divides none of the `aⁱ − 1` with `1 ≤ i < n`, `n`
remainders (agda-stdlib's `allUpTo?`), and only then whether `r` is prime, which
tests every number below `r`.  So a search over many `r` tests few for
primality: a divisor of `aⁿ − 1` that is not primitive is dropped before the
test.

```agda
-- Being a primitive prime divisor is decidable ...
ppd? : ∀ a n r → Dec (PrimitivePrimeDivisor a n r)
ppd? a n r =
  map′  (λ (r∣ , none , pr) → pr , r∣ , λ {i} 0<i i<n → none {i} i<n 0<i)
        (λ (pr , r∣ , none) → r∣ , (λ {i} i<n 0<i → none {i} 0<i i<n) , pr)
        (  r ∣? a ^ n ∸ 1
        ×? allUpTo? (λ i → 0 <? i →? ¬? (r ∣? a ^ i ∸ 1)) n
        ×? prime? r)
```

<!--
```agda
private
  -- For a ≥ 2 and n ≥ 1, aⁿ ≥ 2 ...
  1<a^n : ∀ a n .{{_ : NonTrivial a}} .{{_ : NonZero n}} → 1 < a ^ n
  1<a^n a (suc n) =
    <-≤-trans  (nonTrivial⇒n>1 a)
               (m≤m*n a (a ^ n) ⦃ m^n≢0 a n ⦃ nonTrivial⇒nonZero a ⦄ ⦄)

  -- ... so a primitive prime divisor of aⁿ − 1 is less than aⁿ.
  ppd<a^n : ∀ {a n r} .{{_ : NonTrivial a}} .{{_ : NonZero n}}
    → PrimitivePrimeDivisor a n r → r < a ^ n
  ppd<a^n {a} {n} (_ , r∣ , _) =
    ≤-<-trans  (∣⇒≤ ⦃ >-nonZero (m<n⇒0<n∸m (1<a^n a n)) ⦄ r∣)
               (subst  (a ^ n ∸ 1 <_)
                       (suc-pred (a ^ n) ⦃ >-nonZero 0<a^n ⦄)
                       (n<1+n (pred (a ^ n))))
    where
    0<a^n : 0 < a ^ n
    0<a^n = <-trans z<s (1<a^n a n)
```
-->

```agda
-- ... and so is having one, for a ≥ 2 and n ≥ 1.
∃ppd? : ∀ a n .{{_ : NonTrivial a}} .{{_ : NonZero n}}
  → Dec (∃[ r ] PrimitivePrimeDivisor a n r)
∃ppd? a n = map′  (λ (r , _ , ppd) → r , ppd)
                  (λ (r , ppd) → r , ppd<a^n ppd , ppd)
                  (anyUpTo? (ppd? a n) (a ^ n))

-- The primitive prime divisors of aⁿ − 1, listed in increasing order ...
ppds : ℕ → ℕ → List ℕ
ppds a n = reverse (filter (ppd? a n) (downFrom (a ^ n)))

-- ... are the primitive prime divisors, for a ≥ 2 and n ≥ 1.
∈ppds⇔ : ∀ {a n r} .{{_ : NonTrivial a}} .{{_ : NonZero n}}
  → r ∈ ppds a n ⇔ PrimitivePrimeDivisor a n r
∈ppds⇔ {a} {n} =
  mk⇔  (λ r∈ → ∈-filter⁻  (ppd? a n) {xs = downFrom (a ^ n)}
                            (reverse⁻ r∈) .proj₂)
       (λ ppd → reverse⁺  (∈-filter⁺  (ppd? a n) (∈-downFrom⁺ (ppd<a^n ppd))
                                      ppd))
```

#### The order of a modulo r, and the two properties

A prime `r` is a primitive prime divisor of `aⁿ − 1`, `n ≥ 1`, exactly when `a`
has order `n` modulo `r`: the two definitions say the same, the order adding
only `n ≥ 1`.

```agda
-- A prime r is a primitive prime divisor of aⁿ − 1, n ≥ 1, exactly when a
-- has order n modulo r.
ppd⇔order : ∀ {a n r} → 0 < n
  → PrimitivePrimeDivisor a n r ⇔ (Prime r × OrderModulo a n r)
ppd⇔order 0<n =
  mk⇔  (λ (pr , r∣ , prim) → pr , record  { positive  = 0<n
                                          ; divisor   = r∣
                                          ; least     = prim })
       (λ (pr , o) → pr , OrderModulo.divisor o , OrderModulo.least o)
```

So the properties of the order apply: `r` divides `aʲ − 1` exactly when `n`
divides `j` (`order-∣⇔`), and `n` divides `r − 1` (`order∣p∸1`, from Fermat's
little theorem).

```agda
-- If r is a primitive prime divisor of aⁿ − 1, then r divides aʲ − 1
-- exactly when n divides j ...
ppd-∣⇔ : ∀ {a n r} → 0 < n → PrimitivePrimeDivisor a n r
  → ∀ j → r ∣ a ^ j ∸ 1 ⇔ n ∣ j
ppd-∣⇔ 0<n ppd = order-∣⇔ ((ppd⇔order 0<n) .to ppd .proj₂)

-- ... and r ≡ 1 (mod n) ...
ppd≡1 : ∀ {a n r} → 0 < n → PrimitivePrimeDivisor a n r → n ∣ r ∸ 1
ppd≡1 0<n ppd@(pr , _) = order∣p∸1 pr ((ppd⇔order 0<n) .to ppd .proj₂)
```

As `n ≥ 1` divides `r − 1 ≥ 1`, `n < r`, so `r` does not divide `n`.

```agda
-- ... so r does not divide n.
ppd∤n : ∀ {a n r} → 0 < n → PrimitivePrimeDivisor a n r → r ∤ n
ppd∤n {a} {n} {r} 0<n ppd@(pr , _) r∣n =
  <⇒≱ n<r (∣⇒≤ ⦃ >-nonZero 0<n ⦄ r∣n)
  where
  instance
    _ : NonZero r
    _ = prime⇒nonZero pr

  0<r∸1 : 0 < r ∸ 1
  0<r∸1 = m<n⇒0<n∸m (nonTrivial⇒n>1 r ⦃ prime⇒nonTrivial pr ⦄)

  n<r : n < r
  n<r = ≤-<-trans  (∣⇒≤ ⦃ >-nonZero 0<r∸1 ⦄ (ppd≡1 0<n ppd))
                   (subst (r ∸ 1 <_) (suc-pred r) (n<1+n (pred r)))
```

#### A test by the divisors of n

If a prime `r` divides `aⁿ − 1` and `aⁱ − 1` with `1 ≤ i < n`, then `a` has an
order `f` modulo `r` (`∣⇒∃order`), which divides both `n` and `i`, so it is a
proper divisor of `n` with `r ∣ aᶠ − 1`.

```agda
-- A prime r that divides aⁿ − 1, n ≥ 1, and no aᵈ − 1 for a proper
-- divisor d of n is a primitive prime divisor of aⁿ − 1.
ppd-divisors : ∀ {a n r} → Prime r → 0 < n → r ∣ a ^ n ∸ 1
  → (∀ {d} → d ∣ n → d < n → r ∤ a ^ d ∸ 1)
  → PrimitivePrimeDivisor a n r
ppd-divisors {a} {n} {r} pr 0<n r∣ proper = pr , r∣ , none
  where
  none : ∀ {i} → 0 < i → i < n → r ∤ a ^ i ∸ 1
  none {i} 0<i i<n r∣i with ∣⇒∃order 0<i r∣i
  ... | f , o =
    proper  ((order-∣⇔ o n) .to r∣)
            (≤-<-trans (∣⇒≤ ⦃ >-nonZero 0<i ⦄ ((order-∣⇔ o i) .to r∣i)) i<n)
            (OrderModulo.divisor o)
```
