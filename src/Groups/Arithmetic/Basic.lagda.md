---
layout: default
file: "src/Groups/Arithmetic/Basic.lagda.md"
title: "Groups.Arithmetic.Basic module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Prime divisors, powers less one, and the order of a modulo m

This is the `Groups.Arithmetic.Basic` module of the agda-groups library.

It holds the arithmetic on which the other modules of `Groups.Arithmetic`
build, all of it on agda-stdlib's natural numbers, as follows:

+  **Prime divisors**.  A number `n > 1` has a prime divisor, read off its prime
   factorization (agda-stdlib's `factorise`); and a number `n ≥ 1` that is not a
   power of a prime `p` has a prime divisor other than `p`, by induction on `n`:
   if `p` divides `n`, then `n = q p` with `q < n` not a power of `p`, and a
   prime divisor of `q` other than `p`, which `q` has by induction, will do; if
   not, `n > 1` and any prime divisor of `n` will do.
+  **Powers less one**.  For natural numbers, `aⁿ − 1` is `a ^ n ∸ 1`, which is
   the integer `aⁿ − 1` when `a ≥ 1`.  The identity
   `aᵐ⁺ᵏ − 1 = aᵏ (aᵐ − 1) + (aᵏ − 1)` holds for every `a`, and from it `aᵐ − 1`
   divides `aʲ − 1` when `m` divides `j`, and a number `d` that divides `aᵐ − 1`
   divides `aᵐ⁺ᵏ − 1` exactly when it divides `aᵏ − 1`.
+  **The order of `a` modulo `m`**: the least `k ≥ 1` with `m ∣ aᵏ − 1` (Huppert
   and Blackburn, *Finite Groups II*, IX.8.1, write `f` for the order of `a`
   modulo a prime `q`).  The module defines the relation "`a` has order `n`
   modulo `m`", `OrderModulo a n m`, rather than a function that computes the
   order, and proves that `m` divides `aʲ − 1` exactly when `n` divides `j`,
   that the order is unique, and that `a` has an order modulo `m` as soon as `m`
   divides some `aʲ − 1` with `j ≥ 1`.  For `a = 0` the definition gives 0 the
   order 1 modulo every `m`, since `m` divides `0¹ − 1 = 0`.  The relation
   serves every modulus `m`; for a prime `p` that does not divide `a` it is the
   order of the class of `a` in the group of units `U(ℤ/p)`,
   `Groups.Subgroups.Cyclic`'s `ord`, as `Groups.Arithmetic.Fermat` proves.

The second fact about the order is the textbook's argument: write `j = q n + s`
with `s < n`; `m` divides `aᵠⁿ − 1`, so it divides `aʲ − 1` exactly when it
divides `aˢ − 1`, and `s < n` forces `s = 0`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Arithmetic.Basic where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.List.Base              using  ( List ; [] ; _∷_ )
open import Data.List.Relation.Unary.All
                                        using  ( All ; _∷_ )
open import Data.Nat.Base               using  ( ℕ ; zero ; suc ; _+_ ; _*_
                                               ; _∸_ ; _^_ ; _<_ ; _%_ ; _/_
                                               ; z<s ; s<s ; NonZero
                                               ; >-nonZero )
open import Data.Nat.Divisibility       using  ( _∣_ ; _∤_ ; divides ; _∣?_
                                               ; _∣0 ; ∣-refl ; ∣-trans
                                               ; ∣-antisym ; ∣m∣n⇒∣m+n
                                               ; ∣m+n∣m⇒∣n ; ∣n⇒∣m*n ; m∣m*n
                                               ; quotient-< ; m%n≡0⇒n∣m )
open import Data.Nat.DivMod             using  ( m≡m%n+[m/n]*n ; m%n<n )
open import Data.Nat.Induction          using  ( <-rec )
open import Data.Nat.ListAction         using  ( product )
open import Data.Nat.Primality          using  ( Prime ; prime⇒nonTrivial )
open import Data.Nat.Primality.Factorisation
                                        using  ( PrimeFactorisation
                                               ; factorise )
open import Data.Nat.Properties         using  ( <-trans ; <⇒≢ ; +-comm
                                               ; *-comm ; *-suc ; *-zeroʳ
                                               ; ^-distribˡ-+-* ; m^n≢0
                                               ; _<?_ ; anyUpTo? )
open import Data.Product.Base           using  ( _,_ ; _×_ ; ∃-syntax )
open import Function.Bundles            using  ( _⇔_ ; mk⇔ ; Equivalence )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; _≢_ ; refl ; sym ; trans
                                               ; cong ; subst )
open import Relation.Nullary.Decidable  using  ( yes ; no ; _×?_ )
open import Relation.Nullary.Negation   using  ( ¬_ ; contradiction )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Sylow.PrimePowers  using  ( PowerOf )

open Equivalence using ( to )
open PrimeFactorisation using ( factors ; isFactorisation ; factorsPrime )
```
-->

#### Prime divisors

A number `n > 1` has a prime divisor: its prime factorization is not empty,
since the empty product is 1, and its first factor divides `n`.

```agda
-- A number n > 1 has a prime divisor.
∃prime∣ : ∀ {n} → 1 < n → ∃[ r ] Prime r × r ∣ n
∃prime∣ {n} 1<n = first (factors F) (isFactorisation F) (factorsPrime F)
  where
  F : PrimeFactorisation n
  F = factorise n ⦃ >-nonZero (<-trans z<s 1<n) ⦄

  first : (rs : List ℕ) → n ≡ product rs → All Prime rs
    → ∃[ r ] Prime r × r ∣ n
  first []        n≡1  _          = contradiction (sym n≡1) (<⇒≢ 1<n)
  first (r ∷ rs)  n≡Π  (pr ∷ _)   =
    r , pr , subst (r ∣_) (sym n≡Π) (m∣m*n (product rs))
```

A number `n ≥ 1` that is not a power of a prime `p` has a prime divisor other
than `p`.  The proof is an induction on `n`: if `p` divides `n`, then `n = q p`,
where `q < n`, `q ≥ 1`, and `q` is not a power of `p` (else `n` would be one),
so a prime divisor of `q` other than `p` divides `n`; if `p` does not divide
`n`, then `n ≠ 1 = p⁰`, so `n > 1`, and a prime divisor of `n` is not `p`.

<!--
```agda
private
  -- n > 1 for n ≥ 1 other than 1.
  >1 : ∀ {n} → 0 < n → n ≢ 1 → 1 < n
  >1 {suc zero}     _ n≢1  = contradiction refl n≢1
  >1 {suc (suc _)}  _ _    = s<s z<s
```
-->

```agda
-- A number n ≥ 1 that is not a power of the prime p has a prime divisor
-- other than p.
∃prime≢∣ : ∀ {p n} → Prime p → 0 < n → ¬ PowerOf p n
  → ∃[ r ] Prime r × r ≢ p × r ∣ n
∃prime≢∣ {p} {n} pr = <-rec P step n
  where
  P : ℕ → Type
  P n = 0 < n → ¬ PowerOf p n → ∃[ r ] Prime r × r ≢ p × r ∣ n

  step : ∀ n → (∀ {m} → m < n → P m) → P n
  step n rec 0<n ¬pow with p ∣? n
  ... | yes p∣n@(divides q n≡qp) =
    let r , pr-r , r≢p , r∣q = rec q<n 0<q ¬pow-q
    in  r , pr-r , r≢p , ∣-trans r∣q (divides p (trans n≡qp (*-comm q p)))
    where
    q<n : q < n
    q<n = quotient-< p∣n ⦃ prime⇒nonTrivial pr ⦄ ⦃ >-nonZero 0<n ⦄

    -- q ≥ 1, since n = q p ≥ 1.
    pos : ∀ q → n ≡ q * p → 0 < q
    pos zero     n≡0  = contradiction (sym n≡0) (<⇒≢ 0<n)
    pos (suc _)  _    = z<s

    0<q : 0 < q
    0<q = pos q n≡qp

    ¬pow-q : ¬ PowerOf p q
    ¬pow-q (k , q≡p^k) =
      ¬pow (suc k , trans n≡qp (trans (cong (_* p) q≡p^k) (*-comm (p ^ k) p)))
  ... | no p∤n =
    let r , pr-r , r∣n = ∃prime∣ (>1 0<n (λ n≡1 → ¬pow (0 , n≡1)))
    in  r , pr-r , (λ r≡p → p∤n (subst (_∣ n) r≡p r∣n)) , r∣n
```

#### Powers less one

For every `a`, `aᵐ⁺ᵏ − 1 = aᵏ (aᵐ − 1) + (aᵏ − 1)`.  For `a ≥ 1` it is the
identity `y x − 1 = x (y − 1) + (x − 1)` for `x = aᵏ ≥ 1` and `y = aᵐ ≥ 1`; for
`a = 0` both sides are 0, since `0ⁱ − 1` is 0 for every `i`.

<!--
```agda
private
  -- y x − 1 = x (y − 1) + (x − 1), for x, y ≥ 1.
  *∸1 : ∀ x y → .{{NonZero x}} → .{{NonZero y}}
    → y * x ∸ 1 ≡ x * (y ∸ 1) + (x ∸ 1)
  *∸1 (suc x) (suc y) =
    trans  (+-comm x (y * suc x))
           (cong (_+ x) (trans (*-suc y x) (cong (y +_) (*-comm y x))))
```
-->

```agda
-- aᵐ⁺ᵏ − 1 = aᵏ (aᵐ − 1) + (aᵏ − 1).
^∸1-+ : ∀ a m k → a ^ (m + k) ∸ 1 ≡ a ^ k * (a ^ m ∸ 1) + (a ^ k ∸ 1)
^∸1-+ zero       zero     k        =
  cong (_+ (0 ^ k ∸ 1)) (sym (*-zeroʳ (0 ^ k)))
^∸1-+ zero       (suc m)  zero     = refl
^∸1-+ zero       (suc m)  (suc k)  = refl
^∸1-+ a@(suc _)  m        k        =
  trans  (cong (_∸ 1) (^-distribˡ-+-* a m k))
         (*∸1 (a ^ k) (a ^ m) ⦃ m^n≢0 a k ⦄ ⦃ m^n≢0 a m ⦄)
```

So `aᵐ − 1` divides `a^(qm) − 1`, by induction on `q`, and so `aʲ − 1` whenever
`m` divides `j`.

<!--
```agda
private
  -- aᵐ − 1 divides a^(qm) − 1.
  ^∸1∣^*∸1 : ∀ a m q → a ^ m ∸ 1 ∣ a ^ (q * m) ∸ 1
  ^∸1∣^*∸1 a m zero     = (a ^ m ∸ 1) ∣0
  ^∸1∣^*∸1 a m (suc q)  =
    subst  (a ^ m ∸ 1 ∣_)
           (sym (^∸1-+ a m (q * m)))
           (∣m∣n⇒∣m+n (∣n⇒∣m*n (a ^ (q * m)) ∣-refl) (^∸1∣^*∸1 a m q))
```
-->

```agda
-- aᵐ − 1 divides aʲ − 1 when m divides j.
^∸1∣^∸1 : ∀ a {m j} → m ∣ j → a ^ m ∸ 1 ∣ a ^ j ∸ 1
^∸1∣^∸1 a {m} (divides q j≡qm) =
  subst (λ j → a ^ m ∸ 1 ∣ a ^ j ∸ 1) (sym j≡qm) (^∸1∣^*∸1 a m q)
```

A number `d` that divides `aᵐ − 1` divides the first term `aᵏ (aᵐ − 1)` of
`aᵐ⁺ᵏ − 1`, so it divides `aᵐ⁺ᵏ − 1` exactly when it divides the second,
`aᵏ − 1`.

```agda
-- If d divides aᵐ − 1, then d divides aᵐ⁺ᵏ − 1 exactly when it divides
-- aᵏ − 1.
∣^∸1-+⇔ : ∀ {d} a m k → d ∣ a ^ m ∸ 1
  → d ∣ a ^ (m + k) ∸ 1 ⇔ d ∣ a ^ k ∸ 1
∣^∸1-+⇔ {d} a m k d∣ = mk⇔  (λ h → ∣m+n∣m⇒∣n (subst (d ∣_) eq h) d∣first)
                           (λ h → subst (d ∣_) (sym eq) (∣m∣n⇒∣m+n d∣first h))
  where
  eq : a ^ (m + k) ∸ 1 ≡ a ^ k * (a ^ m ∸ 1) + (a ^ k ∸ 1)
  eq = ^∸1-+ a m k

  d∣first : d ∣ a ^ k * (a ^ m ∸ 1)
  d∣first = ∣n⇒∣m*n (a ^ k) d∣
```

#### The order of a modulo m

`a` has order `n` modulo `m` when `n` is the least `k ≥ 1` with `m ∣ aᵏ − 1`.
The record holds the three clauses of that sentence.  For `a = 0` they make the
order 1 modulo every `m`: `m` divides `0¹ − 1 = 0`, and no `i` lies strictly
between 0 and 1.

```agda
-- a has order n modulo m: n is the least k ≥ 1 with m ∣ aᵏ − 1.
record OrderModulo (a n m : ℕ) : Type where
  field
    positive  : 0 < n
    divisor   : m ∣ a ^ n ∸ 1
    least     : ∀ {i} → 0 < i → i < n → m ∤ a ^ i ∸ 1
```

If `a` has order `n` modulo `m`, then `m` divides `aʲ − 1` exactly when `n`
divides `j`.  If `n` divides `j`, then `aⁿ − 1` divides `aʲ − 1`.  If `m`
divides `aʲ − 1`, write `j = q n + s` with `s < n` (`_/_` and `_%_`); `m`
divides `aᵠⁿ − 1`, so it divides `aˢ − 1`, and `s` is 0, since a positive
`s < n` would contradict the least clause.

```agda
-- If a has order n modulo m, then m divides aʲ − 1 exactly when n divides j.
order-∣⇔ : ∀ {a n m} → OrderModulo a n m → ∀ j → m ∣ a ^ j ∸ 1 ⇔ n ∣ j
order-∣⇔ {a} {n} {m} o j = mk⇔ to′ from′
  where
  open OrderModulo o using ( positive ; least )
                    renaming ( divisor to m∣aⁿ∸1 )
  instance
    _ : NonZero n
    _ = >-nonZero positive

  from′ : n ∣ j → m ∣ a ^ j ∸ 1
  from′ n∣j = ∣-trans m∣aⁿ∸1 (^∸1∣^∸1 a n∣j)

  -- A remainder s < n with m ∣ aˢ − 1 is 0.
  rem≡0 : ∀ {s} → s < n → m ∣ a ^ s ∸ 1 → s ≡ 0
  rem≡0 {zero}   _    _  = refl
  rem≡0 {suc s}  s<n  h  = contradiction h (least z<s s<n)

  to′ : m ∣ a ^ j ∸ 1 → n ∣ j
  to′ h = m%n≡0⇒n∣m j n (rem≡0 (m%n<n j n) m∣a^s∸1)
    where
    j≡ : j ≡ j / n * n + j % n
    j≡ = trans (m≡m%n+[m/n]*n j n) (+-comm (j % n) (j / n * n))

    m∣a^s∸1 : m ∣ a ^ (j % n) ∸ 1
    m∣a^s∸1 = (∣^∸1-+⇔ a (j / n * n) (j % n) (from′′ (divides (j / n) refl)))
              .to (subst (λ i → m ∣ a ^ i ∸ 1) j≡ h)
      where
      from′′ : n ∣ j / n * n → m ∣ a ^ (j / n * n) ∸ 1
      from′′ n∣ = ∣-trans m∣aⁿ∸1 (^∸1∣^∸1 a n∣)
```

The order is unique: two orders `n` and `n′` of `a` modulo `m` divide each
other.

```agda
-- The order of a modulo m is unique.
order-unique : ∀ {a n n′ m} → OrderModulo a n m → OrderModulo a n′ m
  → n ≡ n′
order-unique o o′ =
  ∣-antisym  ((order-∣⇔ o _) .to (OrderModulo.divisor o′))
             ((order-∣⇔ o′ _) .to (OrderModulo.divisor o))
```

If `m` divides `aʲ − 1` for some `j ≥ 1`, then `a` has an order modulo `m`: the
least such `j`, found by an induction on `j` that asks agda-stdlib's `anyUpTo?`
whether a smaller one exists.

```agda
-- If m divides aʲ − 1 for some j ≥ 1, then a has an order modulo m.
∣⇒∃order : ∀ {a j m} → 0 < j → m ∣ a ^ j ∸ 1 → ∃[ n ] OrderModulo a n m
∣⇒∃order {a} {j} {m} = <-rec P step j
  where
  P : ℕ → Type
  P j = 0 < j → m ∣ a ^ j ∸ 1 → ∃[ n ] OrderModulo a n m

  step : ∀ j → (∀ {i} → i < j → P i) → P j
  step j rec 0<j m∣ with anyUpTo? (λ i → 0 <? i ×? m ∣? a ^ i ∸ 1) j
  ... | yes (i , i<j , 0<i , m∣i) = rec i<j 0<i m∣i
  ... | no ¬∃ = j , record
    { positive  = 0<j
    ; divisor   = m∣
    ; least     = λ 0<i i<j m∣i → ¬∃ (_ , i<j , 0<i , m∣i)
    }
```
