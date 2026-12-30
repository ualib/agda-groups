---
layout: default
file: "src/Groups/Arithmetic/SmallExponents.lagda.md"
title: "Groups.Arithmetic.SmallExponents module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Primitive prime divisors for the exponents 1, 2, 3, 4 and 6

This is the `Groups.Arithmetic.SmallExponents` module of the agda-groups
library.

Zsigmondy's theorem says that for `a ≥ 2` and `n ≥ 1`, `aⁿ − 1` has a primitive
prime divisor (`Groups.Arithmetic.PrimitiveDivisors`) unless `(a, n)` is
`(2, 1)`, or `(2, 6)`, or `n = 2` and `a + 1` is a power of 2 (Kleidman and
Liebeck 5.2.14, for `n ≥ 3`; Huppert and Blackburn, *Finite Groups II*, IX.8.3,
for `n ≥ 2`; Cameron, *Permutation Groups*, 6.11, for `n ≥ 2`).  This module
proves it for the exponents 1, 2, 3, 4 and 6, by the factors of `aⁿ − 1`, with
no cyclotomic polynomial, as follows:

+  **`n = 1`**: a primitive prime divisor of `a − 1` is a prime divisor of
   `a − 1`, and for `a ≥ 2`, `a − 1` has one exactly when `a − 1 > 1`, that is,
   `a ≠ 2`.
+  **`n = 2`**: `a² − 1 = (a − 1)(a + 1)`.  An odd prime `r` that divides
   `a + 1` is primitive, since it would otherwise divide
   `(a + 1) − (a − 1) = 2`; and `a + 1` has an odd prime divisor unless it is a
   power of 2 (Huppert and Blackburn, the proof of IX.8.3, from
   `(a + 1, a − 1) ≤ 2`).  Conversely, if `a + 1` is a power of 2, a prime
   divisor of `a² − 1` divides `a − 1` or is 2, and 2 then divides `a − 1` as
   well.
+  **`n = 3`**: `a³ − 1 = (a − 1)(a² + a + 1)`.  A prime `r ≠ 3` that divides
   `a² + a + 1` is primitive: if it divided `a − 1`, it would divide
   `a² + a + 1 − (a − 1)(a + 2) = 3`.  And one exists for `a ≥ 2`:
   `a² + a + 1 ≥ 7`, and 9 never divides `a² + a + 1`, since
   `4(a² + a + 1) = (2a + 1)² + 3`, so `a² + a + 1` is not a power of 3.
+  **`n = 4`**: `a⁴ − 1 = (a² − 1)(a² + 1)`.  An odd prime that divides `a² + 1`
   is primitive, since it would otherwise divide `a² − 1` and so 2; and one
   exists for `a ≥ 2`: `a² + 1 ≥ 5`, and 4 never divides `a² + 1`, so `a² + 1`
   is not a power of 2.
+  **`n = 6`**: `a⁶ − 1 = (a³ − 1)(a + 1)(a² − a + 1)`.  A prime `r ≠ 3` that
   divides `a² − a + 1` is primitive: it does not divide `a − 1`, since
   `a² − a + 1 = (a − 1) a + 1`; nor `a + 1`, since
   `(a² − a + 1) + (a + 1) = (a − 1)(a + 1) + 3`; so not `a² − 1`; and not
   `a³ − 1`, since it divides `a³ + 1` and `a² − a + 1` is odd.  For
   `a = b + 1`, `a² − a + 1 = b² + b + 1`, the factor of the exponent 3, so one
   exists when `b ≥ 2`, that is, `a ≠ 2`; and `2⁶ − 1 = 63 = 3² · 7` has none,
   since 3 divides `2² − 1` and 7 divides `2³ − 1`.

Huppert and Blackburn treat `n = 3` and `n = 6` the same way in their proof of
IX.8.3, from `a² + a + 1 > 3` for `a > 1` and `a² − a + 1 > 6` for `a ≥ 3`.  The
test that a prime is primitive is `ppd-divisors`: it divides `aⁿ − 1` and no
`aᵈ − 1` for a proper divisor `d` of `n`.  The identities between polynomials in
`a` are proved by agda-stdlib's ring solver, for `a = b + 1` where a subtraction
occurs, so that `∸` is exact.

The equivalences for `n = 1` and `n = 2` hold for every `a`.  For `a ≤ 1`,
`a¹ − 1` and `a² − 1` are 0 in `ℕ`: every prime is a primitive prime divisor of
`a¹ − 1`, and `a ≠ 2`; and none is one of `a² − 1`, since every prime divides
`a¹ − 1`, and `a + 1`, which is 1 or 2, is a power of 2.  The existence for
`n = 3`, 4 and 6 needs `a ≥ 2`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Arithmetic.SmallExponents where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Empty                  using  ( ⊥-elim )
open import Data.Nat.Base               using  ( ℕ ; zero ; suc ; _+_ ; _*_
                                               ; _∸_ ; _^_ ; _<_ ; z≤n
                                               ; s≤s ; z<s ; s<s ; NonZero
                                               ; >-nonZero )
open import Data.Nat.Divisibility       using  ( _∣_ ; _∤_ ; divides ; _∣?_
                                               ; _∣0 ; ∣-trans ; ∣m⇒∣m*n
                                               ; ∣n⇒∣m*n ; m∣m*n ; ∣m∣n⇒∣m+n
                                               ; ∣m+n∣m⇒∣n ; ∣m+n∣n⇒∣m
                                               ; *-pres-∣ ; *-cancelˡ-∣
                                               ; ∣1⇒≡1 )
open import Data.Nat.Primality          using  ( Prime ; prime? ; prime[2]
                                               ; ¬prime[1] ; euclidsLemma
                                               ; prime⇒irreducible )
open import Data.Nat.Properties         using  ( +-assoc ; +-comm
                                               ; *-identityʳ ; *-identityˡ
                                               ; *-distribʳ-∸ ; ^-distribˡ-+-*
                                               ; m+n∸n≡m ; m∸n+n≡m ; +-mono-≤
                                               ; ≤-refl ; ≤-trans ; <-trans
                                               ; m≤m*n ; m^n>0 ; m^n≢0 ; _≟_ )
open import Data.Nat.Solver             using  ( module +-*-Solver )
open import Data.Product.Base           using  ( _,_ ; _×_ ; ∃-syntax )
open import Data.Sum.Base               using  ( _⊎_ ; inj₁ ; inj₂ )
open import Function.Bundles            using  ( _⇔_ ; mk⇔ ; Equivalence )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; _≢_ ; refl ; sym ; trans
                                               ; cong ; subst )
open import Relation.Nullary.Decidable  using  ( Dec ; from-yes ; from-no
                                               ; _×?_ ; _⊎?_ )
open import Relation.Nullary.Negation   using  ( ¬_ ; contradiction )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Arithmetic.Basic   using  ( ∃prime∣ ; ∃prime≢∣ ; ^∸1∣^∸1 )
open import Groups.Arithmetic.PrimitiveDivisors
                                      using  ( PrimitivePrimeDivisor ; ∃ppd?
                                             ; ppd-divisors )
open import Groups.Sylow.PrimePowers  using  ( PowerOf ; ¬powerOf ; ∣-powerOf
                                             ; powerOf∧≢1⇒p∣ ; powerOf? )

open +-*-Solver using ( solve ; _:=_ ; _:+_ ; _:*_ ; con )
open Equivalence using ( from )
```
-->

#### Arithmetic

<!--
```agda
private
  -- The prime 3.
  prime[3] : Prime 3
  prime[3] = from-yes (prime? 3)

  -- A prime does not divide 1 ...
  ∤1 : ∀ {r} → Prime r → r ∤ 1
  ∤1 pr r∣1 = ¬prime[1] (subst Prime (∣1⇒≡1 r∣1) pr)

  -- ... and a prime that divides a prime q is q.
  ∣prime⇒≡ : ∀ {r q} → Prime r → Prime q → r ∣ q → r ≡ q
  ∣prime⇒≡ pr pq r∣q with prime⇒irreducible pq r∣q
  ... | inj₁ r≡1  = contradiction (subst Prime r≡1 pr) ¬prime[1]
  ... | inj₂ r≡q  = r≡q

  -- x + 1 = y gives y − 1 = x.
  ∸1-from : ∀ {x y} → x + 1 ≡ y → y ∸ 1 ≡ x
  ∸1-from {x} refl = m+n∸n≡m x 1

  -- x + 1 = (x − 1) + 2 for x ≥ 1 ...
  +1≡∸1+2 : ∀ {x} → 0 < x → x + 1 ≡ (x ∸ 1) + 2
  +1≡∸1+2 {x} 0<x =
    trans (cong (_+ 1) (sym (m∸n+n≡m 0<x))) (+-assoc (x ∸ 1) 1 1)

  -- ... so a prime that divides x − 1 and x + 1 is 2.
  ∣∸1∣+1⇒2 : ∀ {r x} → Prime r → 0 < x → r ∣ x ∸ 1 → r ∣ x + 1 → r ≡ 2
  ∣∸1∣+1⇒2 {r} pr 0<x r∣ r∣+ =
    ∣prime⇒≡ pr prime[2] (∣m+n∣m⇒∣n (subst (r ∣_) (+1≡∸1+2 0<x) r∣+) r∣)

  -- If 2 divides a + 1, it divides a − 1.
  2∣a+1⇒2∣a∸1 : ∀ a → 2 ∣ a + 1 → 2 ∣ a ∸ 1
  2∣a+1⇒2∣a∸1 zero     2∣1  = ⊥-elim (∤1 prime[2] 2∣1)
  2∣a+1⇒2∣a∸1 (suc b)  2∣   =
    ∣m+n∣n⇒∣m (subst (2 ∣_) (+1≡∸1+2 z<s) 2∣) (divides 1 refl)

  -- a¹ = a.
  ^1 : ∀ a → a ^ 1 ≡ a
  ^1 = *-identityʳ

  -- a² = a a.
  ^2 : ∀ a → a ^ 2 ≡ a * a
  ^2 a = cong (a *_) (*-identityʳ a)

  -- a² − a = (a − 1) a.
  ^2∸ : ∀ a → a ^ 2 ∸ a ≡ (a ∸ 1) * a
  ^2∸ a = trans  (cong (_∸ a) (^2 a))
                 (trans  (cong (a * a ∸_) (sym (*-identityˡ a)))
                         (sym (*-distribʳ-∸ a a 1)))

  -- The difference of two squares: x² − 1 = (x − 1)(x + 1).
  sq∸1 : ∀ x → x * x ∸ 1 ≡ (x ∸ 1) * (x + 1)
  sq∸1 zero     = refl
  sq∸1 (suc y)  = ∸1-from (solve 1
    (λ y →  y :* ((con 1 :+ y) :+ con 1) :+ con 1
            := (con 1 :+ y) :* (con 1 :+ y))
    refl y)

  -- 2 divides b (b + 1).
  2∣b[b+1] : ∀ b → 2 ∣ b * suc b
  2∣b[b+1] zero     = 2 ∣0
  2∣b[b+1] (suc b)  =
    subst  (2 ∣_)
           (sym (solve 1  (λ b →  (con 1 :+ b) :* (con 2 :+ b)
                                  := b :* (con 1 :+ b) :+ con 2 :* (con 1 :+ b))
                          refl b))
           (∣m∣n⇒∣m+n (2∣b[b+1] b) (m∣m*n (suc b)))
```
-->

The factors of `aⁿ − 1`, for `n = 2`, 3, 4 and 6, and the factor `a³ + 1` of
`a⁶ − 1`.

```agda
-- a² − 1 = (a − 1)(a + 1).
factor₂ : ∀ a → a ^ 2 ∸ 1 ≡ (a ∸ 1) * (a + 1)
factor₂ a = trans (cong (_∸ 1) (^2 a)) (sq∸1 a)

-- a³ − 1 = (a − 1)(a² + a + 1).
factor₃ : ∀ a → a ^ 3 ∸ 1 ≡ (a ∸ 1) * (a ^ 2 + a + 1)
factor₃ zero     = refl
factor₃ (suc b)  = ∸1-from (solve 1
  (λ b →  b :* (  (con 1 :+ b) :* ((con 1 :+ b) :* con 1)
                 :+ (con 1 :+ b) :+ con 1)
          :+ con 1
          := (con 1 :+ b) :* ((con 1 :+ b) :* ((con 1 :+ b) :* con 1)))
  refl b)

-- a⁴ − 1 = (a² − 1)(a² + 1).
factor₄ : ∀ a → a ^ 4 ∸ 1 ≡ (a ^ 2 ∸ 1) * (a ^ 2 + 1)
factor₄ a = trans (cong (_∸ 1) (^-distribˡ-+-* a 2 2)) (sq∸1 (a ^ 2))

-- a³ + 1 = (a + 1)(a² − a + 1).
factor³⁺¹ : ∀ a → a ^ 3 + 1 ≡ (a + 1) * (a ^ 2 ∸ a + 1)
factor³⁺¹ a = trans (step a) (cong (λ z → (a + 1) * (z + 1)) (sym (^2∸ a)))
  where
  step : ∀ a → a ^ 3 + 1 ≡ (a + 1) * ((a ∸ 1) * a + 1)
  step zero     = refl
  step (suc b)  = solve 1
    (λ b →  (con 1 :+ b) :* ((con 1 :+ b) :* ((con 1 :+ b) :* con 1)) :+ con 1
            := ((con 1 :+ b) :+ con 1) :* (b :* (con 1 :+ b) :+ con 1))
    refl b

-- a⁶ − 1 = (a³ − 1)(a + 1)(a² − a + 1).
factor₆ : ∀ a → a ^ 6 ∸ 1 ≡ (a ^ 3 ∸ 1) * ((a + 1) * (a ^ 2 ∸ a + 1))
factor₆ a =
  trans  (cong (_∸ 1) (^-distribˡ-+-* a 3 3))
         (trans (sq∸1 (a ^ 3)) (cong ((a ^ 3 ∸ 1) *_) (factor³⁺¹ a)))
```

The factor `a² + a + 1` of `a³ − 1`: a prime that divides it and `a − 1` divides
3, since `a² + a + 1 = (a − 1)(a + 2) + 3`; and 9 never divides it, since
`4(a² + a + 1) = (2a + 1)² + 3`: if 9 divided it, 3 would divide `(2a + 1)²`, so
3 would divide `2a + 1`, and 9 would divide `(2a + 1)²` and so 3.

```agda
private
  -- A prime that divides a − 1 and a² + a + 1 is 3.
  ∣∣⇒3 : ∀ {r} a → Prime r → r ∣ a ∸ 1 → r ∣ a ^ 2 + a + 1 → r ≡ 3
  ∣∣⇒3 zero         pr _    r∣1  = ⊥-elim (∤1 pr r∣1)
  ∣∣⇒3 {r} (suc b)  pr r∣b  r∣X  =
    ∣prime⇒≡ pr prime[3]
      (∣m+n∣m⇒∣n (subst (r ∣_) eq r∣X) (∣m⇒∣m*n (suc b + 2) r∣b))
    where
    -- a² + a + 1 = (a − 1)(a + 2) + 3, for a = b + 1.
    eq : suc b ^ 2 + suc b + 1 ≡ b * (suc b + 2) + 3
    eq = solve 1
      (λ b →  (con 1 :+ b) :* ((con 1 :+ b) :* con 1) :+ (con 1 :+ b) :+ con 1
              := b :* ((con 1 :+ b) :+ con 2) :+ con 3)
      refl b

  -- 9 does not divide a² + a + 1.
  9∤ : ∀ a → 9 ∤ a ^ 2 + a + 1
  9∤ a 9∣X = contradiction 9∣3 (from-no (9 ∣? 3))
    where
    t : ℕ
    t = 2 * a + 1

    eq : 4 * (a ^ 2 + a + 1) ≡ t * t + 3
    eq = solve 1
      (λ a →  con 4 :* (a :* (a :* con 1) :+ a :+ con 1)
              := (con 2 :* a :+ con 1) :* (con 2 :* a :+ con 1) :+ con 3)
      refl a

    3∣X : 3 ∣ a ^ 2 + a + 1
    3∣X = ∣-trans (divides 3 refl) 9∣X

    3∣t : 3 ∣ t
    3∣t with euclidsLemma t t prime[3]
               (∣m+n∣n⇒∣m  (subst (3 ∣_) eq (∣n⇒∣m*n 4 3∣X)) (divides 1 refl))
    ... | inj₁ 3∣t′ = 3∣t′
    ... | inj₂ 3∣t′ = 3∣t′

    9∣3 : 9 ∣ 3
    9∣3 = ∣m+n∣m⇒∣n (subst (9 ∣_) eq (∣n⇒∣m*n 4 9∣X)) (*-pres-∣ 3∣t 3∣t)
```

The factor `a² + 1` of `a⁴ − 1`: 4 never divides it.  If it did, 2 would divide
`(a + 1)² = (a² + 1) + 2a`, so 2 would divide `a + 1`, 4 would divide `(a + 1)²`
and so `2a`, and 2 would divide `a`, and so 1.

```agda
private
  -- 4 does not divide a² + 1.
  4∤ : ∀ a → 4 ∤ a ^ 2 + 1
  4∤ a 4∣Y = ∤1 prime[2] (∣m+n∣m⇒∣n 2∣a+1 2∣a)
    where
    -- (a + 1)² = (a² + 1) + 2a.
    eq : (a + 1) * (a + 1) ≡ (a ^ 2 + 1) + 2 * a
    eq = solve 1
      (λ a →  (a :+ con 1) :* (a :+ con 1)
              := (a :* (a :* con 1) :+ con 1) :+ con 2 :* a)
      refl a

    -- 2 divides (a + 1)², so it divides a + 1 ...
    2∣a+1 : 2 ∣ a + 1
    2∣a+1 with euclidsLemma (a + 1) (a + 1) prime[2]
                 (subst  (2 ∣_) (sym eq)
                         (∣m∣n⇒∣m+n (∣-trans (divides 2 refl) 4∣Y) (m∣m*n a)))
    ... | inj₁ h = h
    ... | inj₂ h = h

    -- ... so 4 divides (a + 1)² and so 2a, and 2 divides a.
    2∣a : 2 ∣ a
    2∣a = *-cancelˡ-∣ 2  (∣m+n∣m⇒∣n  (subst (4 ∣_) eq (*-pres-∣ 2∣a+1 2∣a+1))
                                    4∣Y)
```

So `a² + a + 1` has a prime divisor other than 3 when `a ≥ 2`, since it is at
least 7 and 9 does not divide it, so it is not a power of 3
(`Groups.Sylow.PrimePowers`' `¬powerOf`).

```agda
-- For a ≥ 2, a² + a + 1 has a prime divisor other than 3.
∃prime≢3∣ : ∀ {a} → 1 < a → ∃[ r ] Prime r × r ≢ 3 × r ∣ a ^ 2 + a + 1
∃prime≢3∣ {a} 1<a =
  ∃prime≢∣ prime[3] (≤-trans (s≤s z≤n) 3<X) (¬powerOf 3<X (9∤ a))
  where
  3<X : 3 < a ^ 2 + a + 1
  3<X = +-mono-≤  (+-mono-≤ (m^n>0 a ⦃ >-nonZero (<-trans z<s 1<a) ⦄ 2) 1<a)
                  ≤-refl
```

#### The exceptions

```agda
-- The exceptions of Zsigmondy's theorem, the pairs (a, n) with a ≥ 2 and
-- n ≥ 1 for which aⁿ − 1 has no primitive prime divisor: (2, 1), (a, 2)
-- with a + 1 a power of 2, and (2, 6).
Exceptional : ℕ → ℕ → Type
Exceptional a n =
  (a ≡ 2 × n ≡ 1) ⊎ (PowerOf 2 (a + 1) × n ≡ 2) ⊎ (a ≡ 2 × n ≡ 6)

-- Whether (a, n) is exceptional is decidable.
exceptional? : ∀ a n → Dec (Exceptional a n)
exceptional? a n =  a ≟ 2 ×? n ≟ 1
                    ⊎? powerOf? prime[2] (a + 1) ×? n ≟ 2
                    ⊎? a ≟ 2 ×? n ≟ 6
```

`Exceptional` lists the exceptions for `a ≥ 2` alone.  For `a ≤ 1` and `n ≥ 3`,
`aⁿ − 1` has no primitive prime divisor, since every prime divides `a¹ − 1 = 0`,
and `(a, n)` is not exceptional: `1³ − 1` and `0⁴ − 1`, say.  So
`zsigmondy-small` assumes `a ≥ 2`.

For `(2, 1)` and `(2, 6)` the decision `∃ppd?` finds no primitive prime divisor.
If `a + 1` is a power of 2, a prime `r` that divides `a² − 1 = (a − 1)(a + 1)`
divides `a − 1`, or divides `a + 1` and so is 2; then 2 divides `a + 1`, so it
divides `a − 1` too.

```agda
-- In the exceptional cases aⁿ − 1 has no primitive prime divisor.
exceptional⇒∄ppd : ∀ {a n} → Exceptional a n
  → ¬ (∃[ r ] PrimitivePrimeDivisor a n r)
exceptional⇒∄ppd (inj₁ (refl , refl))         = from-no (∃ppd? 2 1)
exceptional⇒∄ppd (inj₂ (inj₂ (refl , refl)))  = from-no (∃ppd? 2 6)
exceptional⇒∄ppd {a} (inj₂ (inj₁ (pow , refl))) (r , pr , r∣ , none)
  with euclidsLemma (a ∸ 1) (a + 1) pr (subst (r ∣_) (factor₂ a) r∣)
... | inj₁ r∣a∸1  =
  none z<s (s<s z<s) (subst (λ x → r ∣ x ∸ 1) (sym (^1 a)) r∣a∸1)
... | inj₂ r∣a+1  =
  none z<s (s<s z<s)
       (subst  (λ x → r ∣ x ∸ 1) (sym (^1 a))
               (subst  (_∣ a ∸ 1) (sym r≡2)
                       (2∣a+1⇒2∣a∸1 a (subst (_∣ a + 1) r≡2 r∣a+1))))
  where
  r≡2 : r ≡ 2
  r≡2 = sym (∣prime⇒≡ prime[2] pr
          (powerOf∧≢1⇒p∣ prime[2] (∣-powerOf prime[2] pow r∣a+1)
                         (λ r≡1 → ¬prime[1] (subst Prime r≡1 pr))))
```

#### The exponent 1

```agda
-- The primitive prime divisors of a − 1 are its prime divisors ...
ppd₁⇔ : ∀ {a r} → PrimitivePrimeDivisor a 1 r ⇔ (Prime r × r ∣ a ∸ 1)
ppd₁⇔ {a} {r} =
  mk⇔  (λ (pr , r∣ , _) → pr , subst (λ x → r ∣ x ∸ 1) (^1 a) r∣)
       (λ (pr , r∣) →  pr , subst (λ x → r ∣ x ∸ 1) (sym (^1 a)) r∣
                       , λ { (s≤s z≤n) (s≤s ()) })

-- ... so a − 1 has one exactly when a ≠ 2 (for a ≤ 1, a − 1 is 0).
∃ppd₁⇔ : ∀ {a} → (∃[ r ] PrimitivePrimeDivisor a 1 r) ⇔ a ≢ 2
∃ppd₁⇔ {a} =
  mk⇔  (λ ∃r a≡2 → exceptional⇒∄ppd (inj₁ (a≡2 , refl)) ∃r)
       (λ a≢2 → let r , pr , r∣ = ∃prime∣∸1 a a≢2
                in  r , (ppd₁⇔ .from (pr , r∣)))
  where
  ∃prime∣∸1 : ∀ a → a ≢ 2 → ∃[ r ] Prime r × r ∣ a ∸ 1
  ∃prime∣∸1 zero                 _    = 2 , prime[2] , 2 ∣0
  ∃prime∣∸1 (suc zero)           _    = 2 , prime[2] , 2 ∣0
  ∃prime∣∸1 (suc (suc zero))     a≢2  = contradiction refl a≢2
  ∃prime∣∸1 (suc (suc (suc _)))  _    = ∃prime∣ (s≤s (s≤s z≤n))
```

#### The exponent 2: a² − 1 = (a − 1)(a + 1)

```agda
-- An odd prime that divides a + 1 is a primitive prime divisor of a² − 1 ...
ppd₂ : ∀ {a r} → Prime r → r ≢ 2 → r ∣ a + 1 → PrimitivePrimeDivisor a 2 r
ppd₂ {zero}           pr _    r∣1  = ⊥-elim (∤1 pr r∣1)
ppd₂ {a@(suc _)} {r}  pr r≢2  r∣   = ppd-divisors pr z<s r∣a²∸1 proper
  where
  r∣a²∸1 : r ∣ a ^ 2 ∸ 1
  r∣a²∸1 = subst (r ∣_) (sym (factor₂ a)) (∣n⇒∣m*n (a ∸ 1) r∣)

  proper : ∀ {d} → d ∣ 2 → d < 2 → r ∤ a ^ d ∸ 1
  proper {0}  0∣ _  = contradiction 0∣ (from-no (0 ∣? 2))
  proper {1}  _  _  = λ r∣a¹∸1 → r≢2 (∣∸1∣+1⇒2 pr z<s
                        (subst (λ x → r ∣ x ∸ 1) (^1 a) r∣a¹∸1) r∣)
  proper {suc (suc _)} _ (s≤s (s≤s ()))

-- ... so a² − 1 has one exactly when a + 1 is not a power of 2.
∃ppd₂⇔ : ∀ {a} → (∃[ r ] PrimitivePrimeDivisor a 2 r) ⇔ (¬ PowerOf 2 (a + 1))
∃ppd₂⇔ {a} =
  mk⇔  (λ ∃r pow → exceptional⇒∄ppd (inj₂ (inj₁ (pow , refl))) ∃r)
       (λ ¬pow →  let r , pr , r≢2 , r∣ = ∃prime≢∣ prime[2] 0<a+1 ¬pow
                  in  r , ppd₂ pr r≢2 r∣)
  where
  0<a+1 : 0 < a + 1
  0<a+1 = subst (0 <_) (+-comm 1 a) z<s
```

#### The exponent 3: a³ − 1 = (a − 1)(a² + a + 1)

```agda
-- A prime other than 3 that divides a² + a + 1 is a primitive prime
-- divisor of a³ − 1 ...
ppd₃ : ∀ {a r} → Prime r → r ≢ 3 → r ∣ a ^ 2 + a + 1
  → PrimitivePrimeDivisor a 3 r
ppd₃ {a} {r} pr r≢3 r∣X = ppd-divisors pr z<s r∣a³∸1 proper
  where
  r∣a³∸1 : r ∣ a ^ 3 ∸ 1
  r∣a³∸1 = subst (r ∣_) (sym (factor₃ a)) (∣n⇒∣m*n (a ∸ 1) r∣X)

  proper : ∀ {d} → d ∣ 3 → d < 3 → r ∤ a ^ d ∸ 1
  proper {0}  0∣ _  = contradiction 0∣ (from-no (0 ∣? 3))
  proper {1}  _  _  =
    λ r∣ → r≢3 (∣∣⇒3 a pr (subst (λ x → r ∣ x ∸ 1) (^1 a) r∣) r∣X)
  proper {2}  2∣ _  = contradiction 2∣ (from-no (2 ∣? 3))
  proper {suc (suc (suc _))} _ (s≤s (s≤s (s≤s ())))

-- ... and for a ≥ 2 there is one, since a² + a + 1 > 3 is not a power of 3.
∃ppd₃ : ∀ {a} → 1 < a → ∃[ r ] PrimitivePrimeDivisor a 3 r
∃ppd₃ 1<a = let r , pr , r≢3 , r∣ = ∃prime≢3∣ 1<a in r , ppd₃ pr r≢3 r∣
```

#### The exponent 4: a⁴ − 1 = (a² − 1)(a² + 1)

```agda
-- An odd prime that divides a² + 1 is a primitive prime divisor of a⁴ − 1 ...
ppd₄ : ∀ {a r} → Prime r → r ≢ 2 → r ∣ a ^ 2 + 1
  → PrimitivePrimeDivisor a 4 r
ppd₄ {zero}           pr _    r∣1  = ⊥-elim (∤1 pr r∣1)
ppd₄ {a@(suc _)} {r}  pr r≢2  r∣Y  = ppd-divisors pr z<s r∣a⁴∸1 proper
  where
  r∣a⁴∸1 : r ∣ a ^ 4 ∸ 1
  r∣a⁴∸1 = subst (r ∣_) (sym (factor₄ a)) (∣n⇒∣m*n (a ^ 2 ∸ 1) r∣Y)

  r∤a²∸1 : r ∤ a ^ 2 ∸ 1
  r∤a²∸1 r∣ = r≢2 (∣∸1∣+1⇒2 pr (m^n>0 a 2) r∣ r∣Y)

  proper : ∀ {d} → d ∣ 4 → d < 4 → r ∤ a ^ d ∸ 1
  proper {0}  0∣ _  = contradiction 0∣ (from-no (0 ∣? 4))
  proper {1}  _  _  =
    λ r∣ → r∤a²∸1 (∣-trans r∣ (^∸1∣^∸1 a {1} {2} (divides 2 refl)))
  proper {2}  _  _  = r∤a²∸1
  proper {3}  3∣ _  = contradiction 3∣ (from-no (3 ∣? 4))
  proper {suc (suc (suc (suc _)))} _ (s≤s (s≤s (s≤s (s≤s ()))))

-- ... and for a ≥ 2 there is one, since a² + 1 > 2 is not a power of 2.
∃ppd₄ : ∀ {a} → 1 < a → ∃[ r ] PrimitivePrimeDivisor a 4 r
∃ppd₄ {a} 1<a =
  let r , pr , r≢2 , r∣ = ∃prime≢∣ prime[2] (≤-trans (s≤s z≤n) 2<Y)
                                    (¬powerOf 2<Y (4∤ a))
  in  r , ppd₄ pr r≢2 r∣
  where
  instance
    _ : NonZero a
    _ = >-nonZero (<-trans z<s 1<a)

  2<Y : 2 < a ^ 2 + 1
  2<Y = +-mono-≤ (≤-trans 1<a (m≤m*n a (a ^ 1) ⦃ m^n≢0 a 1 ⦄)) (≤-refl {1})
```

#### The exponent 6: a⁶ − 1 = (a³ − 1)(a + 1)(a² − a + 1)

```agda
-- A prime other than 3 that divides a² − a + 1 is a primitive prime
-- divisor of a⁶ − 1 ...
ppd₆ : ∀ {a r} → Prime r → r ≢ 3 → r ∣ a ^ 2 ∸ a + 1
  → PrimitivePrimeDivisor a 6 r
ppd₆ {zero}                    pr _    r∣1  = ⊥-elim (∤1 pr r∣1)
ppd₆ {suc zero}                pr _    r∣1  = ⊥-elim (∤1 pr r∣1)
ppd₆ {a@(suc b@(suc _))} {r}   pr r≢3  r∣Z  = ppd-divisors pr z<s r∣a⁶∸1 proper
  where
  r∣a⁶∸1 : r ∣ a ^ 6 ∸ 1
  r∣a⁶∸1 = subst  (r ∣_) (sym (factor₆ a))
                  (∣n⇒∣m*n (a ^ 3 ∸ 1) (∣n⇒∣m*n (a + 1) r∣Z))

  -- a² − a + 1 = b (b + 1) + 1.
  r∣Z′ : r ∣ b * suc b + 1
  r∣Z′ = subst (λ z → r ∣ z + 1) (^2∸ a) r∣Z

  r∤b : r ∤ b
  r∤b r∣b = ∤1 pr (∣m+n∣m⇒∣n r∣Z′ (∣m⇒∣m*n (suc b) r∣b))

  r∤a²∸1 : r ∤ a ^ 2 ∸ 1
  r∤a²∸1 r∣ with euclidsLemma b (a + 1) pr (subst (r ∣_) (factor₂ a) r∣)
  ... | inj₁ r∣b    = r∤b r∣b
  ... | inj₂ r∣a+1  =
    r≢3 (∣prime⇒≡ pr prime[3]
          (∣m+n∣m⇒∣n  (subst (r ∣_) eq (∣m∣n⇒∣m+n r∣Z′ r∣a+1))
                      (∣n⇒∣m*n b r∣a+1)))
    where
    eq : b * suc b + 1 + (suc b + 1) ≡ b * (suc b + 1) + 3
    eq = solve 1
      (λ b →  b :* (con 1 :+ b) :+ con 1 :+ ((con 1 :+ b) :+ con 1)
              := b :* ((con 1 :+ b) :+ con 1) :+ con 3)
      refl b

  r∤a³∸1 : r ∤ a ^ 3 ∸ 1
  r∤a³∸1 r∣ = ∤1 prime[2] (∣m+n∣m⇒∣n (subst (_∣ b * suc b + 1) r≡2 r∣Z′)
                                      (2∣b[b+1] b))
    where
    r≡2 : r ≡ 2
    r≡2 = ∣∸1∣+1⇒2 pr (m^n>0 a 3) r∣
            (subst (r ∣_) (sym (factor³⁺¹ a)) (∣n⇒∣m*n (a + 1) r∣Z))

  proper : ∀ {d} → d ∣ 6 → d < 6 → r ∤ a ^ d ∸ 1
  proper {0}  0∣ _  = contradiction 0∣ (from-no (0 ∣? 6))
  proper {1}  _  _  = λ r∣ → r∤b (subst (λ x → r ∣ x ∸ 1) (^1 a) r∣)
  proper {2}  _  _  = r∤a²∸1
  proper {3}  _  _  = r∤a³∸1
  proper {4}  4∣ _  = contradiction 4∣ (from-no (4 ∣? 6))
  proper {5}  5∣ _  = contradiction 5∣ (from-no (5 ∣? 6))
  proper {suc (suc (suc (suc (suc (suc _)))))} _
    (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s ()))))))
```

For `a = b + 1`, `a² − a + 1 = b² + b + 1`, so `a⁶ − 1` has a primitive prime
divisor when `b ≥ 2`.

```agda
-- ... so for a ≥ 2, a⁶ − 1 has one exactly when a ≠ 2.
∃ppd₆⇔ : ∀ {a} → 1 < a → (∃[ r ] PrimitivePrimeDivisor a 6 r) ⇔ a ≢ 2
∃ppd₆⇔ {a} 1<a =
  mk⇔  (λ ∃r a≡2 → exceptional⇒∄ppd (inj₂ (inj₂ (a≡2 , refl))) ∃r)
       (exists a 1<a)
  where
  exists : ∀ a → 1 < a → a ≢ 2 → ∃[ r ] PrimitivePrimeDivisor a 6 r
  exists zero                 ()
  exists (suc zero)           (s≤s ())
  exists (suc (suc zero))     _ a≢2 = contradiction refl a≢2
  exists a@(suc b@(suc (suc _))) _ _  =
    let r , pr , r≢3 , r∣ = ∃prime≢3∣ {b} (s≤s (s≤s z≤n))
    in  r , ppd₆ pr r≢3 (subst (r ∣_) (sym Z≡) r∣)
    where
    Z≡ : a ^ 2 ∸ a + 1 ≡ b ^ 2 + b + 1
    Z≡ = trans  (cong (_+ 1) (^2∸ a))
                (solve 1  (λ b →  b :* (con 1 :+ b) :+ con 1
                                  := b :* (b :* con 1) :+ b :+ con 1)
                          refl b)
```

#### Zsigmondy's theorem for these exponents

```agda
-- For a ≥ 2 and n ∈ {1, 2, 3, 4, 6}, aⁿ − 1 has a primitive prime divisor
-- exactly when (a, n) is not exceptional.
zsigmondy-small : ∀ {a n} → 1 < a
  → n ≡ 1 ⊎ n ≡ 2 ⊎ n ≡ 3 ⊎ n ≡ 4 ⊎ n ≡ 6
  → (∃[ r ] PrimitivePrimeDivisor a n r) ⇔ (¬ Exceptional a n)
zsigmondy-small {a} 1<a n∈ =
  mk⇔ (λ ∃r exc → exceptional⇒∄ppd exc ∃r) (exists n∈)
  where
  exists : ∀ {n} → n ≡ 1 ⊎ n ≡ 2 ⊎ n ≡ 3 ⊎ n ≡ 4 ⊎ n ≡ 6
    → ¬ Exceptional a n → ∃[ r ] PrimitivePrimeDivisor a n r
  exists (inj₁ refl)                      ¬exc =
    ∃ppd₁⇔ .from (λ a≡2 → ¬exc (inj₁ (a≡2 , refl)))
  exists (inj₂ (inj₁ refl))               ¬exc =
    ∃ppd₂⇔ .from (λ pow → ¬exc (inj₂ (inj₁ (pow , refl))))
  exists (inj₂ (inj₂ (inj₁ refl)))        _    = ∃ppd₃ 1<a
  exists (inj₂ (inj₂ (inj₂ (inj₁ refl)))) _    = ∃ppd₄ 1<a
  exists (inj₂ (inj₂ (inj₂ (inj₂ refl)))) ¬exc =
    (∃ppd₆⇔ 1<a) .from (λ a≡2 → ¬exc (inj₂ (inj₂ (a≡2 , refl))))
```
