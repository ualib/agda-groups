---
layout: default
file: "src/Groups/Arithmetic/Examples/PrimitiveDivisors.lagda.md"
title: "Groups.Arithmetic.Examples.PrimitiveDivisors module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Primitive prime divisors, evaluated

This is the `Groups.Arithmetic.Examples.PrimitiveDivisors` module of the
agda-groups library.

It evaluates `Groups.Arithmetic.PrimitiveDivisors` and
`Groups.Arithmetic.SmallExponents`: the primitive prime divisors of
2ⁿ − 1 for n ≤ 12 and of 3ⁿ − 1 for n ≤ 7, listed by the decision; the
exceptions 2¹ − 1 = 1, 3² − 1 = 8 and 2⁶ − 1 = 63, which have none, by
the decision and by the theorems; the properties of the primitive prime
divisor 13 of 2¹² − 1; and the small exponents, with the primes their
proofs find.  Each evaluation is a named definition proved by `refl`, so
that `--profile=definitions` reports its time; a decision is applied with
`from-yes` or `from-no`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Arithmetic.Examples.PrimitiveDivisors where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.List.Base              using  ( [] ; _∷_ ; map )
open import Data.List.Relation.Unary.Any
                                        using  ( here )
open import Data.Nat.Base               using  ( suc ; _+_ ; _*_ ; _∸_ ; _^_
                                               ; _<_ ; z≤n ; s≤s ; z<s )
open import Data.Nat.Divisibility       using  ( _∣_ ; _∤_ ; divides ; _∣?_ )
open import Data.Nat.Primality          using  ( Prime ; prime? )
open import Data.Product.Base           using  ( _,_ ; proj₁ ; proj₂
                                               ; ∃-syntax )
open import Data.Sum.Base               using  ( inj₁ ; inj₂ )
open import Function.Bundles            using  ( Equivalence )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable  using  ( from-yes ; from-no )
open import Relation.Nullary.Negation   using  ( ¬_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Arithmetic.Basic   using  ( OrderModulo )
open import Groups.Arithmetic.PrimitiveDivisors
                                      using  ( PrimitivePrimeDivisor ; ppd?
                                             ; ∃ppd? ; ppds ; ∈ppds⇔
                                             ; ppd⇔order ; ppd-∣⇔ ; ppd≡1
                                             ; ppd∤n ; ppd-divisors )
open import Groups.Arithmetic.SmallExponents
                                      using  ( factor₂ ; factor₃ ; factor₄
                                             ; factor³⁺¹ ; factor₆ ; ∣∣⇒3 ; 9∤
                                             ; 4∤ ; ¬powerOf ; ∃prime≢3∣
                                             ; Exceptional ; exceptional⇒∄ppd
                                             ; ppd₁⇔ ; ∃ppd₁⇔ ; ppd₂ ; ∃ppd₂⇔
                                             ; ppd₃ ; ∃ppd₃ ; ppd₄ ; ∃ppd₄
                                             ; ppd₆ ; ∃ppd₆⇔ ; zsigmondy-small )
open import Groups.Sylow.PrimePowers  using  ( PowerOf )

open Equivalence using ( to ; from )
```
-->

#### Primes

```agda
private
  -- The primes 3 ...
  prime[3] : Prime 3
  prime[3] = from-yes (prime? 3)

  -- ... 5 ...
  prime[5] : Prime 5
  prime[5] = from-yes (prime? 5)

  -- ... 7 ...
  prime[7] : Prime 7
  prime[7] = from-yes (prime? 7)

  -- ... 13 ...
  prime[13] : Prime 13
  prime[13] = from-yes (prime? 13)

  -- ... and 31.
  prime[31] : Prime 31
  prime[31] = from-yes (prime? 31)
```

#### Primitive prime divisors

The primitive prime divisors of 2ⁿ − 1 for n = 1, ..., 12, and of 3ⁿ − 1
for n = 1, ..., 7, listed by the decision: none for 2¹ − 1 = 1,
3² − 1 = 8 and 2⁶ − 1 = 63, two for 2¹¹ − 1 = 2047 = 23 · 89, and one
otherwise.

```agda
-- The primitive prime divisors of 2ⁿ − 1, n = 1, ..., 12.
ppds-2ⁿ∸1 :  map  (ppds 2)
                   (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ 8 ∷ 9 ∷ 10 ∷ 11 ∷ 12 ∷ [])
             ≡  [] ∷ (3 ∷ []) ∷ (7 ∷ []) ∷ (5 ∷ []) ∷ (31 ∷ []) ∷ []
                ∷ (127 ∷ []) ∷ (17 ∷ []) ∷ (73 ∷ []) ∷ (11 ∷ [])
                ∷ (23 ∷ 89 ∷ []) ∷ (13 ∷ []) ∷ []
ppds-2ⁿ∸1 = refl

-- The primitive prime divisors of 3ⁿ − 1, n = 1, ..., 7.
ppds-3ⁿ∸1 :  map (ppds 3) (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ [])
             ≡  (2 ∷ []) ∷ [] ∷ (13 ∷ []) ∷ (5 ∷ []) ∷ (11 ∷ []) ∷ (7 ∷ [])
                ∷ (1093 ∷ []) ∷ []
ppds-3ⁿ∸1 = refl

-- 2¹ − 1 = 1 has no primitive prime divisor, by the decision ...
∄ppd-2-1 : ¬ (∃[ r ] PrimitivePrimeDivisor 2 1 r)
∄ppd-2-1 = from-no (∃ppd? 2 1)

-- ... nor 3² − 1 = 8 ...
∄ppd-3-2 : ¬ (∃[ r ] PrimitivePrimeDivisor 3 2 r)
∄ppd-3-2 = from-no (∃ppd? 3 2)

-- ... nor 2⁶ − 1 = 63.
∄ppd-2-6 : ¬ (∃[ r ] PrimitivePrimeDivisor 2 6 r)
∄ppd-2-6 = from-no (∃ppd? 2 6)

-- 13 is a primitive prime divisor of 2¹² − 1, by the decision ...
ppd-2-12-13 : PrimitivePrimeDivisor 2 12 13
ppd-2-12-13 = from-yes (ppd? 2 12 13)

-- 5 is a primitive prime divisor of 2⁴ − 1, by its place in the list.
ppd-2-4-5 : PrimitivePrimeDivisor 2 4 5
ppd-2-4-5 = ∈ppds⇔ .to (here refl)

-- So 2 has order 12 modulo 13 ...
ord₁₃2 : OrderModulo 2 12 13
ord₁₃2 = (ppd⇔order z<s) .to ppd-2-12-13 .proj₂

-- ... 13 divides 2²⁴ − 1, since 12 divides 24 ...
13∣2²⁴∸1 : 13 ∣ 2 ^ 24 ∸ 1
13∣2²⁴∸1 = (ppd-∣⇔ z<s ppd-2-12-13 24) .from (divides 2 refl)

-- ... 13 ≡ 1 (mod 12) ...
12∣13∸1 : 12 ∣ 13 ∸ 1
12∣13∸1 = ppd≡1 z<s ppd-2-12-13

-- ... and 13 does not divide 12.
13∤12 : 13 ∤ 12
13∤12 = ppd∤n z<s ppd-2-12-13

-- 7 divides 2³ − 1 and not 2¹ − 1, the one proper divisor of 3 to test.
ppd-2-3-7 : PrimitivePrimeDivisor 2 3 7
ppd-2-3-7 = ppd-divisors prime[7] z<s (divides 1 refl) proper
  where
  proper : ∀ {d} → d ∣ 3 → d < 3 → 7 ∤ 2 ^ d ∸ 1
  proper {0}  0∣ _ _  = from-no (0 ∣? 3) 0∣
  proper {1}  _  _    = from-no (7 ∣? 1)
  proper {2}  2∣ _ _  = from-no (2 ∣? 3) 2∣
  proper {suc (suc (suc _))} _ (s≤s (s≤s (s≤s ())))
```

#### The small exponents

```agda
-- The factors of 5² − 1 ...
5²∸1 : 5 ^ 2 ∸ 1 ≡ 4 * 6
5²∸1 = factor₂ 5

-- ... of 5³ − 1 ...
5³∸1 : 5 ^ 3 ∸ 1 ≡ 4 * 31
5³∸1 = factor₃ 5

-- ... of 5⁴ − 1 ...
5⁴∸1 : 5 ^ 4 ∸ 1 ≡ 24 * 26
5⁴∸1 = factor₄ 5

-- ... of 5³ + 1 ...
5³+1 : 5 ^ 3 + 1 ≡ 6 * 21
5³+1 = factor³⁺¹ 5

-- ... and of 5⁶ − 1.
5⁶∸1 : 5 ^ 6 ∸ 1 ≡ 124 * (6 * 21)
5⁶∸1 = factor₆ 5

-- A prime that divides 4 − 1 and 4² + 4 + 1 = 21 is 3.
∣∣⇒3-4 : ∀ {r} → Prime r → r ∣ 3 → r ∣ 21 → r ≡ 3
∣∣⇒3-4 = ∣∣⇒3 4

-- 9 does not divide 4² + 4 + 1 = 21 ...
9∤21 : 9 ∤ 21
9∤21 = 9∤ 4

-- ... nor 4 divide 5² + 1 = 26.
4∤26 : 4 ∤ 26
4∤26 = 4∤ 5

-- 21 is not a power of 3, since 3 < 21 and 9 ∤ 21.
21-not-3ᵏ : ¬ PowerOf 3 21
21-not-3ᵏ = ¬powerOf (s≤s (s≤s (s≤s (s≤s z≤n)))) (9∤ 4)

-- 4² + 4 + 1 = 21 has the prime divisor 7, other than 3.
∃prime≢3∣21 : ∃prime≢3∣ {4} (s≤s (s≤s z≤n)) .proj₁ ≡ 7
∃prime≢3∣21 = refl

-- (3, 2) is exceptional, since 3 + 1 = 2², and 3² − 1 has no primitive
-- prime divisor, by the theorem as by the decision.
∄ppd-3-2′ : ¬ (∃[ r ] PrimitivePrimeDivisor 3 2 r)
∄ppd-3-2′ = exceptional⇒∄ppd (inj₂ (inj₁ ((2 , refl) , refl)))

-- n = 1: 3 is a primitive prime divisor of 4 − 1 ...
ppd-4-1-3 : PrimitivePrimeDivisor 4 1 3
ppd-4-1-3 = ppd₁⇔ .from (prime[3] , divides 1 refl)

-- ... and 2 − 1 has none.
∄ppd-2-1′ : ¬ (∃[ r ] PrimitivePrimeDivisor 2 1 r)
∄ppd-2-1′ ∃r = (∃ppd₁⇔ (s≤s (s≤s z≤n))) .to ∃r refl

-- n = 2: 3 divides 5 + 1, so it is a primitive prime divisor of 5² − 1 ...
ppd-5-2-3 : PrimitivePrimeDivisor 5 2 3
ppd-5-2-3 = ppd₂ prime[3] (λ ()) (divides 2 refl)

-- ... and 7² − 1 has none, since 7 + 1 = 2³.
∄ppd-7-2 : ¬ (∃[ r ] PrimitivePrimeDivisor 7 2 r)
∄ppd-7-2 ∃r = (∃ppd₂⇔ (s≤s (s≤s z≤n))) .to ∃r (3 , refl)

-- n = 3: 31 = 5² + 5 + 1 is a primitive prime divisor of 5³ − 1 ...
ppd-5-3-31 : PrimitivePrimeDivisor 5 3 31
ppd-5-3-31 = ppd₃ prime[31] (λ ()) (divides 1 refl)

-- ... and the proof of existence finds it.
∃ppd₃-5 : ∃ppd₃ {5} (s≤s (s≤s z≤n)) .proj₁ ≡ 31
∃ppd₃-5 = refl

-- n = 4: 5 divides 3² + 1 = 10, so it is a primitive prime divisor of
-- 3⁴ − 1 ...
ppd-3-4-5 : PrimitivePrimeDivisor 3 4 5
ppd-3-4-5 = ppd₄ prime[5] (λ ()) (divides 2 refl)

-- ... and the proof of existence finds it.
∃ppd₄-3 : ∃ppd₄ {3} (s≤s (s≤s z≤n)) .proj₁ ≡ 5
∃ppd₄-3 = refl

-- n = 6: 7 = 3² − 3 + 1 is a primitive prime divisor of 3⁶ − 1 ...
ppd-3-6-7 : PrimitivePrimeDivisor 3 6 7
ppd-3-6-7 = ppd₆ prime[7] (λ ()) (divides 1 refl)

-- ... the proof of existence finds it ...
∃ppd₆-3 : (∃ppd₆⇔ {3} (s≤s (s≤s z≤n))) .from (λ ()) .proj₁ ≡ 7
∃ppd₆-3 = refl

-- ... and 2⁶ − 1 has none.
∄ppd-2-6′ : ¬ (∃[ r ] PrimitivePrimeDivisor 2 6 r)
∄ppd-2-6′ ∃r = (∃ppd₆⇔ (s≤s (s≤s z≤n))) .to ∃r refl

-- (2, 4) is not exceptional ...
¬exc-2-4 : ¬ Exceptional 2 4
¬exc-2-4 (inj₁ (_ , ()))
¬exc-2-4 (inj₂ (inj₁ (_ , ())))
¬exc-2-4 (inj₂ (inj₂ (_ , ())))

-- ... so by Zsigmondy's theorem for the small exponents 2⁴ − 1 = 15 has a
-- primitive prime divisor, which the proof finds: 5.
zsigmondy-2-4 :
  (zsigmondy-small {2} {4} (s≤s (s≤s z≤n)) (inj₂ (inj₂ (inj₂ (inj₁ refl)))))
    .from ¬exc-2-4 .proj₁ ≡ 5
zsigmondy-2-4 = refl
```
