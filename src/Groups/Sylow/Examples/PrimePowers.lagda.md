---
layout: default
file: "src/Groups/Sylow/Examples/PrimePowers.lagda.md"
title: "Groups.Sylow.Examples.PrimePowers module"
date: "2026-12-08"
author: "the agda-groups development team"
---

### Powers of a prime, evaluated

This is the `Groups.Sylow.Examples.PrimePowers` module of the
agda-groups library.

It applies each public lemma of `Groups.Sylow.PrimePowers` to small numbers,
with `p = 2` and `p = 3`, and checks by `refl` what the lemma returns: the
exponent `j` of a divisor `pʲ` of `pᵏ`, and the quotient of each divisibility it
proves.  Agda computes the exponent by running the proof, which decides at each
step whether `p` divides the divisor.  Each check is a named definition, so that
`--profile=definitions` reports its time.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Sylow.Examples.PrimePowers where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base              using  ( true ; false )
open import Data.List.Base              using  ( [] ; _∷_ )
open import Data.Nat.Base               using  ( z≤n ; s≤s )
open import Data.Nat.Coprimality        using  ( Coprime )
open import Data.Nat.Divisibility       using  ( _∣_ ; _∣?_ ; divides
                                               ; quotient )
open import Data.Nat.Primality          using  ( Prime ; prime? ; prime[2] )
open import Data.Product.Base           using  ( _,_ ; proj₁ )
open import Function.Bundles            using  ( Equivalence )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable  using  ( does ; from-yes ; from-no )
open import Relation.Nullary.Negation   using  ( ¬_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Sylow.PrimePowers  using  ( PowerOf ; ¬powerOf ; ∤⇒coprime
                                             ; ∣p^k⇒≡p^j ; ∣p^k⇔≡p^j
                                             ; ∣-powerOf ; powerOf∧≢1⇒p∣
                                             ; powerOf⇔∣p^n ; powerOf? )
```
-->

#### Powers of 2 and 3

`8 = 2³` and `27 = 3³`, as `PowerOf`; 3 is prime, which agda-stdlib's `prime?`
decides.  `powerOf?` decides that 1, 8 and 32 are powers of 2, that 12 and 0 are
not, and that 27 is a power of 3 and 18 is not, each by one test of divisibility
(`n ∣ pⁿ`, `powerOf⇔∣p^n`), whose quotient for `n = 8` is `2⁸/8 = 32`.  And 21
is not a power of 3, since `3 < 21` and 9 does not divide 21 (`¬powerOf`).

```agda
module Prime-powers where

  -- 3 is prime.
  prime[3] : Prime 3
  prime[3] = from-yes (prime? 3)

  -- 8 = 2³ ...
  8≡2³ : PowerOf 2 8
  8≡2³ = 3 , refl

  -- ... and 27 = 3³.
  27≡3³ : PowerOf 3 27
  27≡3³ = 3 , refl

  -- Which numbers are powers of 2, and of 3.
  decisions :  does (powerOf? prime[2] 1) ∷ does (powerOf? prime[2] 8)
               ∷ does (powerOf? prime[2] 32) ∷ does (powerOf? prime[2] 12)
               ∷ does (powerOf? prime[2] 0) ∷ does (powerOf? prime[3] 27)
               ∷ does (powerOf? prime[3] 18) ∷ []
            ≡  true ∷ true ∷ true ∷ false ∷ false ∷ true ∷ false ∷ []
  decisions = refl

  -- 8 = 2³ divides 2⁸, with quotient 32.
  8∣2⁸ : quotient (Equivalence.to (powerOf⇔∣p^n prime[2] 8) 8≡2³) ≡ 32
  8∣2⁸ = refl

  -- The exponent that the decision finds for 32 = 2⁵.
  32≡2⁵ : proj₁ (from-yes (powerOf? prime[2] 32)) ≡ 5
  32≡2⁵ = refl

  -- 21 is not a power of 3, since 3 < 21 and 9 ∤ 21.
  21-not-3ᵏ : ¬ PowerOf 3 21
  21-not-3ᵏ = ¬powerOf (s≤s (s≤s (s≤s (s≤s z≤n)))) (from-no (9 ∣? 21))
```

#### The divisors of a prime power

4 divides `8 = 2³`, so it is `2ʲ` with `j ≤ 3`, and the proof finds `j = 2`;
conversely `2²` divides `2³` with quotient 2.  9 divides `27 = 3³`, so it is a
power of 3 by `∣-powerOf`, namely `3²`.  2 divides the power 8 of 2, which is
not 1, with quotient 4.  3 does not divide 4, so 4 is prime to 3.

```agda
module Prime-power-divisors where
  open Prime-powers using ( prime[3] ; 8≡2³ ; 27≡3³ )

  -- 4 ∣ 8 gives 4 = 2ʲ with j = 2.
  4≡2² : proj₁ (∣p^k⇒≡p^j prime[2] 3 {4} (divides 2 refl)) ≡ 2
  4≡2² = refl

  -- 2² ∣ 2³, with quotient 2.
  2²∣2³ : quotient (Equivalence.from (∣p^k⇔≡p^j prime[2] 3 {4})
                                     (2 , s≤s (s≤s z≤n) , refl)) ≡ 2
  2²∣2³ = refl

  -- 9 ∣ 27, so 9 is a power of 3, with exponent 2.
  9≡3² : proj₁ (∣-powerOf prime[3] {9} 27≡3³ (divides 3 refl)) ≡ 2
  9≡3² = refl

  -- 2 divides the power 8 of 2, with quotient 4.
  2∣8 : quotient (powerOf∧≢1⇒p∣ prime[2] 8≡2³ (λ ())) ≡ 4
  2∣8 = refl

  -- 3 does not divide 4, so 4 is prime to 3.
  4⊥3 : Coprime 4 3
  4⊥3 = ∤⇒coprime prime[3] (from-no (3 ∣? 4))
```
