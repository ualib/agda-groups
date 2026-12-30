---
layout: default
file: "src/Groups/Subgroups/Examples/Cyclic.lagda.md"
title: "Groups.Subgroups.Examples.Cyclic module"
date: "2026-12-07"
author: "the agda-groups development team"
---

### Cyclic subgroups and the orders of elements, evaluated

This is the `Groups.Subgroups.Examples.Cyclic` module of the agda-groups
library.

It evaluates the orders of elements and the cyclic subgroups of
`Groups.Subgroups.Cyclic` on `S₃` and `A₅` (`Groups.Examples.Small`), and
applies each of the module's theorems.  Each check is a named definition proved
by `refl`, or by a theorem whose instance Agda reduces to numbers, so that
`--profile=definitions` reports its time.  The groups' equality is agda-stdlib's
`_≡_` on `Fin n`, so a power that is 1 is proved by `refl`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Subgroups.Examples.Cyclic where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base                using  ( Fin )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F ; 4F ; 5F )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Nat.Base                using  ( _<_ ; _≤_ ; s≤s ; z≤n )
open import Data.Nat.Divisibility        using  ( _∣_ )
open import Data.Nat.Primality           using  ( prime? )
open import Data.Product.Base            using  ( proj₁ )
open import Function.Bundles             using  ( Equivalence )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( from-yes )
open import Relation.Unary               using  ( _∈_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Alternating5
                                        using  ( a5 ; a5-s ; a5-t ; a5-v₁ )
open import Groups.Examples.Small.Symmetric3
                                        using  ( s3 )
open import Groups.Subgroups.Basic      using  ( module Subgroups )
open import Groups.Subgroups.Cyclic     using  ( module Cyclic )
open import Groups.Subgroups.Notions    using  ( module Notions )

open Equivalence using ( to ; from )
```
-->

#### S₃

In `S₃`, encoded as `e`, `r`, `r²`, `s`, `rs`, `r²s` on 0 to 5 (in
agda-algebras' table, `r r = r²`, `r r² = e`, and each reflection squared is
`e`), the orders of the six elements are 1, 3, 3, 2, 2, 2: the acceptance check
of the issue.  `⟨r⟩` and `⟨s⟩` have orders 3 and 2.

```agda
module S₃-orders where
  open Subgroups s3  using  ( set ; ∣_∣ )
  open Notions s3    using  ( _^ⁿ_ )
  open Cyclic s3     using  ( cyclic ; ord ; 0<ord ; ^ord≈ε ; ord-least
                            ; ^ⁿ∈cyclic ; cyclic≐powers ; powers-distinct
                            ; ∣cyclic∣≡ord ; ord∣∣G∣ ; ^≈ε⇔ord∣ ; ^∣G∣≈ε
                            ; ord≡1⇔ ; ord≡prime )

  -- The orders of e, r, r², s, rs and r²s.
  orders : ord 0F ∷ ord 1F ∷ ord 2F ∷ ord 3F ∷ ord 4F ∷ ord 5F ∷ []
         ≡ 1 ∷ 3 ∷ 3 ∷ 2 ∷ 2 ∷ 2 ∷ []
  orders = refl

  -- |⟨r⟩| = 3 and |⟨s⟩| = 2.
  cyclic-orders : ∣ cyclic 1F ∣ ∷ ∣ cyclic 3F ∣ ∷ [] ≡ 3 ∷ 2 ∷ []
  cyclic-orders = refl
```

The theorems, applied to `r`, of order 3, and to `s`, of order 2: the order of
`r` is positive and `r³ = e`; `r³ = e` bounds the order by 3; `r²` lies in
`⟨r⟩`, as the power `r²` below the order; a power below the order names one
exponent; `|⟨r⟩| = 3`, the order of `r`, which divides 6; `s⁴ = e`, so the order
of `s` divides 4; `r⁶ = e`; `e` has order 1; and `r ≠ e` with `r³ = e` has the
prime order 3.

```agda
  -- The order of r is positive ...
  0<ord-r : 0 < ord 1F
  0<ord-r = 0<ord 1F

  -- ... and r raised to it is e.
  r³≡e : 1F ^ⁿ 3 ≡ 0F
  r³≡e = ^ord≈ε 1F

  -- r³ = e bounds the order of r by 3.
  ord-r≤3 : ord 1F ≤ 3
  ord-r≤3 = ord-least 1F (s≤s z≤n) refl

  -- r² lies in ⟨r⟩ ...
  r²∈⟨r⟩ : 2F ∈ set (cyclic 1F)
  r²∈⟨r⟩ = ^ⁿ∈cyclic 1F 2

  -- ... as the power r² below the order.
  r²-exponent : proj₁ (proj₁ (cyclic≐powers 1F) r²∈⟨r⟩) ≡ 2F
  r²-exponent = refl

  -- r² = r² names the exponent 2 once.
  one-exponent : _≡_ {A = Fin (ord 1F)} 2F 2F
  one-exponent = powers-distinct 1F refl

  -- |⟨r⟩| is the order of r, 3 ...
  ∣⟨r⟩∣≡3 : 3 ≡ 3
  ∣⟨r⟩∣≡3 = ∣cyclic∣≡ord 1F

  -- ... which divides |S₃| = 6.
  3∣6 : 3 ∣ 6
  3∣6 = ord∣∣G∣ 1F

  -- s⁴ = e, so the order of s divides 4.
  2∣4 : 2 ∣ 4
  2∣4 = to (^≈ε⇔ord∣ 3F 4) refl

  -- r⁶ = e.
  r⁶≡e : 1F ^ⁿ 6 ≡ 0F
  r⁶≡e = ^∣G∣≈ε 1F

  -- e has order 1.
  ord-e : ord 0F ≡ 1
  ord-e = from (ord≡1⇔ 0F) refl

  -- r ≠ e and r³ = e: r has order 3.
  ord-r : ord 1F ≡ 3
  ord-r = ord≡prime 1F (from-yes (prime? 3)) refl (λ ())
```

#### A₅

`A₅`'s generators `s = (0 1 2 3 4)` and `t = (0 1 2)`, and the double
transposition `v₁`, have orders 5, 3 and 2, and `⟨s⟩` has order 5.

```agda
module A₅-orders where
  open Subgroups a5  using  ( ∣_∣ )
  open Cyclic a5     using  ( cyclic ; ord )

  -- The orders of s, t and v₁.
  orders : ord a5-s ∷ ord a5-t ∷ ord a5-v₁ ∷ [] ≡ 5 ∷ 3 ∷ 2 ∷ []
  orders = refl

  -- |⟨s⟩| = 5.
  ∣⟨s⟩∣ : ∣ cyclic a5-s ∣ ≡ 5
  ∣⟨s⟩∣ = refl
```
