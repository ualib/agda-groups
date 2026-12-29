---
layout: default
file: "src/Groups/Arithmetic/Examples/Fermat.lagda.md"
title: "Groups.Arithmetic.Examples.Fermat module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Orders modulo a prime and Fermat's little theorem, evaluated

This is the `Groups.Arithmetic.Examples.Fermat` module of the agda-groups
library.

It evaluates `Groups.Arithmetic.Basic`, `Groups.Tables.Units`,
`Groups.Tables.PrimeFieldUnits` and `Groups.Arithmetic.Fermat`: the prime
divisors of 91 and of 12 that the proofs find; the identity for `2⁵ − 1` and the
divisor `2² − 1` of `2⁶ − 1`; the order of 2 modulo 7, given and found by the
search; the group of units `U(ℤ/7)`, of order 6, with the residues and products
of its elements, the inverse of 3, which Bézout's identity gives, the group laws
at 3 and 4, and the powers of 3, which run through `U(ℤ/7)`; Fermat's little
theorem for 7, with the orders of 3 and 2 modulo 7, and the order of 3 modulo 7
as the order of `[3]` in `U(ℤ/7)`; and the isomorphism of `U(ℤ/7)` with the
units of the field `ℤ/7`, at its six elements and at products of them.  Each is
a named definition, so that `--profile=definitions` reports its time: a value is
proved by `refl`, or by the lemma that gives it, and the theorems and the laws
are applied at numerals.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Arithmetic.Examples.Fermat where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base               using  ( Fin ; toℕ )
open import Data.Fin.Patterns           using  ( 1F ; 2F ; 3F ; 4F ; 5F ; 6F )
open import Data.List.Base              using  ( [] ; _∷_ ; map ; allFin )
open import Data.Nat.Base               using  ( suc ; _+_ ; _*_ ; _∸_ ; _^_
                                               ; _%_ ; _<_ ; z≤n ; s≤s ; z<s )
open import Data.Nat.Divisibility       using  ( _∣_ ; _∤_ ; divides ; _∣?_ )
open import Data.Nat.Primality          using  ( Prime ; prime? )
open import Data.Nat.Properties         using  ( _<?_ )
open import Data.Product.Base           using  ( _,_ ; proj₁ ; proj₂ )
open import Function.Bundles            using  ( _⇔_ ; Equivalence )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable  using  ( from-yes ; from-no )

-- Imports from agda-algebras --------------------------------------------------
open import Setoid.Homomorphisms.Basic         using  ( IsHom )
open import Setoid.Homomorphisms.Isomorphisms  using  ( _≅_ )

-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic              using  ( FinField )
open import Fields.PrimeField         using  ( primeField )
open import Groups.Arithmetic.Basic   using  ( ∃prime∣ ; ∃prime≢∣ ; ^∸1-+
                                             ; ^∸1∣^∸1 ; ∣^∸1-+⇔ ; OrderModulo
                                             ; order-∣⇔ ; order-unique
                                             ; ∣⇒∃order )
open import Groups.Arithmetic.Fermat  using  ( fermat ; fermat-∤ ; ∃order
                                             ; order∣p∸1 ; orderModulo-ord )
open import Groups.Finite.Group       using  ( FiniteGroup )
open import Groups.Subgroups.Cyclic   using  ( module Cyclic )
open import Groups.Subgroups.Notions  using  ( module Notions )
open import Groups.Sylow.PrimePowers  using  ( powerOf? )
open import Groups.Tables.Basic       using  ( FinGroup )
open import Groups.Tables.Cyclic      using  ( _*ₘ_ )
open import Groups.Tables.PrimeFieldUnits
                                      using  ( toUnit ; fromUnit ; toℕ-toUnit
                                             ; residue-fromUnit ; toUnitᶠ
                                             ; fromUnitᶠ ; toUnit-∙
                                             ; toUnit-fromUnit ; fromUnit-toUnit
                                             ; toUnit-isHom ; fromUnit-isHom
                                             ; U≅units )
open import Groups.Tables.Units       using  ( module Units )

open Equivalence using ( from )
```
-->

#### Primes

```agda
private
  -- The prime 2 ...
  prime[2] : Prime 2
  prime[2] = from-yes (prime? 2)

  -- ... and the prime 7.
  prime[7] : Prime 7
  prime[7] = from-yes (prime? 7)

-- 91 = 7 · 13 has the prime divisor 7, the first of its factorization ...
∃prime∣91 : ∃prime∣ {91} (s≤s (s≤s z≤n)) .proj₁ ≡ 7
∃prime∣91 = refl

-- ... and 12 = 2² · 3, not a power of 2, has the prime divisor 3.
∃prime≢∣12 : ∃prime≢∣ prime[2] z<s (from-no (powerOf? prime[2] 12)) .proj₁ ≡ 3
∃prime≢∣12 = refl
```

#### Powers less one, and the order of a modulo m

```agda
-- 2⁵ − 1 = 2² (2³ − 1) + (2² − 1): 31 = 4 · 7 + 3.
2⁵∸1 : 2 ^ 5 ∸ 1 ≡ 2 ^ 2 * (2 ^ 3 ∸ 1) + (2 ^ 2 ∸ 1)
2⁵∸1 = ^∸1-+ 2 3 2

-- 2² − 1 = 3 divides 2⁶ − 1 = 63.
3∣63 : 2 ^ 2 ∸ 1 ∣ 2 ^ 6 ∸ 1
3∣63 = ^∸1∣^∸1 2 {2} {6} (divides 3 refl)

-- 7 divides 2³ − 1, so it divides 2³⁺ᵏ − 1 exactly when it divides 2ᵏ − 1.
7∣2³⁺ᵏ∸1⇔ : ∀ k → 7 ∣ 2 ^ (3 + k) ∸ 1 ⇔ 7 ∣ 2 ^ k ∸ 1
7∣2³⁺ᵏ∸1⇔ k = ∣^∸1-+⇔ 2 3 k (divides 1 refl)

-- 2 has order 3 modulo 7.
ord₇2 : OrderModulo 2 3 7
ord₇2 = record
  { positive  = z<s
  ; divisor   = divides 1 refl
  ; least     = λ  { {0} () _
                   ; {1} _ _ → from-no (7 ∣? 1)
                   ; {2} _ _ → from-no (7 ∣? 3)
                   ; {suc (suc (suc _))} _ (s≤s (s≤s (s≤s ()))) }
  }

-- So 7 divides 2⁹ − 1, since 3 divides 9 ...
7∣2⁹∸1 : 7 ∣ 2 ^ 9 ∸ 1
7∣2⁹∸1 = (order-∣⇔ ord₇2 9) .from (divides 3 refl)

-- ... the order is unique ...
ord₇2-unique : ∀ {n} → OrderModulo 2 n 7 → n ≡ 3
ord₇2-unique o = order-unique o ord₇2

-- ... and the search from 2⁶ − 1 = 9 · 7 finds it.
∣⇒∃order-2-7 : ∣⇒∃order {2} {6} {7} z<s (divides 9 refl) .proj₁ ≡ 3
∣⇒∃order-2-7 = refl
```

#### The group of units U(ℤ/7), and Fermat's little theorem

<!--
```agda
open Units prime[7] using  ( residue ; residue<p ; p∤residue
                           ; residue-injective ; residueₘ ; toℕ-residueₘ
                           ; residueₘ-injective ; residueₘ-·ᵤ ; fromResidue
                           ; residue-fromResidue ; [_]ᵤ ; residue-[]ᵤ ; _·ᵤ_
                           ; residue-·ᵤ ; 1ᵤ ; residue-1ᵤ ; ∃inverse ; _⁻¹ᵤ
                           ; ·ᵤ-assoc ; ·ᵤ-comm ; ·ᵤ-identityˡ ; ·ᵤ-identityʳ
                           ; ·ᵤ-inverseˡ ; ·ᵤ-inverseʳ ; units ; U ; ∣U∣≡p∸1
                           ; residue-^ⁿ )
open Notions U using ( _^ⁿ_ )
open Cyclic U using ( ord )

-- The class of 3 modulo 7.
[3] : Fin (7 ∸ 1)
[3] = [ 3 ]ᵤ (from-no (7 ∣? 3))
```
-->

```agda
-- U(ℤ/7) has order 6.
∣U₇∣ : FiniteGroup.order U ≡ 6
∣U₇∣ = ∣U∣≡p∸1

-- U(ℤ/7) is a group on Fin 6.
units₇ : FinGroup.n units ≡ 6
units₇ = refl

-- The class of 3 has the residue 3 ...
residue-[3] : residue [3] ≡ 3
residue-[3] = residue-[]ᵤ 3 (from-no (7 ∣? 3))

-- ... and so does the class of 10, so the two are equal.
[10]≡[3] : [ 10 ]ᵤ (from-no (7 ∣? 10)) ≡ [3]
[10]≡[3] = residue-injective refl

-- In Fin 7 the residue of [3] is 3 ...
residueₘ-[3] : residueₘ [3] ≡ 3F
residueₘ-[3] = refl

-- ... of value 3 ...
toℕ-residueₘ-[3] : toℕ (residueₘ [3]) ≡ 3
toℕ-residueₘ-[3] = toℕ-residueₘ [3]

-- ... which determines the element too.
[10]≡[3]ₘ : [ 10 ]ᵤ (from-no (7 ∣? 10)) ≡ [3]
[10]≡[3]ₘ = residueₘ-injective refl

-- The element of residue 4 ...
[4] : Fin (7 ∸ 1)
[4] = fromResidue 4 z<s (from-yes (4 <? 7))

-- ... has the residue 4 ...
residue-[4] : residue [4] ≡ 4
residue-[4] = residue-fromResidue 4 z<s (from-yes (4 <? 7))

-- ... which is less than 7 ...
residue-[4]<7 : residue [4] < 7
residue-[4]<7 = residue<p [4]

-- ... so 7 does not divide it.
7∤residue-[4] : 7 ∤ residue [4]
7∤residue-[4] = p∤residue [4]

-- The residue of the product of 3 and 4 is 12 % 7 = 5 ...
residue-3·4 : residue ([3] ·ᵤ [4]) ≡ 5
residue-3·4 = residue-·ᵤ [3] [4]

-- ... which is 3 · 4 modulo 7, the product in Fin 7 ...
residueₘ-3·4 : residueₘ ([3] ·ᵤ [4]) ≡ 3F *ₘ 4F
residueₘ-3·4 = residueₘ-·ᵤ [3] [4]

-- ... and the residue of 1 is 1.
residue-1 : residue 1ᵤ ≡ 1
residue-1 = residue-1ᵤ

-- Bézout's identity gives an inverse u of 3 modulo 7: 3 u ≡ 1 (mod 7) ...
3u≡1 : (∃inverse 3 (from-no (7 ∣? 3)) .proj₁ * 3) % 7 ≡ 1
3u≡1 = ∃inverse 3 (from-no (7 ∣? 3)) .proj₂

-- ... and the inverse of 3 in U(ℤ/7) has the residue 5.
3⁻¹≡5 : residue ([3] ⁻¹ᵤ) ≡ 5
3⁻¹≡5 = refl

-- The group laws at 3 and 4: multiplication is associative ...
assoc-3-4-3 : ([3] ·ᵤ [4]) ·ᵤ [3] ≡ [3] ·ᵤ ([4] ·ᵤ [3])
assoc-3-4-3 = ·ᵤ-assoc [3] [4] [3]

-- ... and commutative ...
comm-3-4 : [3] ·ᵤ [4] ≡ [4] ·ᵤ [3]
comm-3-4 = ·ᵤ-comm [3] [4]

-- ... 1 is an identity on the left ...
1·3 : 1ᵤ ·ᵤ [3] ≡ [3]
1·3 = ·ᵤ-identityˡ [3]

-- ... and on the right ...
3·1 : [3] ·ᵤ 1ᵤ ≡ [3]
3·1 = ·ᵤ-identityʳ [3]

-- ... and the inverse is an inverse on the left ...
3⁻¹·3 : [3] ⁻¹ᵤ ·ᵤ [3] ≡ 1ᵤ
3⁻¹·3 = ·ᵤ-inverseˡ [3]

-- ... and on the right.
3·3⁻¹ : [3] ·ᵤ [3] ⁻¹ᵤ ≡ 1ᵤ
3·3⁻¹ = ·ᵤ-inverseʳ [3]

-- The powers 3⁰, ..., 3⁶ modulo 7: 3 generates U(ℤ/7).
powers-of-3 : map (λ k → residue ([3] ^ⁿ k)) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ [])
            ≡ 1 ∷ 3 ∷ 2 ∷ 6 ∷ 4 ∷ 5 ∷ 1 ∷ []
powers-of-3 = refl

-- The residue of 3⁴ is 3⁴ % 7 = 4.
residue-3⁴ : residue ([3] ^ⁿ 4) ≡ 4
residue-3⁴ = residue-^ⁿ 3 (from-no (7 ∣? 3)) 4

-- Fermat's little theorem for 7: 7 divides 3⁷ − 3 ...
7∣3⁷∸3 : 7 ∣ 3 ^ 7 ∸ 3
7∣3⁷∸3 = fermat 3 prime[7]

-- ... and 3⁶ − 1.
7∣3⁶∸1 : 7 ∣ 3 ^ 6 ∸ 1
7∣3⁶∸1 = fermat-∤ prime[7] (from-no (7 ∣? 3))

-- 3 has order 6 modulo 7 ...
∃order-3 : ∃order prime[7] (from-no (7 ∣? 3)) .proj₁ ≡ 6
∃order-3 = refl

-- ... and 2 has order 3 ...
∃order-2 : ∃order prime[7] (from-no (7 ∣? 2)) .proj₁ ≡ 3
∃order-2 = refl

-- ... which divides 7 − 1.
3∣6 : 3 ∣ 7 ∸ 1
3∣6 = order∣p∸1 prime[7] ord₇2

-- The order of [3] in U(ℤ/7) is the order of 3 modulo 7 ...
ord[3] : OrderModulo 3 (ord [3]) 7
ord[3] = orderModulo-ord prime[7] (from-no (7 ∣? 3))

-- ... which is 6.
ord[3]≡6 : ord [3] ≡ 6
ord[3]≡6 = order-unique ord[3] (∃order prime[7] (from-no (7 ∣? 3)) .proj₂)
```

#### U(ℤ/7) and the units of the field ℤ/7

The element `i` of `U(ℤ/7)` goes to the element `i + 1` of the field
`ℤ/7`, so `[3]` goes to 3, and `[3] [3]`, whose residue is `9 % 7 = 2`,
goes to 2, the product of 3 and 3 in the field.

```agda
private
  -- The field ℤ/7.
  𝔽₇ : FinField
  𝔽₇ = primeField 7 prime[7]

-- The six elements of U(ℤ/7) go to 1, 2, 3, 4, 5 and 6 ...
toUnit-table : map (λ i → proj₁ (toUnit prime[7] i)) (allFin 6)
             ≡ 1F ∷ 2F ∷ 3F ∷ 4F ∷ 5F ∷ 6F ∷ []
toUnit-table = refl

-- ... so [3] goes to 3 ...
toUnit-[3] : proj₁ (toUnit prime[7] [3]) ≡ 3F
toUnit-[3] = refl

-- ... and [3] [3] to 2 ...
toUnit-[3][3] : proj₁ (toUnit prime[7] ([3] ·ᵤ [3])) ≡ 2F
toUnit-[3][3] = refl

-- ... which is 3 · 3 in the field, as the product law says.
toUnit-∙-[3][3] : proj₁ (toUnit prime[7] ([3] ·ᵤ [3])) ≡ 3F *ₘ 3F
toUnit-∙-[3][3] = toUnit-∙ prime[7] [3] [3]

-- The value of the image of [4] is the residue 4.
toℕ-toUnit-[4] : toℕ (proj₁ (toUnit prime[7] [4])) ≡ 4
toℕ-toUnit-[4] = toℕ-toUnit prime[7] [4]

-- From [3] to the field and back is [3] ...
fromUnit-toUnit-[3] : fromUnit prime[7] (toUnit prime[7] [3]) ≡ [3]
fromUnit-toUnit-[3] = refl

-- ... as it is at every element.
fromUnit-toUnit₇ : ∀ i → fromUnit prime[7] (toUnit prime[7] i) ≡ i
fromUnit-toUnit₇ = fromUnit-toUnit prime[7]

private
  -- 5 as a unit of the field.
  5ᶠ : FinField.Unit 𝔽₇
  5ᶠ = 5F , λ ()

-- 5 in the field comes back as the element of residue 5 ...
residue-fromUnit-5 : residue (fromUnit prime[7] 5ᶠ) ≡ 5
residue-fromUnit-5 = residue-fromUnit prime[7] 5ᶠ

-- ... which goes to 5 again.
toUnit-fromUnit-5 : proj₁ (toUnit prime[7] (fromUnit prime[7] 5ᶠ)) ≡ 5F
toUnit-fromUnit-5 = toUnit-fromUnit prime[7] 5ᶠ

-- U(ℤ/7) is isomorphic to the multiplicative group of the field ℤ/7.
U₇≅units : FiniteGroup.algebra U ≅ FiniteGroup.algebra (FinField.units 𝔽₇)
U₇≅units = U≅units prime[7]

-- Its two maps are i ↦ i + 1 ...
U₇≅units-to : proj₁ (_≅_.to U₇≅units) ≡ toUnitᶠ prime[7]
U₇≅units-to = refl

-- ... and x ↦ x − 1 ...
U₇≅units-from : proj₁ (_≅_.from U₇≅units) ≡ fromUnitᶠ prime[7]
U₇≅units-from = refl

-- ... the first a homomorphism ...
toUnit₇-isHom : IsHom  (FiniteGroup.algebra U)
                       (FiniteGroup.algebra (FinField.units 𝔽₇))
                       (toUnitᶠ prime[7])
toUnit₇-isHom = toUnit-isHom prime[7]

-- ... and so the second.
fromUnit₇-isHom : IsHom  (FiniteGroup.algebra (FinField.units 𝔽₇))
                         (FiniteGroup.algebra U) (fromUnitᶠ prime[7])
fromUnit₇-isHom = fromUnit-isHom prime[7]
```
