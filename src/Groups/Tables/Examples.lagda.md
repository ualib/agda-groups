---
layout: default
file: "src/Groups/Tables/Examples.lagda.md"
title: "Groups.Tables.Examples module"
date: "2026-11-27"
author: "the agda-groups development team"
---

### Groups on Fin n, evaluated

This is the `Groups.Tables.Examples` module of the agda-groups library.

It evaluates the constructions of `Groups.Tables.Basic`,
`Groups.Tables.TableGroup`, `Groups.Tables.Cyclic` and
`Groups.Tables.Retabulation`: the orders of the Agda Universal Algebra Library's
example groups as finite groups (`Groups.Examples.Small`); `S₃` built by that
library's `TableGroupBuilder` from its action on three points, with the
rotations `A₃` as a Boolean subgroup; the cyclic groups `ℤ/n`, against that
library's tables of `ℤ/3` and `ℤ/6`; multiplication modulo `n`, at `n` equal to
7, 6 and 1; and `A₃` inside `S₃`, re-tabulated, which is `ℤ/3` table for table.
Each value is a named definition proved by `refl`, so that Agda computes both
sides while it checks the module and `--profile=definitions` reports the time of
each; a decision is checked by its Boolean, `does`.  The laws of multiplication
modulo `n` are applied at numerals as well, beside the values of their two
sides.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Tables.Examples where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base              using  ( Bool ; true ; false )
open import Data.Fin.Base               using  ( Fin )
open import Data.Fin.Patterns           using  ( 0F ; 1F ; 2F ; 3F ; 4F ; 5F
                                               ; 6F )
open import Data.List.Base              using  ( List ; [] ; _∷_ )
open import Data.Nat.Base               using  ( _*_ ; _%_ ; nonZero )
open import Data.Product.Base           using  ( _×_ ; _,_ )
open import Data.Vec.Base               using  ( Vec ; lookup ; tabulate )
                                        renaming ( [] to []ᵛ
                                                 ; _∷_ to infixr 5 _∷ᵛ_ )
open import Level                       using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable  using  ( does ; from-yes )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Subgroups         using  ( DecSubgroup )
open import Classical.Structures.Group.TableGroup        using  ( _⨁_ )
open import Examples.Classical.Groups.AlternatingGroup5  using  ( a5-group )
open import Examples.Classical.Groups.CyclicGroup3       using  ( z3-table )
open import Examples.Classical.Groups.CyclicGroup6       using  ( z6-table )
open import Examples.Classical.Groups.SymmetricGroup3    using  ( _·_ ; s3-inv )
open import Overture.Operations.Properties               using  ( LeftIdentity?
                                                                ; RightIdentity?
                                                                ; LeftInverse?
                                                                ; RightInverse? )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Alternating5  using  ( a5 )
open import Groups.Examples.Small.Cyclic2       using  ( z2 )
open import Groups.Examples.Small.Cyclic3       using  ( z3 )
open import Groups.Examples.Small.Cyclic6       using  ( z6 )
open import Groups.Examples.Small.KleinFour     using  ( v4 )
open import Groups.Examples.Small.Symmetric3    using  ( s3 )
open import Groups.Finite.Group                 using  ( FiniteGroup )
open import Groups.Subgroups.Basic              using  ( module Subgroups )
open import Groups.Subgroups.Generated          using  ( module Generated )
open import Groups.Subgroups.Group              using  ( module AsGroup )
open import Groups.Subgroups.Notions            using  ( module Notions )
open import Groups.Tables.Basic                 using  ( FinGroup )
open import Groups.Tables.Cyclic                using  ( ℤ/_ ; _+ₘ_ ; -ₘ_ ; 0ₘ
                                                       ; 1ₘ ; _*ₘ_ ; %-*ˡ
                                                       ; %-*ʳ ; *ₘ-assoc
                                                       ; *ₘ-comm ; *ₘ-distribˡ
                                                       ; *ₘ-distribʳ ; *ₘ-zeroˡ
                                                       ; *ₘ-identityˡ
                                                       ; *ₘ-identityʳ
                                                       ; toℕ≡0⇒≡0ₘ )
open import Groups.Tables.Retabulation          using  ( module Retabulation )
open import Groups.Tables.TableGroup            using  ( module TableGroup )

open FiniteGroup using ( order )
```
-->

#### The Agda Universal Algebra Library's examples

Their orders, by definition and as the number of elements of the whole group,
counted by its decider over the enumeration; and `A₅`'s group is that library's
`a5-group` itself, so its theorems about `A₅` apply to the finite group.

```agda
module Examples where
  -- |V₄| = 4, |ℤ/2| = 2, |ℤ/3| = 3, |ℤ/6| = 6, |S₃| = 6, |A₅| = 60.
  orders : order v4 ∷ order z2 ∷ order z3 ∷ order z6 ∷ order s3 ∷ order a5 ∷ []
         ≡ 4 ∷ 2 ∷ 3 ∷ 6 ∷ 6 ∷ 60 ∷ []
  orders = refl

  -- The same, counted.
  counted :  Subgroups.∣_∣ v4 (Subgroups.whole v4 0ℓ) ∷
             Subgroups.∣_∣ z6 (Subgroups.whole z6 0ℓ) ∷
             Subgroups.∣_∣ s3 (Subgroups.whole s3 0ℓ) ∷
             Subgroups.∣_∣ a5 (Subgroups.whole a5 0ℓ) ∷ []
             ≡ 4 ∷ 6 ∷ 6 ∷ 60 ∷ []
  counted = refl

  -- A₅'s group is the Agda Universal Algebra Library's.
  a5-same : FiniteGroup.group a5 ≡ a5-group
  a5-same = refl
```

#### S₃ from its action on three points

`S₃`, in the Agda Universal Algebra Library's encoding `e`, `r`, `r²`, `s`,
`rs`, `r²s` on 0 to 5, acts on the points 0, 1 and 2, `r` as the rotation
`i ↦ i + 1` and `s` as the reflection that fixes 0; each element is the vector
of its images.  So `TableGroupBuilder` builds `S₃` from its table: the two
quadratic hypotheses (the action is faithful, and the table computes
composition) and the four linear laws are decided once each, in a named
definition, and the group's associativity follows.  The rotations, `A₃`, form a
Boolean subgroup, given by their characteristic vector, with its three closure
checks decided once each.  (`A₅` built the same way from its action on five
points, `a5-act-table`, decides its two quadratic hypotheses in about 1.1 s,
which would take this module over three seconds.)

```agda
module S₃-table where
  -- The element i of S₃ as the vector of its images.
  elt : Fin 6 → Vec (Fin 3) 3
  elt = lookup  (    (0F ∷ᵛ 1F ∷ᵛ 2F ∷ᵛ []ᵛ)  -- e
                  ∷ᵛ (1F ∷ᵛ 2F ∷ᵛ 0F ∷ᵛ []ᵛ)  -- r
                  ∷ᵛ (2F ∷ᵛ 0F ∷ᵛ 1F ∷ᵛ []ᵛ)  -- r²
                  ∷ᵛ (0F ∷ᵛ 2F ∷ᵛ 1F ∷ᵛ []ᵛ)  -- s
                  ∷ᵛ (1F ∷ᵛ 0F ∷ᵛ 2F ∷ᵛ []ᵛ)  -- rs
                  ∷ᵛ (2F ∷ᵛ 1F ∷ᵛ 0F ∷ᵛ []ᵛ)  -- r²s
                  ∷ᵛ []ᵛ )

  open TableGroup 6 3 elt _·_ s3-inv 0F
    using ( elt-inj? ; mul-hom? ; module Build )

  -- The action is faithful ...
  inj : ∀ i j → elt i ≡ elt j → i ≡ j
  inj = from-yes elt-inj?

  -- ... and the table computes composition.
  hom : ∀ i j → elt (i · j) ≡ elt i ⨁ elt j
  hom = from-yes mul-hom?

  -- The identity is an identity on the left ...
  idˡ : ∀ a → 0F · a ≡ a
  idˡ = from-yes (LeftIdentity? _·_ 0F)

  -- ... and on the right.
  idʳ : ∀ a → a · 0F ≡ a
  idʳ = from-yes (RightIdentity? _·_ 0F)

  -- The inverse is an inverse on the left ...
  invˡ : ∀ a → s3-inv a · a ≡ 0F
  invˡ = from-yes (LeftInverse? _·_ 0F s3-inv)

  -- ... and on the right.
  invʳ : ∀ a → a · s3-inv a ≡ 0F
  invʳ = from-yes (RightInverse? _·_ 0F s3-inv)

  open Build inj hom idˡ idʳ invˡ invʳ
    using ( finiteGroup ; chiPred ; chi-∙? ; chi-ε? ; chi-⁻¹? ; boolSubgroup )
  open Subgroups finiteGroup using  ( ∣_∣ )

  -- S₃, built from its action, of order 6.
  order-S₃ : order finiteGroup ≡ 6
  order-S₃ = refl

  -- The characteristic vector of the rotations.
  χ : Vec Bool 6
  χ = true ∷ᵛ true ∷ᵛ true ∷ᵛ false ∷ᵛ false ∷ᵛ false ∷ᵛ []ᵛ

  -- The rotations are closed under products ...
  χ-∙ : ∀ i j → chiPred χ i → chiPred χ j → chiPred χ (i · j)
  χ-∙ = from-yes (chi-∙? χ)

  -- ... hold the identity ...
  χ-ε : chiPred χ 0F
  χ-ε = from-yes (chi-ε? χ)

  -- ... and are closed under inverses.
  χ-⁻¹ : ∀ i → chiPred χ i → chiPred χ (s3-inv i)
  χ-⁻¹ = from-yes (chi-⁻¹? χ)

  -- The rotations A₃, a subgroup of the finite group.
  A₃ : DecSubgroup (FiniteGroup.group finiteGroup) 0ℓ
  A₃ = boolSubgroup χ χ-∙ χ-ε χ-⁻¹

  -- |A₃| = 3.
  order-A₃ : ∣ A₃ ∣ ≡ 3
  order-A₃ = refl
```

#### The cyclic groups

The orders of `ℤ/1`, `ℤ/2` and `ℤ/7`; the tables of `ℤ/3` and `ℤ/6` are the Agda
Universal Algebra Library's; in `ℤ/7`, `−3 = 4`, and the power `1⁵` is 5, as
`1^ⁿ-toℕ` says of every element; `ℤ/6` is abelian, and its subgroups `⟨1⟩`,
`⟨2⟩` and `⟨3⟩`, by generators, have orders 6, 3 and 2.

```agda
module Cyclic where
  -- |ℤ/1| = 1, |ℤ/2| = 2, |ℤ/7| = 7.
  orders : order (ℤ/ 1) ∷ order (ℤ/ 2) ∷ order (ℤ/ 7) ∷ [] ≡ 1 ∷ 2 ∷ 7 ∷ []
  orders = refl

  -- The table of ℤ/3 is agda-algebras' ...
  table₃ : tabulate (λ (a : Fin 3) → tabulate (a +ₘ_)) ≡ z3-table
  table₃ = refl

  -- ... and so is the table of ℤ/6.
  table₆ : tabulate (λ (a : Fin 6) → tabulate (a +ₘ_)) ≡ z6-table
  table₆ = refl

  -- In ℤ/7, −3 = 4 ...
  negation : -ₘ_ {7} 3F ≡ 4F
  negation = refl

  -- ... and 1⁵ = 5.
  power : Notions._^ⁿ_ (ℤ/ 7) 1ₘ 5 ≡ 5F
  power = refl

  open Generated (ℤ/ 6)  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Subgroups (ℤ/ 6)  using  ( ∣_∣ )
  open Notions (ℤ/ 6)    using  ( isAbelian? )

  -- ⟨1⟩, ⟨2⟩ and ⟨3⟩ in ℤ/6.
  𝔾₁ 𝔾₂ 𝔾₃ : Generators
  𝔾₁ = mkGenerators (1ₘ ∷ []) _
  𝔾₂ = mkGenerators (2F ∷ []) _
  𝔾₃ = mkGenerators (3F ∷ []) _

  -- Their orders: 6, 3 and 2.
  orders-⟨⟩ : ∣ ⟨ 𝔾₁ ⟩ ∣ ∷ ∣ ⟨ 𝔾₂ ⟩ ∣ ∷ ∣ ⟨ 𝔾₃ ⟩ ∣ ∷ [] ≡ 6 ∷ 3 ∷ 2 ∷ []
  orders-⟨⟩ = refl

  -- ℤ/6 is abelian.
  abelian : does isAbelian? ≡ true
  abelian = refl
```

#### Multiplication modulo n

The table of multiplication modulo 7, in which every row but that of 0
is a permutation of `0, ..., 6`, since 7 is prime; in `ℤ/6`, where 6 is
not, `2 · 3 = 0`.  At 3, 4 and 5 modulo 7 the two sides of each law of the
product are computed (`sides₇`), and then the law is applied; and so is the
identity law at `n = 1`, where `1 = 0`.

```agda
module Multiplication where
  -- The products a b modulo 7, a the row and b the column.
  table₇ : tabulate (λ (a : Fin 7) → tabulate (a *ₘ_))
         ≡    (0F ∷ᵛ 0F ∷ᵛ 0F ∷ᵛ 0F ∷ᵛ 0F ∷ᵛ 0F ∷ᵛ 0F ∷ᵛ []ᵛ)
           ∷ᵛ (0F ∷ᵛ 1F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ 4F ∷ᵛ 5F ∷ᵛ 6F ∷ᵛ []ᵛ)
           ∷ᵛ (0F ∷ᵛ 2F ∷ᵛ 4F ∷ᵛ 6F ∷ᵛ 1F ∷ᵛ 3F ∷ᵛ 5F ∷ᵛ []ᵛ)
           ∷ᵛ (0F ∷ᵛ 3F ∷ᵛ 6F ∷ᵛ 2F ∷ᵛ 5F ∷ᵛ 1F ∷ᵛ 4F ∷ᵛ []ᵛ)
           ∷ᵛ (0F ∷ᵛ 4F ∷ᵛ 1F ∷ᵛ 5F ∷ᵛ 2F ∷ᵛ 6F ∷ᵛ 3F ∷ᵛ []ᵛ)
           ∷ᵛ (0F ∷ᵛ 5F ∷ᵛ 3F ∷ᵛ 1F ∷ᵛ 6F ∷ᵛ 4F ∷ᵛ 2F ∷ᵛ []ᵛ)
           ∷ᵛ (0F ∷ᵛ 6F ∷ᵛ 5F ∷ᵛ 4F ∷ᵛ 3F ∷ᵛ 2F ∷ᵛ 1F ∷ᵛ []ᵛ)
           ∷ᵛ []ᵛ
  table₇ = refl

  -- In ℤ/6, 2 · 3 = 0.
  zero-divisors₆ : _*ₘ_ {6} 2F 3F ≡ 0F
  zero-divisors₆ = refl

  -- The remainder of 40 modulo 7 is 5, and so it is with 10 reduced first,
  -- on the left and on the right.
  remainders₇ :  (10 * 4) % 7 ∷ (10 % 7 * 4) % 7 ∷ (4 * (10 % 7)) % 7 ∷ []
              ≡  5 ∷ 5 ∷ 5 ∷ []
  remainders₇ = refl

  -- The remainder of 10 modulo 7 may be taken inside 10 · 4 ...
  %-*ˡ-10-4 : (10 % 7 * 4) % 7 ≡ (10 * 4) % 7
  %-*ˡ-10-4 = %-*ˡ {7} 10 4

  -- ... and inside 4 · 10.
  %-*ʳ-4-10 : (4 * (10 % 7)) % 7 ≡ (4 * 10) % 7
  %-*ʳ-4-10 = %-*ʳ {7} 4 10

  private
    -- The elements 3, 4 and 5 of ℤ/7.
    a b c : Fin 7
    a = 3F
    b = 4F
    c = 5F

    -- The two sides of each law below.
    sides : List (Fin 7 × Fin 7)
    sides =  ((a *ₘ b) *ₘ c , a *ₘ (b *ₘ c))
          ∷  (a *ₘ b , b *ₘ a)
          ∷  (a *ₘ (b +ₘ c) , a *ₘ b +ₘ a *ₘ c)
          ∷  ((b +ₘ c) *ₘ a , b *ₘ a +ₘ c *ₘ a)
          ∷  (0ₘ *ₘ a , 0ₘ) ∷ (1ₘ *ₘ a , a) ∷ (a *ₘ 1ₘ , a) ∷ []

  -- Computed: (3 · 4) · 5 and 3 · (4 · 5) are 4, 3 · 4 and 4 · 3 are 5, and
  -- so on.
  sides₇ : sides ≡  (4F , 4F) ∷ (5F , 5F) ∷ (6F , 6F) ∷ (6F , 6F)
                 ∷  (0F , 0F) ∷ (3F , 3F) ∷ (3F , 3F) ∷ []
  sides₇ = refl

  -- (3 · 4) · 5 = 3 · (4 · 5) ...
  assoc₇ : (a *ₘ b) *ₘ c ≡ a *ₘ (b *ₘ c)
  assoc₇ = *ₘ-assoc a b c

  -- ... 3 · 4 = 4 · 3 ...
  comm₇ : a *ₘ b ≡ b *ₘ a
  comm₇ = *ₘ-comm a b

  -- ... 3 (4 + 5) = 3 · 4 + 3 · 5 ...
  distribˡ₇ : a *ₘ (b +ₘ c) ≡ a *ₘ b +ₘ a *ₘ c
  distribˡ₇ = *ₘ-distribˡ a b c

  -- ... (4 + 5) 3 = 4 · 3 + 5 · 3 ...
  distribʳ₇ : (b +ₘ c) *ₘ a ≡ b *ₘ a +ₘ c *ₘ a
  distribʳ₇ = *ₘ-distribʳ a b c

  -- ... 0 · 3 = 0 ...
  zeroˡ₇ : 0ₘ *ₘ a ≡ 0ₘ
  zeroˡ₇ = *ₘ-zeroˡ a

  -- ... 1 · 3 = 3 ...
  identityˡ₇ : 1ₘ *ₘ a ≡ a
  identityˡ₇ = *ₘ-identityˡ a

  -- ... and 3 · 1 = 3.
  identityʳ₇ : a *ₘ 1ₘ ≡ a
  identityʳ₇ = *ₘ-identityʳ a

  -- The element of Fin 7 with the value 0 is 0.
  zero₇ : 0F ≡ 0ₘ {7}
  zero₇ = toℕ≡0⇒≡0ₘ 0F refl

  -- In ℤ/1, 1 = 0 and 1 · 0 = 0 ...
  sides₁ : 1ₘ {1} ∷ 1ₘ {1} *ₘ 0F ∷ [] ≡ 0F ∷ 0F ∷ []
  sides₁ = refl

  -- ... which is the identity law at n = 1.
  identityˡ₁ : 1ₘ *ₘ 0F ≡ 0F
  identityˡ₁ = *ₘ-identityˡ {1} 0F
```

#### Re-tabulation

`A₃ = ⟨r⟩` inside `S₃`, as a finite group (`Groups.Subgroups.Group`), is
enumerated by the indices 0, 1 and 2 of `S₃` that it holds, the elements `e`,
`r` and `r²`; re-tabulated, it is a group on `Fin 3`, and its table is that of
`ℤ/3`.

```agda
module Retabulated where
  open Generated s3  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open AsGroup s3    using  ( asFiniteGroup )

  -- A₃ = ⟨r⟩ in S₃.
  𝔸₃ : Generators
  𝔸₃ = mkGenerators (1F ∷ []) _

  -- A₃ as a finite group.
  A₃ : FiniteGroup 0ℓ 0ℓ
  A₃ = asFiniteGroup ⟨ 𝔸₃ ⟩

  open Retabulation A₃ using ( retabulate )

  -- Re-tabulated, it has the table of ℤ/3.
  table : tabulate (λ a → tabulate (FinGroup.mul retabulate a)) ≡ z3-table
  table = refl
```
