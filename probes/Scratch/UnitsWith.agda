{-# OPTIONS --without-K --exact-split --safe #-}

-- A `with` normalizes the term it is over, where the probes of
-- Scratch.Units compare two terms.  Here is a `with` over a product in the
-- units of ℤ/p of Groups.Tables.Units, over a law, over the group, and
-- over its isomorphism with the units of the field ℤ/p
-- (Groups.Tables.PrimeFieldUnits).  The last two gave no answer in a
-- minute, or exhausted a 4 GB heap, before the proofs of the laws and
-- those that the two maps are homomorphisms were opaque.

-- bound: 100 ms
module Scratch.UnitsWith where

open import Data.Fin.Base               using  ( Fin )
open import Data.Nat.Base               using  ( ℕ ; _∸_ )
open import Data.Nat.Primality          using  ( Prime ; prime? )
open import Data.Product.Base           using  ( proj₁ )
open import Function.Bundles            using  ( Func )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ )
open import Relation.Nullary.Decidable  using  ( from-yes )

open import Setoid.Homomorphisms.Isomorphisms  using  ( mkiso )

open import Fields.Basic                   using  ( FinField )
open import Fields.PrimeField              using  ( primeField )
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Tables.PrimeFieldUnits  using  ( U≅units )
open import Groups.Tables.Units            using  ( module Units )

-- 7 is prime.
prime7 : Prime 7
prime7 = from-yes (prime? 7)

-- For any prime p.
module OfPrime {p : ℕ} (pr : Prime p) where
  open Units pr  using  ( _·ᵤ_ ; ·ᵤ-comm ; U )

  -- bound: 2,200 ms
  three : (x y z : Fin (p ∸ 1)) → ℕ
  three x y z with (x ·ᵤ y) ·ᵤ z
  ... | _ = 0

  -- bound: 200 ms
  comm : (x y : Fin (p ∸ 1)) → x ·ᵤ y ≡ y ·ᵤ x
  comm x y with x ·ᵤ y | ·ᵤ-comm x y
  ... | _ | e = e

  -- Left out: 4.7 s, and at p = 7 7.3 s.
  -- assoc : (x y z : Fin (p ∸ 1)) → (x ·ᵤ y) ·ᵤ z ≡ x ·ᵤ (y ·ᵤ z)
  -- assoc x y z with (x ·ᵤ y) ·ᵤ z | ·ᵤ-assoc x y z
  -- ... | _ | e = e

  -- bound: 200 ms
  group : ℕ
  group with FiniteGroup.group U
  ... | _ = 0

  -- The map i ↦ i + 1, read off the isomorphism.
  -- bound: 950 ms
  to : Fin (p ∸ 1) → FinField.Unit (primeField p pr)
  to i with U≅units pr
  ... | mkiso f _ _ _ = Func.to (proj₁ f) i

-- At p = 7.
module At7 where
  open Units prime7  using  ( _·ᵤ_ )

  -- bound: 2,200 ms
  three : (x y z : Fin 6) → ℕ
  three x y z with (x ·ᵤ y) ·ᵤ z
  ... | _ = 0

  -- Left out: no answer in 50 s.
  -- four : (w x y z : Fin 6) → ℕ
  -- four w x y z with ((w ·ᵤ x) ·ᵤ y) ·ᵤ z
  -- ... | _ = 0

  -- bound: 2,300 ms
  to : Fin 6 → FinField.Unit (primeField 7 prime7)
  to i with U≅units prime7
  ... | mkiso f _ _ _ = Func.to (proj₁ f) i
