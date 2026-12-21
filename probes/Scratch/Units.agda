{-# OPTIONS --without-K --exact-split --safe #-}

-- Scratch.Baseline's probes at the units of ℤ/p of Groups.Tables.Units
-- (a group on Fin (p ∸ 1)), at the units of a finite field of
-- Fields.Basic (pairs of an element and a proof that it is not 0), and
-- at a subgroup of each taken as a group.

-- bound: 100 ms
module Scratch.Units where

open import Data.Nat.Base               using  ( ℕ )
open import Data.Nat.Primality          using  ( Prime ; prime? )
open import Data.Product.Base           using  ( proj₁ )
open import Level                       using  ( 0ℓ )
open import Relation.Nullary.Decidable  using  ( from-yes )
open import Relation.Unary              using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic      using  ( module Group-Op )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup
                                                         ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )

open import Fields.Basic            using  ( FinField )
open import Fields.PrimeField       using  ( primeField )
open import Groups.Finite.Group     using  ( FiniteGroup )
open import Groups.Subgroups.Group  using  ( module AsGroup )
open import Groups.Tables.Units     using  ( module Units )

-- 7 is prime.
prime7 : Prime 7
prime7 = from-yes (prime? 7)

-- The units of ℤ/p, for any prime p.
module ModP {p : ℕ} (pr : Prime p)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (Units.U pr)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (Units.U pr)) K) where
  private 𝒢 = FiniteGroup.group (Units.U pr)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- bound: 300 ms
  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  -- bound: 350 ms
  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g

-- A subgroup of it, as a group.
module ModPSub {p : ℕ} (pr : Prime p)
  (G : DecSubgroup (FiniteGroup.group (Units.U pr)) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (AsGroup.asFiniteGroup (Units.U pr) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (AsGroup.asFiniteGroup (Units.U pr) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (Units.U pr) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  -- bound: 1,200 ms
  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  -- bound: 9,300 ms
  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- Left out: 12.0 s.
  -- five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
  --   → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  -- five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  -- bound: 150 ms
  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- bound: 150 ms
  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  -- bound: 250 ms
  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  -- Left out: over 60 s under a 4 GB heap.
  -- cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  -- cong-implicit g a b = ∼-congˡ g

-- The units of ℤ/7.
module Mod7
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (Units.U prime7)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (Units.U prime7)) K) where
  private 𝒢 = FiniteGroup.group (Units.U prime7)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- Does not check here: Agda does not find the elements.
  -- sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  -- sym-implicit a b = ∼-sym

  -- Does not check here: Agda does not find the elements.
  -- trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  -- trans-implicit a b c = ∼-trans

  -- Does not check here: Agda does not find the elements.
  -- cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  -- cong-implicit g a b = ∼-congˡ g

-- The units of a finite field.
module OfField (𝔽 : FinField)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (FinField.units 𝔽)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (FinField.units 𝔽)) K) where
  private 𝒢 = FiniteGroup.group (FinField.units 𝔽)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- Does not check here: Agda does not find the elements.
  -- sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  -- sym-implicit a b = ∼-sym

  -- Does not check here: Agda does not find the elements.
  -- trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  -- trans-implicit a b c = ∼-trans

  -- Does not check here: Agda does not find the elements.
  -- cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  -- cong-implicit g a b = ∼-congˡ g

-- A subgroup of it, as a group.
module OfFieldSub (𝔽 : FinField)
  (G : DecSubgroup (FiniteGroup.group (FinField.units 𝔽)) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (AsGroup.asFiniteGroup (FinField.units 𝔽) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (AsGroup.asFiniteGroup (FinField.units 𝔽) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (FinField.units 𝔽) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  -- bound: 200 ms
  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- bound: 300 ms
  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- bound: 250 ms
  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  -- bound: 350 ms
  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  -- bound: 350 ms
  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g

-- The units of the field ℤ/p.
module OfPrimeField {p : ℕ} (pr : Prime p)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (FinField.units (primeField p pr))) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (FinField.units (primeField p pr))) K) where
  private 𝒢 = FiniteGroup.group (FinField.units (primeField p pr))
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- Does not check here: Agda does not find the elements (after 14 s).
  -- sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  -- sym-implicit a b = ∼-sym

  -- Does not check here: Agda does not find the elements (after 24 s).
  -- trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  -- trans-implicit a b c = ∼-trans

  -- Does not check here: Agda does not find the elements (after 24 s).
  -- cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  -- cong-implicit g a b = ∼-congˡ g

-- The units of the field ℤ/7.
module OfField7
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (FinField.units (primeField 7 prime7))) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (FinField.units (primeField 7 prime7))) K) where
  private 𝒢 = FiniteGroup.group (FinField.units (primeField 7 prime7))
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- bound: 200 ms
  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- Does not check here: Agda does not find the elements.
  -- sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  -- sym-implicit a b = ∼-sym

  -- Does not check here: Agda does not find the elements.
  -- trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  -- trans-implicit a b c = ∼-trans

  -- Left out: over 60 s under a 4 GB heap.
  -- cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  -- cong-implicit g a b = ∼-congˡ g
