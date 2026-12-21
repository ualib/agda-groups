{-# OPTIONS --without-K --exact-split --safe #-}

-- Scratch.Baseline's probes at the general linear group GL_n(F) of
-- Groups.Linear.Basic (a matrix, its inverse, and two irrelevant
-- proofs): over any finite field, over ℤ/p, at GL₂(2), at SL_n(F) (a
-- subgroup of GL_n(F) taken as a group) and at any subgroup taken so.

-- bound: 100 ms
module Scratch.Linear where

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
open import Groups.Linear.Basic     using  ( module GeneralLinear )
open import Groups.Linear.SL        using  ( module SLTheory )
open import Groups.Subgroups.Group  using  ( module AsGroup )

-- The field ℤ/2.
𝔽₂ : FinField
𝔽₂ = primeField 2 (from-yes (prime? 2))

-- GL_n(F), for any finite field F.
module OverField (𝔽 : FinField) {n : ℕ}
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (GeneralLinear.GL 𝔽 n)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (GeneralLinear.GL 𝔽 n)) K) where
  private 𝒢 = FiniteGroup.group (GeneralLinear.GL 𝔽 n)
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
module OverFieldSub (𝔽 : FinField) {n : ℕ}
  (G : DecSubgroup (GeneralLinear.glGroup 𝔽 n) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (AsGroup.asFiniteGroup (GeneralLinear.GL 𝔽 n) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (AsGroup.asFiniteGroup (GeneralLinear.GL 𝔽 n) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (GeneralLinear.GL 𝔽 n) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  -- bound: 150 ms
  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  -- bound: 300 ms
  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- bound: 1,700 ms
  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  -- bound: 150 ms
  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  -- bound: 250 ms
  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g

-- SL_n(F): the matrices of determinant 1, as a group.
module Special (𝔽 : FinField) {n : ℕ}
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (SLTheory.SLGroup 𝔽 n)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (SLTheory.SLGroup 𝔽 n)) K) where
  private 𝒢 = FiniteGroup.group (SLTheory.SLGroup 𝔽 n)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  -- bound: 2,500 ms
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  -- bound: 8,200 ms
  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  -- Left out: over 60 s under a 4 GB heap.
  -- four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
  --   → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  -- four a b c d p = p

  -- Left out: over 60 s under a 4 GB heap.
  -- five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
  --   → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  -- five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  -- bound: 4,400 ms
  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- bound: 4,700 ms
  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  -- Does not check here: Agda does not find the elements.
  -- trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  -- trans-implicit a b c = ∼-trans

  -- Left out: over 60 s under a 4 GB heap.
  -- cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  -- cong-implicit g a b = ∼-congˡ g

-- GL_n(p).
module OverPrimeField {p : ℕ} (pr : Prime p) {n : ℕ}
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (GeneralLinear.GL (primeField p pr) n)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (GeneralLinear.GL (primeField p pr) n)) K) where
  private 𝒢 = FiniteGroup.group (GeneralLinear.GL (primeField p pr) n)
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

  -- bound: 150 ms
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

-- GL₂(2).
module Two
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (GeneralLinear.GL 𝔽₂ 2)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (GeneralLinear.GL 𝔽₂ 2)) K) where
  private 𝒢 = FiniteGroup.group (GeneralLinear.GL 𝔽₂ 2)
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

-- SL₂(2).
module TwoSpecial
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (SLTheory.SLGroup 𝔽₂ 2)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (SLTheory.SLGroup 𝔽₂ 2)) K) where
  private 𝒢 = FiniteGroup.group (SLTheory.SLGroup 𝔽₂ 2)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  -- Left out: over 60 s under a 4 GB heap.
  -- two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  -- two a b p = p

  -- Left out: over 60 s under a 4 GB heap.
  -- three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  -- three a b c p = p

  -- Left out: exhausts a 4 GB heap (after 31 s).
  -- four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
  --   → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  -- four a b c d p = p

  -- Left out: exhausts a 4 GB heap (after 26 s).
  -- five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
  --   → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  -- five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  -- Left out: over 60 s under a 4 GB heap.
  -- sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  -- sym-given a b = ∼-sym {a} {b}

  -- Left out: over 60 s under a 4 GB heap.
  -- sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  -- sym-implicit a b = ∼-sym

  -- Left out: over 60 s under a 4 GB heap.
  -- trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  -- trans-implicit a b c = ∼-trans

  -- Left out: over 60 s under a 4 GB heap.
  -- cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  -- cong-implicit g a b = ∼-congˡ g
