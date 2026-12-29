{-# OPTIONS --without-K --exact-split --safe #-}

-- Scratch.Baseline's probes at the direct products and powers of
-- Groups.Products: the direct product G × K, the power Gᵏ, the product
-- of a family and the power Gᴵ over a finite set, each for arbitrary
-- factors, at one example by tables (ℤ/2 × S₃, (ℤ/3)², ℤ/2 and ℤ/3,
-- (ℤ/3)^Bool), and at a subgroup of each taken as a group.  At the end,
-- the isomorphism of an internal direct product with the direct product
-- of its factors, its type written out over any finite group and at
-- ℤ/2 × S₃, which its opaque codomain allows.

-- bound: 100 ms
module Scratch.Products where

open import Data.Bool.Base               using  ( Bool )
open import Data.Fin.Base                using  ( Fin )
open import Data.Fin.Patterns            using  ( 0F ; 1F )
open import Data.Fin.Properties          using  ( 2↔Bool )
open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( proj₁ )
open import Function.Properties.Inverse  using  ( ↔-sym )
open import Level                        using  ( Level ; 0ℓ )
open import Relation.Unary               using  ( Pred ; _∈_ )

import Relation.Binary.PropositionalEquality as ≡

open import Classical.Structures.Group.Basic      using  ( module Group-Op )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup
                                                         ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )
open import Setoid.Homomorphisms.Isomorphisms     using  ( _≅_ )

open import Groups.Examples.Small.Cyclic2     using  ( z2 )
open import Groups.Examples.Small.Cyclic3     using  ( z3 )
open import Groups.Examples.Small.Symmetric3  using  ( s3 )
open import Groups.Finite.Group               using  ( FiniteGroup )
open import Groups.Finite.Setoid              using  ( FiniteSetoid
                                                     ; fromInverse )
open import Groups.Products.Direct            using  ( _×ᴳ_ ; internal
                                                     ; direct-≅ᴳ
                                                     ; module DirectProduct )
open import Groups.Products.Powers            using  ( _^ᴳ_ ; ⨅ᴳ ; _^ᴳ[_] )
open import Groups.Subgroups.Group            using  ( module AsGroup )
open import Groups.Subgroups.Products         using  ( module Products )

-- The family ℤ/2, ℤ/3.
Z₂,Z₃ : Fin 2 → FiniteGroup 0ℓ 0ℓ
Z₂,Z₃ 0F = z2
Z₂,Z₃ 1F = z3

-- Bool, a finite set.
Boolᶠ : FiniteSetoid (≡.setoid Bool)
Boolᶠ = fromInverse (↔-sym 2↔Bool)

-- G × K, for any finite groups G and K.
module AnyProduct
  (𝔾 𝕂 : FiniteGroup 0ℓ 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (𝔾 ×ᴳ 𝕂)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (𝔾 ×ᴳ 𝕂)) K) where
  private 𝒢 = FiniteGroup.group (𝔾 ×ᴳ 𝕂)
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

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g


-- A subgroup of it, as a group.
module AnyProductSub
  (𝔾 𝕂 : FiniteGroup 0ℓ 0ℓ)
  (G : DecSubgroup (FiniteGroup.group (𝔾 ×ᴳ 𝕂)) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (AsGroup.asFiniteGroup (𝔾 ×ᴳ 𝕂) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (AsGroup.asFiniteGroup (𝔾 ×ᴳ 𝕂) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (𝔾 ×ᴳ 𝕂) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  -- bound: 150 ms
  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  -- bound: 450 ms
  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- bound: 1,200 ms
  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  -- bound: 150 ms
  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- bound: 150 ms
  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  -- bound: 200 ms
  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  -- bound: 500 ms
  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g


-- ℤ/2 × S₃, both by their tables.
module Z2×S3
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (z2 ×ᴳ s3)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (z2 ×ᴳ s3)) K) where
  private 𝒢 = FiniteGroup.group (z2 ×ᴳ s3)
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

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g


-- A subgroup of it, as a group.
module Z2×S3Sub
  (G : DecSubgroup (FiniteGroup.group (z2 ×ᴳ s3)) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (AsGroup.asFiniteGroup (z2 ×ᴳ s3) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (AsGroup.asFiniteGroup (z2 ×ᴳ s3) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (z2 ×ᴳ s3) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  -- bound: 300 ms
  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  -- bound: 2,200 ms
  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- Left out: over 4 s (4.7 s alone).
  -- five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
  --   → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  -- five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  -- bound: 150 ms
  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- bound: 300 ms
  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  -- bound: 250 ms
  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  -- bound: 1,000 ms
  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g


-- Gᵏ, for any finite group G and any k.
module AnyPower
  (𝔾 : FiniteGroup 0ℓ 0ℓ) (k : ℕ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (𝔾 ^ᴳ k)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (𝔾 ^ᴳ k)) K) where
  private 𝒢 = FiniteGroup.group (𝔾 ^ᴳ k)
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

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g


-- A subgroup of it, as a group.
module AnyPowerSub
  (𝔾 : FiniteGroup 0ℓ 0ℓ) (k : ℕ)
  (G : DecSubgroup (FiniteGroup.group (𝔾 ^ᴳ k)) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (AsGroup.asFiniteGroup (𝔾 ^ᴳ k) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (AsGroup.asFiniteGroup (𝔾 ^ᴳ k) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (𝔾 ^ᴳ k) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  -- bound: 150 ms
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

  -- bound: 150 ms
  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  -- bound: 250 ms
  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g


-- (ℤ/3)², ℤ/3 by its table.
module Z3²
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (z3 ^ᴳ 2)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (z3 ^ᴳ 2)) K) where
  private 𝒢 = FiniteGroup.group (z3 ^ᴳ 2)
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

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g


-- A subgroup of it, as a group.
module Z3²Sub
  (G : DecSubgroup (FiniteGroup.group (z3 ^ᴳ 2)) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (AsGroup.asFiniteGroup (z3 ^ᴳ 2) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (AsGroup.asFiniteGroup (z3 ^ᴳ 2) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (z3 ^ᴳ 2) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  -- bound: 200 ms
  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  -- bound: 900 ms
  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- bound: 4,600 ms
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

  -- bound: 450 ms
  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g


-- The product of any family of finite groups Gᵢ, i ∈ Fin k.
module AnyFamily
  {k : ℕ} (𝔾 : Fin k → FiniteGroup 0ℓ 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (⨅ᴳ 𝔾)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (⨅ᴳ 𝔾)) K) where
  private 𝒢 = FiniteGroup.group (⨅ᴳ 𝔾)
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

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g


-- A subgroup of it, as a group.
module AnyFamilySub
  {k : ℕ} (𝔾 : Fin k → FiniteGroup 0ℓ 0ℓ)
  (G : DecSubgroup (FiniteGroup.group (⨅ᴳ 𝔾)) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (AsGroup.asFiniteGroup (⨅ᴳ 𝔾) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (AsGroup.asFiniteGroup (⨅ᴳ 𝔾) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (⨅ᴳ 𝔾) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  -- bound: 150 ms
  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- bound: 250 ms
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


-- The product of the family ℤ/2, ℤ/3, by their tables.
module Z2,Z3
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (⨅ᴳ Z₂,Z₃)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (⨅ᴳ Z₂,Z₃)) K) where
  private 𝒢 = FiniteGroup.group (⨅ᴳ Z₂,Z₃)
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

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g


-- A subgroup of it, as a group.
module Z2,Z3Sub
  (G : DecSubgroup (FiniteGroup.group (⨅ᴳ Z₂,Z₃)) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (AsGroup.asFiniteGroup (⨅ᴳ Z₂,Z₃) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (AsGroup.asFiniteGroup (⨅ᴳ Z₂,Z₃) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (⨅ᴳ Z₂,Z₃) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  -- bound: 150 ms
  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- bound: 250 ms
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


-- Gᴵ, for any finite group G and any finite set I.
module AnySet
  (𝔾 : FiniteGroup 0ℓ 0ℓ) {I : Set} (E : FiniteSetoid (≡.setoid I))
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (𝔾 ^ᴳ[ E ])) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (𝔾 ^ᴳ[ E ])) K) where
  private 𝒢 = FiniteGroup.group (𝔾 ^ᴳ[ E ])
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

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g


-- A subgroup of it, as a group.
module AnySetSub
  (𝔾 : FiniteGroup 0ℓ 0ℓ) {I : Set} (E : FiniteSetoid (≡.setoid I))
  (G : DecSubgroup (FiniteGroup.group (𝔾 ^ᴳ[ E ])) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (AsGroup.asFiniteGroup (𝔾 ^ᴳ[ E ]) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (AsGroup.asFiniteGroup (𝔾 ^ᴳ[ E ]) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (𝔾 ^ᴳ[ E ]) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  -- bound: 150 ms
  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  -- bound: 250 ms
  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- bound: 400 ms
  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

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

  -- bound: 400 ms
  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g


-- (ℤ/3)^Bool, ℤ/3 by its table.
module Z3^Bool
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (z3 ^ᴳ[ Boolᶠ ])) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (z3 ^ᴳ[ Boolᶠ ])) K) where
  private 𝒢 = FiniteGroup.group (z3 ^ᴳ[ Boolᶠ ])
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

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g


-- A subgroup of it, as a group.
module Z3^BoolSub
  (G : DecSubgroup (FiniteGroup.group (z3 ^ᴳ[ Boolᶠ ])) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (AsGroup.asFiniteGroup (z3 ^ᴳ[ Boolᶠ ]) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (AsGroup.asFiniteGroup (z3 ^ᴳ[ Boolᶠ ]) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (z3 ^ᴳ[ Boolᶠ ]) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  -- bound: 250 ms
  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  -- bound: 1,300 ms
  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- bound: 4,700 ms
  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  -- bound: 150 ms
  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- bound: 150 ms
  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  -- bound: 200 ms
  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  -- bound: 600 ms
  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g

-- The isomorphism of an internal direct product MN with M × N, restated
-- over any finite group ...
module AnyInternal {α ρ ℓ ℓ′ : Level} (𝔾 : FiniteGroup α ρ)
  (M : DecSubgroup (FiniteGroup.group 𝔾) ℓ)
  (N : DecSubgroup (FiniteGroup.group 𝔾) ℓ′)
  (D : Products.IsDirect 𝔾 M N) where

  iso : FiniteGroup.algebra  (AsGroup.asFiniteGroup 𝔾 M
                             ×ᴳ AsGroup.asFiniteGroup 𝔾 N)
        ≅ FiniteGroup.algebra (internal 𝔾 M N D)
  iso = direct-≅ᴳ 𝔾 M N D

-- ... and at ℤ/2 × S₃ and its two factors.
module Z2×S3Internal where
  iso : FiniteGroup.algebra
          (AsGroup.asFiniteGroup (z2 ×ᴳ s3) (DirectProduct.G×1 z2 s3)
          ×ᴳ AsGroup.asFiniteGroup (z2 ×ᴳ s3) (DirectProduct.1×K z2 s3))
        ≅ FiniteGroup.algebra (internal (z2 ×ᴳ s3) (DirectProduct.G×1 z2 s3)
            (DirectProduct.1×K z2 s3) (DirectProduct.direct z2 s3))
  iso = direct-≅ᴳ (z2 ×ᴳ s3) (DirectProduct.G×1 z2 s3)
          (DirectProduct.1×K z2 s3) (DirectProduct.direct z2 s3)
