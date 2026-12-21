{-# OPTIONS --without-K --exact-split --safe #-}

-- The probes of Scratch.Baseline at a subgroup of Sym(m) whose operations
-- are opaque in the library itself: outside an opaque block, and inside
-- one that unfolds them, as an example that computes must be.

-- bound: 100 ms
module Scratch.Inside where

open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( proj₁ )
open import Level                        using  ( 0ℓ )
open import Relation.Unary               using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic      using  ( module Group-Op )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )

open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Subgroups.Group         using  ( module AsGroup )
open import Groups.Permutations.Symmetric  using  ( symGroup ; Sym ; _∙ₛ_ )

-- Outside an opaque block.
module Outside {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-congˡ )

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- bound: 200 ms
  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  -- bound: 150 ms
  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g

-- Inside a block that unfolds the operations.
module Inside {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-congˡ )

  opaque
    unfolding _∙ₛ_
    -- bound: 150 ms
    three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
    three a b c p = p

    -- bound: 300 ms
    four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
    four a b c d p = p

    -- bound: 500 ms
    five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
      → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
    five a b c d e p = p

    sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
    sym-implicit a b = ∼-sym

    -- bound: 350 ms
    cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
      → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
    cong-implicit g a b = ∼-congˡ g
