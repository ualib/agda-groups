{-# OPTIONS --without-K --exact-split --safe #-}

-- agda-algebras' lemmas on left cosets, their elements implicit, in the
-- library's Sym(m): Agda reads the elements off the opaque operations.

-- bound: 100 ms
module Scratch.Implicit where

open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( proj₁ )
open import Level                        using  ( 0ℓ )
open import Relation.Unary               using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic      using  ( module Group-Op )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )

open import Groups.Permutations.Symmetric  using  ( symGroup )

module InSym {m : ℕ} (K : Pred 𝕌[ proj₁ (symGroup m) ] 0ℓ)
             (isK : IsSubgroup (symGroup m) K) where
  private 𝒢 = symGroup m
  module O₁ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ c ∈ K
    → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g
