{-# OPTIONS --without-K --exact-split --safe #-}

-- Products of five to eight factors compared through two openings, at a
-- subgroup of the library's Sym(m) taken as a group.

-- bound: 100 ms
module Scratch.Long where

open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( proj₁ )
open import Level                        using  ( 0ℓ )
open import Relation.Unary               using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic      using  ( module Group-Op )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )

open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Subgroups.Group         using  ( module AsGroup )
open import Groups.Permutations.Symmetric  using  ( symGroup ; Sym )

-- At a subgroup of the library's Sym(m).
module Library {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G)) ] 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- bound: 200 ms
  p5 : (a b c d e : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) ∈ K → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) ∈ K
  p5 a b c d e p = p

  -- bound: 250 ms
  p6 : (a b c d e f : C) → (((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) ∈ K → (((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) ∈ K
  p6 a b c d e f p = p

  -- bound: 350 ms
  p7 : (a b c d e f g : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) ∈ K → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) ∈ K
  p7 a b c d e f g p = p

  -- bound: 500 ms
  p8 : (a b c d e f g h : C) → (((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) ∈ K → (((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) ∈ K
  p8 a b c d e f g h p = p
