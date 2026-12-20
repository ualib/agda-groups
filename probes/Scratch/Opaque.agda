{-# OPTIONS --without-K --exact-split --safe #-}

-- The probes of Scratch.Baseline at a symmetric group whose operations are
-- opaque: the same carrier, setoid, operations and laws.

module Scratch.Opaque where

open import Relation.Binary.PropositionalEquality  using  ( cong₂ )

open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( proj₁ )
open import Level                        using  ( 0ℓ )
open import Relation.Unary               using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic      using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )

open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Subgroups.Group         using  ( module AsGroup )
open import Classical.Structures.Group.Basic       using  ( setoidEqsToGroup )
open import Classical.Structures.Group.TableGroup  using  ( _⨁_ ; ⨁-assoc )
open import Setoid.Algebras.Finite.Irredundant     using  ( IrredundantEnumeration )
open import Groups.Permutations.Symmetric  using  ( Sym ; Perm ; images ; images-preimages
                                                  ; preimages-images ; _∘ₚ_ ; idₚ ; _⁻¹ ; ⁻¹-cong
                                                  ; setoid ; _≈_ ; ⨁-identityˡ ; ⨁-identityʳ )

module _ {n : ℕ} where
  opaque
    mul : Perm n → Perm n → Perm n
    mul = _∘ₚ_

    one : Perm n
    one = idₚ

    inv : Perm n → Perm n
    inv = _⁻¹

    mul-cong : {x y u v : Perm n} → x ≈ y → u ≈ v → mul x u ≈ mul y v
    mul-cong = cong₂ _⨁_

    inv-cong : {x y : Perm n} → x ≈ y → inv x ≈ inv y
    inv-cong {x} {y} = ⁻¹-cong x y

    assoc : (a b c : Perm n) → mul (mul a b) c ≈ mul a (mul b c)
    assoc a b c = ⨁-assoc (images a) (images b) (images c)

    idˡ : (a : Perm n) → mul one a ≈ a
    idˡ a = ⨁-identityˡ (images a)

    idʳ : (a : Perm n) → mul a one ≈ a
    idʳ a = ⨁-identityʳ (images a)

    invˡ : (a : Perm n) → mul (inv a) a ≈ one
    invˡ = preimages-images

    invʳ : (a : Perm n) → mul a (inv a) ≈ one
    invʳ = images-preimages

-- Sym(n) with opaque operations ...
symGroupᵒ : (n : ℕ) → Group 0ℓ 0ℓ
symGroupᵒ n = setoidEqsToGroup (setoid {n}) mul one inv mul-cong inv-cong assoc idˡ idʳ invˡ invʳ

-- ... as a finite group, with Sym n's enumeration.
Symᵒ : (n : ℕ) → FiniteGroup 0ℓ 0ℓ
Symᵒ n = record
  { group        = symGroupᵒ n
  ; irredundant  = record  { icard = I.icard ; ienum[_] = I.ienum[_]
                           ; ienum-sur = I.ienum-sur ; ienum-inj = I.ienum-inj }
  }
  where module I = IrredundantEnumeration (FiniteGroup.irredundant (Sym n))

-- In the symmetric group.
module InSym {m : ℕ} (K : Pred 𝕌[ proj₁ (symGroupᵒ m) ] 0ℓ)
             (isK : IsSubgroup (symGroupᵒ m) K) where
  private 𝒢 = symGroupᵒ m
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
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

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ c ∈ K
    → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g

-- In a subgroup of it, as a group.
module InSubgroup {m : ℕ} (G : DecSubgroup (symGroupᵒ m) 0ℓ)
                  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (AsGroup.asFiniteGroup (Symᵒ m) G)) ] 0ℓ)
                  (isK : IsSubgroup (FiniteGroup.group (AsGroup.asFiniteGroup (Symᵒ m) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (Symᵒ m) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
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

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ c ∈ K
    → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g
