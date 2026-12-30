{-# OPTIONS --without-K --exact-split --safe #-}

-- Scratch.Views' probes, at the sealed view of each direct product and
-- power of Scratch.Products that has a probe over 200 ms, or a lemma
-- whose implicit elements Agda does not find: a module of its own beside
-- Scratch.Views, so that neither grows past what one profile reads
-- cleanly (probes/README.md, "The same probes at a sealed view").

-- bound: 100 ms
module Scratch.ViewsProducts where

open import Data.Bool.Base               using  ( Bool )
open import Data.Fin.Properties          using  ( 2↔Bool )
open import Data.Product.Base            using  ( proj₁ )
open import Function.Properties.Inverse  using  ( ↔-sym )
open import Level                        using  ( 0ℓ )
open import Relation.Unary               using  ( Pred ; _∈_ )

import Relation.Binary.PropositionalEquality as ≡

open import Classical.Sealed.Group                using  ( Sealedᵍᵖ )
open import Classical.Structures.Group.Basic      using  ( module Group-Op )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup
                                                         ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )

open import Groups.Examples.Small.Cyclic2     using  ( z2 )
open import Groups.Examples.Small.Cyclic3     using  ( z3 )
open import Groups.Examples.Small.Symmetric3  using  ( s3 )
open import Groups.Finite.Group               using  ( FiniteGroup )
open import Groups.Finite.Setoid              using  ( FiniteSetoid
                                                     ; fromInverse )
open import Groups.Products.Direct            using  ( _×ᴳ_ )
open import Groups.Products.Powers            using  ( _^ᴳ_ ; _^ᴳ[_] )
open import Groups.Subgroups.Group            using  ( module AsGroup )

-- Bool, a finite set.
Boolᶠ : FiniteSetoid (≡.setoid Bool)
Boolᶠ = fromInverse (↔-sym 2↔Bool)

-- A subgroup of G × K, G and K any finite groups, as a group.
module AnyProductSub
  (𝔾 𝕂 : FiniteGroup 0ℓ 0ℓ)
  (G : DecSubgroup (FiniteGroup.group (𝔾 ×ᴳ 𝕂)) 0ℓ)
  (K : Pred 𝕌[ proj₁ (Sealedᵍᵖ (FiniteGroup.group
      (AsGroup.asFiniteGroup (𝔾 ×ᴳ 𝕂) G))) ] 0ℓ)
  (isK : IsSubgroup (Sealedᵍᵖ (FiniteGroup.group
      (AsGroup.asFiniteGroup (𝔾 ×ᴳ 𝕂) G))) K) where
  private 𝒢 = Sealedᵍᵖ (FiniteGroup.group (AsGroup.asFiniteGroup (𝔾 ×ᴳ 𝕂) G))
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


-- ℤ/2 × S₃, both by their tables.
module Z2×S3
  (K : Pred 𝕌[ proj₁ (Sealedᵍᵖ (FiniteGroup.group (z2 ×ᴳ s3))) ] 0ℓ)
  (isK : IsSubgroup (Sealedᵍᵖ (FiniteGroup.group (z2 ×ᴳ s3))) K) where
  private 𝒢 = Sealedᵍᵖ (FiniteGroup.group (z2 ×ᴳ s3))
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


-- A subgroup of ℤ/2 × S₃, as a group.
module Z2×S3Sub
  (G : DecSubgroup (FiniteGroup.group (z2 ×ᴳ s3)) 0ℓ)
  (K : Pred 𝕌[ proj₁ (Sealedᵍᵖ (FiniteGroup.group
      (AsGroup.asFiniteGroup (z2 ×ᴳ s3) G))) ] 0ℓ)
  (isK : IsSubgroup (Sealedᵍᵖ (FiniteGroup.group
      (AsGroup.asFiniteGroup (z2 ×ᴳ s3) G))) K) where
  private 𝒢 = Sealedᵍᵖ (FiniteGroup.group (AsGroup.asFiniteGroup (z2 ×ᴳ s3) G))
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


-- (ℤ/3)², ℤ/3 by its table.
module Z3²
  (K : Pred 𝕌[ proj₁ (Sealedᵍᵖ (FiniteGroup.group (z3 ^ᴳ 2))) ] 0ℓ)
  (isK : IsSubgroup (Sealedᵍᵖ (FiniteGroup.group (z3 ^ᴳ 2))) K) where
  private 𝒢 = Sealedᵍᵖ (FiniteGroup.group (z3 ^ᴳ 2))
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


-- A subgroup of (ℤ/3)², as a group.
module Z3²Sub
  (G : DecSubgroup (FiniteGroup.group (z3 ^ᴳ 2)) 0ℓ)
  (K : Pred 𝕌[ proj₁ (Sealedᵍᵖ (FiniteGroup.group
      (AsGroup.asFiniteGroup (z3 ^ᴳ 2) G))) ] 0ℓ)
  (isK : IsSubgroup (Sealedᵍᵖ (FiniteGroup.group
      (AsGroup.asFiniteGroup (z3 ^ᴳ 2) G))) K) where
  private 𝒢 = Sealedᵍᵖ (FiniteGroup.group (AsGroup.asFiniteGroup (z3 ^ᴳ 2) G))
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


-- (ℤ/3)^Bool, ℤ/3 by its table.
module Z3^Bool
  (K : Pred 𝕌[ proj₁ (Sealedᵍᵖ (FiniteGroup.group (z3 ^ᴳ[ Boolᶠ ]))) ] 0ℓ)
  (isK : IsSubgroup (Sealedᵍᵖ (FiniteGroup.group (z3 ^ᴳ[ Boolᶠ ]))) K) where
  private 𝒢 = Sealedᵍᵖ (FiniteGroup.group (z3 ^ᴳ[ Boolᶠ ]))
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


-- A subgroup of (ℤ/3)^Bool, as a group.
module Z3^BoolSub
  (G : DecSubgroup (FiniteGroup.group (z3 ^ᴳ[ Boolᶠ ])) 0ℓ)
  (K : Pred 𝕌[ proj₁ (Sealedᵍᵖ (FiniteGroup.group
      (AsGroup.asFiniteGroup (z3 ^ᴳ[ Boolᶠ ]) G))) ] 0ℓ)
  (isK : IsSubgroup (Sealedᵍᵖ (FiniteGroup.group
      (AsGroup.asFiniteGroup (z3 ^ᴳ[ Boolᶠ ]) G))) K) where
  private 𝒢 = Sealedᵍᵖ (FiniteGroup.group
            (AsGroup.asFiniteGroup (z3 ^ᴳ[ Boolᶠ ]) G))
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
