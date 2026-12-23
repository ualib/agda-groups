{-# OPTIONS --without-K --exact-split --safe #-}

-- Scratch.Baseline's probes at the group on Fin |G| that
-- Groups.Tables.Retabulation makes of a finite group through its
-- enumeration: of an arbitrary finite group, of Sym(m), of Sym(3), and
-- at a subgroup of the second taken as a group.

-- bound: 100 ms
module Scratch.Retabulation where

open import Data.Nat.Base      using  ( ℕ )
open import Data.Product.Base  using  ( proj₁ )
open import Level              using  ( 0ℓ )
open import Relation.Unary     using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic      using  ( module Group-Op )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup
                                                         ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )

open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Permutations.Symmetric  using  ( Sym )
open import Groups.Subgroups.Group         using  ( module AsGroup )
open import Groups.Tables.Basic            using  ( FinGroup )
open import Groups.Tables.Retabulation     using  ( module Retabulation )

-- An arbitrary finite group, re-tabulated.
module OfArbitrary (𝔾 : FiniteGroup 0ℓ 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (FinGroup.finiteGroup (Retabulation.retabulate 𝔾))) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (FinGroup.finiteGroup (Retabulation.retabulate 𝔾))) K) where
  private 𝒢 = FiniteGroup.group
            (FinGroup.finiteGroup (Retabulation.retabulate 𝔾))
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

  -- bound: 200 ms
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

  -- bound: 150 ms
  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g

-- Sym(m), re-tabulated.
module OfSym {m : ℕ}
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (FinGroup.finiteGroup (Retabulation.retabulate (Sym m)))) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (FinGroup.finiteGroup (Retabulation.retabulate (Sym m)))) K) where
  private 𝒢 = FiniteGroup.group
            (FinGroup.finiteGroup (Retabulation.retabulate (Sym m)))
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  -- bound: 9,800 ms
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  -- bound: 12,000 ms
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

  -- Left out: 5.4 s.
  -- sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  -- sym-given a b = ∼-sym {a} {b}

  -- Left out: 5.5 s.
  -- sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  -- sym-implicit a b = ∼-sym

  -- Left out: 7.7 s.
  -- trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  -- trans-implicit a b c = ∼-trans

  -- Left out: 37.2 s.
  -- cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  -- cong-implicit g a b = ∼-congˡ g

-- A subgroup of it, as a group.
module OfSymSub {m : ℕ}
  (G : DecSubgroup
         (FinGroup.group (Retabulation.retabulate (Sym m))) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (AsGroup.asFiniteGroup
         (FinGroup.finiteGroup (Retabulation.retabulate (Sym m))) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (AsGroup.asFiniteGroup
         (FinGroup.finiteGroup (Retabulation.retabulate (Sym m))) G)) K) where
  private 𝒢 = FiniteGroup.group
            (AsGroup.asFiniteGroup
               (FinGroup.finiteGroup (Retabulation.retabulate (Sym m))) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  -- Left out: 4.9 s.
  -- two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  -- two a b p = p

  -- Left out: 54.6 s.
  -- three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  -- three a b c p = p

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

  -- Left out: 10.2 s.
  -- sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  -- sym-given a b = ∼-sym {a} {b}

  -- Left out: 10.6 s.
  -- sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  -- sym-implicit a b = ∼-sym

  -- Left out: 15.3 s.
  -- trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  -- trans-implicit a b c = ∼-trans

  -- Left out: over 60 s under a 4 GB heap.
  -- cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  -- cong-implicit g a b = ∼-congˡ g

-- Sym(3), re-tabulated.
module OfSym3
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (FinGroup.finiteGroup (Retabulation.retabulate (Sym 3)))) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (FinGroup.finiteGroup (Retabulation.retabulate (Sym 3)))) K) where
  private 𝒢 = FiniteGroup.group
            (FinGroup.finiteGroup (Retabulation.retabulate (Sym 3)))
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  -- Left out: exhausts a 4 GB heap (after 35 s).
  -- two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  -- two a b p = p

  -- Left out: over 60 s under a 4 GB heap.
  -- three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  -- three a b c p = p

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

  -- Left out: exhausts a 4 GB heap (after 36 s).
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
