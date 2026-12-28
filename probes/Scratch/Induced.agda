{-# OPTIONS --without-K --exact-split --safe #-}

-- Scratch.Baseline's probes at the induced group of
-- Groups.Permutations.Induced, the image of the permutation representation
-- of an action taken as a group: of an arbitrary action of an arbitrary
-- finite group, at a subgroup of that image taken as a group, and of the
-- dihedral group of order 8 on the cosets of a point stabilizer.  An
-- element of the image is a permutation with an element of the group it
-- is the image of and the equation that says so; a probe left out was
-- measured alone, one probe to a module, under a timeout of 60 s.

-- bound: 100 ms
module Scratch.Induced where

open import Data.Product.Base  using  ( proj₁ )
open import Level              using  ( 0ℓ )
open import Relation.Binary.Bundles
                               using  ( Setoid )
open import Relation.Binary.Definitions
                               using  ( Decidable )
open import Relation.Unary     using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic      using  ( module Group-Op )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup
                                                         ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )

open import Groups.Finite.Group             using  ( FiniteGroup )
open import Groups.Finite.Setoid            using  ( FiniteSetoid )
open import Groups.Permutations.Actions     using  ( Action ; module Actions )
open import Groups.Permutations.Examples.Blocks
                                            using  ( module D₄-on-square )
open import Groups.Permutations.Examples.CosetRepresentations
                                            using  ( module D₄-on-cosets )
open import Groups.Permutations.Induced     using  ( module InducedBy )
open import Groups.Subgroups.Cosets         using  ( module Cosets )
open import Groups.Subgroups.Group          using  ( module AsGroup )

-- The induced group of an arbitrary action of an arbitrary finite group.
module OfArbitrary (𝔾 : FiniteGroup 0ℓ 0ℓ) (X : Setoid 0ℓ 0ℓ)
  (A : Action 𝔾 X) (F : FiniteSetoid X) (d : Decidable (Setoid._≈_ X))
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (InducedBy.inducedGroup A F d)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group (InducedBy.inducedGroup A F d)) K) where
  private 𝒢 = FiniteGroup.group (InducedBy.inducedGroup A F d)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  -- bound: 450 ms
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  -- bound: 2,400 ms
  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  -- bound: 8,200 ms
  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- bound: 16,000 ms
  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  -- bound: 750 ms
  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- bound: 750 ms
  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  -- bound: 1,300 ms
  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  -- bound: 12,000 ms
  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g

-- A subgroup of it, as a group.
module OfArbitrarySub (𝔾 : FiniteGroup 0ℓ 0ℓ) (X : Setoid 0ℓ 0ℓ)
  (A : Action 𝔾 X) (F : FiniteSetoid X) (d : Decidable (Setoid._≈_ X))
  (G : DecSubgroup (FiniteGroup.group (InducedBy.inducedGroup A F d)) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
      (AsGroup.asFiniteGroup (InducedBy.inducedGroup A F d) G)) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
      (AsGroup.asFiniteGroup (InducedBy.inducedGroup A F d) G)) K) where
  private 𝒢 = FiniteGroup.group
            (AsGroup.asFiniteGroup (InducedBy.inducedGroup A F d) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  -- bound: 1,800 ms
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  -- Left out: 5.4 s.
  -- three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  -- three a b c p = p

  -- Left out: 36.6 s.
  -- four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
  --   → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  -- four a b c d p = p

  -- Left out: over 60 s under a 4 GB heap.
  -- five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
  --   → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  -- five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  -- bound: 3,000 ms
  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- bound: 3,200 ms
  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  -- bound: 4,700 ms
  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → (b O₁.⁻¹) O₁.∙ c ∈ K → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  -- Left out: 52.1 s.
  -- cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
  --   → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  -- cong-implicit g a b = ∼-congˡ g

-- The induced group of D₄ on the cosets of a point stabilizer.  No probe
-- of this section answers in a minute; Scratch.Sealed's InducedD₄ has
-- the eight of them at the sealed view of the same group, each under
-- 10 ms.
module OfD₄
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group
    (InducedBy.inducedGroup
      (Actions.cosetAction D₄-on-square.D₄ D₄-on-cosets.G₀)
      (Cosets.rightCosets D₄-on-square.D₄ D₄-on-cosets.G₀)
      (Actions.sameRightCoset? D₄-on-square.D₄ D₄-on-cosets.G₀))) ] 0ℓ)
  (isK : IsSubgroup (FiniteGroup.group
    (InducedBy.inducedGroup
      (Actions.cosetAction D₄-on-square.D₄ D₄-on-cosets.G₀)
      (Cosets.rightCosets D₄-on-square.D₄ D₄-on-cosets.G₀)
      (Actions.sameRightCoset? D₄-on-square.D₄ D₄-on-cosets.G₀))) K) where
  private 𝒢 = FiniteGroup.group
            (InducedBy.inducedGroup
              (Actions.cosetAction D₄-on-square.D₄ D₄-on-cosets.G₀)
              (Cosets.rightCosets D₄-on-square.D₄ D₄-on-cosets.G₀)
              (Actions.sameRightCoset? D₄-on-square.D₄ D₄-on-cosets.G₀))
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

  -- Left out: exhausts a 4 GB heap (after 60 s).
  -- four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
  --   → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  -- four a b c d p = p

  -- Left out: over 60 s under a 4 GB heap.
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
