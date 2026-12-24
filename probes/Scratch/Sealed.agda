{-# OPTIONS --without-K --exact-split --safe #-}

-- A prototype, and evidence only: a view of a group on the same setoid
-- with its three operations behind `opaque`, and Scratch.Baseline's
-- probes at the view of the constructions whose own probes are the
-- slowest.  The library has no such view; agda-algebras is to give one.

-- bound: 100 ms
module Scratch.Sealed where

open import Data.Nat.Base            using  ( nonZero )
open import Data.Product.Base        using  ( proj₁ )
open import Level                    using  ( 0ℓ )
open import Relation.Binary.Bundles  using  ( Setoid )
open import Relation.Binary.Definitions
                                     using  ( Decidable )
open import Relation.Unary           using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic      using  ( Group
                                                         ; module Group-Op
                                                         ; setoidEqsToGroup )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup
                                                         ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] ; 𝔻[_] )

open import Groups.Examples.Small.Alternating5  using  ( a5 )
open import Groups.Examples.Small.Symmetric3    using  ( s3 )
open import Groups.Finite.Group                 using  ( FiniteGroup )
open import Groups.Finite.Setoid                using  ( FiniteSetoid )
open import Groups.Permutations.Actions         using  ( Action
                                                       ; module Actions )
open import Groups.Permutations.Examples.Blocks
                                                using  ( module D₄-on-square )
open import Groups.Permutations.Examples.CosetRepresentations
                                                using  ( module D₄-on-cosets )
open import Groups.Permutations.Induced         using  ( module InducedBy )
open import Groups.Permutations.Symmetric       using  ( Sym )
open import Groups.Subgroups.Cosets             using  ( module Cosets )
open import Groups.Subgroups.Group              using  ( module AsGroup )
open import Groups.Tables.Basic                 using  ( FinGroup )
open import Groups.Tables.Cyclic                using  ( ℤ/_ )
open import Groups.Tables.Retabulation          using  ( module Retabulation )

-- The view: the setoid of 𝒢, and its operations as opaque names.
module Sealed (𝒢 : Group 0ℓ 0ℓ) where
  open Group-Op 𝒢  using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; ⁻¹-cong ; assoc-law
                          ; idˡ-law ; idʳ-law ; invˡ-law ; invʳ-law )
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ )
  private C = 𝕌[ proj₁ 𝒢 ]

  infixl 7 _∙ˢ_
  infix  8 _⁻¹ˢ

  opaque
    -- The product, the identity and the inverse of 𝒢 ...
    _∙ˢ_ : C → C → C
    _∙ˢ_ = _∙_

    εˢ : C
    εˢ = ε

    _⁻¹ˢ : C → C
    _⁻¹ˢ = _⁻¹

    -- ... and its laws, at them.
    ∙ˢ-cong : ∀ {x y u v} → x ≈ y → u ≈ v → x ∙ˢ u ≈ y ∙ˢ v
    ∙ˢ-cong = ∙-cong

    ⁻¹ˢ-cong : ∀ {x y} → x ≈ y → x ⁻¹ˢ ≈ y ⁻¹ˢ
    ⁻¹ˢ-cong = ⁻¹-cong

    assocˢ : ∀ a b c → (a ∙ˢ b) ∙ˢ c ≈ a ∙ˢ (b ∙ˢ c)
    assocˢ = assoc-law

    idˡˢ : ∀ a → εˢ ∙ˢ a ≈ a
    idˡˢ = idˡ-law

    idʳˢ : ∀ a → a ∙ˢ εˢ ≈ a
    idʳˢ = idʳ-law

    invˡˢ : ∀ a → a ⁻¹ˢ ∙ˢ a ≈ εˢ
    invˡˢ = invˡ-law

    invʳˢ : ∀ a → a ∙ˢ a ⁻¹ˢ ≈ εˢ
    invʳˢ = invʳ-law

  -- The group on the same setoid, from the opaque operations.
  sealed : Group 0ℓ 0ℓ
  sealed = setoidEqsToGroup 𝔻[ proj₁ 𝒢 ] _∙ˢ_ εˢ _⁻¹ˢ ∙ˢ-cong ⁻¹ˢ-cong
                            assocˢ idˡˢ idʳˢ invˡˢ invʳˢ

-- A₅, by its table of 60 rows.
module A5
  (K : Pred 𝕌[ proj₁ (Sealed.sealed (FiniteGroup.group a5)) ] 0ℓ)
  (isK : IsSubgroup (Sealed.sealed (FiniteGroup.group a5)) K) where
  private 𝒢 = Sealed.sealed (FiniteGroup.group a5)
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

-- A subgroup of A₅, as a group.
module A5Sub (G : DecSubgroup (FiniteGroup.group a5) 0ℓ)
  (K : Pred 𝕌[ proj₁ (Sealed.sealed (AsGroup.asGroup a5 G)) ] 0ℓ)
  (isK : IsSubgroup (Sealed.sealed (AsGroup.asGroup a5 G)) K) where
  private 𝒢 = Sealed.sealed (AsGroup.asGroup a5 G)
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

-- A subgroup of S₃, as a group.
module S3Sub (G : DecSubgroup (FiniteGroup.group s3) 0ℓ)
  (K : Pred 𝕌[ proj₁ (Sealed.sealed (AsGroup.asGroup s3 G)) ] 0ℓ)
  (isK : IsSubgroup (Sealed.sealed (AsGroup.asGroup s3 G)) K) where
  private 𝒢 = Sealed.sealed (AsGroup.asGroup s3 G)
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

-- A subgroup of ℤ/6, as a group.
module SixSub (G : DecSubgroup (FiniteGroup.group (ℤ/ 6)) 0ℓ)
  (K : Pred 𝕌[ proj₁ (Sealed.sealed (AsGroup.asGroup (ℤ/ 6) G)) ] 0ℓ)
  (isK : IsSubgroup (Sealed.sealed (AsGroup.asGroup (ℤ/ 6) G)) K) where
  private 𝒢 = Sealed.sealed (AsGroup.asGroup (ℤ/ 6) G)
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

-- Sym(3), re-tabulated.
module RetabulatedSym3
  (K : Pred 𝕌[ proj₁ (Sealed.sealed
      (FinGroup.group (Retabulation.retabulate (Sym 3)))) ] 0ℓ)
  (isK : IsSubgroup (Sealed.sealed
      (FinGroup.group (Retabulation.retabulate (Sym 3)))) K) where
  private 𝒢 = Sealed.sealed (FinGroup.group (Retabulation.retabulate (Sym 3)))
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

-- A subgroup of the induced group of an arbitrary action of an arbitrary
-- finite group (Scratch.Induced's second section), as a group.
module InducedSub (𝔾 : FiniteGroup 0ℓ 0ℓ) (X : Setoid 0ℓ 0ℓ)
  (A : Action 𝔾 X) (F : FiniteSetoid X) (d : Decidable (Setoid._≈_ X))
  (G : DecSubgroup (FiniteGroup.group (InducedBy.inducedGroup A F d)) 0ℓ)
  (K : Pred 𝕌[ proj₁ (Sealed.sealed
      (AsGroup.asGroup (InducedBy.inducedGroup A F d) G)) ] 0ℓ)
  (isK : IsSubgroup (Sealed.sealed
      (AsGroup.asGroup (InducedBy.inducedGroup A F d) G)) K) where
  private 𝒢 = Sealed.sealed (AsGroup.asGroup (InducedBy.inducedGroup A F d) G)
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


-- The induced group of D₄ on the cosets of a point stabilizer
-- (Scratch.Induced's third section, where no probe answers in a minute).
module InducedD₄
  (K : Pred 𝕌[ proj₁ (Sealed.sealed (FiniteGroup.group
    (InducedBy.inducedGroup
      (Actions.cosetAction D₄-on-square.D₄ D₄-on-cosets.G₀)
      (Cosets.rightCosets D₄-on-square.D₄ D₄-on-cosets.G₀)
      (Actions.sameRightCoset? D₄-on-square.D₄ D₄-on-cosets.G₀)))) ] 0ℓ)
  (isK : IsSubgroup (Sealed.sealed (FiniteGroup.group
    (InducedBy.inducedGroup
      (Actions.cosetAction D₄-on-square.D₄ D₄-on-cosets.G₀)
      (Cosets.rightCosets D₄-on-square.D₄ D₄-on-cosets.G₀)
      (Actions.sameRightCoset? D₄-on-square.D₄ D₄-on-cosets.G₀)))) K) where
  private 𝒢 = Sealed.sealed (FiniteGroup.group
            (InducedBy.inducedGroup
              (Actions.cosetAction D₄-on-square.D₄ D₄-on-cosets.G₀)
              (Cosets.rightCosets D₄-on-square.D₄ D₄-on-cosets.G₀)
              (Actions.sameRightCoset? D₄-on-square.D₄ D₄-on-cosets.G₀)))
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
