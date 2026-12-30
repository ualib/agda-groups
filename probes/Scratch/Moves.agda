{-# OPTIONS --without-K --exact-split --safe #-}

-- What a move costs: a product taken from agda-algebras' sealed view of
-- a group to the group itself by `sealed-∙-cong-group`, one factor at a
-- time, at each group of Scratch.Views.  Both sides are written with
-- the names of `Group-Op` itself and the lemma is given every element,
-- so the type of a use is the lemma's own type, and nothing is evaluated.
-- The last section spells a move the other ways, at one concrete group.

-- bound: 100 ms
module Scratch.Moves where

open import Data.Bool.Base              using  ( Bool )
open import Data.Fin.Properties         using  ( 2↔Bool )
open import Data.Nat.Base               using  ( ℕ ; NonZero ; nonZero )
open import Data.Nat.Primality          using  ( Prime ; prime? )
open import Data.Product.Base           using  ( proj₁ ; proj₂ )
open import Function.Properties.Inverse using  ( ↔-sym )
open import Level                       using  ( 0ℓ )
open import Relation.Binary.Bundles     using  ( Setoid )
open import Relation.Binary.Definitions using  ( Decidable )
open import Relation.Unary              using  ( Pred ; _∈_ )
open import Relation.Nullary.Decidable  using  ( from-yes )

import Relation.Binary.PropositionalEquality as ≡

open import Classical.Sealed.Group
  using  ( Sealedᵍᵖ ; sealed-∙-group ; sealed-⁻¹-group ; sealed-∙-cong-group
         ; sealed-⁻¹-cong-group )
open import Classical.Structures.Group.Basic      using  ( module Group-Op )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup
                                                         ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] ; 𝔻[_] )

open import Fields.Basic                        using  ( FinField )
open import Fields.PrimeField                   using  ( primeField )
open import Groups.Examples.Small.Alternating5  using  ( a5 )
open import Groups.Examples.Small.Cyclic2       using  ( z2 )
open import Groups.Examples.Small.Cyclic3       using  ( z3 )
open import Groups.Examples.Small.Cyclic6       using  ( z6 )
open import Groups.Examples.Small.KleinFour     using  ( v4 )
open import Groups.Examples.Small.Symmetric3    using  ( s3 )
open import Groups.Finite.Group                 using  ( FiniteGroup )
open import Groups.Finite.Setoid                using  ( FiniteSetoid
                                                       ; fromInverse )
open import Groups.Homomorphisms.Examples.Quotients
                                                using  ( module S₃-quotient
                                                       ; module ℤ/6-quotients )
open import Groups.Homomorphisms.Quotients      using  ( module Quotients )
open import Groups.Linear.Basic                 using  ( module GeneralLinear )
open import Groups.Linear.SL                    using  ( module SLTheory )
open import Groups.Permutations.Actions         using  ( Action
                                                       ; module Actions )
open import Groups.Permutations.Examples.Blocks
                                                using  ( module D₄-on-square )
open import Groups.Permutations.Examples.CosetRepresentations
                                                using  ( module D₄-on-cosets )
open import Groups.Permutations.Induced         using  ( module InducedBy )
open import Groups.Permutations.Symmetric       using  ( Sym )
open import Groups.Products.Direct              using  ( _×ᴳ_ )
open import Groups.Products.Powers              using  ( _^ᴳ_ ; _^ᴳ[_] )
open import Groups.Subgroups.Cosets             using  ( module Cosets )
open import Groups.Subgroups.Examples.Basic     using  ( module A₅ )
open import Groups.Subgroups.Generated          using  ( module Generated )
open import Groups.Subgroups.Group              using  ( module AsGroup )
open import Groups.Tables.Basic                 using  ( FinGroup )
open import Groups.Tables.Cyclic                using  ( ℤ/_ )
open import Groups.Tables.Retabulation          using  ( module Retabulation )
open import Groups.Tables.Units                 using  ( module Units )

-- The operations of `Group-Op` itself, which the lemmas' types name.
open Group-Op  using  ()  renaming  ( _∙_ to mul ; _⁻¹ to inv )

-- 7 is prime.
prime7 : Prime 7
prime7 = from-yes (prime? 7)

-- The field ℤ/2.
𝔽₂ : FinField
𝔽₂ = primeField 2 (from-yes (prime? 2))

-- Bool, a finite set.
Boolᶠ : FiniteSetoid (≡.setoid Bool)
Boolᶠ = fromInverse (↔-sym 2↔Bool)

-- The Klein four-group, by its table.
module V4 where
  private 𝒢 = FiniteGroup.group (v4)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of it, as a group.
module V4Sub
  (G : DecSubgroup (FiniteGroup.group v4) 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup v4 G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- S₃, by its table.
module S3 where
  private 𝒢 = FiniteGroup.group (s3)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of it, as a group.
module S3Sub
  (G : DecSubgroup (FiniteGroup.group s3) 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup s3 G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A₅, by its table of 60 rows.
module A5 where
  private 𝒢 = FiniteGroup.group (a5)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of it, as a group.
module A5Sub
  (G : DecSubgroup (FiniteGroup.group a5) 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup a5 G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- ℤ/2, by its table.
module Z2 where
  private 𝒢 = FiniteGroup.group (z2)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of it, as a group.
module Z2Sub
  (G : DecSubgroup (FiniteGroup.group z2) 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup z2 G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- ℤ/3, by its table.
module Z3 where
  private 𝒢 = FiniteGroup.group (z3)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of it, as a group.
module Z3Sub
  (G : DecSubgroup (FiniteGroup.group z3) 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup z3 G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- ℤ/6, by its table.
module Z6 where
  private 𝒢 = FiniteGroup.group (z6)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of it, as a group.
module Z6Sub
  (G : DecSubgroup (FiniteGroup.group z6) 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup z6 G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- ℤ/n, addition modulo n, for any n.
module AnyN
  {n : ℕ} .{{_ : NonZero n}} where
  private 𝒢 = FiniteGroup.group (ℤ/ n)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of it, as a group.
module AnyNSub
  {n : ℕ} .{{_ : NonZero n}}
  (G : DecSubgroup (FiniteGroup.group (ℤ/ n)) 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (ℤ/ n) G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- ℤ/6, addition modulo 6.
module Six where
  private 𝒢 = FiniteGroup.group (ℤ/ 6)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of it, as a group.
module SixSub
  (G : DecSubgroup (FiniteGroup.group (ℤ/ 6)) 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (ℤ/ 6) G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- Sym(m), re-tabulated.
module RetabulatedSym
  {m : ℕ} where
  private 𝒢 = FiniteGroup.group
            (FinGroup.finiteGroup (Retabulation.retabulate (Sym m)))
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of it, as a group.
module RetabulatedSymSub
  {m : ℕ}
  (G : DecSubgroup
         (FinGroup.group (Retabulation.retabulate (Sym m))) 0ℓ) where
  private 𝒢 = FiniteGroup.group
            (AsGroup.asFiniteGroup
               (FinGroup.finiteGroup (Retabulation.retabulate (Sym m))) G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- Sym(3), re-tabulated.
module RetabulatedSym3 where
  private 𝒢 = FiniteGroup.group
            (FinGroup.finiteGroup (Retabulation.retabulate (Sym 3)))
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- S₃/A₃, S₃ by its table.
module QuotientS3 where
  private 𝒢 = FiniteGroup.group
            (Quotients.quotient s3
               (Generated.⟨_⟩ s3 S₃-quotient.𝔸₃)
               S₃-quotient.A₃◁S₃)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- (ℤ/6)/⟨3⟩, ℤ/6 by its table.
module QuotientZ6 where
  private 𝒢 = FiniteGroup.group
            (Quotients.quotient z6
               (Generated.⟨_⟩ z6 ℤ/6-quotients.𝕋)
               ℤ/6-quotients.⟨3⟩◁ℤ/6)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of the units of ℤ/p, p any prime, as a group.
module UnitsModPSub
  {p : ℕ} (pr : Prime p)
  (G : DecSubgroup (FiniteGroup.group (Units.U pr)) 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (Units.U pr) G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- The units of ℤ/7.
module UnitsMod7 where
  private 𝒢 = FiniteGroup.group (Units.U prime7)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- The units of a finite field.
module UnitsOfField
  (𝔽 : FinField) where
  private 𝒢 = FiniteGroup.group (FinField.units 𝔽)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- The units of the field ℤ/p.
module UnitsOfPrimeField
  {p : ℕ} (pr : Prime p) where
  private 𝒢 = FiniteGroup.group (FinField.units (primeField p pr))
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- The units of the field ℤ/7.
module UnitsOfField7 where
  private 𝒢 = FiniteGroup.group (FinField.units (primeField 7 prime7))
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- GL_n(F), for any finite field F.
module GLOverField
  (𝔽 : FinField) {n : ℕ} where
  private 𝒢 = FiniteGroup.group (GeneralLinear.GL 𝔽 n)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of it, as a group.
module GLOverFieldSub
  (𝔽 : FinField) {n : ℕ}
  (G : DecSubgroup (GeneralLinear.glGroup 𝔽 n) 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (GeneralLinear.GL 𝔽 n) G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- SL_n(F): the matrices of determinant 1, as a group.
module SLOverField
  (𝔽 : FinField) {n : ℕ} where
  private 𝒢 = FiniteGroup.group (SLTheory.SLGroup 𝔽 n)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- GL_n(p).
module GLOverPrimeField
  {p : ℕ} (pr : Prime p) {n : ℕ} where
  private 𝒢 = FiniteGroup.group (GeneralLinear.GL (primeField p pr) n)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- GL₂(2).
module GLTwo where
  private 𝒢 = FiniteGroup.group (GeneralLinear.GL 𝔽₂ 2)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- SL₂(2).
module SLTwo where
  private 𝒢 = FiniteGroup.group (SLTheory.SLGroup 𝔽₂ 2)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- The induced group of an arbitrary action of an arbitrary finite group.
module Induced
  (𝔾 : FiniteGroup 0ℓ 0ℓ) (X : Setoid 0ℓ 0ℓ)
  (A : Action 𝔾 X) (F : FiniteSetoid X) (d : Decidable (Setoid._≈_ X)) where
  private 𝒢 = FiniteGroup.group (InducedBy.inducedGroup A F d)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of it, as a group.
module InducedSub
  (𝔾 : FiniteGroup 0ℓ 0ℓ) (X : Setoid 0ℓ 0ℓ)
  (A : Action 𝔾 X) (F : FiniteSetoid X) (d : Decidable (Setoid._≈_ X))
  (G : DecSubgroup (FiniteGroup.group (InducedBy.inducedGroup A F d)) 0ℓ) where
  private 𝒢 = FiniteGroup.group
            (AsGroup.asFiniteGroup (InducedBy.inducedGroup A F d) G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- The induced group of D₄ on the cosets of a point stabilizer, where no
-- probe of the group's own section answers in a minute.
module InducedD₄ where
  private 𝒢 = FiniteGroup.group
            (InducedBy.inducedGroup
              (Actions.cosetAction D₄-on-square.D₄ D₄-on-cosets.G₀)
              (Cosets.rightCosets D₄-on-square.D₄ D₄-on-cosets.G₀)
              (Actions.sameRightCoset? D₄-on-square.D₄ D₄-on-cosets.G₀))
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of G × K, G and K any finite groups, as a group.
module AnyProductSub
  (𝔾 𝕂 : FiniteGroup 0ℓ 0ℓ)
  (G : DecSubgroup (FiniteGroup.group (𝔾 ×ᴳ 𝕂)) 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (𝔾 ×ᴳ 𝕂) G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- ℤ/2 × S₃, both by their tables.
module Z2×S3 where
  private 𝒢 = FiniteGroup.group (z2 ×ᴳ s3)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of ℤ/2 × S₃, as a group.
module Z2×S3Sub
  (G : DecSubgroup (FiniteGroup.group (z2 ×ᴳ s3)) 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (z2 ×ᴳ s3) G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- (ℤ/3)², ℤ/3 by its table.
module Z3² where
  private 𝒢 = FiniteGroup.group (z3 ^ᴳ 2)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of (ℤ/3)², as a group.
module Z3²Sub
  (G : DecSubgroup (FiniteGroup.group (z3 ^ᴳ 2)) 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (z3 ^ᴳ 2) G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- (ℤ/3)^Bool, ℤ/3 by its table.
module Z3^Bool where
  private 𝒢 = FiniteGroup.group (z3 ^ᴳ[ Boolᶠ ])
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- A subgroup of (ℤ/3)^Bool, as a group.
module Z3^BoolSub
  (G : DecSubgroup (FiniteGroup.group (z3 ^ᴳ[ Boolᶠ ])) 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (z3 ^ᴳ[ Boolᶠ ]) G)
  private C = 𝕌[ proj₁ 𝒢 ]
  open Setoid 𝔻[ proj₁ 𝒢 ]  using  ( _≈_ ; refl )

  module _ (let 𝒱 = Sealedᵍᵖ 𝒢) where

    -- a⁻¹b, from the view to the group.
    move-two : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul 𝒢 (inv 𝒢 a) b
    move-two a b =
      sealed-∙-cong-group 𝒢 (inv 𝒱 a) (inv 𝒢 a) b b
        (sealed-⁻¹-group 𝒢 a) (refl {b})

    -- (((ab)c)d)e, one factor at a time.
    move-five : (a b c d e : C)
      → mul 𝒱 (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) e
      ≈ mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e
    move-five a b c d e =
      sealed-∙-cong-group 𝒢
        (mul 𝒱 (mul 𝒱 (mul 𝒱 a b) c) d) (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e e
        (sealed-∙-cong-group 𝒢
          (mul 𝒱 (mul 𝒱 a b) c) (mul 𝒢 (mul 𝒢 a b) c) d d
          (sealed-∙-cong-group 𝒢 (mul 𝒱 a b) (mul 𝒢 a b) c c
            (sealed-∙-group 𝒢 a b) (refl {c}))
          (refl {d}))
        (refl {e})

    -- (ga)⁻¹(gb), the conclusion of `∼-congˡ`.
    move-cong : (g a b : C)
      → mul 𝒱 (inv 𝒱 (mul 𝒱 g a)) (mul 𝒱 g b)
      ≈ mul 𝒢 (inv 𝒢 (mul 𝒢 g a)) (mul 𝒢 g b)
    move-cong g a b =
      sealed-∙-cong-group 𝒢
        (inv 𝒱 (mul 𝒱 g a)) (inv 𝒢 (mul 𝒢 g a)) (mul 𝒱 g b) (mul 𝒢 g b)
        (sealed-⁻¹-cong-group 𝒢 (mul 𝒱 g a) (mul 𝒢 g a) (sealed-∙-group 𝒢 g a))
        (sealed-∙-group 𝒢 g b)

-- How a move is spelled, at A₄ = ⟨t, v₁⟩ in A₅ taken as a group, with K
-- the members of A₄ that lie in V = ⟨v₁, v₂⟩ (the group and the subgroup
-- of Groups.Subgroups.Examples.Sealed).  A definition left out was
-- measured alone, one to a module, on 2026-12-28 (probes/README.md).
module A₄InA₅ where
  private ℋ = AsGroup.asGroup a5 (Generated.⟨_⟩ a5 A₅.𝔸₄)
  private C = 𝕌[ proj₁ ℋ ]
  private K = AsGroup.restrict a5 (Generated.⟨_⟩ a5 A₅.𝔸₄)
                (Generated.⟨_⟩ a5 A₅.𝕍)
  private 𝑲 = K .proj₁ .proj₁
  open Setoid 𝔻[ proj₁ ℋ ]           using  ( _≈_ ; refl )
  open IsSubgroup (K .proj₁ .proj₂)  using  ( respects )

  module _ (let 𝒱 = Sealedᵍᵖ ℋ) where

    -- As the lemma spells them: both sides in the names of `Group-Op`
    -- itself, and the view by a `let`, which Agda replaces by `Sealedᵍᵖ ℋ`.
    spelled : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul ℋ (inv ℋ a) b
    spelled a b =
      sealed-∙-cong-group ℋ (inv 𝒱 a) (inv ℋ a) b b
        (sealed-⁻¹-group ℋ a) (refl {b})

    -- A membership carried along the move, `respects` given its elements.
    respects-given : (a b : C) → mul 𝒱 (inv 𝒱 a) b ∈ 𝑲 → mul ℋ (inv ℋ a) b ∈ 𝑲
    respects-given a b =
      respects {mul 𝒱 (inv 𝒱 a) b} {mul ℋ (inv ℋ a) b} (spelled a b)

    -- Left out: exhausts a 4 GB heap (after 29 s).  The elements of
    -- `respects` left to Agda.
    -- respects-implicit : (a b : C)
    --   → mul 𝒱 (inv 𝒱 a) b ∈ 𝑲 → mul ℋ (inv ℋ a) b ∈ 𝑲
    -- respects-implicit a b = respects (spelled a b)

    -- Left out: exhausts a 4 GB heap (after 22 s).  The group's side in
    -- the names of an opening, `open Group-Op ℋ using ( _∙_ ; _⁻¹ )`.
    -- group-opened : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ (a ⁻¹) ∙ b
    -- group-opened a b =
    --   sealed-∙-cong-group ℋ (inv 𝒱 a) (a ⁻¹) b b
    --     (sealed-⁻¹-group ℋ a) (refl {b})

    -- Left out: exhausts a 4 GB heap (after 22 s).  The statement as
    -- `spelled`, and the lemma's first element through a definition,
    -- `𝒮 = Sealedᵍᵖ ℋ`.
    -- elements-defined : (a b : C) → mul 𝒱 (inv 𝒱 a) b ≈ mul ℋ (inv ℋ a) b
    -- elements-defined a b =
    --   sealed-∙-cong-group ℋ (inv 𝒮 a) (inv ℋ a) b b
    --     (sealed-⁻¹-group ℋ a) (refl {b})

  -- Left out: exhausts a 4 GB heap (after 22 s).  The view named by a
  -- definition, `𝒮 = Sealedᵍᵖ ℋ`, in the statement and in the elements.
  -- view-defined : (a b : C) → mul 𝒮 (inv 𝒮 a) b ≈ mul ℋ (inv ℋ a) b
  -- view-defined a b =
  --   sealed-∙-cong-group ℋ (inv 𝒮 a) (inv ℋ a) b b
  --     (sealed-⁻¹-group ℋ a) (refl {b})

  -- Left out: exhausts a 4 GB heap (after 22 s).  The view's side in the
  -- names of an opening, `open Group-Op (Sealedᵍᵖ ℋ) using ()
  -- renaming ( _∙_ to _∙ᵛ_ ; _⁻¹ to _⁻¹ᵛ )`.
  -- view-opened : (a b : C) → (a ⁻¹ᵛ) ∙ᵛ b ≈ mul ℋ (inv ℋ a) b
  -- view-opened a b =
  --   sealed-∙-cong-group ℋ (a ⁻¹ᵛ) (inv ℋ a) b b
  --     (sealed-⁻¹-group ℋ a) (refl {b})

  -- The lemmas on cosets in the group itself, with no view.
  open Coset ℋ 𝑲 (K .proj₁ .proj₂)  using  ( ∼-sym ; ∼-trans )

  -- Given their elements, with the statement in the names of `Group-Op`
  -- itself, two of the three check at once.
  direct-sym : (a b : C) → mul ℋ (inv ℋ a) b ∈ 𝑲 → mul ℋ (inv ℋ b) a ∈ 𝑲
  direct-sym a b = ∼-sym {a} {b}

  direct-trans : (a b c : C) → mul ℋ (inv ℋ a) b ∈ 𝑲 → mul ℋ (inv ℋ b) c ∈ 𝑲
    → mul ℋ (inv ℋ a) c ∈ 𝑲
  direct-trans a b c = ∼-trans {a} {b} {c}

  -- Left out: exhausts a 4 GB heap (after 22 s).  The same statement in
  -- the names of an opening of `Group-Op ℋ`.
  -- direct-trans-opened : (a b c : C)
  --   → (a ⁻¹) ∙ b ∈ 𝑲 → (b ⁻¹) ∙ c ∈ 𝑲 → (a ⁻¹) ∙ c ∈ 𝑲
  -- direct-trans-opened a b c = ∼-trans {a} {b} {c}

  -- Left out: exhausts a 4 GB heap (after 21 s).  `∼-congˡ`, given its
  -- elements, the statement in the names of `Group-Op` itself.
  -- direct-cong : (g a b : C) → mul ℋ (inv ℋ a) b ∈ 𝑲
  --   → mul ℋ (inv ℋ (mul ℋ g a)) (mul ℋ g b) ∈ 𝑲
  -- direct-cong g a b = ∼-congˡ g {a} {b}

  -- Left out: each exhausts a 4 GB heap (after 31 s).  The three lemmas
  -- with their elements left to Agda.
  -- direct-sym-implicit : (a b : C)
  --   → mul ℋ (inv ℋ a) b ∈ 𝑲 → mul ℋ (inv ℋ b) a ∈ 𝑲
  -- direct-sym-implicit a b = ∼-sym
