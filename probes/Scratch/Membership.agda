{-# OPTIONS --without-K --exact-split --safe #-}

-- Two copies of agda-groups' AsGroup.asGroup, over a finite group and a
-- decidable subgroup as the original is: one exactly as the library writes
-- it, and one whose elements carry their proof of membership as an
-- irrelevant field.  The probes of Scratch.Baseline at a subgroup of Sym(m)
-- through each, beside the library's own.

-- bound: 100 ms
module Scratch.Membership where

open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( Σ ; _,_ ; proj₁ )
open import Function.Base                using  ( _∘_ )
open import Level                        using  ( 0ℓ )
open import Relation.Unary               using  ( Pred ; _∈_ )
import Relation.Binary.Construct.On as On

open import Classical.Structures.Group.Basic      using  ( Group ; module Group-Op ; setoidEqsToGroup )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )

open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Finite.Subset           using  ( subsetoid )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Group         using  ( module AsGroup )
open import Groups.Permutations.Symmetric  using  ( symGroup ; Sym )

-- The library's asGroup, copied as it is written.
module CopyR (𝔾 : FiniteGroup 0ℓ 0ℓ) where
  private 𝒢 = FiniteGroup.group 𝔾
  open Group-Op 𝒢     using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; ⁻¹-cong
                             ; assoc-law ; idˡ-law ; idʳ-law ; invˡ-law ; invʳ-law )
  open Subgroups 𝔾    using  ( isSubgroup ; subset )

  module _ (H : DecSubgroup 𝒢 0ℓ) where
    open IsSubgroup (isSubgroup H) using ( ∙-closed ; ε-closed ; ⁻¹-closed )

    asGroupR : Group 0ℓ 0ℓ
    asGroupR = setoidEqsToGroup  (subsetoid (subset H))
                                 (λ (x , p) (y , q) → x ∙ y , ∙-closed p q)
                                 (ε , ε-closed)
                                 (λ (x , p) → x ⁻¹ , ⁻¹-closed p)
                                 ∙-cong ⁻¹-cong
                                 (λ (a , _) (b , _) (c , _) → assoc-law a b c)
                                 (idˡ-law ∘ proj₁)
                                 (idʳ-law ∘ proj₁)
                                 (invˡ-law ∘ proj₁)
                                 (invʳ-law ∘ proj₁)

-- The same, with the proof of membership irrelevant.
module CopyI (𝔾 : FiniteGroup 0ℓ 0ℓ) where
  private 𝒢 = FiniteGroup.group 𝔾
  open FiniteGroup 𝔾  using  ( Carrier ; setoid )
  open Group-Op 𝒢     using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; ⁻¹-cong
                             ; assoc-law ; idˡ-law ; idʳ-law ; invˡ-law ; invʳ-law )
  open Subgroups 𝔾    using  ( isSubgroup ; set )

  module _ (H : DecSubgroup 𝒢 0ℓ) where
    open IsSubgroup (isSubgroup H) using ( ∙-closed ; ε-closed ; ⁻¹-closed )

    record Elt : Set where
      constructor elt
      field
        val   : Carrier
        .mem  : val ∈ set H

    open Elt using ( val )

    asGroupI : Group 0ℓ 0ℓ
    asGroupI = setoidEqsToGroup  (On.setoid {B = Elt} setoid val)
                                 (λ (elt x p) (elt y q) → elt (x ∙ y) (∙-closed p q))
                                 (elt ε ε-closed)
                                 (λ (elt x p) → elt (x ⁻¹) (⁻¹-closed p))
                                 ∙-cong ⁻¹-cong
                                 (λ a b c → assoc-law (val a) (val b) (val c))
                                 (idˡ-law ∘ val)
                                 (idʳ-law ∘ val)
                                 (invˡ-law ∘ val)
                                 (invʳ-law ∘ val)

-- Through the library's own asGroup ...
module Library {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G)) ] 0ℓ) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- bound: 200 ms
  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

-- ... through the copy as it is written ...
module Relevant {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
  (K : Pred 𝕌[ proj₁ (CopyR.asGroupR (Sym m) G) ] 0ℓ) where
  private 𝒢 = CopyR.asGroupR (Sym m) G
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  -- bound: 150 ms
  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

-- ... and through the copy with the membership irrelevant.
module Irrelevant {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
  (K : Pred 𝕌[ proj₁ (CopyI.asGroupI (Sym m) G) ] 0ℓ) where
  private 𝒢 = CopyI.asGroupI (Sym m) G
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p
