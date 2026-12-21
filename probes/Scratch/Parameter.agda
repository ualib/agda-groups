{-# OPTIONS --without-K --exact-split --safe #-}

-- Why issue 59's copy of AsGroup.asGroup cost many times the original: what
-- the module that builds the group takes as its parameter, and what that
-- parameter is given.  One product of three factors through two openings,
-- at a subgroup of Sym(m), through copies of asGroup that differ in one
-- thing each.  The slow ones take the group itself, or a finite group that
-- reduces to a constructor; the fast ones take a finite group, or a group,
-- that is defined by copatterns and so does not reduce on its own.

-- bound: 100 ms
module Scratch.Parameter where

open import Data.Nat.Base      using  ( ℕ )
open import Data.Product.Base  using  ( Σ ; _,_ ; proj₁ ; proj₂ )
open import Function.Base      using  ( _∘_ ; id )
open import Level              using  ( 0ℓ )
open import Relation.Unary     using  ( Pred ; _∈_ )

import Relation.Binary.Construct.On as On

open import Classical.Structures.Group.Basic      using  ( Group
                                                         ; module Group-Op
                                                         ; setoidEqsToGroup )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup
                                                         ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] ; 𝔻[_] )

open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Permutations.Symmetric  using  ( symGroup ; Sym )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Group         using  ( module AsGroup )

-- The issue's copy, as written: over a group, a predicate and a proof that
-- it is a subgroup.
module OverGroup (𝒢 : Group 0ℓ 0ℓ) (H : Pred 𝕌[ proj₁ 𝒢 ] 0ℓ)
                 (isH : IsSubgroup 𝒢 H) where
  open Group-Op 𝒢      using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; ⁻¹-cong ; assoc-law
                              ; idˡ-law ; idʳ-law ; invˡ-law ; invʳ-law )
  open IsSubgroup isH  using  ( ∙-closed ; ε-closed ; ⁻¹-closed )

  sub : Group 0ℓ 0ℓ
  sub = setoidEqsToGroup (On.setoid {B = Σ 𝕌[ proj₁ 𝒢 ] H} 𝔻[ proj₁ 𝒢 ] proj₁)
          (λ (x , p) (y , q) → x ∙ y , ∙-closed p q)
          (ε , ε-closed)
          (λ (x , p) → x ⁻¹ , ⁻¹-closed p)
          ∙-cong ⁻¹-cong
          (λ (a , _) (b , _) (c , _) → assoc-law a b c)
          (idˡ-law ∘ proj₁) (idʳ-law ∘ proj₁) (invˡ-law ∘ proj₁)
          (invʳ-law ∘ proj₁)

-- The same over a finite group, the predicate and the proof still apart:
-- the group is projected from the parameter at each use.
module OverFinite (𝔾 : FiniteGroup 0ℓ 0ℓ)
                  (H : Pred 𝕌[ proj₁ (FiniteGroup.group 𝔾) ] 0ℓ)
                  (isH : IsSubgroup (FiniteGroup.group 𝔾) H) where
  private 𝒢 = FiniteGroup.group 𝔾
  open Group-Op 𝒢      using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; ⁻¹-cong ; assoc-law
                              ; idˡ-law ; idʳ-law ; invˡ-law ; invʳ-law )
  open IsSubgroup isH  using  ( ∙-closed ; ε-closed ; ⁻¹-closed )

  sub : Group 0ℓ 0ℓ
  sub = setoidEqsToGroup (On.setoid {B = Σ 𝕌[ proj₁ 𝒢 ] H} 𝔻[ proj₁ 𝒢 ] proj₁)
          (λ (x , p) (y , q) → x ∙ y , ∙-closed p q)
          (ε , ε-closed)
          (λ (x , p) → x ⁻¹ , ⁻¹-closed p)
          ∙-cong ⁻¹-cong
          (λ (a , _) (b , _) (c , _) → assoc-law a b c)
          (idˡ-law ∘ proj₁) (idʳ-law ∘ proj₁) (invˡ-law ∘ proj₁)
          (invʳ-law ∘ proj₁)

-- The same over a group and a decidable subgroup of it.
module OverGroupDec (𝒢 : Group 0ℓ 0ℓ) (D : DecSubgroup 𝒢 0ℓ) where
  private
    H = proj₁ (proj₁ D)
    isH = proj₂ (proj₁ D)
  open Group-Op 𝒢      using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; ⁻¹-cong ; assoc-law
                              ; idˡ-law ; idʳ-law ; invˡ-law ; invʳ-law )
  open IsSubgroup isH  using  ( ∙-closed ; ε-closed ; ⁻¹-closed )

  sub : Group 0ℓ 0ℓ
  sub = setoidEqsToGroup (On.setoid {B = Σ 𝕌[ proj₁ 𝒢 ] H} 𝔻[ proj₁ 𝒢 ] proj₁)
          (λ (x , p) (y , q) → x ∙ y , ∙-closed p q)
          (ε , ε-closed)
          (λ (x , p) → x ⁻¹ , ⁻¹-closed p)
          ∙-cong ⁻¹-cong
          (λ (a , _) (b , _) (c , _) → assoc-law a b c)
          (idˡ-law ∘ proj₁) (idʳ-law ∘ proj₁) (invˡ-law ∘ proj₁)
          (invʳ-law ∘ proj₁)

-- Sym(m)'s group behind a definition by copatterns: it does not reduce
-- until one of its two components is asked for.
symGroupᶜ : ℕ → Group 0ℓ 0ℓ
proj₁ (symGroupᶜ m) = proj₁ (symGroup m)
proj₂ (symGroupᶜ m) = proj₂ (symGroup m)

-- Sym(m) as a finite group that reduces to its constructor.  The library's
-- Sym m is defined by a record expression, which Agda reads as copatterns.
Symᵏ : ℕ → FiniteGroup 0ℓ 0ℓ
Symᵏ m = id (record  { group = symGroup m
                     ; irredundant = FiniteGroup.irredundant (Sym m) })

-- The issue's copy, given the group itself: slow.
module Copy {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
  (K : Pred 𝕌[ proj₁ (OverGroup.sub (symGroup m) (Subgroups.set (Sym m) G)
                                    (Subgroups.isSubgroup (Sym m) G)) ] 0ℓ)
  where
  private
    𝒢 = OverGroup.sub (symGroup m) (Subgroups.set (Sym m) G)
                      (Subgroups.isSubgroup (Sym m) G)
    C = 𝕌[ proj₁ 𝒢 ]
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

-- The issue's copy, given the group projected from the finite group Sym m:
-- as slow, so the spelling of the argument is not the cause.
module CopyProjected {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
  (K : Pred 𝕌[ proj₁ (OverGroup.sub (FiniteGroup.group (Sym m))
                                    (Subgroups.set (Sym m) G)
                                    (Subgroups.isSubgroup (Sym m) G)) ] 0ℓ)
  where
  private
    𝒢 = OverGroup.sub (FiniteGroup.group (Sym m)) (Subgroups.set (Sym m) G)
                      (Subgroups.isSubgroup (Sym m) G)
    C = 𝕌[ proj₁ 𝒢 ]
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

-- The issue's copy, given the group behind copatterns: fast.
module CopyCopatterns {m : ℕ} (G : DecSubgroup (symGroupᶜ m) 0ℓ)
  (K : Pred 𝕌[ proj₁ (OverGroup.sub (symGroupᶜ m) (proj₁ (proj₁ G))
                                    (proj₂ (proj₁ G))) ] 0ℓ)
  where
  private
    𝒢 = OverGroup.sub (symGroupᶜ m) (proj₁ (proj₁ G)) (proj₂ (proj₁ G))
    C = 𝕌[ proj₁ 𝒢 ]
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

-- Over a finite group, the predicate and the proof apart: fast, so the
-- decidable subgroup is not the cause.
module Finite {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
  (K : Pred 𝕌[ proj₁ (OverFinite.sub (Sym m) (Subgroups.set (Sym m) G)
                                     (Subgroups.isSubgroup (Sym m) G)) ] 0ℓ)
  where
  private
    𝒢 = OverFinite.sub (Sym m) (Subgroups.set (Sym m) G)
                       (Subgroups.isSubgroup (Sym m) G)
    C = 𝕌[ proj₁ 𝒢 ]
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

-- Over a group and a decidable subgroup: slow.
module GroupDec {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
  (K : Pred 𝕌[ proj₁ (OverGroupDec.sub (symGroup m) G) ] 0ℓ) where
  private
    𝒢 = OverGroupDec.sub (symGroup m) G
    C = 𝕌[ proj₁ 𝒢 ]
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢

  -- bound: 150 ms
  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

-- The library's own asGroup, as it is: fast.
module Library {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
  (K : Pred 𝕌[ proj₁ (AsGroup.asGroup (Sym m) G) ] 0ℓ) where
  private
    𝒢 = AsGroup.asGroup (Sym m) G
    C = 𝕌[ proj₁ 𝒢 ]
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

-- The library's own asGroup, given the finite group that reduces to its
-- constructor: as slow as the issue's copy.
module LibraryConstructor {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
  (K : Pred 𝕌[ proj₁ (AsGroup.asGroup (Symᵏ m) G) ] 0ℓ) where
  private
    𝒢 = AsGroup.asGroup (Symᵏ m) G
    C = 𝕌[ proj₁ 𝒢 ]
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢

  -- bound: 150 ms
  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p
