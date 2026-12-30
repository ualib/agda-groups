---
layout: default
file: "src/Groups/Subgroups/Products.lagda.md"
title: "Groups.Subgroups.Products module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### Products of subgroups

This is the `Groups.Subgroups.Products` module of the agda-groups library.

For subgroups `H` and `K` of a finite group `G`, the set `HK` of the products
`h k` is the Agda Universal Algebra Library's complex product, decided as
`Groups.Subgroups.Basic`'s `H ∙ᵈ K` (Aschbacher, § 1: "For `X, Y ⊆ G` define
`XY = {xy : x ∈ X, y ∈ Y}`").  This module counts it and says when it is a
subgroup, as Aschbacher's (1.7) does, then applies the count to complements and
to internal direct products.  The results are the following:

+  **The product formula** (Aschbacher (1.7)(3); Gorenstein 1.2.2; Isaacs X.2;
   Kurzweil and Stellmacher 1.1.6; Rotman 2.20): `|HK| |H ∩ K| = |H| |K|`, and
   `|HK| = |H| |K| / |H ∩ K|`, Aschbacher's form.  The proof is Isaacs's and
   Kurzweil and Stellmacher's: the pairs `(h, k)` form a finite setoid of size
   `|H| |K|`, two pairs are related when they have one product, the classes
   correspond to the elements of `HK`, and each class has `|H ∩ K|` elements.
   So `|HK| = |KH|` (Gorenstein 1.2.2).
+  **When `HK` is a subgroup** (Aschbacher (1.7)(1); Gorenstein 1.2.2; Isaacs
   X.1; Kurzweil and Stellmacher 1.1.5; Rotman, Exercise 2.47): exactly when
   `HK = KH`, that library's `_permutes_`.  It proves that permuting subgroups
   have a subgroup for their product (`permuting-∙ᶜ-isSubgroup`); the converse
   needs only that `HK` is closed under inverses.  `H` and `K` permute when
   every element of `K` normalizes `H` (Aschbacher (1.7)(2)), and so when `H` is
   normal (that library's `normal-permutes`).  The product of two permuting
   subgroups is the decidable subgroup `product`, decided by the decider of
   `HK`.  Since `|HK| = |KH|`, the one inclusion `HK ⊆ KH` gives `HK = KH`, so a
   decider of permuting tests one inclusion.
+  **Complements** (Aschbacher, § 10): for `K` a complement to `N`, `N ∩ K = 1`
   and `NK = G` (`Groups.Subgroups.Notions`' `IsComplement`), `|N| |K| = |G|`
   and `|K| = |G : N|`; conversely, `N ∩ K = 1` and `|N| |K| = |G|` make `K` a
   complement.  Of two complements to `N`, one inside the other, each contains
   the other: that library's `complement-⊆-collapse`, for every group, by
   Dedekind's law.
+  **Internal direct products** (Aschbacher (1.9); Gorenstein 1.2.12; Isaacs
   X.22 and X.23; Kurzweil and Stellmacher 1.6.1; Rotman 2.29): for `M` and `N`
   normal with `M ∩ N = 1`, every element of `M` commutes with every element of
   `N` (that library's `normals-centralize`), `MN` is a normal subgroup of order
   `|M| |N|`, each of its elements is `m n` in exactly one way, and
   `(m, n) ↦ m n` is an isomorphism of the direct product `M × N` of `M` and `N`
   as groups (that library's `×ᵍ-Group`) with `MN`.
+  **Products and translates of decidable subsets**: the set `YZ` of the
   products of two decidable subsets is `Groups.Subgroups.Basic`'s `Y ∙ˢ Z`; the
   translate `y Z` is decided as the set of the `x` with `y⁻¹ x` in `Z`, it has
   the elements of the textbook's set of the `y z`, `z ↦ y z` is a bijection of
   `Z` with `y Z`, and `y Z ⊆ Y Z` for `y` in `Y`.

Dedekind's law (Aschbacher (1.14); Isaacs X.3) is that library's
`dedekindˡ` and `dedekindʳ`, which `complement-⊆-collapse` applies; no
statement here needs it for decidable subgroups.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Subgroups.Products where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Nat.Base                using  ( _*_ ; _/_ ; >-nonZero )
open import Data.Nat.DivMod              using  ( m*n/n≡m )
open import Data.Nat.Properties          using  ( *-comm ; *-identityʳ
                                                ; *-cancelʳ-≡ ; *-cancelˡ-≡ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ ; _×_
                                                ; ∃-syntax ; swap )
open import Data.Product.Relation.Binary.Pointwise.NonDependent
                                         using  ( _×ₛ_ )
open import Data.Unit.Base               using  ( tt )
open import Function.Bundles             using  ( Func ; Inverse ; _⇔_ ; mk⇔ )
open import Level                        using  ( Level ; _⊔_ ; lift ; lower )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl ; sym ; trans
                                                ; cong ; cong₂ )
open import Relation.Nullary.Decidable   using  ( Dec ; map′ ; _×?_ )
open import Relation.Unary               using  ( Pred ; _∈_ ; _⊆_ ; _≐_ ; _∩_ )

import Algebra.Properties.Group as GroupProperties
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group  using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Centralizer
                                     using  ( module Centralizer )
open import Classical.Structures.Group.Complements
                                     using  ( module Complements )
open import Classical.Structures.Group.Complexes
                                     using  ( module Complex )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )
open import Classical.Structures.Group.Product
                                     using  ( module GroupProduct )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; DecSubgroup )
open import Overture.Relations       using  ( Equivalence )
open import Setoid.Algebras.Basic    using  ( 𝔻[_] )
open import Setoid.Homomorphisms.Isomorphisms
                                     using  ( _≅_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Finite.Setoid        using  ( FiniteSetoid ; inverse⇒≡ )
open import Groups.Finite.Subset        using  ( DecSubset ; full ; subsetoid
                                               ; module Counting )
open import Groups.Finite.Sum           using  ( _×ᶠ_ ; module Partition )
open import Groups.Homomorphisms.Basic  using  ( module Isomorphisms )
open import Groups.Subgroups.Basic      using  ( module Subgroups )
open import Groups.Subgroups.Cosets     using  ( module Cosets )
open import Groups.Subgroups.Group      using  ( module AsGroup )
open import Groups.Subgroups.Notions    using  ( module Notions )

private variable α ρ : Level
```
-->

Everything below is about one finite group `𝔾`, the parameter of the module
`Products`.

<!--
```agda
module Products (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using  ( Carrier ; setoid ; finite ; order ; _≟_ )
  open Setoid setoid  using  ( _≈_ )
                      renaming ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans )
  open Group-Op 𝒢     using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; ⁻¹-cong ; assoc-law
                             ; idʳ-law )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using  ( ⁻¹-involutive ; ⁻¹-anti-homo-∙
                                       ; ⁻¹-anti-homo-// ; x∙y⁻¹≈ε⇒x≈y
                                       ; \\-leftDividesˡ ; \\-leftDividesʳ
                                       ; //-rightDividesˡ ; //-rightDividesʳ )
  open SetoidReasoning setoid   using  ( begin_ ; step-≈-⟩ ; step-≈-⟨ ; _∎ )
  open Complex 𝒢                using  ( _∙ᶜ_ ; mem-∙ᶜ ; ∙ᶜ-respects ; ∙ᶜ-mono )
  open Complements 𝒢            using  ( permuting-∙ᶜ-isSubgroup ; Factors
                                       ; Factors-sym ; complement-⊆-collapse )
  open Conjugate 𝒢              using  ( conj-syntax ; IsNormal ; conj-cong
                                       ; conj-∙-hom )
  open Centralizer 𝒢            using  ( normals-centralize )
  open Subgroups 𝔾              using  ( set ; isSubgroup ; subset ; ∣_∣
                                       ; H≐K⇒∣H∣≡∣K∣ ; liftᵈ ; trivial
                                       ; ∣trivial∣≡1 ; _∩ᵈ_ ; _∙ˢ_ ; _∙ᵈ_ ; _⊆?_
                                       ; Normalizes )
  open Cosets 𝔾                 using  ( index ; lagrange ; 0<∣H∣ )
  open AsGroup 𝔾                using  ( asGroup )
  open Notions 𝔾                using  ( IsComplement ; normal? )
  open Counting finite          using  ( P≐Q⇒∣P∣≡∣Q∣ ; P⊆Q∧∣P∣≡∣Q∣⇒P≐Q
                                       ; ∣full∣≡n ; ∣P∣≡n⇒∈P )
                                renaming  ( ∣_∣ to ∣_∣ˢ ; _⊆?_ to _⊆?ˢ_
                                          ; finite to finiteˢ )

  private variable ℓ ℓ′ ℓ₁ ℓ₂ : Level

  -- Permuting subsets, and a normal subgroup permuting with every subset.
  open Complements 𝒢 public using ( _permutes_ ; normal-permutes )

  private
    -- h₀ k₀ = h k gives h₀⁻¹ h = k₀ k⁻¹.
    shift : ∀ {h₀ k₀ h k} → h₀ ∙ k₀ ≈ h ∙ k → h₀ ⁻¹ ∙ h ≈ k₀ ∙ k ⁻¹
    shift {h₀} {k₀} {h} {k} e = begin
      h₀ ⁻¹ ∙ h                 ≈⟨ ∙-cong ≈refl (//-rightDividesʳ k h) ⟨
      h₀ ⁻¹ ∙ (h ∙ k ∙ k ⁻¹)    ≈⟨ ∙-cong ≈refl (∙-cong (≈sym e) ≈refl) ⟩
      h₀ ⁻¹ ∙ (h₀ ∙ k₀ ∙ k ⁻¹)  ≈⟨ assoc-law (h₀ ⁻¹) (h₀ ∙ k₀) (k ⁻¹) ⟨
      h₀ ⁻¹ ∙ (h₀ ∙ k₀) ∙ k ⁻¹  ≈⟨ ∙-cong (\\-leftDividesʳ h₀ k₀) ≈refl ⟩
      k₀ ∙ k ⁻¹                 ∎

    -- (h₀ t) (t⁻¹ k₀) = h₀ k₀.
    regroup : ∀ h₀ k₀ t → h₀ ∙ k₀ ≈ h₀ ∙ t ∙ (t ⁻¹ ∙ k₀)
    regroup h₀ k₀ t = begin
      h₀ ∙ k₀                 ≈⟨ ∙-cong ≈refl (\\-leftDividesˡ t k₀) ⟨
      h₀ ∙ (t ∙ (t ⁻¹ ∙ k₀))  ≈⟨ assoc-law h₀ t (t ⁻¹ ∙ k₀) ⟨
      h₀ ∙ t ∙ (t ⁻¹ ∙ k₀)    ∎

    -- h k = k h^(k⁻¹), where h^(k⁻¹) = k⁻¹ h k.
    swapˡ : ∀ k h → h ∙ k ≈ k ∙ h ^ (k ⁻¹)
    swapˡ k h = begin
      h ∙ k                         ≈⟨ \\-leftDividesˡ k (h ∙ k) ⟨
      k ∙ (k ⁻¹ ∙ (h ∙ k))          ≈⟨ ∙-cong ≈refl (assoc-law (k ⁻¹) h k) ⟨
      k ∙ (k ⁻¹ ∙ h ∙ k)
        ≈⟨ ∙-cong ≈refl (∙-cong ≈refl (⁻¹-involutive k)) ⟨
      k ∙ (k ⁻¹ ∙ h ∙ (k ⁻¹) ⁻¹)    ∎

    -- k h = h^k k, where h^k = k h k⁻¹.
    swapʳ : ∀ k h → k ∙ h ≈ h ^ k ∙ k
    swapʳ k h = ≈sym (//-rightDividesˡ k (k ∙ h))
```
-->

#### The product formula

The pairs `(h, k)`, `h` in `H` and `k` in `K`, compared in each place, form the
finite setoid `Pairs` of size `|H| |K|` (`Groups.Finite.Sum`'s `_×ᶠ_` of the
subsetoids of `H` and `K`).  Two pairs are related when they have one product, a
decidable equivalence coarser than the setoid's, so `Partition` of
`Groups.Finite.Sum` holds its classes, the *fibers* of the map `(h, k) ↦ h k`.

```agda
  module _ (H : DecSubgroup 𝒢 ℓ) (K : DecSubgroup 𝒢 ℓ′) where
    private
      module H = IsSubgroup (isSubgroup H)
      module K = IsSubgroup (isSubgroup K)

      -- The pairs (h , k), h in H and k in K, compared in each place.
      Pairs : Setoid _ _
      Pairs = subsetoid (subset H) ×ₛ subsetoid (subset K)

      -- The product h k of a pair.
      π : Setoid.Carrier Pairs → Carrier
      π ((h , _) , (k , _)) = h ∙ k

      -- Two pairs are related when they have one product.
      sameProduct : Equivalence (Setoid.Carrier Pairs) {ρ}
      sameProduct = (λ u v → π u ≈ π v) ,
                    record { refl = ≈refl ; sym = ≈sym ; trans = ≈trans }

      -- The pairs, a finite setoid of size |H| |K|.
      pairs : FiniteSetoid Pairs
      pairs = finiteˢ (subset H) ×ᶠ finiteˢ (subset K)

      module P = Partition pairs sameProduct (λ u v → π u ≟ π v)
                           (λ (e₁ , e₂) → ∙-cong e₁ e₂)
```

The pairs with the product of a pair `(h₀, k₀)` correspond to the elements `t`
of `H ∩ K`, by `t ↦ (h₀ t, t⁻¹ k₀)`, with inverse `(h, k) ↦ h₀⁻¹ h`, which lies
in `K` since `h₀ k₀ = h k` gives `h₀⁻¹ h = k₀ k⁻¹` (Isaacs X.2: "The pairs
`(hd, d⁻¹k)` are distinct for distinct elements `d ∈ D`").  So each fiber has
`|H ∩ K|` elements.  The fibers correspond to the elements of `HK` by
`(h, k) ↦ h k`, whose inverse reads off the factors that a member of `HK`
carries, so no factorization is chosen.  `Partition`'s `size≡#classes*k` then
gives `|H| |K| = |HK| |H ∩ K|`, and the cancellation of `|H ∩ K|`, which is
positive, gives Aschbacher's form.

```agda
    private
      -- The fiber of (h₀ , k₀) is in bijection with H ∩ K.
      fiber↔H∩K : (u : Setoid.Carrier Pairs)
        → Inverse (subsetoid (P.class u)) (subsetoid (subset (H ∩ᵈ K)))
      fiber↔H∩K ((h₀ , h₀∈H) , (k₀ , k₀∈K)) = record
        { to         = λ (((h , h∈H) , (k , k∈K)) , e) →
                       h₀ ⁻¹ ∙ h ,
                       H.∙-closed (H.⁻¹-closed h₀∈H) h∈H ,
                       K.respects (≈sym (shift e))
                                  (K.∙-closed k₀∈K (K.⁻¹-closed k∈K))
        ; from       = λ (t , t∈H , t∈K) →
                       ((h₀ ∙ t , H.∙-closed h₀∈H t∈H) ,
                        (t ⁻¹ ∙ k₀ , K.∙-closed (K.⁻¹-closed t∈K) k₀∈K)) ,
                       regroup h₀ k₀ t
        ; to-cong    = λ (e₁ , _) → ∙-cong ≈refl e₁
        ; from-cong  = λ e → ∙-cong ≈refl e , ∙-cong (⁻¹-cong e) ≈refl
        ; inverse    =
            (λ {t} (e₁ , _) →
               ≈trans (∙-cong ≈refl e₁) (\\-leftDividesʳ h₀ (proj₁ t))) ,
            (λ { {(((h , _) , (k , _)) , e)} {(t , _)} e′ →
                 ≈trans (∙-cong ≈refl e′) (\\-leftDividesˡ h₀ h) ,
                 (begin
                   t ⁻¹ ∙ k₀
                     ≈⟨ ∙-cong (⁻¹-cong (≈trans e′ (shift e))) ≈refl ⟩
                   (k₀ ∙ k ⁻¹) ⁻¹ ∙ k₀
                     ≈⟨ ∙-cong (⁻¹-anti-homo-// k₀ k) ≈refl ⟩
                   k ∙ k₀ ⁻¹ ∙ k₀
                     ≈⟨ //-rightDividesˡ k₀ k ⟩
                   k
                     ∎) })
        }

      -- So each fiber has |H ∩ K| elements.
      ∣fiber∣≡∣H∩K∣ : ∀ u → Counting.∣_∣ pairs (P.class u) ≡ ∣ H ∩ᵈ K ∣
      ∣fiber∣≡∣H∩K∣ u = inverse⇒≡  (Counting.finite pairs (P.class u))
                                   (finiteˢ (subset (H ∩ᵈ K))) (fiber↔H∩K u)

      -- The fibers correspond to the elements of HK, by (h , k) ↦ h k.
      fibers↔HK : Inverse P.classSetoid (subsetoid (H ∙ᵈ K))
      fibers↔HK = record
        { to         = λ u@((h , h∈H) , (k , k∈K)) →
                       π u , h , k , h∈H , k∈K , ≈refl
        ; from       = λ (_ , h , k , h∈H , k∈K , _) → (h , h∈H) , (k , k∈K)
        ; to-cong    = λ e → e
        ; from-cong  = λ { {(_ , _ , _ , _ , _ , x≈hk)}
                           {(_ , _ , _ , _ , _ , y≈hk)} e
                           → ≈trans (≈sym x≈hk) (≈trans e y≈hk) }
        ; inverse    =
            (λ { {(_ , _ , _ , _ , _ , x≈hk)} e → ≈trans e (≈sym x≈hk) }) ,
            (λ { {_} {(_ , _ , _ , _ , _ , x≈hk)} e → ≈trans (≈sym x≈hk) e })
        }

    -- The product formula (Aschbacher (1.7)(3)): |HK| |H ∩ K| = |H| |K|.
    product-formula : ∣ H ∙ᵈ K ∣ˢ * ∣ H ∩ᵈ K ∣ ≡ ∣ H ∣ * ∣ K ∣
    product-formula =
      trans  (cong (_* ∣ H ∩ᵈ K ∣)
                   (sym (inverse⇒≡ P.classes (finiteˢ (H ∙ᵈ K)) fibers↔HK)))
             (sym (P.size≡#classes*k P.classes ∣fiber∣≡∣H∩K∣))

    -- In Aschbacher's form, |HK| = |H| |K| / |H ∩ K|.
    product-formula/ :
      ∣ H ∙ᵈ K ∣ˢ ≡ (∣ H ∣ * ∣ K ∣ / ∣ H ∩ᵈ K ∣) ⦃ >-nonZero (0<∣H∣ (H ∩ᵈ K)) ⦄
    product-formula/ =
      trans  (sym (m*n/n≡m ∣ H ∙ᵈ K ∣ˢ ∣ H ∩ᵈ K ∣
                           ⦃ >-nonZero (0<∣H∣ (H ∩ᵈ K)) ⦄))
             (cong (λ m → (m / ∣ H ∩ᵈ K ∣) ⦃ >-nonZero (0<∣H∣ (H ∩ᵈ K)) ⦄)
                   product-formula)
```

#### When HK is a subgroup

The product formula for `H` and `K` and for `K` and `H`, with
`|H ∩ K| = |K ∩ H|`, gives `|HK| = |KH|` (Gorenstein 1.2.2:
"`|XY| = |YX| = |X||Y|/|X ∩ Y|`").  `HK` is a subgroup exactly when `HK = KH`
(Isaacs X.1).  If `HK` is closed under inverses, then `x` in `HK` gives
`x⁻¹ = h k`, so `x = k⁻¹ h⁻¹` lies in `KH`; and `k h = (h⁻¹ k⁻¹)⁻¹` lies in
`HK`.  If every element `k` of `K` normalizes `H`, then `h k = k (k⁻¹ h k)` and
`k h = (k h k⁻¹) k` (Aschbacher (1.7)(2), which says that `XY` is then a
subgroup).

```agda
  module _ (H : DecSubgroup 𝒢 ℓ) (K : DecSubgroup 𝒢 ℓ′) where
    private
      module H = IsSubgroup (isSubgroup H)
      module K = IsSubgroup (isSubgroup K)

    -- |HK| = |KH| (Gorenstein 1.2.2).
    ∣HK∣≡∣KH∣ : ∣ H ∙ᵈ K ∣ˢ ≡ ∣ K ∙ᵈ H ∣ˢ
    ∣HK∣≡∣KH∣ = *-cancelʳ-≡ ∣ H ∙ᵈ K ∣ˢ ∣ K ∙ᵈ H ∣ˢ ∣ H ∩ᵈ K ∣
      ⦃ >-nonZero (0<∣H∣ (H ∩ᵈ K)) ⦄
      (trans  (product-formula H K)
      (trans  (*-comm ∣ H ∣ ∣ K ∣)
      (trans  (sym (product-formula K H))
              (cong (∣ K ∙ᵈ H ∣ˢ *_)
                    (H≐K⇒∣H∣≡∣K∣ (K ∩ᵈ H) (H ∩ᵈ K) (swap , swap))))))

    -- If HK is closed under inverses, then HK = KH.
    ⁻¹-closed⇒permutes : (∀ {x} → x ∈ set H ∙ᶜ set K → x ⁻¹ ∈ set H ∙ᶜ set K)
      → set H permutes set K
    ⁻¹-closed⇒permutes inv = HK⊆KH , KH⊆HK
      where
      HK⊆KH : set H ∙ᶜ set K ⊆ set K ∙ᶜ set H
      HK⊆KH {x} x∈HK with inv x∈HK
      ... | h , k , h∈H , k∈K , x⁻¹≈hk =
        k ⁻¹ , h ⁻¹ , K.⁻¹-closed k∈K , H.⁻¹-closed h∈H ,
        (begin
          x              ≈⟨ ⁻¹-involutive x ⟨
          x ⁻¹ ⁻¹        ≈⟨ ⁻¹-cong x⁻¹≈hk ⟩
          (h ∙ k) ⁻¹     ≈⟨ ⁻¹-anti-homo-∙ h k ⟩
          k ⁻¹ ∙ h ⁻¹    ∎)

      KH⊆HK : set K ∙ᶜ set H ⊆ set H ∙ᶜ set K
      KH⊆HK {x} (k , h , k∈K , h∈H , x≈kh) =
        ∙ᶜ-respects (set H) (set K) eq
                    (inv (mem-∙ᶜ (H.⁻¹-closed h∈H) (K.⁻¹-closed k∈K)))
        where
        eq : (h ⁻¹ ∙ k ⁻¹) ⁻¹ ≈ x
        eq = begin
          (h ⁻¹ ∙ k ⁻¹) ⁻¹    ≈⟨ ⁻¹-anti-homo-∙ (h ⁻¹) (k ⁻¹) ⟩
          k ⁻¹ ⁻¹ ∙ h ⁻¹ ⁻¹   ≈⟨ ∙-cong (⁻¹-involutive k) (⁻¹-involutive h) ⟩
          k ∙ h               ≈⟨ x≈kh ⟨
          x                   ∎

    -- HK is a subgroup exactly when HK = KH (Aschbacher (1.7)(1)).
    isSubgroup⇔permutes : IsSubgroup 𝒢 (set H ∙ᶜ set K) ⇔ set H permutes set K
    isSubgroup⇔permutes =
      mk⇔ (λ sg → ⁻¹-closed⇒permutes (IsSubgroup.⁻¹-closed sg))
          (permuting-∙ᶜ-isSubgroup (isSubgroup H) (isSubgroup K))

    -- A subgroup K whose elements normalize H permutes with it
    -- (Aschbacher (1.7)(2)).
    normalizes⇒permutes : set K ⊆ Normalizes H → set H permutes set K
    normalizes⇒permutes N =
      (λ (h , k , h∈H , k∈K , x≈hk) →
         k , h ^ (k ⁻¹) , k∈K , N k∈K h∈H .proj₂ , ≈trans x≈hk (swapˡ k h)) ,
      (λ (k , h , k∈K , h∈H , x≈kh) →
         h ^ k , k , N k∈K h∈H .proj₁ , k∈K , ≈trans x≈kh (swapʳ k h))
```

The product `HK` of two permuting subgroups is a decidable subgroup, with the
predicate of the set `HK` and its decider; its order is the size of `HK` by
definition.  For a normal `N`, `product N K (normal-permutes (set K) N-normal)`
is `NK`.  Since `|HK| = |KH|`, an inclusion `HK ⊆ KH` is an equality
(`Groups.Finite.Subset`'s `P⊆Q∧∣P∣≡∣Q∣⇒P≐Q`), so permuting is decided by one
inclusion of decidable subsets.

```agda
    -- The subgroup HK, for H and K that permute.
    product : set H permutes set K → DecSubgroup 𝒢 (α ⊔ ρ ⊔ ℓ ⊔ ℓ′)
    product p =
      ( set H ∙ᶜ set K ,
        permuting-∙ᶜ-isSubgroup (isSubgroup H) (isSubgroup K) p ) ,
      DecSubset.decide (H ∙ᵈ K)

    -- Its order is the size of the set HK.
    ∣product∣≡∣HK∣ : (p : set H permutes set K) → ∣ product p ∣ ≡ ∣ H ∙ᵈ K ∣ˢ
    ∣product∣≡∣HK∣ p = refl

    -- One inclusion suffices: HK ⊆ KH gives HK = KH.
    HK⊆KH⇒permutes : set H ∙ᶜ set K ⊆ set K ∙ᶜ set H → set H permutes set K
    HK⊆KH⇒permutes HK⊆KH = P⊆Q∧∣P∣≡∣Q∣⇒P≐Q (H ∙ᵈ K) (K ∙ᵈ H) HK⊆KH ∣HK∣≡∣KH∣

    -- So whether H and K permute is decided by one inclusion.
    permutes? : Dec (set H permutes set K)
    permutes? = map′ HK⊆KH⇒permutes proj₁ ((H ∙ᵈ K) ⊆?ˢ (K ∙ᵈ H))
```

#### Complements

For `K` a complement to `N`, `N ∩ K` is trivial, so `|N ∩ K| = 1`, and `NK` is
the whole group, so `|NK| = |G|`; the product formula gives `|N| |K| = |G|`, and
Lagrange's theorem, `|G| = |G : N| |N|`, gives `|K| = |G : N|` after the
cancellation of `|N|`, which is positive.  Conversely, `N ∩ K = 1` and
`|N| |K| = |G|` give `|NK| = |G|`, so every element is in `NK`.

```agda
  module _ (N : DecSubgroup 𝒢 ℓ) (K : DecSubgroup 𝒢 ℓ′) where
    private
      module N = IsSubgroup (isSubgroup N)
      module K = IsSubgroup (isSubgroup K)

    -- N ∩ K ⊆ 1 gives |N ∩ K| = 1.
    ∣N∩K∣≡1 : set N ∩ set K ⊆ set trivial → ∣ N ∩ᵈ K ∣ ≡ 1
    ∣N∩K∣≡1 meet = trans
      (H≐K⇒∣H∣≡∣K∣ (N ∩ᵈ K) trivial
        ( meet ,
          λ x≈ε →  N.respects (≈sym x≈ε) N.ε-closed ,
                   K.respects (≈sym x≈ε) K.ε-closed ))
      ∣trivial∣≡1

    -- NK = G gives |NK| = |G|.
    ∣NK∣≡∣G∣ : Factors (set N) (set K) → ∣ N ∙ᵈ K ∣ˢ ≡ order
    ∣NK∣≡∣G∣ fac =
      trans  (P≐Q⇒∣P∣≡∣Q∣ (N ∙ᵈ K) full ((λ _ → tt) , (λ {x} _ → fac x)))
             ∣full∣≡n

    -- A complement K of N has |N| |K| = |G| ...
    ∣N∣*∣K∣≡∣G∣ : IsComplement N K → ∣ N ∣ * ∣ K ∣ ≡ order
    ∣N∣*∣K∣≡∣G∣ c =
      trans  (sym (product-formula N K))
             (trans  (cong₂ _*_ (∣NK∣≡∣G∣ (IsComplement.factors c))
                                (∣N∩K∣≡1 (IsComplement.meet c)))
                     (*-identityʳ order))

    -- ... so |K| = |G : N|.
    ∣K∣≡index : IsComplement N K → ∣ K ∣ ≡ index N
    ∣K∣≡index c = *-cancelˡ-≡ (∣ K ∣) (index N) (∣ N ∣) ⦃ >-nonZero (0<∣H∣ N) ⦄
      (trans (∣N∣*∣K∣≡∣G∣ c) (trans (lagrange N) (*-comm (index N) ∣ N ∣)))

    -- Conversely, N ∩ K ⊆ 1 and |N| |K| = |G| make K a complement of N.
    orders⇒complement : set N ∩ set K ⊆ set trivial → ∣ N ∣ * ∣ K ∣ ≡ order
      → IsComplement N K
    orders⇒complement meet e = record
      { meet     = λ {x} → meet {x}
      ; factors  = ∣P∣≡n⇒∈P (N ∙ᵈ K)
          (trans  (sym (*-identityʳ ∣ N ∙ᵈ K ∣ˢ))
          (trans  (cong (∣ N ∙ᵈ K ∣ˢ *_) (sym (∣N∩K∣≡1 meet)))
          (trans  (product-formula N K) e)))
      }
```

Of two complements to `N`, one inside the other, each contains the other: that
library's `complement-⊆-collapse` (for subgroups `H ⊆ B₁ ⊆ B₂` and `A` with
`A ∩ B₂ ⊆ H` and `B₁A = G`, `B₂ ⊆ B₁`, by Dedekind's law), with `H` the trivial
subgroup and `A = N`, after `Factors-sym` turns `NK₁ = G` into `K₁N = G`.  It
takes `B₁` and `B₂` at one level, so `K₁` and `K₂` are lifted to the larger of
theirs (`liftᵈ`).  The orders would give it again for a finite group; one proof
is enough.

```agda
  module _ (N : DecSubgroup 𝒢 ℓ)
           (K₁ : DecSubgroup 𝒢 ℓ₁) (K₂ : DecSubgroup 𝒢 ℓ₂) where

    -- Comparable complements are equal.
    complement-⊆⇒≐ : IsComplement N K₁ → IsComplement N K₂
      → set K₁ ⊆ set K₂ → set K₁ ≐ set K₂
    complement-⊆⇒≐ c₁ c₂ K₁⊆K₂ = K₁⊆K₂ , λ x∈K₂ → lower (collapse (lift x∈K₂))
      where
      module K₁ = IsSubgroup (isSubgroup K₁)
      collapse : set (liftᵈ ℓ₁ K₂) ⊆ set (liftᵈ ℓ₂ K₁)
      collapse = complement-⊆-collapse {H = set trivial} {A = set N}
        (isSubgroup (liftᵈ ℓ₂ K₁)) (isSubgroup (liftᵈ ℓ₁ K₂))
        (λ x≈ε → lift (K₁.respects (≈sym x≈ε) K₁.ε-closed))
        (λ k → lift (K₁⊆K₂ (lower k)))
        (λ (n , k) → IsComplement.meet c₂ (n , lower k))
        (Factors-sym (isSubgroup N) (isSubgroup (liftᵈ ℓ₂ K₁))
                     (λ x → ∙ᶜ-mono (λ n → n) lift (IsComplement.factors c₁ x)))
```

#### Internal direct products

`IsDirect M N` says that `M` and `N` are normal and meet trivially, the
hypotheses of Aschbacher's (1.9)(2) for two factors; it is decided by
`Groups.Subgroups.Notions`' `normal?` and an inclusion.  Then `M` and `N`
permute (`normal-permutes`), and the subgroup `MN` is
`product M N (direct-permutes M N D)`.  Its order is `|M| |N|`, by the product
formula with `|M ∩ N| = 1`; it is normal, since `(m n)ᵍ = mᵍ nᵍ`; and
`m n = m′ n′` gives `m⁻¹ m′ = n n′⁻¹` in `M ∩ N`, so `m = m′` and `n = n′`.

```agda
  -- M and N are normal and meet trivially.
  record IsDirect (M : DecSubgroup 𝒢 ℓ) (N : DecSubgroup 𝒢 ℓ′)
    : Type (α ⊔ ρ ⊔ ℓ ⊔ ℓ′) where
    field
      normalˡ  : IsNormal (set M)
      normalʳ  : IsNormal (set N)
      meet     : set M ∩ set N ⊆ set trivial

  -- It is decidable.
  isDirect? : (M : DecSubgroup 𝒢 ℓ) (N : DecSubgroup 𝒢 ℓ′) → Dec (IsDirect M N)
  isDirect? M N =
    map′  (λ (m , n , d) → record  { normalˡ = m ; normalʳ = n
                                   ; meet = λ {x} → d {x} })
          (λ D → IsDirect.normalˡ D , IsDirect.normalʳ D ,
                 λ {x} → IsDirect.meet D {x})
          (normal? M ×? normal? N ×? ((M ∩ᵈ N) ⊆? trivial))

  module _ (M : DecSubgroup 𝒢 ℓ) (N : DecSubgroup 𝒢 ℓ′) (D : IsDirect M N) where
    private
      module M = IsSubgroup (isSubgroup M)
      module N = IsSubgroup (isSubgroup N)
    open IsDirect D using ( normalˡ ; normalʳ ; meet )

    -- Every element of M commutes with every element of N.
    direct-commute : ∀ {m n} → m ∈ set M → n ∈ set N → m ∙ n ≈ n ∙ m
    direct-commute {m} m∈M n∈N = ≈sym
      (normals-centralize (isSubgroup M) (isSubgroup N) normalˡ normalʳ
                          (λ w∈M w∈N → meet (w∈M , w∈N)) n∈N m m∈M)

    -- M and N permute.
    direct-permutes : set M permutes set N
    direct-permutes = normal-permutes (set N) normalˡ

    -- MN is normal.
    direct-normal : IsNormal (set M ∙ᶜ set N)
    direct-normal g (m , n , m∈M , n∈N , x≈mn) =
      m ^ g , n ^ g , normalˡ g m∈M , normalʳ g n∈N ,
      ≈trans (conj-cong g x≈mn) (conj-∙-hom g m n)

    -- |MN| = |M| |N|.
    ∣MN∣≡∣M∣*∣N∣ : ∣ M ∙ᵈ N ∣ˢ ≡ ∣ M ∣ * ∣ N ∣
    ∣MN∣≡∣M∣*∣N∣ =
      trans  (sym (*-identityʳ ∣ M ∙ᵈ N ∣ˢ))
             (trans (cong (∣ M ∙ᵈ N ∣ˢ *_) (sym (∣N∩K∣≡1 M N meet)))
                    (product-formula M N))

    -- Each element of MN is m n in exactly one way.
    direct-unique : ∀ {m n m′ n′} → m ∈ set M → n ∈ set N
      → m′ ∈ set M → n′ ∈ set N → m ∙ n ≈ m′ ∙ n′ → (m ≈ m′) × (n ≈ n′)
    direct-unique {m} {n} {m′} {n′} m∈M n∈N m′∈M n′∈N e =
      (begin
        m                 ≈⟨ idʳ-law m ⟨
        m ∙ ε             ≈⟨ ∙-cong ≈refl e₀ ⟨
        m ∙ (m ⁻¹ ∙ m′)   ≈⟨ \\-leftDividesˡ m m′ ⟩
        m′                ∎) ,
      x∙y⁻¹≈ε⇒x≈y n n′ (≈trans (≈sym (shift e)) e₀)
      where
      e₀ : m ⁻¹ ∙ m′ ≈ ε
      e₀ = meet ( M.∙-closed (M.⁻¹-closed m∈M) m′∈M ,
                  N.respects  (≈sym (shift e))
                              (N.∙-closed n∈N (N.⁻¹-closed n′∈N)) )
```

The map `(m, n) ↦ m n` is an isomorphism of the direct product `M × N` of `M`
and `N` as groups (that library's `×ᵍ-Group` of `asGroup M` and `asGroup N`)
with `MN` as a group (Isaacs X.23).  Its inverse reads off the factors that a
member of `MN` carries, and respects equality by the uniqueness of the factors;
the map preserves the product since `n₁` and `m₂` commute, so
`Groups.Homomorphisms.Basic`'s `groupIso` makes the pair an isomorphism.  The
isomorphism is between groups, not finite groups: `Groups.Products.Direct`'s
`direct-≅ᴳ` restates it between finite groups.

```agda
    private
      -- M × N, the direct product of M and N as groups.
      M×N : Group _ _
      M×N = GroupProduct.×ᵍ-Group (asGroup M) (asGroup N)

      -- MN as a group.
      MN : Group _ _
      MN = asGroup (product M N direct-permutes)

      -- (m , n) ↦ m n ...
      mult : Func 𝔻[ proj₁ M×N ] 𝔻[ proj₁ MN ]
      mult = record
        { to    = λ ((m , m∈M) , (n , n∈N)) → m ∙ n , m , n , m∈M , n∈N , ≈refl
        ; cong  = λ (e₁ , e₂) → ∙-cong e₁ e₂ }

      -- ... with inverse x ↦ (m , n), for x = m n.
      split : Func 𝔻[ proj₁ MN ] 𝔻[ proj₁ M×N ]
      split = record
        { to    = λ (_ , m , n , m∈M , n∈N , _) → (m , m∈M) , (n , n∈N)
        ; cong  = λ { {(_ , _ , _ , m∈M , n∈N , x≈mn)}
                      {(_ , _ , _ , m′∈M , n′∈N , y≈mn′)} e
                      → direct-unique m∈M n∈N m′∈M n′∈N
                                      (≈trans (≈sym x≈mn) (≈trans e y≈mn′)) } }

    -- The internal direct product MN is isomorphic to M × N.
    direct-≅ : proj₁ M×N ≅ proj₁ MN
    direct-≅ = Isomorphisms.groupIso M×N MN mult split
      (λ ((m₁ , _) , (n₁ , n₁∈N)) ((m₂ , m₂∈M) , (n₂ , _)) → begin
        m₁ ∙ m₂ ∙ (n₁ ∙ n₂)    ≈⟨ assoc-law m₁ m₂ (n₁ ∙ n₂) ⟩
        m₁ ∙ (m₂ ∙ (n₁ ∙ n₂))  ≈⟨ ∙-cong ≈refl (assoc-law m₂ n₁ n₂) ⟨
        m₁ ∙ (m₂ ∙ n₁ ∙ n₂)
          ≈⟨ ∙-cong ≈refl (∙-cong (direct-commute m₂∈M n₁∈N) ≈refl) ⟩
        m₁ ∙ (n₁ ∙ m₂ ∙ n₂)    ≈⟨ ∙-cong ≈refl (assoc-law n₁ m₂ n₂) ⟩
        m₁ ∙ (n₁ ∙ (m₂ ∙ n₂))  ≈⟨ assoc-law m₁ n₁ (m₂ ∙ n₂) ⟨
        m₁ ∙ n₁ ∙ (m₂ ∙ n₂)    ∎)
      (λ (_ , _ , _ , _ , _ , x≈mn) → ≈sym x≈mn)
      (λ _ → ≈refl , ≈refl)
```

#### Products and translates of decidable subsets

The set `YZ` of the products of two decidable subsets `Y` and `Z` is
`Groups.Subgroups.Basic`'s `Y ∙ˢ Z`, of which `H ∙ᵈ K` is the case of two
subgroups.  The translate `y Z` of a decidable subset `Z` by an element `y` is
given in the two forms of `Groups.Subgroups.Cosets`' left cosets: the textbook's
set of the products `y z`, `z` in `Z`, and the decided set of the `x` with
`y⁻¹ x` in `Z`, with the theorem that they have the same elements.  The map
`z ↦ y z` is a bijection of `Z` with `y Z`, with inverse `x ↦ y⁻¹ x`, so `y Z`
has the size of `Z`; and `y Z` lies in `Y Z` for `y` in `Y`.

```agda
  module _ {p} (y : Carrier) (Z : DecSubset setoid p) where
    private
      module Z = DecSubset Z

    -- The textbook's translate y Z: the products y z, z in Z.
    translate : Pred Carrier (α ⊔ ρ ⊔ p)
    translate x = ∃[ z ] (z ∈ Z.set × x ≈ y ∙ z)

    -- The translate y Z, decided: the x with y⁻¹ x in Z.
    translateᵈ : DecSubset setoid p
    translateᵈ = record
      { set       = λ x → y ⁻¹ ∙ x ∈ Z.set
      ; respects  = λ x≈x′ → Z.respects (∙-cong ≈refl x≈x′)
      ; decide    = λ x → Z.decide (y ⁻¹ ∙ x)
      }

    -- It is the textbook's y Z.
    translateᵈ-≐ : DecSubset.set translateᵈ ≐ translate
    translateᵈ-≐ =
      (λ {x} z∈Z → y ⁻¹ ∙ x , z∈Z , ≈sym (\\-leftDividesˡ y x)) ,
      (λ (z , z∈Z , x≈yz)
         → Z.respects  (≈sym (≈trans (∙-cong ≈refl x≈yz) (\\-leftDividesʳ y z)))
                       z∈Z)

    -- z ↦ y z, a bijection of Z with y Z.
    Z↔yZ : Inverse (subsetoid Z) (subsetoid translateᵈ)
    Z↔yZ = record
      { to         = λ (z , z∈Z) →
                     y ∙ z , Z.respects (≈sym (\\-leftDividesʳ y z)) z∈Z
      ; from       = λ (x , z∈Z) → y ⁻¹ ∙ x , z∈Z
      ; to-cong    = ∙-cong ≈refl
      ; from-cong  = ∙-cong ≈refl
      ; inverse    =  (λ {x} e →  ≈trans  (∙-cong ≈refl e)
                                          (\\-leftDividesˡ y (proj₁ x))) ,
                      (λ {x} e →  ≈trans  (∙-cong ≈refl e)
                                          (\\-leftDividesʳ y (proj₁ x)))
      }

    -- So y Z has the size of Z.
    ∣yZ∣≡∣Z∣ : ∣ translateᵈ ∣ˢ ≡ ∣ Z ∣ˢ
    ∣yZ∣≡∣Z∣ = sym (inverse⇒≡ (finiteˢ Z) (finiteˢ translateᵈ) Z↔yZ)

  -- For y in Y, the translate y Z lies in Y Z.
  yZ⊆YZ : (Y : DecSubset setoid ℓ) (Z : DecSubset setoid ℓ′) {y : Carrier}
    → y ∈ DecSubset.set Y
    → DecSubset.set (translateᵈ y Z) ⊆ DecSubset.set (Y ∙ˢ Z)
  yZ⊆YZ Y Z {y} y∈Y {x} z∈Z =
    y , y ⁻¹ ∙ x , y∈Y , z∈Z , ≈sym (\\-leftDividesˡ y x)
```
