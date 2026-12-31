---
layout: default
file: "src/Groups/Subgroups/Normalizers.lagda.md"
title: "Groups.Subgroups.Normalizers module"
date: "2026-12-07"
author: "the agda-groups development team"
---

### Normalizers, centralizers and the center

This is the `Groups.Subgroups.Normalizers` module of the agda-groups library.

`Groups.Subgroups.Basic` defines the normalizer `N_G(H)` of a subgroup `H`, the
`g` for which conjugation by `g` and by `g⁻¹` maps `H` into `H`, with the
theorem that this is the textbook's condition `g H g⁻¹ = H`; and the centralizer
`C_G(S)` of a decidable subset `S`, the Agda Universal Algebra Library's `C[_]`.
This module adds what finiteness and the textbook give them (Aschbacher, § 1),
as follows:

+  **Conjugates have the order of `H`**: `x ↦ g x g⁻¹` is a bijection of
   `g⁻¹ H g` with `H`, so `|H^g| = |g H g⁻¹| = |H|`.
+  **One inclusion suffices**: in a finite group, `g H g⁻¹ ⊆ H` gives
   `g H g⁻¹ = H`, since the two have the same order (`H⊆K∧∣H∣≡∣K∣⇒H≐K`), and so
   does `g⁻¹ H g ⊆ H`.  So `g` normalizes `H` exactly when `g H g⁻¹ ⊆ H`, and
   the normalizer's decider may test one inclusion, half the questions of the
   textbook decider.
+  **`N_G(H)` is the largest subgroup in which `H` is normal** (Aschbacher,
   § 1): `H` lies in `N_G(H)` and is normal in it, as a subgroup of `N_G(H)`
   taken as a group (`Groups.Subgroups.Group`), and every subgroup `K` that
   holds `H`, with `H` normal in `K`, lies in `N_G(H)`.  So `H` is normal in `G`
   exactly when `N_G(H)` holds every element.
+  **The centralizer of an element**: `C_G(x)` is the centralizer of the
   singleton `{x}`, the textbook's definition, and is decided by one comparison,
   `g x = x g`.
+  **The center** `Z(G) = C_G(G)` (Aschbacher, § 1), the elements that commute
   with every element: a decidable subgroup, normal and abelian, inside every
   `C_G(x)`; and `G` is abelian exactly when `Z(G)` is `G`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Subgroups.Normalizers where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ ; _×_ )
open import Function.Bundles             using  ( _⇔_ ; mk⇔ )
open import Level                        using  ( Level ; _⊔_ ; 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.Definitions  using  ( _Respects_ )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; sym )
open import Relation.Nullary.Decidable   using  ( Dec ; map′ ; _→?_ )
open import Relation.Unary               using  ( Pred ; _∈_ ; _⊆_ ; _≐_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Centralizer
                                     using  ( module Centralizer )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; DecSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group       using  ( FiniteGroup )
open import Groups.Finite.Setoid      using  ( inverse⇒≡ )
open import Groups.Finite.Subset      using  ( DecSubset ; module Counting )
open import Groups.Subgroups.Basic    using  ( module Subgroups )
open import Groups.Subgroups.Group    using  ( module AsGroup )
open import Groups.Subgroups.Notions  using  ( module Notions )

private variable α ρ : Level
```
-->

Everything below is about one finite group `𝔾`, the parameter of the module
`Normalizers`.

<!--
```agda
module Normalizers (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾    using  ( Carrier ; setoid ; finite ; _≟_ ; all? )
  open Setoid setoid    using  ( _≈_ )
                        renaming  ( refl to ≈refl ; sym to ≈sym
                                  ; trans to ≈trans )
  open Group-Op 𝒢       using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong )
  open Conjugate 𝒢      using  ( conj-syntax ; conjugate-syntax ; IsNormal
                               ; conj-cong ; conj-conj⁻¹ ; conj⁻¹-conj
                               ; mem-conjugate ; fullSubgroupIsnormal )
  open Centralizer 𝒢    using  ( C-isNormal )
  open Subgroups 𝔾      using  ( set ; isSubgroup ; _∈?_ ; subset ; ∣_∣ ; whole
                               ; preimage ; conjugateᵈ ; Normalizes
                               ; normalizes-isSubgroup ; normalizer
                               ; centralizer ; ≐-isSubgroup
                               ; H⊆K∧∣H∣≡∣K∣⇒H≐K )
  open Notions 𝔾        using  ( IsAbelian ; Abelian )
  open AsGroup 𝔾        using  ( asGroup ; restrict )
  open Counting finite  using  () renaming ( finite to finiteˢ )

  private variable ℓ ℓ′ : Level
```
-->

#### Conjugates have the order of the subgroup

Write `x ^ g` for `g x g⁻¹`, the Agda Universal Algebra Library's conjugation.
The preimage of `H` under conjugation by `g`, `preimage g H`, is Aschbacher's
`H^g = g⁻¹ H g`, and `x ↦ x ^ g` maps it onto `H`, with `y ↦ y ^ g⁻¹` as its
inverse; so the two have the same order.  The conjugate `g H g⁻¹`,
`conjugateᵈ g H`, is the preimage under conjugation by `g⁻¹`.

```agda
  -- H^g = g⁻¹ H g has the order of H ...
  ∣preimage∣≡∣H∣ : (g : Carrier) (H : DecSubgroup 𝒢 ℓ)
    → ∣ preimage g H ∣ ≡ ∣ H ∣
  ∣preimage∣≡∣H∣ g H =
    inverse⇒≡ (finiteˢ (subset (preimage g H))) (finiteˢ (subset H)) record
      { to         = λ (x , p) → x ^ g , p
      ; from       = λ (y , q)
                     → y ^ (g ⁻¹) , respects (≈sym (conj-conj⁻¹ g y)) q
      ; to-cong    = conj-cong g
      ; from-cong  = conj-cong (g ⁻¹)
      ; inverse    =  (λ {y} e → ≈trans  (conj-cong g e)
                                         (conj-conj⁻¹ g (proj₁ y)))
                   ,  (λ {x} e → ≈trans  (conj-cong (g ⁻¹) e)
                                         (conj⁻¹-conj g (proj₁ x)))
      }
    where open IsSubgroup (isSubgroup H) using ( respects )

  -- ... and so does g H g⁻¹.
  ∣conjugateᵈ∣≡∣H∣ : (g : Carrier) (H : DecSubgroup 𝒢 ℓ)
    → ∣ conjugateᵈ g H ∣ ≡ ∣ H ∣
  ∣conjugateᵈ∣≡∣H∣ g = ∣preimage∣≡∣H∣ (g ⁻¹)
```

#### One inclusion suffices

If conjugation by `g` maps `H` into `H`, then `H` lies in `g⁻¹ H g`, which has
the order of `H`, so the two are equal, and conjugation by `g⁻¹` maps `H` into
`H` too.  The same holds from `g⁻¹ H g ⊆ H`.  So `g` normalizes `H` exactly when
`g H g⁻¹ ⊆ H`, the textbook's conjugate (`[ H ]^ g`) inside `H`.

```agda
  module _ (H : DecSubgroup 𝒢 ℓ) (g : Carrier) where
    open IsSubgroup (isSubgroup H) using ( respects )

    -- g H g⁻¹ ⊆ H: g normalizes H.
    conj⊆⇒normalizes : (∀ {x} → x ∈ set H → x ^ g ∈ set H) → Normalizes H g
    conj⊆⇒normalizes Hᵍ⊆H {x} x∈H =
      Hᵍ⊆H x∈H , back (respects (≈sym (conj-conj⁻¹ g x)) x∈H)
      where
      back : set (preimage g H) ⊆ set H
      back = H⊆K∧∣H∣≡∣K∣⇒H≐K H (preimage g H) (λ {y} → Hᵍ⊆H {y})
               (sym (∣preimage∣≡∣H∣ g H)) .proj₂

    -- g⁻¹ H g ⊆ H, Aschbacher's H^g ⊆ H: g normalizes H.
    preimage⊆⇒normalizes : set (preimage g H) ⊆ set H → Normalizes H g
    preimage⊆⇒normalizes Hᵍ⊆H = conj⊆⇒normalizes (λ {x} → forth {x})
      where
      forth : set H ⊆ set (preimage g H)
      forth = H⊆K∧∣H∣≡∣K∣⇒H≐K (preimage g H) H (λ {y} → Hᵍ⊆H {y})
                (∣preimage∣≡∣H∣ g H) .proj₂

    -- g normalizes H exactly when g H g⁻¹ ⊆ H.
    Normalizes⇔⊆ : Normalizes H g ⇔ [ set H ]^ g ⊆ set H
    Normalizes⇔⊆ =
      mk⇔ to (λ s → conj⊆⇒normalizes (λ x∈H → s (mem-conjugate g x∈H)))
      where
      to : Normalizes H g → [ set H ]^ g ⊆ set H
      to N (h , h∈H , x≈hᵍ) = respects (≈sym x≈hᵍ) (N h∈H .proj₁)
```

So the normalizer is decided by one inclusion: `x ^ g ∈ H` for every enumerated
`x` in `H`.  `normalizer⊆ H` is `N_G(H)`, the textbook predicate of
`Groups.Subgroups.Basic`, with that decider.

```agda
  -- g normalizes H, decided by one inclusion.
  normalizes⊆? : (H : DecSubgroup 𝒢 ℓ) (g : Carrier) → Dec (Normalizes H g)
  normalizes⊆? H g =
    map′  (λ t → conj⊆⇒normalizes H g (λ {x} → t x))
          (λ N x x∈H → N x∈H .proj₁)
          (all? resp (λ x → (x ∈? H) →? (x ^ g ∈? H)))
    where
    open IsSubgroup (isSubgroup H) using ( respects )
    resp : (λ x → x ∈ set H → x ^ g ∈ set H) Respects _≈_
    resp x≈y t y∈H = respects (conj-cong g x≈y) (t (respects (≈sym x≈y) y∈H))

  -- N_G(H), decided by one inclusion.
  normalizer⊆ : DecSubgroup 𝒢 ℓ → DecSubgroup 𝒢 (α ⊔ ℓ)
  normalizer⊆ H = (Normalizes H , normalizes-isSubgroup H) , normalizes⊆? H
```

#### The largest subgroup in which H is normal

`H` lies in `N_G(H)`, since a subgroup is closed under conjugation by its own
elements.  Taken as a group, `N_G(H)` holds `H` as a subgroup (the restriction
of `Groups.Subgroups.Group`), and conjugation by a member of `N_G(H)` maps `H`
into `H`, so `H` is normal in it.  Conversely, a subgroup `K` that holds `H`,
with `H` normal in `K`, lies in `N_G(H)`, by one inclusion.  So `N_G(H)` is the
largest subgroup in which `H` is normal (Aschbacher, § 1), and `H` is normal in
`G` exactly when `N_G(H)` holds every element.

```agda
  module _ (H : DecSubgroup 𝒢 ℓ) where
    open IsSubgroup (isSubgroup H) using ( ∙-closed ; ⁻¹-closed )

    -- H lies in N_G(H) ...
    H⊆N[H] : set H ⊆ set (normalizer H)
    H⊆N[H] h∈H x∈H =
      ∙-closed (∙-closed h∈H x∈H) (⁻¹-closed h∈H) ,
      ∙-closed (∙-closed (⁻¹-closed h∈H) x∈H) (⁻¹-closed (⁻¹-closed h∈H))

    -- ... and is normal in it, taken as a group.
    normal-in-normalizer :
      Conjugate.IsNormal  (asGroup (normalizer H))
                          (restrict (normalizer H) H .proj₁ .proj₁)
    normal-in-normalizer (g , N) x∈H = N x∈H .proj₁

    -- Every subgroup K that holds H, with H normal in K, lies in N_G(H).
    normalizer-largest : (K : DecSubgroup 𝒢 ℓ′) → set H ⊆ set K
      → Conjugate.IsNormal (asGroup K) (restrict K H .proj₁ .proj₁)
      → set K ⊆ set (normalizer H)
    normalizer-largest K H⊆K nrm {k} k∈K =
      conj⊆⇒normalizes H k (λ {x} x∈H → nrm (k , k∈K) {x , H⊆K x∈H} x∈H)

    -- H is normal exactly when N_G(H) holds every element.
    normal⇔G⊆N[H] : IsNormal (set H) ⇔ (∀ g → g ∈ set (normalizer H))
    normal⇔G⊆N[H] = mk⇔ to from
      where
      to : IsNormal (set H) → ∀ g → g ∈ set (normalizer H)
      to nrm g x∈H = nrm g x∈H , nrm (g ⁻¹) x∈H

      from : (∀ g → g ∈ set (normalizer H)) → IsNormal (set H)
      from N g x∈H = N g x∈H .proj₁
```

#### The centralizer of an element

The centralizer of a decidable subset `S`, `Groups.Subgroups.Basic`'s
`centralizer S`, is the Agda Universal Algebra Library's `C[ S ]`: the `g` with
`g y = y g` for every `y` in `S`, decided by testing every enumerated element of
`S`.  The textbook's `C_G(x)` is the centralizer of the singleton `{x}`, the
decidable subset of the elements equal to `x`; its members are the `g` with
`g x = x g`, so `centralizerᵉ x` is that predicate, decided by one comparison,
and `centralizerᵉ-≐` says that it is `C_G({x})`.

```agda
  -- The singleton {x}, a decidable subset.
  singleton : Carrier → DecSubset setoid ρ
  singleton x = record  { set       = _≈ x
                        ; respects  = λ y≈z y≈x → ≈trans (≈sym y≈z) y≈x
                        ; decide    = _≟ x }

  private
    -- The g with g x = x g are the centralizer of {x}.
    commutes-≐ : (x : Carrier)
      → (λ g → g ∙ x ≈ x ∙ g) ≐ set (centralizer (singleton x))
    commutes-≐ x =
      (λ c y y≈x → ≈trans  (∙-cong ≈refl y≈x)
                           (≈trans c (∙-cong (≈sym y≈x) ≈refl))) ,
      (λ c → c x ≈refl)

  -- C_G(x): the g with g x = x g, decided by one comparison ...
  centralizerᵉ : Carrier → DecSubgroup 𝒢 ρ
  centralizerᵉ x =
    ( (λ g → g ∙ x ≈ x ∙ g) ,
      ≐-isSubgroup (centralizer (singleton x)) (commutes-≐ x) ) ,
    λ g → g ∙ x ≟ x ∙ g

  -- ... the centralizer of {x}.
  centralizerᵉ-≐ : (x : Carrier)
    → set (centralizerᵉ x) ≐ set (centralizer (singleton x))
  centralizerᵉ-≐ = commutes-≐
```

#### The center

The center `Z(G)` is `C_G(G)` (Aschbacher, § 1), the centralizer of the whole
group as a decidable subset: the elements that commute with every element.  It
is normal, since the centralizer of a normal subset is normal (the Agda
Universal Algebra Library's `C-isNormal`), abelian, and inside every `C_G(x)`;
and `G` is abelian exactly when `Z(G)` holds every element.

```agda
  -- Z(G) = C_G(G).
  center : DecSubgroup 𝒢 (α ⊔ ρ)
  center = centralizer (subset (whole 0ℓ))

  -- Its members are the elements that commute with every element.
  ∈center⇔ : (g : Carrier) → g ∈ set center ⇔ (∀ x → g ∙ x ≈ x ∙ g)
  ∈center⇔ g = mk⇔ (λ z x → z x _) (λ c x _ → c x)

  -- Z(G) is normal ...
  center-normal : IsNormal (set center)
  center-normal = C-isNormal (fullSubgroupIsnormal 0ℓ)

  -- ... abelian ...
  center-abelian : Abelian center
  center-abelian {x} {y} x∈Z _ = x∈Z y _

  -- ... and inside every C_G(x).
  center⊆centralizerᵉ : (x : Carrier) → set center ⊆ set (centralizerᵉ x)
  center⊆centralizerᵉ x z = z x _

  -- G is abelian exactly when Z(G) holds every element.
  abelian⇔G⊆Z : IsAbelian ⇔ (∀ g → g ∈ set center)
  abelian⇔G⊆Z = mk⇔ (λ ab g x _ → ab g x) (λ Z x y → Z x y _)
```
