---
layout: default
file: "src/Groups/Homomorphisms/SecondIsomorphism.lagda.md"
title: "Groups.Homomorphisms.SecondIsomorphism module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### The second isomorphism theorem

This is the `Groups.Homomorphisms.SecondIsomorphism` module of the
agda-groups library.

For a subgroup `H` and a normal subgroup `N` of a group `G`, `HN` is a subgroup
of `G`, `H ∩ N` is normal in `H`, and `HN/N` is isomorphic to `H/(H ∩ N)`; so
`|HN : N| = |H : H ∩ N|` (Aschbacher (1.7)(2), which asks only that `H`
normalize `N`; Gorenstein 1.2.6; Isaacs X.20; Kurzweil and Stellmacher 1.2.6;
Rotman 2.26).  This module proves it for a finite group `G` and decidable
subgroups `H` and `N`, with `N` normal, as follows:

+  **`HN`** is the preimage of the image of `H` under the projection `π` onto
   `G/N` (`Groups.Homomorphisms.Quotients`): `x` lies in it when `x ∼ h` for
   some `h` in `H`, that is, `x h⁻¹ ∈ N`.  It is a subgroup by the
   correspondence theorem, and it has the elements of the set `N H` of products,
   and, `N` being normal, of the set `H N` (`Groups.Subgroups.Basic`'s
   `H ∙ᵈ N`).
+  **`H ∩ N`, in `H`**, is `N` restricted to `H` as a group
   (`Groups.Subgroups.Group`'s `restrict`), whose members are those of `H ∩ N`;
   it is normal in `H`, as `N` is in `G`.  So is `N`, restricted to `HN`, in
   `HN`.
+  **The two quotients** are those of `Groups.Homomorphisms.Quotients`, applied
   to `H` and to `HN` as finite groups, and the isomorphism sends `N x` in
   `HN/N` to `(H ∩ N) h` for the `h` in `H` with `x ∼ h` that `x`'s membership
   in `HN` carries; its inverse sends `(H ∩ N) h` to `N h`.  The textbooks prove
   it by the homomorphism theorem, applied to `h ↦ N h`; here the two maps are
   given, the second preserves the product, and `Groups.Homomorphisms.Basic`'s
   `groupIso` makes the pair an isomorphism.
+  **The index**: the two quotients have the same order, so
   `|HN : N| = |H : H ∩ N|`, which is `Groups.Subgroups.Tower`'s `index∩ H N`.

This module applies `Quotients` to `H` and to `HN` as groups, which
`Groups.Homomorphisms.Quotients` cannot do inside itself, so it is a module of
its own.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Homomorphisms.SecondIsomorphism where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ )
open import Function.Bundles             using  ( Func ; Inverse )
open import Level                        using  ( Level ; _⊔_ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; sym ; trans )
open import Relation.Unary               using  ( _⊆_ ; _≐_ )

import Algebra.Properties.Group as GroupProperties

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group  using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Complements
                                     using  ( module Complements )
open import Classical.Structures.Group.Complexes
                                     using  ( module Complex )
open import Classical.Structures.Group.Congruences
                                     using  ( module GroupCongruences )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; DecSubgroup )
open import Setoid.Algebras.Basic    using  ( Algebra ; 𝔻[_] )
open import Setoid.Homomorphisms.Isomorphisms
                                     using  ( _≅_ ; ≅-sym )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group     using  ( FiniteGroup )
open import Groups.Finite.Setoid    using  ( inverse⇒≡ )
open import Groups.Finite.Subset    using  ( DecSubset )
open import Groups.Homomorphisms.Basic
                                    using  ( module Isomorphisms )
open import Groups.Homomorphisms.Quotients
                                    using  ( module Quotients )
open import Groups.Subgroups.Basic  using  ( module Subgroups )
open import Groups.Subgroups.Group  using  ( module AsGroup )
open import Groups.Subgroups.Tower  using  ( module Tower )

open Func using ( cong ) renaming ( to to _⟨$⟩_ )

private variable α ρ ℓ ℓ′ : Level
```
-->

Everything below is about one finite group `𝔾`, a decidable subgroup `H` of it,
and a decidable subgroup `N` with a proof that `N` is normal, the parameters of
the module `SecondIsomorphism`.

<!--
```agda
module SecondIsomorphism
  (𝔾    : FiniteGroup α ρ)
  (H    : DecSubgroup (FiniteGroup.group 𝔾) ℓ)
  (N    : DecSubgroup (FiniteGroup.group 𝔾) ℓ′)
  (N◁G  : Conjugate.IsNormal (FiniteGroup.group 𝔾) (Subgroups.set 𝔾 N))
  where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using  ( setoid )
  open Setoid setoid  using  ( _≈_ ) renaming ( refl to ≈refl ; sym to ≈sym
                                              ; trans to ≈trans )
  open Group-Op 𝒢     using  ( _∙_ ; _⁻¹ ; ∙-cong )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using  ( //-rightDividesˡ ; //-rightDividesʳ )
  open Complex 𝒢                using  ( _∙ᶜ_ )
  open Complements 𝒢            using  ( normal-permutes )
  open Subgroups 𝔾              using  ( set ; isSubgroup ; _∙ᵈ_ )
  open AsGroup 𝔾                using  ( asGroup ; asFiniteGroup ; restrict )
  open Tower 𝔾                  using  ( index∩ ; indexIn )
  open Quotients 𝔾 N N◁G        using  ( normalSubgroup ; π[_] ; π⁻¹[_]
                                       ; N⊆π⁻¹ ; H⊆π⁻¹π )
  open GroupCongruences 𝒢       using  ( module NormalCon )
  open NormalCon normalSubgroup  using  ( _∼_ ; ∼-refl ; ∼-sym ; ∼-trans )
  open IsSubgroup (isSubgroup N)   using  () renaming ( respects to N-respects )
```
-->

#### HN, and N H and H N

`HN` is the preimage of the image of `H` in `G/N`.  It holds `H` and `N`, by the
correspondence theorem.  An `x` in it has `x ∼ h` for some `h` in `H`, so
`x = (x h⁻¹) h` lies in `N H`; conversely `x = n h` gives `x h⁻¹ = n` in `N`.
`N` is normal, so `N H = H N`, by agda-algebras' `normal-permutes`.

```agda
  -- HN: the preimage of the image of H in G/N.
  HN : DecSubgroup 𝒢 (α ⊔ ℓ ⊔ ℓ′)
  HN = π⁻¹[ π[ H ] ]

  -- It holds H ...
  H⊆HN : set H ⊆ set HN
  H⊆HN = H⊆π⁻¹π H

  -- ... and N.
  N⊆HN : set N ⊆ set HN
  N⊆HN = N⊆π⁻¹ π[ H ]

  -- HN is the set N H of products ...
  HN≐NH : set HN ≐ (set N ∙ᶜ set H)
  HN≐NH =
    (λ {x} (h , h∈H , x∼h)
       → x ∙ h ⁻¹ , h , x∼h , h∈H , ≈sym (//-rightDividesˡ h x)) ,
    (λ (n , h , n∈N , h∈H , x≈nh) →
       h , h∈H , N-respects (≈trans  (≈sym (//-rightDividesʳ h n))
                                     (∙-cong (≈sym x≈nh) ≈refl))
                            n∈N)

  -- ... and the set H N.
  HN≐H∙N : set HN ≐ DecSubset.set (H ∙ᵈ N)
  HN≐H∙N =
    (λ x∈HN → proj₁ (normal-permutes (set H) N◁G) (proj₁ HN≐NH x∈HN)) ,
    (λ x∈HN → proj₂ HN≐NH (proj₂ (normal-permutes (set H) N◁G) x∈HN))
```

#### The two quotients

`N` restricted to a subgroup `K`, as a group, is normal in `K`, since the
operations of `K` are those of `G`; for `K = H` its members are those of
`H ∩ N`, and for `K = HN` those of `N`.

```agda
  -- N restricted to a subgroup K is normal in K.
  restrict-normal : ∀ {ℓ″} (K : DecSubgroup 𝒢 ℓ″)
    → Conjugate.IsNormal  (asGroup K)
                          (Subgroups.set (asFiniteGroup K) (restrict K N))
  restrict-normal K (g , _) x∈N = N◁G g x∈N

  -- H/(H ∩ N): the quotient of H by N restricted to it.
  H/H∩N : FiniteGroup (α ⊔ ℓ) ℓ′
  H/H∩N = Quotients.quotient  (asFiniteGroup H) (restrict H N)
                              (restrict-normal H)

  -- HN/N: the quotient of HN by N restricted to it.
  HN/N : FiniteGroup (α ⊔ ℓ ⊔ ℓ′) ℓ′
  HN/N = Quotients.quotient  (asFiniteGroup HN) (restrict HN N)
                             (restrict-normal HN)
```

<!--
```agda
  private
    -- The algebra of H/(H ∩ N) ...
    𝑨 : Algebra (α ⊔ ℓ) ℓ′
    𝑨 = proj₁ (FiniteGroup.group H/H∩N)

    -- ... and of HN/N.
    𝑩 : Algebra (α ⊔ ℓ ⊔ ℓ′) ℓ′
    𝑩 = proj₁ (FiniteGroup.group HN/N)

    -- A member x of HN carries an h in H with x ∼ h.
    carried : (x : FiniteGroup.Carrier HN/N) → proj₁ x ∼ proj₁ (proj₂ x)
    carried x = proj₂ (proj₂ (proj₂ x))
```
-->

#### The isomorphism

`(H ∩ N) h ↦ N h` is well defined and one-to-one, since in both quotients two
classes are equal exactly when `h k⁻¹ ∈ N`.  Its inverse sends `N x`, `x` in
`HN`, to `(H ∩ N) h` for the member `h` of `H` with `x ∼ h` that `x`'s
membership in `HN` carries: if `x ∼ y`, then `h ∼ x ∼ y ∼ k`.  The first map
preserves the product by definition.

```agda
  -- (H ∩ N) h ↦ N h, from H/(H ∩ N) to HN/N ...
  toHN/N : Func 𝔻[ 𝑨 ] 𝔻[ 𝑩 ]
  toHN/N = record  { to = λ (h , h∈H) → h , H⊆HN h∈H
                   ; cong = λ h∼k → h∼k }

  -- ... and N x ↦ (H ∩ N) h, for the h in H with x ∼ h.
  fromHN/N : Func 𝔻[ 𝑩 ] 𝔻[ 𝑨 ]
  fromHN/N = record
    { to = λ (_ , h , h∈H , _) → h , h∈H
    ; cong = λ {x} {y} x∼y
             → ∼-trans (∼-trans (∼-sym (carried x)) x∼y) (carried y)
    }

  -- The two maps are inverse to each other.
  H/H∩N↔HN/N : Inverse 𝔻[ 𝑨 ] 𝔻[ 𝑩 ]
  H/H∩N↔HN/N = record
    { to = toHN/N ⟨$⟩_
    ; from = fromHN/N ⟨$⟩_
    ; to-cong = λ {x} {y} → cong toHN/N {x} {y}
    ; from-cong = λ {x} {y} → cong fromHN/N {x} {y}
    ; inverse =  (λ {x} e → ∼-trans e (∼-sym (carried x))) ,
                 (λ {_} {y} e → ∼-trans (∼-sym (carried y)) e)
    }
```

So the two quotients are isomorphic (Aschbacher (1.7)(2); Gorenstein 1.2.6(ii);
Isaacs X.20; Kurzweil and Stellmacher 1.2.6; Rotman 2.26), and have the same
order: `|HN : N| = |H : H ∩ N|`.

```agda
  -- The second isomorphism theorem: HN/N ≅ H/(H ∩ N).
  secondIsomorphism : 𝑩 ≅ 𝑨
  secondIsomorphism = ≅-sym (Isomorphisms.groupIso
    (FiniteGroup.group H/H∩N) (FiniteGroup.group HN/N)
    toHN/N fromHN/N (λ _ _ → ∼-refl) (λ x → ∼-sym (carried x)) (λ _ → ∼-refl))

  -- The two quotients have the same order ...
  ∣HN/N∣≡∣H/H∩N∣ : FiniteGroup.order HN/N ≡ FiniteGroup.order H/H∩N
  ∣HN/N∣≡∣H/H∩N∣ = sym  (inverse⇒≡  (FiniteGroup.finite H/H∩N)
                                    (FiniteGroup.finite HN/N) H/H∩N↔HN/N)

  -- ... so |HN : N| = |H : H ∩ N|.
  index-HN≡index∩ : indexIn HN N N⊆HN ≡ index∩ H N
  index-HN≡index∩ = trans
    (sym (Quotients.∣G/N∣≡index (asFiniteGroup HN) (restrict HN N)
                                (restrict-normal HN)))
    (trans ∣HN/N∣≡∣H/H∩N∣
           (Quotients.∣G/N∣≡index (asFiniteGroup H) (restrict H N)
                                  (restrict-normal H)))
```
