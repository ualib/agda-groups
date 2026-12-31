---
layout: default
file: "src/Groups/Subgroups/Tower.lagda.md"
title: "Groups.Subgroups.Tower module"
date: "2026-11-29"
author: "the agda-groups development team"
---

### The index in a subgroup, and the tower law

This is the `Groups.Subgroups.Tower` module of the agda-groups library.

For subgroups `H` and `K` of a finite group `G`, `K` restricted to `H`'s carrier
is `H ∩ K` as a decidable subgroup of `H`, a finite group in its own right
(`Groups.Subgroups.Group`), so its index there is `|H : H ∩ K|`, for every `K`.
When `K ⊆ H` that subgroup is `K`, its order counted over `H`'s enumeration is
`|K|`, and its index is the index `|H : K|` of `K` in `H`, which a textbook
defines only for `K ⊆ H`; so the library's `|H : K|` takes the inclusion as an
argument.  The **tower law** (Isaacs X.10; Rotman, Exercise 2.10) says that
indices multiply:

    |G : K| = |G : H| |H : K|.

It follows from Lagrange's theorem (`Groups.Subgroups.Cosets`) three times, in
`G` for `K` and for `H`, and in `H` for `K`, by cancelling `|K|`, which is
positive.  So a subgroup `K` of `H` with `|H : K| = 1` contains `H`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Subgroups.Tower where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Nat.Base                using  ( ℕ ; _*_ ; >-nonZero )
open import Data.Nat.Properties          using  ( *-assoc ; *-cancelʳ-≡
                                                ; *-identityʳ )
open import Data.Product.Base            using  ( _,_ )
open import Function.Base                using  ( id )
open import Level                        using  ( Level )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; sym ; trans ; cong )
open import Relation.Unary               using  ( _⊆_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic      using  ( Group )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group     using  ( FiniteGroup )
open import Groups.Finite.Setoid    using  ( inverse⇒≡ )
open import Groups.Finite.Subset    using  ( module Counting )
open import Groups.Subgroups.Basic  using  ( module Subgroups )
open import Groups.Subgroups.Cosets
                                    using  ( module Cosets )
open import Groups.Subgroups.Group  using  ( module AsGroup )

private variable α ρ : Level
```
-->

Everything below is about one finite group `𝔾`, the parameter of the module
`Tower`.

<!--
```agda
module Tower (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using  ( finite )
  open Subgroups 𝔾    using  ( set ; subset ; ∣_∣ )
  open Cosets 𝔾       using  ( index ; lagrange ; 0<∣H∣ )
  open AsGroup 𝔾      using  ( asFiniteGroup ; restrict )
  open Counting finite using () renaming ( finite to finiteˢ )

  private variable ℓ ℓ′ : Level

  module _ (H : DecSubgroup 𝒢 ℓ) (K : DecSubgroup 𝒢 ℓ′) where
    private
      -- H as a finite group, and K restricted to it.
      ℍ = asFiniteGroup H
      K∣H = restrict H K
```
-->

#### The index of K in H

`index∩ H K` is `|H : H ∩ K|`, for any `K`; `indexIn H K K⊆H` is `|H : K|`, the
same number, stated only where `K ⊆ H`, so that no caller reads the first as the
second.

```agda
    -- |H : H ∩ K|, the index of H ∩ K in H as a finite group.
    index∩ : ℕ
    index∩ = Cosets.index ℍ K∣H

    -- |H : K|, the index of K in H as a finite group, for K ⊆ H.
    indexIn : set K ⊆ set H → ℕ
    indexIn _ = index∩

    -- K restricted to H has the order of K, when K ⊆ H.
    ∣K∣H∣≡∣K∣ : set K ⊆ set H → Subgroups.∣_∣ ℍ K∣H ≡ ∣ K ∣
    ∣K∣H∣≡∣K∣ K⊆H = inverse⇒≡
      (Counting.finite (FiniteGroup.finite ℍ) (Subgroups.subset ℍ K∣H))
      (finiteˢ (subset K))
      record  { to = λ ((x , _) , k) → x , k
              ; from = λ (x , k) → (x , K⊆H k) , k
              ; to-cong = id
              ; from-cong = id
              ; inverse = id , id }
```

#### The tower law

Lagrange's theorem in `G` gives `|G| = |G : K| |K|` and `|G| = |G : H| |H|`, and
in `H`, whose order is `|H|` by definition, `|H| = |H : K| |K|`.  So
`|G : K| |K| = (|G : H| |H : K|) |K|`, and `|K|` cancels.

```agda
    -- The tower law (Isaacs X.10): |G : K| = |G : H| |H : K| for K ⊆ H.
    tower : (K⊆H : set K ⊆ set H) → index K ≡ index H * indexIn K⊆H
    tower K⊆H = *-cancelʳ-≡ (index K) (index H * index∩) ∣ K ∣
      ⦃ >-nonZero (0<∣H∣ K) ⦄
      (trans  (sym (lagrange K))
      (trans  (lagrange H)
      (trans  (cong (index H *_) lagrangeᴴ)
              (sym (*-assoc (index H) index∩ ∣ K ∣)))))
      where
      lagrangeᴴ : ∣ H ∣ ≡ index∩ * ∣ K ∣
      lagrangeᴴ = trans  (Cosets.lagrange ℍ K∣H)
                         (cong (index∩ *_) (∣K∣H∣≡∣K∣ K⊆H))
```

A subgroup `K` of `H` of index 1 in `H` has the index of `H` in `G`, so it
contains `H` (`Groups.Subgroups.Cosets`' `K⊆H∧index≡⇒H⊆K`).

```agda
    -- A subgroup K of H with |H : K| = 1 contains H.
    indexIn≡1⇒H⊆K : (K⊆H : set K ⊆ set H) → indexIn K⊆H ≡ 1 → set H ⊆ set K
    indexIn≡1⇒H⊆K K⊆H e = Cosets.K⊆H∧index≡⇒H⊆K 𝔾 K H K⊆H
      (trans (tower K⊆H) (trans (cong (index H *_) e) (*-identityʳ (index H))))
```
