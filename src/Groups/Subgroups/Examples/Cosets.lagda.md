---
layout: default
file: "src/Groups/Subgroups/Examples/Cosets.lagda.md"
title: "Groups.Subgroups.Examples.Cosets module"
date: "2026-11-29"
author: "the agda-groups development team"
---

### Cosets and indices, evaluated

This is the `Groups.Subgroups.Examples.Cosets` module of the agda-groups
library.

It evaluates the cosets and indices of `Groups.Subgroups.Cosets` and the index
in a subgroup of `Groups.Subgroups.Tower` on `S₃`
(`Groups.Examples.Small.Symmetric3`), and applies each of their theorems to a
subgroup of `S₃`; `Groups.Subgroups.Examples.Indices` evaluates the indices of
four subgroups of `A₅`.  Each check is a named definition proved by `refl` (or
by a theorem whose instance Agda reduces to numbers), so that
`--profile=definitions` reports its time.  A membership or an inclusion that a
theorem needs is supplied by its decider, through agda-stdlib's `toWitness`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Subgroups.Examples.Cosets where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true ; false )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F ; 4F ; 5F )
open import Data.List.Base               using  ( [] ; _∷_ ; tabulate )
open import Data.Nat.Base                using  ( _*_ ; _<_ )
open import Data.Nat.Divisibility        using  ( _∣_ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; _×_ )
open import Data.Unit.Base               using  ( tt )
open import Function.Bundles             using  ( Inverse )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( does ; toWitness )
open import Relation.Unary               using  ( _∈_ ; _⊆_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic  using  ( module Group-Op )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Symmetric3
                                        using  ( s3 )
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Finite.Setoid        using  ( FiniteSetoid )
open import Groups.Finite.Subset        using  ( DecSubset ; module Counting )
open import Groups.Subgroups.Basic      using  ( module Subgroups )
open import Groups.Subgroups.Cosets     using  ( module Cosets )
open import Groups.Subgroups.Generated  using  ( module Generated )
open import Groups.Subgroups.Tower      using  ( module Tower )

open FiniteSetoid using ( enum )
```
-->

#### The indices of the subgroups of S₃

In `S₃`, encoded as `e`, `r`, `r²`, `s`, `rs`, `r²s` on 0 to 5, the subgroups
are 1, the three of order 2, `⟨s⟩`, `⟨rs⟩` and `⟨r²s⟩`, `A₃ = ⟨r⟩` and `S₃`.
Their indices are 6, 3, 3, 3, 2 and 1, by each form: the number of left cosets
counted by their first members, the size of agda-algebras' coset space, the
number of right cosets, and `|G|/|H|`.  The first is the acceptance check of the
issue: a subgroup of order 2 has index 3.

```agda
module S₃-cosets where
  open Group-Op (FiniteGroup.group s3)  using  ( _∙_ ; _⁻¹ )
  open Subgroups s3  using  ( set ; ∣_∣ ; _∈?_ ; _⊆?_ ; trivial ; whole
                            ; normalizer ; memo ; memo-≐ )
  open Generated s3  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Cosets s3     using  ( leftCoset ; leftCosetᵈ ; leftCosetᵈ-≐ ; H↔gH
                            ; ∣gH∣≡∣H∣ ; cosets ; index ; cosetsᶜ ; indexᶜ
                            ; index≡indexᶜ ; ∼ʳ-equivalence ; rightCoset
                            ; rightCosetᵈ ; rightCosetᵈ-≐ ; H↔Hg ; ∣Hg∣≡∣H∣
                            ; rightCosetSetoid ; rightCosets ; indexʳ
                            ; gH↦Hg⁻¹ ; index≡indexʳ ; lagrange ; lagrangeʳ
                            ; ∣H∣∣∣G∣ ; index∣∣G∣ ; 0<∣H∣ ; index/
                            ; index/≡index ; index≡1⇒∈H ; K⊆H∧index≡⇒H⊆K )
  open Tower s3      using  ( index∩ ; indexIn ; ∣K∣H∣≡∣K∣ ; tower
                            ; indexIn≡1⇒H⊆K )
  open Counting (FiniteGroup.finite s3) using () renaming ( ∣_∣ to ∣_∣ˢ )

  -- ⟨s⟩, ⟨rs⟩, ⟨r²s⟩ and A₃ = ⟨r⟩, by generators.
  𝕊 𝕊′ 𝕊″ 𝔸₃ : Generators
  𝕊   = mkGenerators (3F ∷ []) _
  𝕊′  = mkGenerators (4F ∷ []) _
  𝕊″  = mkGenerators (5F ∷ []) _
  𝔸₃  = mkGenerators (1F ∷ []) _

  -- The acceptance check: ⟨s⟩, of order 2, has index 3.
  index-⟨s⟩ : ∣ ⟨ 𝕊 ⟩ ∣ ∷ index ⟨ 𝕊 ⟩ ∷ [] ≡ 2 ∷ 3 ∷ []
  index-⟨s⟩ = refl

  -- The indices of the six subgroups, as numbers of left cosets ...
  indices : index trivial ∷ index ⟨ 𝕊 ⟩ ∷ index ⟨ 𝕊′ ⟩ ∷ index ⟨ 𝕊″ ⟩
            ∷ index ⟨ 𝔸₃ ⟩ ∷ index (whole 0ℓ) ∷ []
          ≡ 6 ∷ 3 ∷ 3 ∷ 3 ∷ 2 ∷ 1 ∷ []
  indices = refl

  -- ... by agda-algebras' coset space ...
  indicesᶜ : indexᶜ trivial ∷ indexᶜ ⟨ 𝕊 ⟩ ∷ indexᶜ ⟨ 𝕊′ ⟩ ∷ indexᶜ ⟨ 𝕊″ ⟩
             ∷ indexᶜ ⟨ 𝔸₃ ⟩ ∷ indexᶜ (whole 0ℓ) ∷ []
           ≡ 6 ∷ 3 ∷ 3 ∷ 3 ∷ 2 ∷ 1 ∷ []
  indicesᶜ = refl

  -- ... as numbers of right cosets ...
  indicesʳ : indexʳ trivial ∷ indexʳ ⟨ 𝕊 ⟩ ∷ indexʳ ⟨ 𝕊′ ⟩ ∷ indexʳ ⟨ 𝕊″ ⟩
             ∷ indexʳ ⟨ 𝔸₃ ⟩ ∷ indexʳ (whole 0ℓ) ∷ []
           ≡ 6 ∷ 3 ∷ 3 ∷ 3 ∷ 2 ∷ 1 ∷ []
  indicesʳ = refl

  -- ... and as |G|/|H|.
  indices/ : index/ trivial ∷ index/ ⟨ 𝕊 ⟩ ∷ index/ ⟨ 𝕊′ ⟩ ∷ index/ ⟨ 𝕊″ ⟩
             ∷ index/ ⟨ 𝔸₃ ⟩ ∷ index/ (whole 0ℓ) ∷ []
           ≡ 6 ∷ 3 ∷ 3 ∷ 3 ∷ 2 ∷ 1 ∷ []
  indices/ = refl
```

#### Cosets in S₃

The left cosets of `⟨s⟩` are `{e, s}`, `{r, rs}` and `{r², r²s}`, so their first
members are `e`, `r` and `r²` (0, 1 and 2), in the coset space and in
agda-algebras' deduplicated one alike; the right cosets are `{e, s}`, `{r, r²s}`
and `{r², rs}`.  So `r⟨s⟩` holds `rs` and `⟨s⟩r` does not, while `⟨s⟩r` holds
`r²s`; each coset has two elements; and inversion takes `r⟨s⟩` to `⟨s⟩r²`.

```agda
  -- The first members of the left cosets of ⟨s⟩, and of the right cosets.
  first-members : tabulate (enum (cosets ⟨ 𝕊 ⟩))
                  ∷ tabulate (enum (rightCosets ⟨ 𝕊 ⟩)) ∷ []
                ≡ (0F ∷ 1F ∷ 2F ∷ []) ∷ (0F ∷ 1F ∷ 2F ∷ []) ∷ []
  first-members = refl

  -- rs lies in r⟨s⟩ and not in ⟨s⟩r; r²s lies in ⟨s⟩r.
  memberships : does (DecSubset.decide (leftCosetᵈ ⟨ 𝕊 ⟩ 1F) 4F)
                ∷ does (DecSubset.decide (rightCosetᵈ ⟨ 𝕊 ⟩ 1F) 4F)
                ∷ does (DecSubset.decide (rightCosetᵈ ⟨ 𝕊 ⟩ 1F) 5F) ∷ []
              ≡ true ∷ false ∷ true ∷ []
  memberships = refl

  -- The cosets r⟨s⟩ and ⟨s⟩r have two elements each.
  coset-sizes : ∣ leftCosetᵈ ⟨ 𝕊 ⟩ 1F ∣ˢ ∷ ∣ rightCosetᵈ ⟨ 𝕊 ⟩ 1F ∣ˢ ∷ []
              ≡ 2 ∷ 2 ∷ []
  coset-sizes = refl

  -- Inversion sends r to r², so r⟨s⟩ to ⟨s⟩r².
  inversion : Inverse.to (gH↦Hg⁻¹ ⟨ 𝕊 ⟩) 1F ≡ 2F
  inversion = refl
```

The theorems about cosets, each applied to `⟨s⟩` and the element `r`: `rs` is
`r s`, as the textbook's `r⟨s⟩` says, and `r²s` is `s r`; the bijections send
`s` to `rs` and to `r²s`; `r` and `r²s` lie in one right coset, since
`r (r²s)⁻¹ = s`; and `r` is a point of the right coset space of `⟨s⟩`.

```agda
  -- s lies in ⟨s⟩, by its decider.
  s∈⟨s⟩ : 3F ∈ set ⟨ 𝕊 ⟩
  s∈⟨s⟩ = toWitness {a? = 3F ∈? ⟨ 𝕊 ⟩} tt

  -- rs lies in the textbook's r⟨s⟩ ...
  rs∈r⟨s⟩ : leftCoset ⟨ 𝕊 ⟩ 1F 4F
  rs∈r⟨s⟩ =
    leftCosetᵈ-≐ ⟨ 𝕊 ⟩ 1F .proj₁
      (toWitness {a? = DecSubset.decide (leftCosetᵈ ⟨ 𝕊 ⟩ 1F) 4F} tt)

  -- ... as the product r s.
  rs≡r∙s : proj₁ rs∈r⟨s⟩ ∷ 1F ∙ proj₁ rs∈r⟨s⟩ ∷ [] ≡ 3F ∷ 4F ∷ []
  rs≡r∙s = refl

  -- r²s lies in the textbook's ⟨s⟩r ...
  r²s∈⟨s⟩r : rightCoset ⟨ 𝕊 ⟩ 1F 5F
  r²s∈⟨s⟩r =
    rightCosetᵈ-≐ ⟨ 𝕊 ⟩ 1F .proj₁
      (toWitness {a? = DecSubset.decide (rightCosetᵈ ⟨ 𝕊 ⟩ 1F) 5F} tt)

  -- ... as the product s r.
  r²s≡s∙r : proj₁ r²s∈⟨s⟩r ∷ proj₁ r²s∈⟨s⟩r ∙ 1F ∷ [] ≡ 3F ∷ 5F ∷ []
  r²s≡s∙r = refl

  -- h ↦ r h sends s to rs, and h ↦ h r sends s to r²s.
  bijections : proj₁ (Inverse.to (H↔gH ⟨ 𝕊 ⟩ 1F) (3F , s∈⟨s⟩))
               ∷ proj₁ (Inverse.to (H↔Hg ⟨ 𝕊 ⟩ 1F) (3F , s∈⟨s⟩)) ∷ []
             ≡ 4F ∷ 5F ∷ []
  bijections = refl

  -- |r⟨s⟩| = |⟨s⟩| and |⟨s⟩r| = |⟨s⟩|.
  ∣r⟨s⟩∣ ∣⟨s⟩r∣ : 2 ≡ 2
  ∣r⟨s⟩∣ = ∣gH∣≡∣H∣ ⟨ 𝕊 ⟩ 1F
  ∣⟨s⟩r∣ = ∣Hg∣≡∣H∣ ⟨ 𝕊 ⟩ 1F

  -- r and r²s lie in one right coset of ⟨s⟩: r (r²s)⁻¹ = s.
  r∼ʳr²s : proj₁ (∼ʳ-equivalence ⟨ 𝕊 ⟩) 1F 5F
  r∼ʳr²s = toWitness {a? = 1F ∙ 5F ⁻¹ ∈? ⟨ 𝕊 ⟩} tt

  -- r, as a point of the right coset space of ⟨s⟩.
  ⟨s⟩r : Setoid.Carrier (rightCosetSetoid ⟨ 𝕊 ⟩)
  ⟨s⟩r = 1F
```

#### Lagrange's theorem in S₃

Each statement about the index, applied, is a statement about numbers that Agda
checks by reducing both sides: Lagrange's theorem for `⟨s⟩` says `6 = 3 · 2`, by
left and by right cosets; `|A₃|` and `|S₃ : A₃|` divide 6; the three forms of
the index of `⟨s⟩` agree.  Two inclusions follow from indices: `S₃`, of index 1,
holds `rs`; and `⟨s⟩ ⊆ N(⟨s⟩)` with equal indices gives `N(⟨s⟩) ⊆ ⟨s⟩`.

```agda
  -- Lagrange's theorem for ⟨s⟩: 6 = 3 · 2, by left and by right cosets.
  lagrange-⟨s⟩ lagrangeʳ-⟨s⟩ : 6 ≡ 3 * 2
  lagrange-⟨s⟩   = lagrange ⟨ 𝕊 ⟩
  lagrangeʳ-⟨s⟩  = lagrangeʳ ⟨ 𝕊 ⟩

  -- |A₃| = 3 divides 6 ...
  ∣A₃∣∣6 : 3 ∣ 6
  ∣A₃∣∣6 = ∣H∣∣∣G∣ ⟨ 𝔸₃ ⟩

  -- ... and so does |S₃ : A₃| = 2.
  index-A₃∣6 : 2 ∣ 6
  index-A₃∣6 = index∣∣G∣ ⟨ 𝔸₃ ⟩

  -- |⟨s⟩| is positive.
  0<∣⟨s⟩∣ : 0 < 2
  0<∣⟨s⟩∣ = 0<∣H∣ ⟨ 𝕊 ⟩

  -- The three forms of the index of ⟨s⟩ agree.
  forms : 3 ≡ 3
  forms = index≡indexᶜ ⟨ 𝕊 ⟩

  -- The numbers of left and right cosets of ⟨s⟩ agree.
  sides : 3 ≡ 3
  sides = index≡indexʳ ⟨ 𝕊 ⟩

  -- |S₃|/|⟨s⟩| is the number of cosets.
  quotient : 3 ≡ 3
  quotient = index/≡index ⟨ 𝕊 ⟩

  -- S₃ has index 1, so it holds rs.
  rs∈S₃ : 4F ∈ set (whole 0ℓ)
  rs∈S₃ = index≡1⇒∈H (whole 0ℓ) refl 4F

  -- ⟨s⟩ ⊆ N(⟨s⟩), and the two have index 3, so N(⟨s⟩) ⊆ ⟨s⟩.
  N⟨s⟩⊆⟨s⟩ : set (normalizer ⟨ 𝕊 ⟩) ⊆ set ⟨ 𝕊 ⟩
  N⟨s⟩⊆⟨s⟩ = K⊆H∧index≡⇒H⊆K ⟨ 𝕊 ⟩ (normalizer ⟨ 𝕊 ⟩)
               (toWitness {a? = ⟨ 𝕊 ⟩ ⊆? normalizer ⟨ 𝕊 ⟩} tt) refl
```

The tower law in `S₃`, for `1 ⊆ A₃`: `|S₃ : 1| = |S₃ : A₃| |A₃ : 1|`,
`6 = 2 · 3`, with `|A₃ : 1| = 3` counted in `A₃` as a group; `⟨s⟩` does not lie
in `A₃`, so `|A₃ : ⟨s⟩|` is not defined, and the index of `A₃ ∩ ⟨s⟩ = 1` in `A₃`
is 3; and `A₃` remembered as a table lies in `A₃` with index 1 there, so it
contains `A₃`.

```agda
  -- 1 ⊆ A₃, by A₃'s decider.
  1⊆A₃ : set trivial ⊆ set ⟨ 𝔸₃ ⟩
  1⊆A₃ = toWitness {a? = trivial ⊆? ⟨ 𝔸₃ ⟩} tt

  -- |A₃ : 1| = 3.
  index-in-A₃ : indexIn ⟨ 𝔸₃ ⟩ trivial 1⊆A₃ ≡ 3
  index-in-A₃ = refl

  -- ⟨s⟩ ⊄ A₃, and |A₃ : A₃ ∩ ⟨s⟩| = |A₃ : 1| = 3.
  index∩-A₃-⟨s⟩ : does (⟨ 𝕊 ⟩ ⊆? ⟨ 𝔸₃ ⟩) ≡ false × index∩ ⟨ 𝔸₃ ⟩ ⟨ 𝕊 ⟩ ≡ 3
  index∩-A₃-⟨s⟩ = refl , refl

  -- The order of 1, counted in A₃, is the order of 1.
  ∣1∣-in-A₃ : 1 ≡ 1
  ∣1∣-in-A₃ = ∣K∣H∣≡∣K∣ ⟨ 𝔸₃ ⟩ trivial 1⊆A₃

  -- The tower law: |S₃ : 1| = |S₃ : A₃| |A₃ : 1|.
  tower-1⊆A₃ : 6 ≡ 2 * 3
  tower-1⊆A₃ = tower ⟨ 𝔸₃ ⟩ trivial 1⊆A₃

  -- A₃ remembered as a table, of index 1 in A₃, contains A₃.
  A₃⊆memo : set ⟨ 𝔸₃ ⟩ ⊆ set (memo ⟨ 𝔸₃ ⟩)
  A₃⊆memo =
    indexIn≡1⇒H⊆K ⟨ 𝔸₃ ⟩ (memo ⟨ 𝔸₃ ⟩) (memo-≐ ⟨ 𝔸₃ ⟩ .proj₁) refl
```
