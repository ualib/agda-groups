---
layout: default
file: "src/Groups/Sylow/Examples/PGroups.lagda.md"
title: "Groups.Sylow.Examples.PGroups module"
date: "2026-12-08"
author: "the agda-groups development team"
---

### p-groups and their fixed points, evaluated

This is the `Groups.Sylow.Examples.PGroups` module of the agda-groups
library.

It evaluates the p-groups of `Groups.Sylow.PGroups` and applies each of its
theorems on three examples, as follows: `V₄` (`Groups.Examples.Small.KleinFour`,
the identity 0 and 1, 2, 3), a 2-group whose center is all of it; the subgroup
`⟨r⟩` of order 3 of `S₃` (`Groups.Examples.Small.Symmetric3`, `e`, `r`, `r²`,
`s`, `rs`, `r²s` on 0 to 5) acting on `S₃` by conjugation, where
`|S₃| = 6 ≡ 0 ≡ 3 = |Fix(⟨r⟩)| (mod 3)`; and the subgroup `⟨s⟩` of order 2
acting on the three right cosets of `⟨s⟩`, where `3 ≡ 1 (mod 2)`, so that `⟨s⟩`
fixes a coset.  Each check is a named definition proved by `refl` (or by a
theorem whose instance Agda reduces to numbers), so that `--profile=definitions`
reports its time; a fixed point that a theorem returns is computed, and a
decision that a theorem needs is supplied by `from-yes` or `from-no`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Sylow.Examples.PGroups where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base              using  ( true ; false )
open import Data.Fin.Patterns           using  ( 0F ; 1F ; 2F ; 3F )
open import Data.List.Base              using  ( [] ; _∷_ ; tabulate )
open import Data.Nat.Base               using  ( _%_ )
open import Data.Nat.Divisibility       using  ( _∣_ ; _∣?_ ; divides
                                               ; quotient )
open import Data.Nat.Primality          using  ( Prime ; prime? ; prime[2] )
open import Data.Product.Base           using  ( _,_ ; proj₁ )
open import Function.Bundles            using  ( Equivalence )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable  using  ( does ; from-yes ; from-no )
open import Relation.Unary              using  ( _∈_ ; _∉_ ; _⊆_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Conjugation
                                        using  ( module Conjugate )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.KleinFour
                                        using  ( v4 )
open import Groups.Examples.Small.Symmetric3
                                        using  ( s3 )
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Finite.Setoid        using  ( FiniteSetoid )
open import Groups.Finite.Subset        using  ( DecSubset ; module Counting )
open import Groups.Permutations.Actions
                                        using  ( module Actions )
open import Groups.Permutations.Orbits  using  ( module Stabilizers
                                               ; module OrbitsBy )
open import Groups.Subgroups.Basic      using  ( module Subgroups )
open import Groups.Subgroups.Cosets     using  ( module Cosets )
open import Groups.Subgroups.Generated  using  ( module Generated )
open import Groups.Subgroups.Group      using  ( module AsGroup )
open import Groups.Subgroups.Normalizers
                                        using  ( module Normalizers )
open import Groups.Subgroups.Notions    using  ( module Notions )
open import Groups.Sylow.PGroups        using  ( IsPGroup ; IsPSubgroup
                                               ; module PGroups
                                               ; module PGroupAction
                                               ; module PSubgroupAction
                                               ; module Centers )

open FiniteSetoid using ( size )

-- 3 is prime.
prime[3] : Prime 3
prime[3] = from-yes (prime? 3)
```
-->

#### V₄, a 2-group

`V₄` has order `4 = 2²`, so it is a 2-group, as `isPGroup?` decides; its
subgroup `⟨a⟩ = {0, 1}` is a 2-subgroup, of order `2¹`, and so is the trivial
subgroup inside it, of order `2⁰`.  `⟨a⟩` is normal, and `V₄/⟨a⟩` is a 2-group
of order `2¹`.  `V₄` is abelian, so its center is all of it, of order 4, which 2
divides; the element of `Z(V₄)` other than 0 that the search finds is 1, the
first; and `⟨a⟩`, a normal subgroup other than 1, meets `Z(V₄)` in `a = 1`.

```agda
module V₄-2-group where
  open Generated v4    using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Subgroups v4    using  ( set ; ∣_∣ ; trivial ; _∈?_ ; _⊆?_ )
  open Notions v4      using  ( normalGen? )
  open Normalizers v4  using  ( center )
  open Conjugate (FiniteGroup.group v4)  using  ( IsNormal )
  open PGroups prime[2] v4
    using  ( isPGroup? ; isPSubgroup? ; pGroup⇒pSubgroup ; pSubgroup-⊆
           ; pGroup⇒quotient )

  -- |V₄| = 4 = 2².
  V₄-2-group : IsPGroup 2 v4
  V₄-2-group = 2 , refl

  open Centers prime[2] v4 V₄-2-group
    using  ( p∣∣Z∣ ; center-nontrivial ; normal∩center-nontrivial )

  -- ⟨a⟩ = {0, 1}.
  𝔸 : Generators
  𝔸 = mkGenerators (1F ∷ []) _

  -- V₄ is a 2-group, and ⟨a⟩ a 2-subgroup, as decided.
  decisions : does isPGroup? ∷ does (isPSubgroup? ⟨ 𝔸 ⟩) ∷ [] ≡ true ∷ true ∷ []
  decisions = refl

  -- ⟨a⟩ has order 2¹, as a subgroup of a 2-group.
  ⟨a⟩-order : proj₁ (pGroup⇒pSubgroup V₄-2-group ⟨ 𝔸 ⟩) ≡ 1
  ⟨a⟩-order = refl

  -- The trivial subgroup lies in ⟨a⟩ ...
  1⊆⟨a⟩ : set trivial ⊆ set ⟨ 𝔸 ⟩
  1⊆⟨a⟩ {x} = from-yes (trivial ⊆? ⟨ 𝔸 ⟩) {x}

  -- ... so it is a 2-subgroup, of order 2⁰.
  1-order :  proj₁ (pSubgroup-⊆  ⟨ 𝔸 ⟩ trivial
                                 (pGroup⇒pSubgroup V₄-2-group ⟨ 𝔸 ⟩)
                                 (λ {x} → 1⊆⟨a⟩ {x}))
             ≡ 0
  1-order = refl

  -- ⟨a⟩ is normal ...
  ⟨a⟩◁V₄ : IsNormal (set ⟨ 𝔸 ⟩)
  ⟨a⟩◁V₄ = from-yes (normalGen? 𝔸)

  -- ... and V₄/⟨a⟩ is a 2-group of order 2¹.
  quotient-order : proj₁ (pGroup⇒quotient V₄-2-group ⟨ 𝔸 ⟩ ⟨a⟩◁V₄) ≡ 1
  quotient-order = refl

  -- Z(V₄) = V₄, of order 4 ...
  ∣Z∣≡4 : ∣ center ∣ ≡ 4
  ∣Z∣≡4 = refl

  -- ... which 2 divides.
  2∣∣Z∣ : 2 ∣ ∣ center ∣
  2∣∣Z∣ = p∣∣Z∣ {1F} (λ ())

  -- The element of Z(V₄) other than 0 that the search finds: 1.
  central : proj₁ (center-nontrivial {1F} (λ ())) ≡ 1F
  central = refl

  -- a lies in ⟨a⟩ ...
  a∈⟨a⟩ : 1F ∈ set ⟨ 𝔸 ⟩
  a∈⟨a⟩ = from-yes (1F ∈? ⟨ 𝔸 ⟩)

  -- ... so ⟨a⟩ meets Z(V₄) in an element other than 0, namely a.
  central-in-⟨a⟩ :
    proj₁ (normal∩center-nontrivial ⟨ 𝔸 ⟩ ⟨a⟩◁V₄ a∈⟨a⟩ (λ ())) ≡ 1F
  central-in-⟨a⟩ = refl
```

#### ⟨r⟩ on S₃ by conjugation

`⟨r⟩ = {e, r, r²}` has order `3 = 3¹`, a 3-subgroup of `S₃`, and acts on `S₃` by
conjugation.  Its fixed points are the elements it centralizes, `e`, `r` and
`r²`, three of them; `6 = 3 + 1 · 3`, so `|S₃| ≡ |Fix(⟨r⟩)| (mod 3)`, and 3
divides both.  The orbit of `s` under `⟨r⟩` is `{s, rs, r²s}`, of `3¹` elements,
which 3 divides, since `s` is not fixed.  `e` is fixed, and the search for
another fixed point finds `r`.

```agda
module ⟨r⟩-by-conjugation where
  open Generated s3     using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Subgroups s3     using  ( subset )
  open Actions s3       using  ( conjugation ; restrict )
  open AsGroup s3       using  ( asFiniteGroup )
  open FiniteGroup s3   using  ( finite ; _≟_ )
  open Counting finite  using  ( ∣_∣ )
  open Stabilizers conjugation _≟_  using  ( Fix )

  -- ⟨r⟩.
  ℝ : Generators
  ℝ = mkGenerators (1F ∷ []) _

  -- ⟨r⟩ has order 3¹.
  ⟨r⟩-3-subgroup : IsPSubgroup 3 s3 ⟨ ℝ ⟩
  ⟨r⟩-3-subgroup = 1 , refl

  open OrbitsBy (restrict ⟨ ℝ ⟩ conjugation) finite _≟_
    using  ( fixedPoints )
  open PGroupAction  prime[3] {asFiniteGroup ⟨ ℝ ⟩} ⟨r⟩-3-subgroup
                     (restrict ⟨ ℝ ⟩ conjugation) finite _≟_
    using  ( ∣orbit∣-powerOf ; p∣∣orbit∣ )
  open PSubgroupAction prime[3] conjugation finite _≟_ ⟨ ℝ ⟩ ⟨r⟩-3-subgroup
    using  ( size≡∣Fix∣+q*p ; size%p≡∣Fix∣%p ; p∣size⇔p∣∣Fix∣
           ; p∣size⇒fixed≉ )

  -- The fixed points of ⟨r⟩, over the elements of S₃: e, r and r² ...
  fixed :  tabulate (λ g → does (DecSubset.decide (Fix (subset ⟨ ℝ ⟩)) g))
           ≡ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ []
  fixed = refl

  -- ... three of them.
  ∣Fix∣≡3 : ∣ Fix (subset ⟨ ℝ ⟩) ∣ ≡ 3
  ∣Fix∣≡3 = refl

  -- 6 = 3 + q · 3 with q = 1 ...
  q≡1 : proj₁ size≡∣Fix∣+q*p ≡ 1
  q≡1 = refl

  -- ... so 6 ≡ 3 (mod 3) ...
  mod-3 : 6 % 3 ≡ 3 % 3
  mod-3 = size%p≡∣Fix∣%p

  -- ... and 3 ∣ 6 gives 3 ∣ |Fix(⟨r⟩)|.
  3∣∣Fix∣ : 3 ∣ ∣ Fix (subset ⟨ ℝ ⟩) ∣
  3∣∣Fix∣ = Equivalence.to p∣size⇔p∣∣Fix∣ (divides 2 refl)

  -- The orbit of s has 3¹ elements ...
  ∣s⟨r⟩∣ : proj₁ (∣orbit∣-powerOf 3F) ≡ 1
  ∣s⟨r⟩∣ = refl

  -- ... s is not fixed ...
  s-moves : 3F ∉ DecSubset.set fixedPoints
  s-moves = from-no (DecSubset.decide fixedPoints 3F)

  -- ... so 3 divides the size of its orbit, with quotient 1.
  3∣∣s⟨r⟩∣ : quotient (p∣∣orbit∣ 3F s-moves) ≡ 1
  3∣∣s⟨r⟩∣ = refl

  -- e is fixed ...
  e-fixed : 0F ∈ DecSubset.set (Fix (subset ⟨ ℝ ⟩))
  e-fixed = from-yes (DecSubset.decide (Fix (subset ⟨ ℝ ⟩)) 0F)

  -- ... and the search for another fixed point finds r.
  another : proj₁ (p∣size⇒fixed≉ (divides 2 refl) e-fixed) ≡ 1F
  another = refl
```

#### ⟨s⟩ on the cosets of ⟨s⟩

`⟨s⟩ = {e, s}` has order `2 = 2¹`, a 2-subgroup of `S₃`, and acts by right
multiplication on the three right cosets of `⟨s⟩`, `{e, s}`, `{r, r²s}` and
`{r², rs}`, with their equality decided by `⟨s⟩`'s decider.  It fixes one coset,
`⟨s⟩` itself, since a coset `⟨s⟩g` is fixed exactly when `g` normalizes `⟨s⟩`;
`3 ≡ 1 (mod 2)`.  2 does not divide 3, so (a) finds a fixed coset: the coset of
`e`, the first, both for `⟨s⟩` in `S₃` and for `⟨s⟩` taken as a group.

```agda
module ⟨s⟩-on-cosets where
  open Generated s3  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Subgroups s3  using  ( subset )
  open Actions s3    using  ( cosetAction ; sameRightCoset? ; restrict )
  open AsGroup s3    using  ( asFiniteGroup )
  open Cosets s3     using  ( rightCosets )

  -- ⟨s⟩.
  𝕊 : Generators
  𝕊 = mkGenerators (3F ∷ []) _

  -- ⟨s⟩ has order 2¹.
  ⟨s⟩-2-subgroup : IsPSubgroup 2 s3 ⟨ 𝕊 ⟩
  ⟨s⟩-2-subgroup = 1 , refl

  open Stabilizers (cosetAction ⟨ 𝕊 ⟩) (sameRightCoset? ⟨ 𝕊 ⟩)
    using  ( Fix )
  open Counting (rightCosets ⟨ 𝕊 ⟩)  using  ( ∣_∣ )
  open PSubgroupAction  prime[2] (cosetAction ⟨ 𝕊 ⟩) (rightCosets ⟨ 𝕊 ⟩)
                        (sameRightCoset? ⟨ 𝕊 ⟩) ⟨ 𝕊 ⟩ ⟨s⟩-2-subgroup
    using  ( size%p≡∣Fix∣%p ; ¬p∣size⇒fixed )
  open PGroupAction  prime[2] {asFiniteGroup ⟨ 𝕊 ⟩} ⟨s⟩-2-subgroup
                     (restrict ⟨ 𝕊 ⟩ (cosetAction ⟨ 𝕊 ⟩)) (rightCosets ⟨ 𝕊 ⟩)
                     (sameRightCoset? ⟨ 𝕊 ⟩)
    using  () renaming ( ¬p∣size⇒fixed to ¬p∣size⇒fixedᴾ )

  -- Three cosets, of which ⟨s⟩ fixes one ...
  sizes : size (rightCosets ⟨ 𝕊 ⟩) ∷ ∣ Fix (subset ⟨ 𝕊 ⟩) ∣ ∷ [] ≡ 3 ∷ 1 ∷ []
  sizes = refl

  -- ... so 3 ≡ 1 (mod 2).
  mod-2 : 3 % 2 ≡ 1 % 2
  mod-2 = size%p≡∣Fix∣%p

  -- 2 does not divide 3, so (a) finds a fixed coset, the coset of e ...
  fixed-coset : proj₁ (¬p∣size⇒fixed (from-no (2 ∣? 3))) ≡ 0F
  fixed-coset = refl

  -- ... and finds it again for ⟨s⟩ taken as a group.
  fixed-cosetᴾ : proj₁ (¬p∣size⇒fixedᴾ (from-no (2 ∣? 3))) ≡ 0F
  fixed-cosetᴾ = refl
```
