---
layout: default
file: "src/Groups/Permutations/Examples/ClassEquation.lagda.md"
title: "Groups.Permutations.Examples.ClassEquation module"
date: "2026-12-08"
author: "the agda-groups development team"
---

### The class equation, evaluated

This is the `Groups.Permutations.Examples.ClassEquation` module of the
agda-groups library.

It evaluates the conjugacy classes and the class equation of
`Groups.Permutations.ClassEquation` on `S₃`
(`Groups.Examples.Small.Symmetric3`), where the class equation reads
`6 = 1 + 2 + 3`, and on `V₄` (`Groups.Examples.Small.KleinFour`), which is
abelian, so that every class is central and the class equation reads
`4 = 4 + 0`; and it applies each of the module's theorems.  Each check is a
named definition proved by `refl`, or by a theorem whose instance Agda reduces
to numbers, so that `--profile=definitions` reports its time.

`A₅` is left out.  Its class equation, `60 = 1 + 12 + 12 + 15 + 20`, is a sum
over its five classes, and counting them takes longer than an examples module
may: by their first members 6.5 s, and from five representatives, the decision
that every element is conjugate to one of them 3.2 s.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.ClassEquation where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true ; false )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Nat.Base                using  ( _+_ ; s≤s ; z≤n )
open import Data.Nat.Divisibility        using  ( _∣_ )
open import Data.Product.Base            using  ( proj₁ )
open import Function.Base                using  ( _∘_ )
open import Function.Bundles             using  ( Equivalence )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( does ; from-yes ; ¬? )
open import Relation.Unary               using  ( _∈_ ; _∉_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.KleinFour    using  ( v4 )
open import Groups.Examples.Small.Symmetric3   using  ( s3 )
open import Groups.Finite.Group                using  ( FiniteGroup )
open import Groups.Finite.Setoid               using  ( FiniteSetoid )
open import Groups.Finite.Subset               using  ( module Counting )
open import Groups.Finite.Sum                  using  ( sumOn )
open import Groups.Permutations.ClassEquation  using  ( module ClassEquation )
open import Groups.Subgroups.Basic             using  ( module Subgroups )
open import Groups.Subgroups.Cosets            using  ( module Cosets )
open import Groups.Subgroups.Normalizers       using  ( module Normalizers )

open FiniteSetoid using ( size ; enum )
open Equivalence using ( to )
```
-->

#### S₃

In `S₃`, encoded as `e`, `r`, `r²`, `s`, `rs`, `r²s` on 0 to 5, the conjugacy
classes are `{e}`, `{r, r²}` and `{s, rs, r²s}`, with first members `e`, `r` and
`s`.  Only the first is central, `Z(S₃) = {e}`, and the centralizers of `r` and
`s`, `⟨r⟩` and `⟨s⟩`, have indices 2 and 3.  So the class equation of `S₃` is
`6 = 1 + 2 + 3`: `|Z(S₃)| = 1`, and the classes of `r` and `s`.

```agda
module S₃-class-equation where
  open Subgroups s3     using  ( set ; ∣_∣ )
  open Cosets s3        using  ( index )
  open Normalizers s3   using  ( centralizerᵉ ; center )
  open Counting (FiniteGroup.finite s3)  using () renaming ( ∣_∣ to ∣_∣ˢ )
  open ClassEquation s3
    using  ( Conjugate ; conjugate? ; conjugate⇔ ; conjugacyClass
           ; conjugacyClasses ; ∣xᴳ∣∣∣G∣ ; ∣xᴳ∣≡1⇔central ; 1<∣xᴳ∣⇔noncentral
           ; CentralClass ; centralClass? ; #central≡∣Z∣ ; ∣G∣≡∑∣xᴳ∣
           ; ∣G∣≡∑index ; class-equation )

  -- S₃ has three conjugacy classes ...
  three : size conjugacyClasses ≡ 3
  three = refl

  -- ... with first members e, r and s ...
  first-members :  enum conjugacyClasses 0F ∷ enum conjugacyClasses 1F
                   ∷ enum conjugacyClasses 2F ∷ [] ≡ 0F ∷ 1F ∷ 3F ∷ []
  first-members = refl

  -- ... and 1, 2 and 3 elements.
  class-sizes :  ∣ conjugacyClass 0F ∣ˢ ∷ ∣ conjugacyClass 1F ∣ˢ
                 ∷ ∣ conjugacyClass 3F ∣ˢ ∷ [] ≡ 1 ∷ 2 ∷ 3 ∷ []
  class-sizes = refl

  -- r and r² are conjugate ...
  r∼r² : Conjugate 1F 2F
  r∼r² = from-yes (conjugate? 1F 2F)

  -- ... by s: r² = s r s⁻¹, in agda-algebras' notation r ^ s.
  r²≈r^s : proj₁ (to (conjugate⇔ 1F 2F) r∼r²) ≡ 3F
  r²≈r^s = refl

  -- |s^G| = 3 divides |S₃| = 6.
  ∣sᴳ∣∣6 : 3 ∣ 6
  ∣sᴳ∣∣6 = ∣xᴳ∣∣∣G∣ 3F

  -- e is central, its class having one element ...
  e-central : 0F ∈ set center
  e-central = to (∣xᴳ∣≡1⇔central 0F) refl

  -- ... and s is not, its class having three.
  s-noncentral : 3F ∉ set center
  s-noncentral = to (1<∣xᴳ∣⇔noncentral 3F) (s≤s (s≤s z≤n))

  -- Only the first class is central ...
  central :  does (centralClass? 0F) ∷ does (centralClass? 1F)
             ∷ does (centralClass? 2F) ∷ [] ≡ true ∷ false ∷ false ∷ []
  central = refl

  -- ... the class of e ...
  class-of-e : CentralClass 0F
  class-of-e = from-yes (centralClass? 0F)

  -- ... so the central classes number |Z(S₃)| = 1.
  one-central : 1 ≡ 1
  one-central = #central≡∣Z∣

  -- The terms of the class equation: |Z(S₃)| = 1, |S₃ : C(r)| = 2 and
  -- |S₃ : C(s)| = 3.
  terms :  ∣ center ∣ ∷ index (centralizerᵉ 1F) ∷ index (centralizerᵉ 3F) ∷ []
           ≡ 1 ∷ 2 ∷ 3 ∷ []
  terms = refl

  -- The classes not central contribute 2 + 3.
  noncentral-sum :
    sumOn  (¬? ∘ centralClass?)
           (λ c → index (centralizerᵉ (enum conjugacyClasses c))) ≡ 2 + 3
  noncentral-sum = refl

  -- |S₃| = 1 + 2 + 3, the sum of the sizes of the classes ...
  sizes-sum : 6 ≡ 1 + 2 + 3
  sizes-sum = ∣G∣≡∑∣xᴳ∣

  -- ... and of the indices of the centralizers of e, r and s ...
  indices-sum : 6 ≡ 1 + 2 + 3
  indices-sum = ∣G∣≡∑index

  -- ... and the class equation of S₃, 6 = 1 + (2 + 3).
  class-equation-S₃ : 6 ≡ 1 + (2 + 3)
  class-equation-S₃ = class-equation
```

#### V₄

`V₄` is abelian, so each of its four elements is central and is a class of its
own: `Z(V₄) = V₄`, no class has more than one element, and the class equation
reads `4 = 4 + 0`.

```agda
module V₄-class-equation where
  open Subgroups v4     using  ( ∣_∣ )
  open Normalizers v4   using  ( center )
  open ClassEquation v4
    using  ( conjugacyClasses ; centralClass? ; class-equation )

  -- V₄ has four conjugacy classes ...
  four : size conjugacyClasses ≡ 4
  four = refl

  -- ... each central ...
  all-central :  does (centralClass? 0F) ∷ does (centralClass? 1F)
                 ∷ does (centralClass? 2F) ∷ does (centralClass? 3F) ∷ []
                 ≡ true ∷ true ∷ true ∷ true ∷ []
  all-central = refl

  -- ... so Z(V₄) = V₄ ...
  center-order : ∣ center ∣ ≡ 4
  center-order = refl

  -- ... and the class equation of V₄ is 4 = 4 + 0.
  class-equation-V₄ : 4 ≡ 4 + 0
  class-equation-V₄ = class-equation
```
