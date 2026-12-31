---
layout: default
file: "src/Groups/Homomorphisms/Examples/SecondIsomorphism.lagda.md"
title: "Groups.Homomorphisms.Examples.SecondIsomorphism module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### The second isomorphism theorem, evaluated

This is the `Groups.Homomorphisms.Examples.SecondIsomorphism` module of the
agda-groups library.

It evaluates the second isomorphism theorem of
`Groups.Homomorphisms.SecondIsomorphism` in `S₃`, encoded as `e`, `r`, `r²`,
`s`, `rs`, `r²s` on 0 to 5, for `H = ⟨s⟩` and `N = A₃ = ⟨r⟩`, and applies each
of its theorems there.  Each check is by evaluation, `refl`, or applies a
theorem to the groups at hand.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Homomorphisms.Examples.SecondIsomorphism where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Patterns           using  ( 1F ; 3F ; 4F )
open import Data.List.Base              using  ( [] ; _∷_ )
open import Data.Product.Base           using  ( _,_ ; proj₁ )
open import Data.Unit.Base              using  ( tt )
open import Function.Bundles            using  ( Func ; Inverse )
open import Level                       using  ( 0ℓ ; lift )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable  using  ( toWitness )
open import Relation.Unary              using  ( _∈_ ; _⊆_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Conjugation
                                        using  ( module Conjugate )
open import Setoid.Homomorphisms.Isomorphisms
                                        using  ( _≅_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Symmetric3
                                        using  ( s3 )
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Finite.Subset        using  ( DecSubset )
open import Groups.Homomorphisms.SecondIsomorphism
                                        using  ( module SecondIsomorphism )
open import Groups.Subgroups.Basic      using  ( module Subgroups )
open import Groups.Subgroups.Generated  using  ( module Generated )
open import Groups.Subgroups.Group      using  ( module AsGroup )
open import Groups.Subgroups.Notions    using  ( module Notions )
open import Groups.Subgroups.Tower      using  ( module Tower )

open Func using () renaming ( to to _⟨$⟩_ )
```
-->

#### HN/N and H/(H ∩ N) in S₃

For `H = ⟨s⟩` and `N = A₃`, `HN` is `S₃` and `H ∩ N` is 1, so
`|HN : N| = 2 = |H : 1|`, and both quotients have order 2.

```agda
module S₃-second-isomorphism where
  open Subgroups s3  using  ( set ; ∣_∣ ; _∈?_ ; _⊆?_ ; _∩ᵈ_ ; _∙ᵈ_ ; whole )
  open Generated s3  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Notions s3    using  ( normalGen? )
  open Tower s3      using  ( index∩ ; indexIn )
  open AsGroup s3    using  ( asGroup ; asFiniteGroup ; restrict )
  open Conjugate (FiniteGroup.group s3)  using  ( IsNormal )

  -- A₃ = ⟨r⟩ and ⟨s⟩, by generators.
  𝔸₃ 𝕊 : Generators
  𝔸₃ = mkGenerators (1F ∷ []) _
  𝕊  = mkGenerators (3F ∷ []) _

  -- A₃ is normal, by its generator.
  A₃◁S₃ : IsNormal (set ⟨ 𝔸₃ ⟩)
  A₃◁S₃ = toWitness {a? = normalGen? 𝔸₃} tt

  open SecondIsomorphism s3 ⟨ 𝕊 ⟩ ⟨ 𝔸₃ ⟩ A₃◁S₃
    using  ( HN ; H⊆HN ; N⊆HN ; HN≐NH ; HN≐H∙N ; restrict-normal ; H/H∩N
           ; HN/N ; toHN/N ; fromHN/N ; H/H∩N↔HN/N ; secondIsomorphism
           ; ∣HN/N∣≡∣H/H∩N∣ ; index-HN≡index∩ )

  -- |HN| = 6, |H ∩ N| = 1, |HN : N| = 2 = |H : H ∩ N|, and both quotients
  -- have order 2.
  orders : ∣ HN ∣ ∷ ∣ ⟨ 𝕊 ⟩ ∩ᵈ ⟨ 𝔸₃ ⟩ ∣ ∷ indexIn HN ⟨ 𝔸₃ ⟩ N⊆HN
           ∷ index∩ ⟨ 𝕊 ⟩ ⟨ 𝔸₃ ⟩ ∷ FiniteGroup.order HN/N
           ∷ FiniteGroup.order H/H∩N ∷ []
         ≡ 6 ∷ 1 ∷ 2 ∷ 2 ∷ 2 ∷ 2 ∷ []
  orders = refl
```

The theorems, each applied: `HN` is `S₃`, a decided inclusion; it holds `s`,
since `s ∈ H`, and `r`, since `r ∈ N`; `rs` lies in the set `N H` of products
and in the set `H N`; `N` restricted to `H` is normal in `H`; the isomorphism
sends `1 s` to `A₃ s`, and `A₃ rs`, which is `A₃ s`, back to `1 s`, since the
member of `H` that the membership of `rs` in `HN` carries is `s`; and so
`HN/N ≅ H/(H ∩ N)`, the two have the same order, and `|HN : N| = |H : H ∩ N|`.

```agda
  -- HN is S₃, a decided inclusion.
  S₃⊆HN : set (whole 0ℓ) ⊆ set HN
  S₃⊆HN {x} = toWitness {a? = whole 0ℓ ⊆? HN} tt {x}

  -- s lies in ⟨s⟩ ...
  s∈⟨s⟩ : 3F ∈ set ⟨ 𝕊 ⟩
  s∈⟨s⟩ = toWitness {a? = 3F ∈? ⟨ 𝕊 ⟩} tt

  -- ... so in HN ...
  s∈HN : 3F ∈ set HN
  s∈HN = H⊆HN s∈⟨s⟩

  -- ... and r lies in HN, since r ∈ A₃.
  r∈HN : 1F ∈ set HN
  r∈HN = N⊆HN (toWitness {a? = 1F ∈? ⟨ 𝔸₃ ⟩} tt)

  -- rs lies in the set N H of products ...
  rs∈NH : 4F ∈ DecSubset.set (⟨ 𝔸₃ ⟩ ∙ᵈ ⟨ 𝕊 ⟩)
  rs∈NH = proj₁ HN≐NH (S₃⊆HN {4F} (lift tt))

  -- ... and in the set H N.
  rs∈HN′ : 4F ∈ DecSubset.set (⟨ 𝕊 ⟩ ∙ᵈ ⟨ 𝔸₃ ⟩)
  rs∈HN′ = proj₁ HN≐H∙N (S₃⊆HN {4F} (lift tt))

  -- N restricted to H is normal in H.
  A₃∣⟨s⟩◁ : Conjugate.IsNormal  (asGroup ⟨ 𝕊 ⟩)
                                (Subgroups.set  (asFiniteGroup ⟨ 𝕊 ⟩)
                                                (restrict ⟨ 𝕊 ⟩ ⟨ 𝔸₃ ⟩))
  A₃∣⟨s⟩◁ = restrict-normal ⟨ 𝕊 ⟩

  -- The isomorphism sends 1 s to A₃ s, and A₃ rs back to 1 s.
  maps : proj₁ (toHN/N ⟨$⟩ (3F , s∈⟨s⟩))
         ∷ proj₁ (fromHN/N ⟨$⟩ (4F , toWitness {a? = 4F ∈? HN} tt))
         ∷ proj₁ (Inverse.to H/H∩N↔HN/N (3F , s∈⟨s⟩)) ∷ []
       ≡ 3F ∷ 3F ∷ 3F ∷ []
  maps = refl

  -- HN/N ≅ H/(H ∩ N) ...
  HN/N≅H/H∩N : FiniteGroup.algebra HN/N ≅ FiniteGroup.algebra H/H∩N
  HN/N≅H/H∩N = secondIsomorphism

  -- ... so the two have the same order ...
  same-order : FiniteGroup.order HN/N ≡ FiniteGroup.order H/H∩N
  same-order = ∣HN/N∣≡∣H/H∩N∣

  -- ... and |HN : N| = |H : H ∩ N|.
  index-HN : indexIn HN ⟨ 𝔸₃ ⟩ N⊆HN ≡ index∩ ⟨ 𝕊 ⟩ ⟨ 𝔸₃ ⟩
  index-HN = index-HN≡index∩
```
