---
layout: default
file: "src/Groups/Tables/Retabulation.lagda.md"
title: "Groups.Tables.Retabulation module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### Finite groups, re-tabulated on Fin n

This is the `Groups.Tables.Retabulation` module of the agda-groups library.

Every finite group `G` is isomorphic to a group on `Fin |G|`
(`Groups.Tables.Basic`), through its enumeration: the product of the indices `a`
and `b` is the index of the product of the elements at `a` and `b`.  So the
groups on `Fin n` are, up to isomorphism, all finite groups: a view and a
constructor, not the type of a finite group, since a re-tabulated product
recomputes the original product and its index each time (ADR 0001, § 1, and its
note, § 2).

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Tables.Retabulation where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base            using  ( Fin )
open import Function.Bundles         using  ( Func )
open import Level                    using  ( Level )
open import Relation.Binary.Bundles  using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                     using  ( refl ; trans )
                                     renaming ( setoid to ≡-setoid )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic   using  ( Group
                                                      ; module Group-Op )
open import Setoid.Homomorphisms.Isomorphisms  using  ( _≅_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Homomorphisms.Basic  using  ( module Homomorphisms
                                               ; module Isomorphisms )
open import Groups.Tables.Basic         using  ( FinGroup ; fromEqs )

private variable α ρ : Level
```
-->

#### Re-tabulation

Every finite group `G`, with its enumeration `e` and index map `idx`, gives a
group on `Fin |G|`: the product of `a` and `b` is `idx(e(a) e(b))`, the identity
`idx(1)`, and the inverse of `a` is `idx(e(a)⁻¹)`.  The enumeration is an
isomorphism from it onto `G`, with the index map its inverse, since
`e(idx(x)) = x` and `idx(e(i)) = i`.

<!--
```agda
module Retabulation (𝔾 : FiniteGroup α ρ) where
  private
    -- The group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using  ( setoid ; order ; enum ; idx ; enum-idx ; idx-cong
                             ; idx-enum )
  open Setoid setoid  using  ( _≈_ )
                      renaming ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans )
  open Group-Op 𝒢     using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; assoc-law ; idˡ-law
                             ; idʳ-law ; invˡ-law ; invʳ-law )
```
-->

```agda
  -- The group on Fin |G| through the enumeration.
  retabulate : FinGroup
  retabulate = fromEqs order
    (λ a b → idx (enum a ∙ enum b))
    (idx ε)
    (λ a → idx (enum a ⁻¹))
    (λ _ _ _ → idx-cong (≈trans  (∙-cong (enum-idx _) ≈refl)
                                 (≈trans  (assoc-law _ _ _)
                                          (∙-cong ≈refl (≈sym (enum-idx _))))))
    (λ a → trans  (idx-cong (≈trans  (∙-cong (enum-idx ε) ≈refl)
                                     (idˡ-law (enum a))))
                  (idx-enum a))
    (λ a → trans  (idx-cong (≈trans  (∙-cong ≈refl (enum-idx ε))
                                     (idʳ-law (enum a))))
                  (idx-enum a))
    (λ a → idx-cong (≈trans (∙-cong (enum-idx _) ≈refl) (invˡ-law (enum a))))
    (λ a → idx-cong (≈trans (∙-cong ≈refl (enum-idx _)) (invʳ-law (enum a))))

  -- The enumeration, as a map of setoids.
  enumᶠ : Func (≡-setoid (Fin order)) setoid
  enumᶠ = record { to = enum ; cong = λ { refl → ≈refl } }

  -- The index map, as a map of setoids.
  idxᶠ : Func setoid (≡-setoid (Fin order))
  idxᶠ = record { to = idx ; cong = idx-cong }

  -- The enumeration preserves the product.
  enum-∙ : Homomorphisms.PreservesProduct (FinGroup.group retabulate) 𝒢 enumᶠ
  enum-∙ a b = enum-idx (enum a ∙ enum b)

  -- The re-tabulated group is isomorphic to G, by the enumeration.
  retabulate-≅ : FinGroup.algebra retabulate ≅ FiniteGroup.algebra 𝔾
  retabulate-≅ = Isomorphisms.groupIso  (FinGroup.group retabulate) 𝒢
                                        enumᶠ idxᶠ enum-∙ enum-idx idx-enum
```
