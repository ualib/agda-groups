---
layout: default
file: "src/Groups/Factorization/Examples/Transitivity.lagda.md"
title: "Groups.Factorization.Examples.Transitivity module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Transitive subgroups of S₄, evaluated

This is the `Groups.Factorization.Examples.Transitivity` module of the
agda-groups library.

It evaluates the theorems of `Groups.Factorization.Transitivity` on
`S₄ = Sym(4)` (`Groups.Permutations.Symmetric`, whose product `στ` applies `τ`
first), with the subgroups of `Groups.Factorization.Examples.Basic`: the
stabilizer `G₀ ≅ S₃` of the point 0 and the cyclic groups `C₄ = ⟨(0 1 2 3)⟩` and
`C₃ = ⟨(0 1 2)⟩`.

A statement about a concrete subgroup `A` acting on the cosets of `B` is
cheapest through the names of `Transitivity`: `SubgroupOnCosets A B` and the
theorems.  A type that names `asFiniteGroup A`, `rightCosetSetoid B` or an index
through copies of `Groups.Subgroups.Group` and `Groups.Subgroups.Cosets` opened
in the examples module, beside the copies inside `Transitivity`, makes Agda
compare the two by evaluating both.  The type of `onCosets C₄ G₀` restated that
way had not checked after five minutes, so `C₄-on-cosets` leaves its type to
Agda.  An index is stated here as the number Agda evaluates it to: `index≡`,
with the two indices in its type
(`Cosets.index (asFiniteGroup C₄) (restrict C₄ G₀) ≡ index G₀`), took 0.31 s,
and as `4 ≡ 4` it takes 0.15 s, as each definition below that evaluates two
indices does (measured 2026-12-20).

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Factorization.Examples.Transitivity where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( false )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Nat.Base                using  ( _≤_ )
open import Data.Vec.Base                using  ()
                                         renaming  ( [] to []ᵛ
                                                   ; _∷_ to infixr 5 _∷ᵛ_ )
open import Function.Bundles             using  ( Equivalence )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( does ; from-yes )
open import Relation.Nullary.Negation    using  ( ¬_ )
open import Relation.Unary               using  ( _≐_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic
                                     using  ( module Group-Op )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Factorization.Basic         using  ( module Factorizations )
open import Groups.Factorization.Transitivity  using  ( module Transitivity )
open import Groups.Finite.Group                using  ( FiniteGroup )
open import Groups.Permutations.Actions        using  ( Action )
open import Groups.Permutations.Symmetric      using  ( Perm ; fromImages
                                                      ; Sym ; _∙ₛ_ )
open import Groups.Subgroups.Basic             using  ( module Subgroups )
open import Groups.Subgroups.Generated         using  ( module Generated )
open import Groups.Subgroups.Group             using  ( module AsGroup )
```
-->

#### The subgroups

```agda
module S₄-transitivity where
  open Generated (Sym 4)       using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Subgroups (Sym 4)       using  ( set ; isSubgroup )
  open AsGroup (Sym 4)         using  ( asFiniteGroup ; restrict )
  open Group-Op (FiniteGroup.group (Sym 4))
                               using  ( ε )
  open Factorizations (Sym 4)  using  ( Factors ; Factors-sym ; factors? )
  open Transitivity (Sym 4)    using  ( onCosets ; module SubgroupOnCosets
                                      ; transitive⇔factors
                                      ; transitive⇔factorsʳ ; stabilizer≐A∩B
                                      ; index≤index ; factors⇔index≡index )

  -- (0 1 2 3), (0 1 2), (1 2 3), (1 2).
  c₄ c₃ c₃′ t₁₂ : Perm 4
  c₄   = fromImages (1F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ 0F ∷ᵛ []ᵛ) refl refl
  c₃   = fromImages (1F ∷ᵛ 2F ∷ᵛ 0F ∷ᵛ 3F ∷ᵛ []ᵛ) refl refl
  c₃′  = fromImages (0F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ 1F ∷ᵛ []ᵛ) refl refl
  t₁₂  = fromImages (0F ∷ᵛ 2F ∷ᵛ 1F ∷ᵛ 3F ∷ᵛ []ᵛ) refl refl

  opaque
    unfolding _∙ₛ_
    -- G₀, C₄ and C₃, with their certificates checked here.
    𝔾₀ ℂ₄ ℂ₃ : Generators
    𝔾₀  = mkGenerators (c₃′ ∷ t₁₂ ∷ []) _
    ℂ₄  = mkGenerators (c₄ ∷ []) _
    ℂ₃  = mkGenerators (c₃ ∷ []) _

  opaque
    unfolding _∙ₛ_ 𝔾₀
    -- S₄ = G₀ C₄ ...
    G₀C₄ : Factors (set ⟨ 𝔾₀ ⟩) (set ⟨ ℂ₄ ⟩)
    G₀C₄ = from-yes (factors? ⟨ 𝔾₀ ⟩ ⟨ ℂ₄ ⟩)

  opaque
    unfolding _∙ₛ_ G₀C₄
    -- ... but S₄ ≠ C₃ G₀.
    C₃G₀ : does (factors? ⟨ ℂ₃ ⟩ ⟨ 𝔾₀ ⟩) ≡ false
    C₃G₀ = refl
```

#### Transitive subgroups, the stabilizer and the index

Since `S₄ = G₀ C₄`, `G₀` is transitive on the six right cosets of `C₄`, and `C₄`
on the four right cosets of `G₀` (Isaacs 8.5, in its proof; Aschbacher (5.20));
the stabilizer in `C₄` of the coset `G₀` is `C₄ ∩ G₀`.  So
`|C₄ : C₄ ∩ G₀| = |S₄ : G₀|` (Dixon 1.T.2); conversely, the two indices,
computed, give `S₄ = C₄ G₀` without the decider.  For `C₃` they differ:
`|C₃ : C₃ ∩ G₀| = 3` is not `|S₄ : G₀| = 4`, so `S₄ ≠ C₃ G₀` (Dixon 1.T.2), as
the decider says; so `C₃` is not transitive on the four right cosets of `G₀`,
and `G₀` is not transitive on the eight right cosets of `C₃`.  The inequality
`3 ≤ 4` is the other half of Dixon 1.T.2, which holds for every pair of
subgroups.

```agda
  -- C₄ acting on the right cosets of G₀.
  C₄-on-cosets : Action _ _
  C₄-on-cosets = onCosets ⟨ ℂ₄ ⟩ ⟨ 𝔾₀ ⟩

  -- G₀ is transitive on the right cosets of C₄ ...
  G₀-transitive : SubgroupOnCosets.Transitive ⟨ 𝔾₀ ⟩ ⟨ ℂ₄ ⟩
  G₀-transitive = Equivalence.from (transitive⇔factors ⟨ 𝔾₀ ⟩ ⟨ ℂ₄ ⟩) G₀C₄

  -- ... and C₄ on the right cosets of G₀ ...
  C₄-transitive : SubgroupOnCosets.Transitive ⟨ ℂ₄ ⟩ ⟨ 𝔾₀ ⟩
  C₄-transitive = Equivalence.from (transitive⇔factorsʳ ⟨ 𝔾₀ ⟩ ⟨ ℂ₄ ⟩) G₀C₄

  -- ... with C₄ ∩ G₀ the stabilizer in C₄ of the coset G₀ ...
  C₄-stabilizer :
    Subgroups.set (asFiniteGroup ⟨ ℂ₄ ⟩)
                  (SubgroupOnCosets.stabilizer ⟨ ℂ₄ ⟩ ⟨ 𝔾₀ ⟩ ε)
    ≐ Subgroups.set (asFiniteGroup ⟨ ℂ₄ ⟩) (restrict ⟨ ℂ₄ ⟩ ⟨ 𝔾₀ ⟩)
  C₄-stabilizer = stabilizer≐A∩B ⟨ ℂ₄ ⟩ ⟨ 𝔾₀ ⟩

  opaque
    unfolding _∙ₛ_ C₃G₀
    -- ... so |C₄ : C₄ ∩ G₀| = |S₄ : G₀|, which Agda evaluates to 4 ≡ 4.
    index≡ : 4 ≡ 4
    index≡ = Equivalence.to (factors⇔index≡index ⟨ ℂ₄ ⟩ ⟨ 𝔾₀ ⟩)
               (Factors-sym (isSubgroup ⟨ 𝔾₀ ⟩) (isSubgroup ⟨ ℂ₄ ⟩) G₀C₄)

  opaque
    unfolding _∙ₛ_ index≡
    -- Conversely, the indices, computed, give S₄ = C₄ G₀.
    C₄G₀-by-index : Factors (set ⟨ ℂ₄ ⟩) (set ⟨ 𝔾₀ ⟩)
    C₄G₀-by-index = Equivalence.from (factors⇔index≡index ⟨ ℂ₄ ⟩ ⟨ 𝔾₀ ⟩) refl

  opaque
    unfolding _∙ₛ_ C₄G₀-by-index
    -- |C₃ : C₃ ∩ G₀| = 3 is not |S₄ : G₀| = 4, so S₄ ≠ C₃ G₀ ...
    C₃G₀-by-index : ¬ Factors (set ⟨ ℂ₃ ⟩) (set ⟨ 𝔾₀ ⟩)
    C₃G₀-by-index fac =
      3≢4 (Equivalence.to (factors⇔index≡index ⟨ ℂ₃ ⟩ ⟨ 𝔾₀ ⟩) fac)
      where
      -- 3 is not 4.
      3≢4 : ¬ (3 ≡ 4)
      3≢4 ()

  -- ... so C₃ is not transitive on the right cosets of G₀ ...
  C₃-not-transitive : ¬ SubgroupOnCosets.Transitive ⟨ ℂ₃ ⟩ ⟨ 𝔾₀ ⟩
  C₃-not-transitive tr =
    C₃G₀-by-index (Equivalence.to (transitive⇔factors ⟨ ℂ₃ ⟩ ⟨ 𝔾₀ ⟩) tr)

  -- ... nor G₀ on the right cosets of C₃ ...
  G₀-not-transitive : ¬ SubgroupOnCosets.Transitive ⟨ 𝔾₀ ⟩ ⟨ ℂ₃ ⟩
  G₀-not-transitive tr =
    C₃G₀-by-index (Equivalence.to (transitive⇔factorsʳ ⟨ ℂ₃ ⟩ ⟨ 𝔾₀ ⟩) tr)

  opaque
    unfolding _∙ₛ_ C₃G₀-by-index
    -- ... while |C₃ : C₃ ∩ G₀| ≤ |S₄ : G₀|, true of every pair, which Agda
    -- evaluates to 3 ≤ 4.
    C₃G₀-index : 3 ≤ 4
    C₃G₀-index = index≤index ⟨ ℂ₃ ⟩ ⟨ 𝔾₀ ⟩
```
