---
layout: default
file: "src/Groups/Permutations/Conjugates.lagda.md"
title: "Groups.Permutations.Conjugates module"
date: "2026-12-07"
author: "the agda-groups development team"
---

### The number of conjugates

This is the `Groups.Permutations.Conjugates` module of the agda-groups
library.

A finite group `G` acts on itself by conjugation, `x · g = g⁻¹ x g` (Aschbacher
(5.5); `Groups.Permutations.Actions`' `conjugation`), and on the conjugates of a
subgroup `H` (`conjugateAction`).  Aschbacher (5.5) says what the stabilizers
are: under conjugation on `G`, the stabilizer of a point `x` is `C_G(x)`, and
the stabilizer of `H` among its conjugates is `N_G(H)`.  So the orbit-stabilizer
theorem of `Groups.Permutations.Orbits` counts conjugates, as follows:

+  **The conjugates of an element**: the orbit of `x` under conjugation, the set
   of its conjugates `g⁻¹ x g`, has `|G : C_G(x)|` elements (Gorenstein
   1.2.3(i); Isaacs 1.5; Rotman 3.21(i)), the index of
   `Groups.Subgroups.Normalizers`' `centralizerᵉ x`.
+  **The conjugates of a subgroup**: `H` has exactly `|G : N_G(H)|` conjugates
   (Aschbacher (5.12); Gorenstein 1.2.3(iii); Isaacs 1.6; Rotman 3.21(ii)).  The
   conjugates of `H` form the finite setoid `conjugates H` of
   `Groups.Permutations.Actions`, `G`'s elements with `g` and `h` the same when
   `H^g = H^h`, on which `G` acts transitively; so their number, its size, is
   the index of the stabilizer of `H`, which is `N_G(H)` (Aschbacher (5.11)).
   This is the theorem that ADR 0001's § 5 asks for: the number of conjugates of
   a subgroup in its two forms, the size of their setoid and the index of the
   normalizer, agree.
+  **The center is the set of fixed points of conjugation**: `x` is fixed by
   every `g` exactly when `x` commutes with every `g`, so `Z(G)` is the set of
   fixed points of `G` acting on itself by conjugation.  This is the route by
   which a p-group acting on itself has a nontrivial center.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Conjugates where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ )
open import Function.Bundles             using  ( _⇔_ ; mk⇔ ; Equivalence )
open import Level                        using  ( Level )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.Definitions  using  ( Decidable )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; trans )
open import Relation.Unary               using  ( _∈_ ; _≐_ )

import Algebra.Properties.Group as GroupProperties

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group  using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; DecSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group             using  ( FiniteGroup )
open import Groups.Finite.Setoid            using  ( FiniteSetoid )
open import Groups.Finite.Subset            using  ( DecSubset
                                                   ; module Counting )
open import Groups.Permutations.Actions     using  ( Action ; module Actions )
open import Groups.Permutations.Orbits      using  ( module Orbits
                                                   ; module OrbitsBy
                                                   ; module OnCosets )
open import Groups.Subgroups.Basic          using  ( module Subgroups )
open import Groups.Subgroups.Cosets         using  ( module Cosets )
open import Groups.Subgroups.Normalizers    using  ( module Normalizers )

private variable α ρ : Level

open FiniteSetoid using ( size ; _≟_ )
```
-->

Everything below is about one finite group `𝔾`, the parameter of the module
`Conjugates`.

<!--
```agda
module Conjugates (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾    using  ( Carrier ; setoid ; finite )
  open Setoid setoid    using  ( _≈_ )
                        renaming  ( refl to ≈refl ; sym to ≈sym
                                  ; trans to ≈trans )
  open Group-Op 𝒢       using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using  ( ⁻¹-involutive ; //-rightDividesˡ
                                       ; //-rightDividesʳ )
  open Conjugate 𝒢      using  ( conj-syntax )
  open Subgroups 𝔾      using  ( set ; isSubgroup ; normalizer )
  open Cosets 𝔾         using  ( index ; ≐⇒index≡ )
  open Normalizers 𝔾    using  ( centralizerᵉ ; center )
  open Actions 𝔾        using  ( conjugation ; conjugates ; conjugateAction )
  open OnCosets 𝔾       using  ( conjugateAction-transitive
                               ; stabilizer-conjugate )
  open Orbits conjugation finite
                        using  ( orbit ; stabilizer ; fixedPoints
                               ; orbit-stabilizer )
  open Counting finite  using  ( ∣_∣ )
  open Equivalence      using  ( to ; from )

  private variable ℓ ξ ℓˣ : Level
```
-->

#### The conjugates of an element

`g` commutes with `x` exactly when conjugation by `g` fixes `x`: `g x = x g`
gives `g x g⁻¹ = x g g⁻¹ = x`, and `g x g⁻¹ = x` gives `g x = g x g⁻¹ g = x g`.
Under the action by conjugation, `x · g` is `x ^ g⁻¹`, so the stabilizer of `x`
is the set of the `g` whose inverse commutes with `x`, which is `C_G(x)`, a
subgroup.

```agda
  private
    -- g x = x g exactly when x ^ g = x.
    commutes⇔fixes : (g x : Carrier) → g ∙ x ≈ x ∙ g ⇔ x ^ g ≈ x
    commutes⇔fixes g x =
      mk⇔  (λ c → ≈trans (∙-cong c ≈refl) (//-rightDividesʳ g x))
           (λ f → ≈trans (≈sym (//-rightDividesˡ g (g ∙ x))) (∙-cong f ≈refl))

  -- The stabilizer of x under conjugation is C_G(x).
  stabilizer≐centralizerᵉ : (x : Carrier)
    → set (stabilizer x) ≐ set (centralizerᵉ x)
  stabilizer≐centralizerᵉ x =
    (λ {g} f → respects  (⁻¹-involutive g)
                         (⁻¹-closed (from (commutes⇔fixes (g ⁻¹) x) f))) ,
    (λ {g} c → to (commutes⇔fixes (g ⁻¹) x) (⁻¹-closed c))
    where
    open IsSubgroup (isSubgroup (centralizerᵉ x)) using ( respects ; ⁻¹-closed )
```

So, by the orbit-stabilizer theorem, the conjugates of `x` number
`|G : C_G(x)|`.

```agda
  -- x has |G : C_G(x)| conjugates (Gorenstein 1.2.3(i); Isaacs 1.5).
  ∣xᴳ∣≡index : (x : Carrier) → ∣ orbit x ∣ ≡ index (centralizerᵉ x)
  ∣xᴳ∣≡index x =
    trans  (orbit-stabilizer x)
           (≐⇒index≡  (stabilizer x) (centralizerᵉ x)
                      (stabilizer≐centralizerᵉ x))
```

#### The center and the fixed points

`x` is a fixed point of conjugation when every `g` fixes it, that is, when every
`g` lies in its stabilizer, `C_G(x)`: when `x` commutes with every element.

```agda
  -- Z(G) is the set of the fixed points of conjugation.
  center≐fixedPoints : set center ≐ DecSubset.set fixedPoints
  center≐fixedPoints =
    (λ {x} z g → stabilizer≐centralizerᵉ x .proj₂ (≈sym (z g _))) ,
    (λ {x} f y _ → ≈sym (stabilizer≐centralizerᵉ x .proj₁ (f y)))
```

#### The conjugates of a subgroup

`G` is transitive on the conjugates of `H`, and the stabilizer of `H`, the
conjugate by 1, is `N_G(H)` (`Groups.Permutations.Orbits`' `OnCosets`); so the
conjugates of `H` number `|G : N_G(H)|` (Aschbacher (5.11)).

The composite is stated first for an arbitrary action, a transitive one whose
point stabilizer has the elements of a subgroup `K`, and then applied to the
action on the conjugates.  Stated at that action directly, it took Agda minutes:
the index that `OrbitsBy` states its theorem with and the index of this module
are two copies of `Groups.Subgroups.Cosets`' `index`, and Agda compared them by
unfolding the coset space of the stabilizer, with the decider of the conjugates'
equality inside it.  Over an arbitrary action the same comparison stops at the
action's fields, in milliseconds.

```agda
  private
    module _ {X : Setoid ξ ℓˣ} (A : Action 𝔾 X) (F : FiniteSetoid X)
             (_≟ˣ_ : Decidable (Setoid._≈_ X)) where
      open OrbitsBy A F _≟ˣ_  using ( Transitive ; transitive⇒size≡index )
                              renaming ( stabilizer to stabilizerˣ )

      -- A transitive action has |G : K| points, for K with the elements of a
      -- point stabilizer.
      size≡index : Transitive → (x : Setoid.Carrier X) (K : DecSubgroup 𝒢 ℓ)
        → set (stabilizerˣ x) ≐ set K → size F ≡ index K
      size≡index tr x K eq =
        trans (transitive⇒size≡index tr x) (≐⇒index≡ (stabilizerˣ x) K eq)

  -- H has |G : N_G(H)| conjugates (Aschbacher (5.12); Gorenstein 1.2.3(iii);
  -- Isaacs 1.6).
  ∣Hᴳ∣≡index : (H : DecSubgroup 𝒢 ℓ)
    → size (conjugates H) ≡ index (normalizer H)
  ∣Hᴳ∣≡index H =
    size≡index  (conjugateAction H) (conjugates H) (_≟_ (conjugates H))
                (conjugateAction-transitive H) ε (normalizer H)
                (stabilizer-conjugate H)
```
