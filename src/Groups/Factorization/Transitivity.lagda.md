---
layout: default
file: "src/Groups/Factorization/Transitivity.lagda.md"
title: "Groups.Factorization.Transitivity module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Factorizations and transitive subgroups

This is the `Groups.Factorization.Transitivity` module of the agda-groups
library.

A subgroup A of a finite group G acts on the right cosets B x of another
subgroup B by right multiplication, B x · a = B (x a), the restriction to
A of G's action on the cosets of B (Aschbacher (5.4);
`Groups.Permutations.Actions`' `cosetAction`).  Factorizations are
exactly the transitive actions of this kind, as follows:

+  **The transitivity criterion** (Isaacs 8.5; Aschbacher (5.20)): A is
   transitive on the right cosets of B exactly when G = AB, and so is B
   on the right cosets of A.  It is Aschbacher's (5.20), which
   `Groups.Permutations.Primitivity` proves, applied to G acting on the
   cosets of B, where the stabilizer of the coset B is B.
+  **The stabilizer** (Isaacs 8.5): the stabilizer in A of the coset B
   is A ∩ B, as a subgroup of A (`Groups.Subgroups.Group`'s
   `restrict A B`).
+  **The index** (Dixon 1.T.2): |A : A ∩ B| ≤ |G : B|, with equality
   exactly when G = AB.  The orbit of the coset B under A has
   |A : A ∩ B| members, by the orbit-stabilizer theorem, among the
   |G : B| cosets.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Factorization.Transitivity where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Nat.Base                using  ( _≤_ )
open import Data.Nat.Properties          using  ( ≤-reflexive ; ≤-trans )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ )
open import Function.Base                using  ( id )
open import Function.Bundles             using  ( _⇔_ ; mk⇔ ; Equivalence )
open import Level                        using  ( Level )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; sym ; trans )
open import Relation.Unary               using  ( _∈_ ; _≐_ )

import Algebra.Properties.Group as GroupProperties

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group  using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Complements
                                     using  ( module Complements )
open import Classical.Structures.Group.Complexes
                                     using  ( module Complex )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; DecSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group             using  ( FiniteGroup )
open import Groups.Finite.Subset            using  ( DecSubset
                                                   ; module Counting )
open import Groups.Permutations.Actions     using  ( Action ; module Actions )
open import Groups.Permutations.Orbits      using  ( module OrbitsBy )
                                            renaming  ( module OnCosets
                                                        to OnCosetsᴳ )
open import Groups.Permutations.Primitivity
                                            using  ( module Primitivity )
open import Groups.Subgroups.Basic          using  ( module Subgroups )
open import Groups.Subgroups.Cosets         using  ( module Cosets )
open import Groups.Subgroups.Group          using  ( module AsGroup )

private variable α ρ : Level
```
-->

Everything below is about one finite group 𝔾, the parameter of the
module `Transitivity`.

<!--
```agda
module Transitivity (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾   using ( setoid )
  open Setoid setoid   using ( _≈_ ) renaming ( sym to ≈sym ; trans to ≈trans )
  open Group-Op 𝒢      using ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; idˡ-law ; idʳ-law )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using  ( ε⁻¹≈ε )
  open Complements 𝒢   using ( Factors ; Factors-sym )
  open Complex 𝒢       using ( ∙ᶜ-mono )
  open Subgroups 𝔾     using ( set ; isSubgroup )
  open Cosets 𝔾        using  ( rightCosetSetoid ; rightCosets ; index
                              ; index≡indexʳ )
  open Actions 𝔾       using ( cosetAction ; sameRightCoset? )
                       renaming ( restrict to restrictᵃ )
  open AsGroup 𝔾       using ( asFiniteGroup ; restrict )
  open OnCosetsᴳ 𝔾     using ( cosetAction-transitive ; stabilizer-coset )

  private variable ℓ ℓ′ : Level

  private
    -- (ε g) ε⁻¹ ≈ g.
    ε-sandwich : ∀ g → (ε ∙ g) ∙ ε ⁻¹ ≈ g
    ε-sandwich g = ≈trans (∙-cong (idˡ-law g) ε⁻¹≈ε) (idʳ-law g)
```
-->

#### A acting on the cosets of B

`onCosets A B` is A acting on the right cosets of B by right
multiplication.  `OnCosets A B` holds its orbits and stabilizers, from
`Groups.Permutations.Orbits`' `OrbitsBy`, with the right coset space
enumerated by first members and compared by B's decider.  For a concrete
group, use them through these names: a type that restates `onCosets A B`
with `asFiniteGroup A` and `rightCosetSetoid B` from copies of
`Groups.Subgroups.Group` and `Groups.Subgroups.Cosets` opened elsewhere
makes Agda compare the copies by evaluating them, which for S₄ had not
finished after five minutes (`Groups.Factorization.Examples.Transitivity`).

```agda
  -- A acting on the right cosets of B: B x · a = B (x a).
  onCosets : (A : DecSubgroup 𝒢 ℓ) (B : DecSubgroup 𝒢 ℓ′)
    → Action (asFiniteGroup A) (rightCosetSetoid B)
  onCosets A B = restrictᵃ A (cosetAction B)

  -- Its orbits and stabilizers.
  module OnCosets  {ℓ₁ ℓ₂ : Level}
                   (A : DecSubgroup 𝒢 ℓ₁) (B : DecSubgroup 𝒢 ℓ₂) =
    OrbitsBy (onCosets A B) (rightCosets B) (sameRightCoset? B)
```

#### The transitivity criterion, the stabilizer and the index

G is transitive on the right cosets of B, and the stabilizer of the coset
B is B (`Groups.Permutations.Orbits`' `cosetAction-transitive` and
`stabilizer-coset`, Aschbacher (5.4)).  So Aschbacher (5.20), in
`Groups.Permutations.Primitivity`'s `transitive⇔G≐GₓH`, says that A is
transitive exactly when G = BA, which holds exactly when G = AB (the Agda
Universal Algebra Library's `Factors-sym`).

An element a of A fixes the coset B exactly when B a = B, that is, when
a lies in B; so the stabilizer of the coset B in A is A ∩ B, as a
subgroup of A.  By the orbit-stabilizer theorem
(`Groups.Permutations.Orbits`' `orbit-stabilizer`, Aschbacher (5.11)),
the orbit of the coset B under A has |A : A ∩ B| members, among the
|G : B| right cosets of B; they are all of them exactly when A is
transitive, that is, when G = AB.

```agda
  module _ (A : DecSubgroup 𝒢 ℓ) (B : DecSubgroup 𝒢 ℓ′) where
    open OnCosets A B  using  ( Transitive ; stabilizer ; orbit ; orbitSetoid
                              ; orbit-stabilizer ; transitive⇒size≡index )
    open Subgroups (asFiniteGroup A)  using () renaming ( set to setᴬ )
    open Cosets (asFiniteGroup A)     using ( ≐⇒index≡ )
                                      renaming ( index to indexᴬ )
    open Counting (rightCosets B)     using ( ∣P∣≤n ; ∣P∣≡n⇒∈P )
                                      renaming ( ∣_∣ to ∣_∣ᴮ )
    open Primitivity (cosetAction B) (rightCosets B) (sameRightCoset? B)
                                      using ( transitive⇔G≐GₓH )
    open Setoid orbitSetoid           using ()
                                      renaming ( sym to ∼sym ; trans to ∼trans )
    private
      module B = IsSubgroup (isSubgroup B)

      -- Aschbacher (5.20) for A on the cosets of B.
      A-transitive⇔ : Transitive ⇔ Factors (set (OrbitsBy.stabilizer
                        (cosetAction B) (rightCosets B) (sameRightCoset? B) ε))
                        (set A)
      A-transitive⇔ = transitive⇔G≐GₓH (cosetAction-transitive B) ε A

    -- Isaacs 8.5, Aschbacher (5.20): A is transitive on the right cosets of
    -- B exactly when G = AB.
    transitive⇔factors : Transitive ⇔ Factors (set A) (set B)
    transitive⇔factors = mk⇔
      (λ tr → Factors-sym (isSubgroup B) (isSubgroup A)
                (λ x → ∙ᶜ-mono (proj₁ (stabilizer-coset B)) id
                               (Equivalence.to A-transitive⇔ tr x)))
      (λ fac → Equivalence.from A-transitive⇔
                 (λ x → ∙ᶜ-mono (proj₂ (stabilizer-coset B)) id
                                (Factors-sym  (isSubgroup A) (isSubgroup B)
                                              fac x)))

    -- Isaacs 8.5: the stabilizer in A of the coset B is A ∩ B.
    stabilizer≐A∩B : setᴬ (stabilizer ε) ≐ setᴬ (restrict A B)
    stabilizer≐A∩B =  (λ {(a , _)} m → B.respects (ε-sandwich a) m)
                   ,  (λ {(a , _)} m → B.respects (≈sym (ε-sandwich a)) m)

    private
      -- The orbit of the coset B under A has |A : A ∩ B| members.
      ∣orbit∣≡indexᴬ : ∣ orbit ε ∣ᴮ ≡ indexᴬ (restrict A B)
      ∣orbit∣≡indexᴬ =
        trans  (orbit-stabilizer ε)
               (≐⇒index≡ (stabilizer ε) (restrict A B) stabilizer≐A∩B)

    -- Dixon 1.T.2: |A : A ∩ B| ≤ |G : B| ...
    index≤index : indexᴬ (restrict A B) ≤ index B
    index≤index =
      ≤-trans  (≤-reflexive (sym ∣orbit∣≡indexᴬ))
               (≤-trans (∣P∣≤n (orbit ε)) (≤-reflexive (sym (index≡indexʳ B))))

    -- ... with equality exactly when G = AB.
    factors⇔index≡index :
      Factors (set A) (set B) ⇔ (indexᴬ (restrict A B) ≡ index B)
    factors⇔index≡index = mk⇔
      (λ fac → trans  (sym (≐⇒index≡ (stabilizer ε) (restrict A B)
                                     stabilizer≐A∩B))
                      (trans  (sym (transitive⇒size≡index
                                     (Equivalence.from transitive⇔factors fac)
                                     ε))
                              (sym (index≡indexʳ B))))
      (λ e → Equivalence.to transitive⇔factors
               (λ x y → ∼trans (∼sym (all e x)) (all e y)))
      where
      -- With the indices equal, the orbit of the coset B is every coset.
      all : indexᴬ (restrict A B) ≡ index B → ∀ y → y ∈ DecSubset.set (orbit ε)
      all e = ∣P∣≡n⇒∈P (orbit ε)
                (trans ∣orbit∣≡indexᴬ (trans e (index≡indexʳ B)))
```

The criterion with the two subgroups exchanged: B is transitive on the
right cosets of A exactly when G = BA, which holds exactly when G = AB.

```agda
  -- Isaacs 8.5: B is transitive on the right cosets of A exactly when G = AB.
  transitive⇔factorsʳ : (A : DecSubgroup 𝒢 ℓ) (B : DecSubgroup 𝒢 ℓ′)
    → OnCosets.Transitive B A ⇔ Factors (set A) (set B)
  transitive⇔factorsʳ A B = mk⇔
    (λ tr → Factors-sym (isSubgroup B) (isSubgroup A)
              (Equivalence.to (transitive⇔factors B A) tr))
    (λ fac → Equivalence.from (transitive⇔factors B A)
               (Factors-sym (isSubgroup A) (isSubgroup B) fac))
```
