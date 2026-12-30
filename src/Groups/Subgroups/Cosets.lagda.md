---
layout: default
file: "src/Groups/Subgroups/Cosets.lagda.md"
title: "Groups.Subgroups.Cosets module"
date: "2026-11-29"
author: "the agda-groups development team"
---

### Cosets, the index and Lagrange's theorem

This is the `Groups.Subgroups.Cosets` module of the agda-groups library.

For a subgroup `H` of a finite group `G` and an element `g`, the **left coset**
`g H` is the set of the products `g h`, `h` in `H`, and the **right coset**
`H g` the set of the `h g`.  Aschbacher (§ 1) works with right cosets; the Agda
Universal Algebra Library's `Coset` works with left ones: `x` and `y` lie in one
left coset when `x⁻¹ y ∈ H`.  This module gives both, as follows:

+  **The cosets**.  The left coset `g H` is decided as the set of the `x` with
   `g⁻¹ x` in `H`, the class of `g` under agda-algebras' coset relation, and the
   theorem `leftCosetᵈ-≐` says that it has the elements of the textbook's `g H`.
   The map `h ↦ g h` is a bijection of `H` with `g H`, so every left coset has
   `|H|` elements.  The same for `H g`, decided as the set of the `y` with
   `g y⁻¹` in `H` (agda-algebras' `SubgroupRel`, the relation of a normal
   subgroup's congruence, which is an equivalence for every subgroup), with the
   bijection `h ↦ h g`.
+  **The coset spaces**.  The left cosets form agda-algebras' coset space
   `cosetSetoid`, `G`'s carrier under the coset relation, and the right cosets
   the space of `G`'s carrier under the right relation.  Each is a finite
   setoid, enumerated by the *first members* of its classes, the least index of
   `G`'s enumeration in each (`Groups.Finite.Sum`'s `Partition`), so that no
   representative is chosen by a choice principle.  The map `x ↦ x⁻¹` carries
   `g H` to `H g⁻¹`, a bijection of the two spaces.
+  **The index** `|G : H|`, in three forms, the textbook's first (ADR 0001,
   § 5): the number of left cosets, the size of the finite setoid `G/H`
   (`index`); the size of agda-algebras' coset space with the enumeration that
   library derives from its finiteness witness (`indexᶜ`); and `|G|/|H|`,
   Gorenstein's definition (`index/`).  The number of right cosets, Aschbacher's
   `|G : H|` (`indexʳ`), is the number of left cosets, by the bijection of the
   spaces.
+  **Lagrange's theorem** (Aschbacher (1.5); Gorenstein 1.2.1; Isaacs X.8;
   Kurzweil and Stellmacher 1.1.7; Rotman 2.11): `|G| = |G : H| |H|`, so `|H|`
   and `|G : H|` divide `|G|`.  It is the partition lemma of
   `Groups.Finite.Sum`, `size≡#classes*k`, applied to the left cosets, each of
   size `|H|`, and again to the right cosets, Aschbacher's form.  So the index
   `|G|/|H|` is the number of cosets.
+  **Indices force inclusions**: a subgroup of index 1 is `G`, and a subgroup
   `K` of `H` with `|G : K| = |G : H|` contains `H`; and subgroups with the same
   elements have the same index.  (The form with orders, that `K ⊆ H` and
   `|K| = |H|` give `H ⊆ K`, is `Groups.Subgroups.Basic`'s `H⊆K∧∣H∣≡∣K∣⇒H≐K`.)

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Subgroups.Cosets where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Properties          using  ( nonZeroIndex )
open import Data.Nat.Base                using  ( ℕ ; _*_ ; _/_ ; _<_
                                                ; >-nonZero )
open import Data.Nat.Divisibility        using  ( _∣_ ; divides )
open import Data.Nat.DivMod              using  ( m*n/n≡m )
open import Data.Nat.Properties          using  ( *-comm ; *-identityˡ
                                                ; *-cancelˡ-≡ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ ; _×_
                                                ; ∃-syntax )
open import Function.Base                using  ( id )
open import Function.Bundles             using  ( Inverse )
open import Level                        using  ( Level ; _⊔_ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; sym ; trans ; cong )
open import Relation.Unary               using  ( Pred ; _∈_ ; _⊆_ ; _≐_ )

import Algebra.Properties.Group as GroupProperties

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group  using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Congruences
                                     using  ( module GroupCongruences )
open import Classical.Structures.Group.Cosets
                                     using  ( module Coset )
open import Classical.Structures.Group.GSet
                                     using  ( module CosetAction )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; DecSubgroup )
open import Overture.Relations       using  ( Equivalence )
open import Setoid.Algebras.Finite.Irredundant
                                     using  ( irredundantEnumeration )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group     using  ( FiniteGroup )
open import Groups.Finite.Setoid    using  ( FiniteSetoid ; fromIrredundant
                                           ; size-unique ; inverse⇒≡ )
open import Groups.Finite.Subset    using  ( DecSubset ; subsetoid
                                           ; module Counting )
open import Groups.Finite.Sum       using  ( module Partition )
open import Groups.Subgroups.Basic  using  ( module Subgroups )

private variable α ρ : Level

open FiniteSetoid using ( size ; idx )
```
-->

Everything below is about one finite group `𝔾`, the parameter of the module
`Cosets`, and, in each part, one decidable subgroup `H` of it.

<!--
```agda
module Cosets (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using  ( Carrier ; setoid ; finite ; order
                             ; toFiniteAlgebra )
  open Setoid setoid  using  ( _≈_ )
                      renaming ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans )
  open Group-Op 𝒢     using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using  ( ⁻¹-involutive
                                       ; \\-leftDividesˡ ; \\-leftDividesʳ
                                       ; //-rightDividesˡ ; //-rightDividesʳ )
  open Subgroups 𝔾              using  ( set ; isSubgroup ; _∈?_ ; subset ; ∣_∣
                                       ; H⊆K∧∣H∣≡∣K∣⇒H≐K )
  open Counting finite          using  ( ∈⇒0<∣P∣ ; ∣P∣≡n⇒∈P )
                                renaming ( ∣_∣ to ∣_∣ˢ ; finite to finiteˢ )
  open GroupCongruences 𝒢       using  ( module SubgroupRel )

  private variable ℓ ℓ′ : Level

  module _ (H : DecSubgroup 𝒢 ℓ) where
    open IsSubgroup (isSubgroup H)  using  ( respects ; ε-closed )
    open Coset 𝒢 (set H) (isSubgroup H)
                                    using  ( _∼_ ; ∼-equivalence ; ∼-dec ; ≈⇒∼
                                           ; cosetSetoid )
    open CosetAction 𝒢 (set H) (isSubgroup H)
                                    using  ( cosetAlgebra
                                           ; cosetAlgebra-FiniteAlgebra )
    open SubgroupRel (set H) (isSubgroup H)
                                    using  ()
                                    renaming  ( _∼_ to _∼ʳ_ ; ∼-sym to ∼ʳ-sym
                                              ; ≈⇒∼ to ≈⇒∼ʳ
                                              ; ∼-isEquivalence
                                                to ∼ʳ-isEquivalence )
```
-->

#### Left cosets

`x` and `y` lie in one left coset when `x⁻¹ y ∈ H`, agda-algebras' relation
`_∼_`, decided by `H`'s decider; the left cosets are its classes, and the module
`L` holds `Partition`'s theorems about them.  The left coset of `g`, decided, is
the class of `g`, the set of the `x` with `g⁻¹ x` in `H`; the textbook's `g H`
is the set of the products `g h`, `h` in `H`; they have the same elements.

```agda
    private
      module L = Partition finite ∼-equivalence (∼-dec (proj₂ H)) ≈⇒∼

    -- The textbook's left coset g H: the products g h, h in H.
    leftCoset : Carrier → Pred Carrier (α ⊔ ρ ⊔ ℓ)
    leftCoset g x = ∃[ h ] (h ∈ set H × x ≈ g ∙ h)

    -- The left coset g H, decided: the x with g⁻¹ x in H.
    leftCosetᵈ : Carrier → DecSubset setoid ℓ
    leftCosetᵈ = L.class

    -- It is the textbook's g H.
    leftCosetᵈ-≐ : (g : Carrier) → DecSubset.set (leftCosetᵈ g) ≐ leftCoset g
    leftCosetᵈ-≐ g =
      (λ {x} g∼x → g ⁻¹ ∙ x , g∼x , ≈sym (\\-leftDividesˡ g x)) ,
      (λ (h , h∈H , x≈gh)
         → respects  (≈sym (≈trans (∙-cong ≈refl x≈gh) (\\-leftDividesʳ g h)))
                     h∈H)
```

The map `h ↦ g h` is a bijection of `H` with `g H`, with inverse `x ↦ g⁻¹ x`; so
`g H` has the order of `H` (Isaacs X.8(c), which states it for right cosets).

```agda
    -- h ↦ g h, a bijection of H with g H.
    H↔gH : (g : Carrier)
      → Inverse (subsetoid (subset H)) (subsetoid (leftCosetᵈ g))
    H↔gH g = record
      { to         = λ (h , h∈H) →
                     g ∙ h , respects (≈sym (\\-leftDividesʳ g h)) h∈H
      ; from       = λ (x , g∼x) → g ⁻¹ ∙ x , g∼x
      ; to-cong    = ∙-cong ≈refl
      ; from-cong  = ∙-cong ≈refl
      ; inverse    =  (λ {x} e →  ≈trans  (∙-cong ≈refl e)
                                          (\\-leftDividesˡ g (proj₁ x))) ,
                      (λ {x} e →  ≈trans  (∙-cong ≈refl e)
                                          (\\-leftDividesʳ g (proj₁ x)))
      }

    -- Every left coset has |H| elements.
    ∣gH∣≡∣H∣ : (g : Carrier) → ∣ leftCosetᵈ g ∣ˢ ≡ ∣ H ∣
    ∣gH∣≡∣H∣ g =
      sym (inverse⇒≡ (finiteˢ (subset H)) (finiteˢ (leftCosetᵈ g)) (H↔gH g))
```

#### The coset space and the index

The coset space `G/H` is agda-algebras' `cosetSetoid`, `G`'s carrier under
`_∼_`.  It is a finite setoid enumerated by the first members of the left
cosets, and the **index** `|G : H|` is its size, the number of left cosets.

```agda
    -- The coset space G/H, enumerated by the first members of the cosets.
    cosets : FiniteSetoid cosetSetoid
    cosets = L.classes

    -- The index |G : H|: the number of left cosets.
    index : ℕ
    index = size cosets
```

The second computation is agda-algebras' own: its coset space is an algebra
(`cosetAlgebra`, `G` acting by left multiplication) on `cosetSetoid`, finite
with `G`'s enumeration and the decided coset relation
(`cosetAlgebra-FiniteAlgebra`), and that library's deduplication
(`irredundantEnumeration`) makes it a finite setoid.  Two finite structures on
one setoid have one size, so the two counts agree.  The deduplicated enumeration
is slow to look up in (ADR 0001, § 1); its size alone is cheap, and is all that
`indexᶜ` evaluates.

```agda
    -- agda-algebras' coset space, finite by deduplication.
    cosetsᶜ : FiniteSetoid cosetSetoid
    cosetsᶜ = fromIrredundant {𝑨 = cosetAlgebra}
      (irredundantEnumeration
        (cosetAlgebra-FiniteAlgebra toFiniteAlgebra (∼-dec (proj₂ H))))

    -- The index, counted by agda-algebras' coset space.
    indexᶜ : ℕ
    indexᶜ = size cosetsᶜ

    -- The two counts agree.
    index≡indexᶜ : index ≡ indexᶜ
    index≡indexᶜ = size-unique cosets cosetsᶜ
```

#### Right cosets

`x` and `y` lie in one right coset when `x y⁻¹ ∈ H`, agda-algebras'
`SubgroupRel`, decided by `H`'s decider; the right cosets are its classes, held
by the module `R`.  The right coset of `g`, decided, is the class of `g`, the
set of the `y` with `g y⁻¹` in `H`; the textbook's `H g` is the set of the
`h g`, `h` in `H`; they have the same elements, and `h ↦ h g` is a bijection of
`H` with `H g` (Aschbacher, § 1: "the map `h ↦ hx` is a bijection of `H` with
`Hx`").

```agda
    -- The right coset relation, as an equivalence.
    ∼ʳ-equivalence : Equivalence Carrier {ℓ}
    ∼ʳ-equivalence = _∼ʳ_ , ∼ʳ-isEquivalence

    private
      module R = Partition finite ∼ʳ-equivalence (λ x y → x ∙ y ⁻¹ ∈? H) ≈⇒∼ʳ

    -- The textbook's right coset H g: the products h g, h in H.
    rightCoset : Carrier → Pred Carrier (α ⊔ ρ ⊔ ℓ)
    rightCoset g y = ∃[ h ] (h ∈ set H × y ≈ h ∙ g)

    -- The right coset H g, decided: the y with g y⁻¹ in H.
    rightCosetᵈ : Carrier → DecSubset setoid ℓ
    rightCosetᵈ = R.class

    -- It is the textbook's H g.
    rightCosetᵈ-≐ : (g : Carrier) → DecSubset.set (rightCosetᵈ g) ≐ rightCoset g
    rightCosetᵈ-≐ g =
      (λ {y} g∼y → y ∙ g ⁻¹ , ∼ʳ-sym g∼y , ≈sym (//-rightDividesˡ g y)) ,
      (λ {y} (h , h∈H , y≈hg)
         → ∼ʳ-sym {y} {g} (respects  (≈sym (≈trans  (∙-cong y≈hg ≈refl)
                                                    (//-rightDividesʳ g h)))
                                     h∈H))

    -- h ↦ h g, a bijection of H with H g.
    H↔Hg : (g : Carrier)
      → Inverse (subsetoid (subset H)) (subsetoid (rightCosetᵈ g))
    H↔Hg g = record
      { to         = λ (h , h∈H) →
                     h ∙ g , rightCosetᵈ-≐ g .proj₂ (h , h∈H , ≈refl)
      ; from       = λ (y , g∼y) → y ∙ g ⁻¹ , ∼ʳ-sym g∼y
      ; to-cong    = λ e → ∙-cong e ≈refl
      ; from-cong  = λ e → ∙-cong e ≈refl
      ; inverse    =  (λ {x} e →  ≈trans  (∙-cong e ≈refl)
                                          (//-rightDividesˡ g (proj₁ x))) ,
                      (λ {x} e →  ≈trans  (∙-cong e ≈refl)
                                          (//-rightDividesʳ g (proj₁ x)))
      }

    -- Every right coset has |H| elements.
    ∣Hg∣≡∣H∣ : (g : Carrier) → ∣ rightCosetᵈ g ∣ˢ ≡ ∣ H ∣
    ∣Hg∣≡∣H∣ g =
      sym (inverse⇒≡ (finiteˢ (subset H)) (finiteˢ (rightCosetᵈ g)) (H↔Hg g))
```

The right coset space is `G`'s carrier under the right relation, a finite setoid
enumerated by first members, and the number of right cosets is its size.
Inversion carries the left coset `g H` to the right coset `H g⁻¹` and back
(Isaacs, after X.9), so it is a bijection of the two spaces, and the two numbers
of cosets are equal: Aschbacher's `|G : H|`, the number of right cosets, is the
index.

```agda
    -- The right coset space.
    rightCosetSetoid : Setoid α ℓ
    rightCosetSetoid = R.classSetoid

    -- The right cosets, enumerated by their first members.
    rightCosets : FiniteSetoid rightCosetSetoid
    rightCosets = R.classes

    -- The number of right cosets.
    indexʳ : ℕ
    indexʳ = size rightCosets

    -- g H ↦ H g⁻¹, a bijection of the left coset space with the right.
    gH↦Hg⁻¹ : Inverse cosetSetoid rightCosetSetoid
    gH↦Hg⁻¹ = record
      { to         = _⁻¹
      ; from       = _⁻¹
      ; to-cong    = λ {_} {y} →
                     respects (∙-cong ≈refl (≈sym (⁻¹-involutive y)))
      ; from-cong  = λ {x} {_} →
                     respects (∙-cong (≈sym (⁻¹-involutive x)) ≈refl)
      ; inverse    =  (λ {_} {_} p → p) ,
                      (λ {x} {y} → respects  (∙-cong  (≈sym (⁻¹-involutive y))
                                                      (⁻¹-involutive x)))
      }

    -- The numbers of left and of right cosets are equal.
    index≡indexʳ : index ≡ indexʳ
    index≡indexʳ = inverse⇒≡ cosets rightCosets gH↦Hg⁻¹
```

#### Lagrange's theorem

The left cosets partition `G`, each with `|H|` elements, so `|G|` is `|H|` times
their number: `Partition`'s `size≡#classes*k`, with every class of size `|H|`.
The same lemma over the right cosets gives Aschbacher's form, with `|G : H|` the
number of right cosets.

```agda
    -- Lagrange's theorem (Aschbacher (1.5)): |G| = |G : H| |H|.
    lagrange : order ≡ index * ∣ H ∣
    lagrange = L.size≡#classes*k L.classes ∣gH∣≡∣H∣

    -- The same, counting right cosets.
    lagrangeʳ : order ≡ indexʳ * ∣ H ∣
    lagrangeʳ = R.size≡#classes*k R.classes ∣Hg∣≡∣H∣

    -- The same, with the factors commuted: |G| = |H| |G : H|.
    order≡∣H∣*index : order ≡ ∣ H ∣ * index
    order≡∣H∣*index = trans lagrange (*-comm index ∣ H ∣)
```

So `|H|` and `|G : H|` divide `|G|` (Aschbacher (1.5); Kurzweil and Stellmacher
1.1.7).

```agda
    -- The order of H divides the order of G ...
    ∣H∣∣∣G∣ : ∣ H ∣ ∣ order
    ∣H∣∣∣G∣ = divides index lagrange

    -- ... and so does the index.
    index∣∣G∣ : index ∣ order
    index∣∣G∣ = divides ∣ H ∣ (trans lagrange (*-comm index ∣ H ∣))
```

`H` holds 1, so `|H|` is not 0, and `|G|/|H|` is defined: it is Gorenstein's
index (Gorenstein 1.2.1: "Thus `|G|/|H|` is an integer, which we designate
`|G : H|` and call the index of `H` in `G`"), and by Lagrange's theorem it is
the number of cosets (Isaacs X.8(d)).

```agda
    -- H is not empty, so its order is positive.
    0<∣H∣ : 0 < ∣ H ∣
    0<∣H∣ = ∈⇒0<∣P∣ (subset H) ε-closed

    -- The index as |G|/|H|.
    index/ : ℕ
    index/ = (order / ∣ H ∣) ⦃ >-nonZero 0<∣H∣ ⦄

    -- It is the number of cosets.
    index/≡index : index/ ≡ index
    index/≡index =
      trans  (cong (λ m → (m / ∣ H ∣) ⦃ >-nonZero 0<∣H∣ ⦄) lagrange)
             (m*n/n≡m index ∣ H ∣ ⦃ >-nonZero 0<∣H∣ ⦄)
```

#### Indices force inclusions

A subgroup of index 1 has the order of `G`, so it is `G`.

```agda
    -- A subgroup of index 1 is the whole group.
    index≡1⇒∈H : index ≡ 1 → ∀ x → x ∈ set H
    index≡1⇒∈H e =
      ∣P∣≡n⇒∈P (subset H) (sym (trans  lagrange
                                       (trans  (cong (_* ∣ H ∣) e)
                                               (*-identityˡ ∣ H ∣))))
```

A subgroup `K` of `H` with the index of `H` has the order of `H`, by Lagrange's
theorem in `G`, cancelling the index, which is positive since the coset space
holds the coset of 1; so `K` contains `H`, by the form with orders.  Conversely,
subgroups with the same elements have the same index, since their coset spaces
are the classes of equivalent relations, and the identity is a bijection of the
two.

```agda
  module _ (K : DecSubgroup 𝒢 ℓ) (H : DecSubgroup 𝒢 ℓ′) where

    -- Subgroups with the same elements have the same index.
    ≐⇒index≡ : set K ≐ set H → index K ≡ index H
    ≐⇒index≡ (K⊆H , H⊆K) = inverse⇒≡ (cosets K) (cosets H)
      record  { to = id ; from = id ; to-cong = K⊆H ; from-cong = H⊆K
              ; inverse = K⊆H , H⊆K }

    -- A subgroup K of H with |G : K| = |G : H| contains H.
    K⊆H∧index≡⇒H⊆K : set K ⊆ set H → index K ≡ index H → set H ⊆ set K
    K⊆H∧index≡⇒H⊆K K⊆H e = H⊆K∧∣H∣≡∣K∣⇒H≐K K H K⊆H ∣K∣≡∣H∣ .proj₂
      where
      ∣K∣≡∣H∣ : ∣ K ∣ ≡ ∣ H ∣
      ∣K∣≡∣H∣ = *-cancelˡ-≡ ∣ K ∣ ∣ H ∣ (index K)
        ⦃ nonZeroIndex (idx (cosets K) ε) ⦄
        (trans  (sym (lagrange K))
                (trans (lagrange H) (cong (_* ∣ H ∣) (sym e))))
```
