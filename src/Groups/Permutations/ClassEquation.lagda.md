---
layout: default
file: "src/Groups/Permutations/ClassEquation.lagda.md"
title: "Groups.Permutations.ClassEquation module"
date: "2026-12-08"
author: "the agda-groups development team"
---

### Conjugacy classes and the class equation

This is the `Groups.Permutations.ClassEquation` module of the agda-groups
library.

A finite group G acts on itself by conjugation, x · g = g⁻¹ x g
(Aschbacher (5.5); `Groups.Permutations.Actions`' `conjugation`), and
its orbits are the conjugacy classes.  This module names them and counts
them, from the theorems of `Groups.Permutations.Orbits` and
`Groups.Permutations.Conjugates`, as follows:

+  **Conjugacy**: x and y are conjugate when y = x^g = g⁻¹ x g for some
   g (Aschbacher, § 1), which is the orbit relation of conjugation, so
   it is decided by a search of G's enumeration; in the Agda Universal
   Algebra Library's notation, where x ^ g is g x g⁻¹, it says that
   y = x ^ g for some g.
+  **The conjugacy classes**: the class x^G of x is its orbit under
   conjugation, and the classes form a finite setoid, counted by their
   first members, the least position of G's enumeration in each, which
   are the representatives of the classes.
+  **Their sizes**: x^G has |G : C_G(x)| elements (Gorenstein 1.2.3(i);
   Aschbacher (5.12), for the subset {x}; `Groups.Permutations.Conjugates`'
   `∣xᴳ∣≡index`), so its size divides |G|; and it has one element exactly
   when x is central, more than one exactly when x is not (Kurzweil and
   Stellmacher, § 3.1, before 3.1.8).
+  **The class equation**, in three forms: |G| is the sum of the sizes of
   the classes (Isaacs, p. 5, "sometimes called the class equation"), so
   |G| = Σᵢ |G : C_G(xᵢ)| over the first members xᵢ of all the classes
   (Gorenstein 1.2.3(ii)); and |G| = |Z(G)| + Σᵢ |G : C_G(xᵢ)|, the sum
   over the first members of the classes of more than one element
   (Kurzweil and Stellmacher 3.1.8).  Aschbacher does not state it.

The last form is a sum over the positions of the classes, `Fin k` for k
classes, restricted by `Groups.Finite.Sum`'s `sumOn` to the classes
whose first member is not central, which are the classes of more than
one element.  It is `Groups.Finite.Sum`'s split of a sum by a decidable
set of indices, `sum≡sumOn+sumOn∁`, with the central classes as the set;
a count modulo p splits the same sum by the same set
(`sum≡sumOn+q*p`).

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.ClassEquation where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base                using  ( Fin )
open import Data.Nat.Base                using  ( ℕ ; _+_ ; _<_ )
open import Data.Nat.Divisibility        using  ( _∣_ )
open import Data.Nat.Properties          using  ( ≤∧≢⇒< ; <-irrefl )
open import Data.Product.Base            using  ( Σ ; _,_ ; proj₁ ; proj₂
                                                ; ∃-syntax )
open import Function.Base                using  ( _∘_ )
open import Function.Bundles             using  ( Inverse ; _⇔_ ; mk⇔
                                                ; Equivalence )
open import Level                        using  ( Level ; _⊔_ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.Definitions  using  ( Decidable )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl ; sym ; trans
                                                ; cong )
open import Relation.Nullary.Decidable   using  ( ¬? )
open import Relation.Unary               using  ( Pred ; _∈_ ; _∉_ )

open import Algebra.Properties.CommutativeMonoid.Sum
  Data.Nat.Properties.+-0-commutativeMonoid
                                         using  ( sum ; sum-syntax
                                                ; sum-cong-≗ )

import Algebra.Properties.Group as GroupProperties
import Data.Nat.Properties
import Relation.Binary.PropositionalEquality as ≡
import Relation.Unary as U

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group  using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group             using  ( FiniteGroup )
open import Groups.Finite.Setoid            using  ( FiniteSetoid ; Finᶠ
                                                   ; inverse⇒≡ )
open import Groups.Finite.Subset            using  ( DecSubset ; subsetoid
                                                   ; module Counting )
open import Groups.Finite.Sum               using  ( sumOn ; sumOn-1
                                                   ; sumOn-cong
                                                   ; sum≡sumOn+sumOn∁ )
open import Groups.Permutations.Actions     using  ( module Actions )
open import Groups.Permutations.Conjugates  using  ( module Conjugates )
open import Groups.Permutations.Orbits      using  ( module Orbits )
open import Groups.Subgroups.Basic          using  ( module Subgroups )
open import Groups.Subgroups.Cosets         using  ( module Cosets )
open import Groups.Subgroups.Normalizers    using  ( module Normalizers )

private variable α ρ : Level

open FiniteSetoid using ( size ; enum ; idx ; enum-idx ; idx-cong ; idx-enum )
```
-->

Everything below is about one finite group 𝔾, the parameter of the
module `ClassEquation`.

<!--
```agda
module ClassEquation (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾    using  ( Carrier ; setoid ; finite ; order )
  open Setoid setoid    using  ( _≈_ )
                        renaming  ( refl to ≈refl ; sym to ≈sym
                                  ; trans to ≈trans ; reflexive to ≈reflexive )
  open Group-Op 𝒢       using  ( _⁻¹ )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using  ( ⁻¹-involutive )
  open Conjugate 𝒢      using  ( conj-syntax ; conj-congᵍ )
  open Subgroups 𝔾      using  ( set ; _∈?_ ; subset ; ∣_∣ )
  open Cosets 𝔾         using  ( index )
  open Normalizers 𝔾    using  ( centralizerᵉ ; center )
  open Actions 𝔾        using  ( conjugation )
  open Orbits conjugation finite
                        using  ( SameOrbit ; sameOrbit? ; ≈⇒sameOrbit
                               ; orbitSetoid ; orbit ; orbits ; fixed⇔∣orbit∣≡1
                               ; size≡∑∣orbit∣ ; ∣orbit∣∣∣G∣ )
  open Setoid orbitSetoid  using () renaming ( sym to ∼sym )
  open Conjugates 𝔾     using  ( ∣xᴳ∣≡index ; center≐fixedPoints )
  open Counting finite  using  ( ∈⇒0<∣P∣ )
                        renaming ( ∣_∣ to ∣_∣ˢ ; finite to finiteˢ )
  open Equivalence      using  ( to ; from )
```
-->

#### Conjugacy

x and y are conjugate when y = x^g = g⁻¹ x g for some g (Aschbacher,
§ 1), that is, when y = x · g under conjugation: the orbit relation of
`Groups.Permutations.Orbits`, decided by its search of G's enumeration.
The Agda Universal Algebra Library writes x ^ g for g x g⁻¹, Aschbacher's
x^(g⁻¹); so x and y are conjugate exactly when y = x ^ g for some g,
with g⁻¹ for g each way.

```agda
  -- x and y are conjugate: y = g⁻¹ x g for some g.
  Conjugate : Carrier → Carrier → Type (α ⊔ ρ)
  Conjugate = SameOrbit

  -- Conjugacy is decided by a search of G.
  conjugate? : Decidable Conjugate
  conjugate? = sameOrbit?

  -- In agda-algebras' notation: y = x ^ g = g x g⁻¹ for some g.
  conjugate⇔ : (x y : Carrier) → Conjugate x y ⇔ (∃[ g ] x ^ g ≈ y)
  conjugate⇔ x y = mk⇔
    (λ (g , p) → g ⁻¹ , p)
    (λ (g , q) → g ⁻¹ , ≈trans (conj-congᵍ x (⁻¹-involutive g)) q)
```

#### The conjugacy classes and their sizes

The conjugacy class x^G of x is its orbit under conjugation, and the
classes are the orbits, a finite setoid enumerated by their first
members (`Groups.Finite.Sum`'s `Partition`).

```agda
  -- The conjugacy class of x, x^G, decided.
  conjugacyClass : Carrier → DecSubset setoid (α ⊔ ρ)
  conjugacyClass = orbit

  -- The conjugacy classes, a finite setoid enumerated by their first members.
  conjugacyClasses : FiniteSetoid orbitSetoid
  conjugacyClasses = orbits
```

x^G has |G : C_G(x)| elements (`Groups.Permutations.Conjugates`'
`∣xᴳ∣≡index`, Gorenstein 1.2.3(i)), so its size divides |G|, by the
orbit-stabilizer theorem (`∣orbit∣∣∣G∣`).  x is central exactly when
conjugation fixes it (`center≐fixedPoints`), and a fixed point is a point
whose orbit has one element (`fixed⇔∣orbit∣≡1`): so x^G has one element
exactly when x lies in Z(G).  It holds x, so it has more than one
element exactly when x does not.

```agda
  -- |x^G| divides |G|.
  ∣xᴳ∣∣∣G∣ : (x : Carrier) → ∣ conjugacyClass x ∣ˢ ∣ order
  ∣xᴳ∣∣∣G∣ = ∣orbit∣∣∣G∣

  -- x^G has one element exactly when x is central ...
  ∣xᴳ∣≡1⇔central : (x : Carrier) → ∣ conjugacyClass x ∣ˢ ≡ 1 ⇔ x ∈ set center
  ∣xᴳ∣≡1⇔central x = mk⇔
    (λ e → center≐fixedPoints .proj₂ {x} (from (fixed⇔∣orbit∣≡1 x) e))
    (λ z → to (fixed⇔∣orbit∣≡1 x) (center≐fixedPoints .proj₁ {x} z))

  -- ... and more than one exactly when x is not.
  1<∣xᴳ∣⇔noncentral : (x : Carrier) → 1 < ∣ conjugacyClass x ∣ˢ ⇔ x ∉ set center
  1<∣xᴳ∣⇔noncentral x = mk⇔
    (λ lt z → <-irrefl (sym (from (∣xᴳ∣≡1⇔central x) z)) lt)
    (λ nz → ≤∧≢⇒<  (∈⇒0<∣P∣ (conjugacyClass x) {x} (≈⇒sameOrbit ≈refl))
                   (λ e → nz (to (∣xᴳ∣≡1⇔central x) (sym e))))
```

#### The central classes

A class is *central* when its first member lies in Z(G), so that it has
one element; the central classes are a decidable set of the positions of
the classes, decided by Z(G)'s decider.

```agda
  -- The c-th class is central: its first member lies in Z(G).
  CentralClass : Pred (Fin (size conjugacyClasses)) (α ⊔ ρ)
  CentralClass c = enum conjugacyClasses c ∈ set center

  -- It is decided by Z(G)'s decider.
  centralClass? : U.Decidable CentralClass
  centralClass? c = enum conjugacyClasses c ∈? center
```

The central classes are as many as the central elements: a central x is
the first member of its class, since the class holds x alone; so the
class of x, at the position `idx x`, is central, and c ↦ the first member
of the c-th class is a bijection of the central classes with Z(G), with
x ↦ `idx x` as its inverse.  Each of its laws is a lemma of its own, typed
on the carriers: the same proofs written in the record's fields took Agda
four seconds to check.

```agda
  private
    -- The central classes, a decidable subset of the positions of the classes.
    centralClasses : DecSubset (≡.setoid (Fin (size conjugacyClasses))) (α ⊔ ρ)
    centralClasses = record  { set       = CentralClass
                             ; respects  = λ { refl z → z }
                             ; decide    = centralClass? }

    -- The first member of the class of a central x is x.
    first≈ : ∀ {x} → x ∈ set center
      → enum conjugacyClasses (idx conjugacyClasses x) ≈ x
    first≈ {x} z = ≈trans  (≈sym (proj₂ s))
                           (center≐fixedPoints .proj₁ {x} z (proj₁ s))
      where
      s : SameOrbit x (enum conjugacyClasses (idx conjugacyClasses x))
      s = ∼sym (enum-idx conjugacyClasses x)

    -- The central classes, as the carrier of their subsetoid.
    Classᶻ : Type (α ⊔ ρ)
    Classᶻ = Σ (Fin (size conjugacyClasses)) CentralClass

    -- The central elements, as the carrier of Z(G)'s subsetoid.
    Elemᶻ : Type (α ⊔ ρ)
    Elemᶻ = Σ Carrier (set center)

    -- A central class to its first member ...
    toᶻ : Classᶻ → Elemᶻ
    toᶻ (c , z) = enum conjugacyClasses c , z

    -- ... and a central element to its class.
    fromᶻ : Elemᶻ → Classᶻ
    fromᶻ (x , z) =
      idx conjugacyClasses x ,
      DecSubset.respects (subset center) (≈sym (first≈ {x} z)) z

    -- The first member respects the classes' equality ...
    to-congᶻ : {u v : Classᶻ} → proj₁ u ≡ proj₁ v
      → enum conjugacyClasses (proj₁ u) ≈ enum conjugacyClasses (proj₁ v)
    to-congᶻ e = ≈reflexive (cong (enum conjugacyClasses) e)

    -- ... the class respects the elements' equality ...
    from-congᶻ : {u v : Elemᶻ} → proj₁ u ≈ proj₁ v
      → idx conjugacyClasses (proj₁ u) ≡ idx conjugacyClasses (proj₁ v)
    from-congᶻ e = idx-cong conjugacyClasses (≈⇒sameOrbit e)

    -- ... the first member of the class of x is x ...
    inverseˡᶻ : {u : Elemᶻ} {v : Classᶻ}
      → proj₁ v ≡ idx conjugacyClasses (proj₁ u)
      → enum conjugacyClasses (proj₁ v) ≈ proj₁ u
    inverseˡᶻ {u} e = ≈trans  (≈reflexive (cong (enum conjugacyClasses) e))
                              (first≈ {proj₁ u} (proj₂ u))

    -- ... and the class of the first member of a class is that class.
    inverseʳᶻ : {v : Classᶻ} {u : Elemᶻ}
      → proj₁ u ≈ enum conjugacyClasses (proj₁ v)
      → idx conjugacyClasses (proj₁ u) ≡ proj₁ v
    inverseʳᶻ {v} e = trans  (idx-cong conjugacyClasses (≈⇒sameOrbit e))
                             (idx-enum conjugacyClasses (proj₁ v))

    -- c ↦ its first member, a bijection of the central classes with Z(G).
    central↔Z : Inverse (subsetoid centralClasses) (subsetoid (subset center))
    central↔Z = record
      { to         = toᶻ
      ; from       = fromᶻ
      ; to-cong    = λ {u} {v} → to-congᶻ {u} {v}
      ; from-cong  = λ {u} {v} → from-congᶻ {u} {v}
      ; inverse    =  (λ {u} {v} → inverseˡᶻ {u} {v}) ,
                      (λ {v} {u} → inverseʳᶻ {v} {u})
      }

  -- The central classes number |Z(G)|.
  #central≡∣Z∣ : sumOn centralClass? (λ _ → 1) ≡ ∣ center ∣
  #central≡∣Z∣ =
    trans  (sumOn-1 centralClass?)
           (inverse⇒≡  (Counting.finite (Finᶠ (size conjugacyClasses))
                                        centralClasses)
                       (finiteˢ (subset center)) central↔Z)
```

#### The class equation

G is the disjoint union of its classes, so |G| is the sum of their sizes
(`Groups.Permutations.Orbits`' `size≡∑∣orbit∣`, Isaacs, p. 5), and so of
the indices of the centralizers of their first members (Gorenstein
1.2.3(ii)).

```agda
  -- |G| is the sum of the sizes of the classes (Isaacs, p. 5) ...
  ∣G∣≡∑∣xᴳ∣ : order ≡ ∑[ c < size conjugacyClasses ]
                        ∣ conjugacyClass (enum conjugacyClasses c) ∣ˢ
  ∣G∣≡∑∣xᴳ∣ = size≡∑∣orbit∣ conjugacyClasses

  -- ... so |G| = Σᵢ |G : C_G(xᵢ)| (Gorenstein 1.2.3(ii)).
  ∣G∣≡∑index : order ≡ ∑[ c < size conjugacyClasses ]
                         index (centralizerᵉ (enum conjugacyClasses c))
  ∣G∣≡∑index =
    trans ∣G∣≡∑∣xᴳ∣ (sum-cong-≗ (∣xᴳ∣≡index ∘ enum conjugacyClasses))
```

The sum splits into the central classes and the others
(`sum≡sumOn+sumOn∁`).  The centralizer of a central x is G, of index 1,
so the central part is the number of central classes, |Z(G)|: the class
equation (Kurzweil and Stellmacher 3.1.8), |G| = |Z(G)| + Σᵢ |G : C_G(xᵢ)|,
the sum over the first members xᵢ of the classes that are not central,
which are the classes of more than one element (`1<∣xᴳ∣⇔noncentral`).

```agda
  -- The class equation (Kurzweil and Stellmacher 3.1.8).
  class-equation : order
    ≡ ∣ center ∣ + sumOn  (¬? ∘ centralClass?)
                          (λ c → index (centralizerᵉ (enum conjugacyClasses c)))
  class-equation = begin
    order                         ≡⟨ ∣G∣≡∑index ⟩
    sum f                         ≡⟨ sum≡sumOn+sumOn∁ centralClass? f ⟩
    sumOn centralClass? f + rest  ≡⟨ cong (_+ rest) central-part ⟩
    ∣ center ∣ + rest             ∎
    where
    open ≡.≡-Reasoning using ( begin_ ; step-≡-⟩ ; _∎ )

    f : Fin (size conjugacyClasses) → ℕ
    f c = index (centralizerᵉ (enum conjugacyClasses c))

    rest : ℕ
    rest = sumOn (¬? ∘ centralClass?) f

    index≡1 : ∀ c → CentralClass c → f c ≡ 1
    index≡1 c z =
      trans  (sym (∣xᴳ∣≡index (enum conjugacyClasses c)))
             (from (∣xᴳ∣≡1⇔central (enum conjugacyClasses c)) z)

    central-part : sumOn centralClass? f ≡ ∣ center ∣
    central-part =
      trans (sumOn-cong centralClass? {g = λ _ → 1} index≡1) #central≡∣Z∣
```
