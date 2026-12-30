---
layout: default
file: "src/Groups/Permutations/Orbits.lagda.md"
title: "Groups.Permutations.Orbits module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### Orbits and stabilizers

This is the `Groups.Permutations.Orbits` module of the agda-groups library.

For an action of a finite group `G` on a setoid `X`
(`Groups.Permutations.Actions`, `x · g`, a right action), Aschbacher (§ 5)
defines the following, each decided here over `G`'s enumeration:

+  **the stabilizer** `G_x` of a point `x`, the `g` with `x · g = x`, a
   decidable subgroup; **the fixed points** `Fix(S)` of a set `S` of elements,
   the `x` with `x · s = x` for every `s` in `S`, a decidable subset of `X`; and
   the conjugate stabilizer (5.6), `G_{x g} = (G_x)^g`, stated as inclusions;
+  **the orbit** `xG` of `x`, the `y` with `x · g = y` for some `g`, decided by
   a search of `G`'s enumeration, which finds `g`.  The relation "`y` is in the
   orbit of `x`" is an equivalence coarser than `X`'s equality, so the orbits
   partition `X` (`Groups.Finite.Sum`'s `Partition`), and they form a finite
   setoid, counted by their first members, the least position of `X`'s
   enumeration in each, which are the set of representatives of the orbits; no
   representative is chosen by a choice principle;
+  **transitive and regular actions**: `G` is transitive on `X` when any point
   is carried to any other, and regular when it is transitive and every
   stabilizer is trivial; both are decided.

Then the theorems, as follows:

+  **the orbit-stabilizer theorem** (Aschbacher (5.11); Isaacs 1.4, the
   Fundamental Counting Principle; Kurzweil and Stellmacher 3.1.5; Rotman 3.19):
   the orbit of `x` is in bijection with the right cosets of `G_x`, by
   `G_x g ↦ x · g`, whose inverse sends `y` to the coset of the `g` that the
   search finds; so `|xG| = |G : G_x|`, which divides `|G|`.  Aschbacher states
   it for a transitive `G`, and Rotman for left actions and left cosets;
+  **the orbit equation**: `|X|` is the sum of the sizes of the orbits,
   `Partition`'s `size≡∑∣class∣`, and so the sum of `|G : G_x|` over the first
   members `x` of the orbits; the fixed points are the orbits of size 1;
+  **transitive actions are coset actions** (Aschbacher (5.8) and (5.9)(1);
   Gorenstein 2.7.1): a transitive action is equivalent to `G`'s action on the
   right cosets of `G_x`, and its action on the positions of `X`'s enumeration
   satisfies the Agda Universal Algebra Library's `IsCosetAction`; so
   `|X| = |G : G_x|` (Aschbacher (5.11)), and `|G| = |X| |G_x|`;
+  **the actions of `Groups.Permutations.Actions`**: `G` is transitive on the
   right cosets of `H`, with `H` the stabilizer of the coset `H` (Aschbacher
   (5.4)), and on the conjugates of `H`, with `N_G(H)` the stabilizer of `H`
   (5.5);
+  **the stabilizer of a subset** `S` of `G` under right multiplication, the `g`
   with `S g = S`, in two forms, the textbook's (the stabilizer of `S` in `G`'s
   action on its decidable subsets, Aschbacher (5.3)) and the decided one (`s g`
   and `s g⁻¹` lie in `S` for every `s` in `S`), with the theorem that they
   agree.  `S` is the union of the cosets `s D` of its stabilizer `D`, `s` in
   `S`, so `|D|` divides `|S|`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Orbits where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base                using  ( Fin ; zero )
open import Data.Nat.Base                using  ( _*_ ; _≤_ ; >-nonZero )
open import Data.Nat.Divisibility        using  ( _∣_ ; divides ; ∣⇒≤ )
open import Data.Nat.Properties          using  ( ≤-antisym ; *-comm )
open import Data.Product.Base            using  ( Σ ; _,_ ; proj₁ ; proj₂ ; _×_
                                                ; ∃-syntax )
open import Function.Base                using  ( _∘_ )
open import Function.Bundles             using  ( Inverse ; _⇔_ ; mk⇔ )
open import Level                        using  ( Level ; _⊔_ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.Definitions  using  ( Decidable ; _Respects_ )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl ; sym ; trans
                                                ; cong ; subst )
open import Relation.Nullary.Decidable   using  ( Dec ; map′ ; _×?_ ; _→?_ )
open import Relation.Unary               using  ( Pred ; _∈_ ; _⊆_ ; _≐_ )

open import Algebra.Properties.CommutativeMonoid.Sum
  Data.Nat.Properties.+-0-commutativeMonoid
                                         using  ( sum-syntax ; sum-cong-≗ )

import Algebra.Properties.Group as GroupProperties
import Data.Nat.Properties
import Relation.Binary.Construct.On as On
import Relation.Binary.PropositionalEquality as ≡
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning
import Relation.Unary as U

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group  using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Congruences
                                     using  ( module GroupCongruences )
open import Classical.Structures.Group.Cosets
                                     using  ( module Coset )
open import Classical.Structures.Group.IndexAction
                                     using  ( IsCosetAction )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; mkIsSubgroup
                                            ; DecSubgroup )
open import Overture.Relations       using  ( Equivalence )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group           using  ( FiniteGroup )
open import Groups.Finite.Setoid          using  ( FiniteSetoid ; Finᶠ
                                                 ; injective⇒≤ ; inverse⇒≡ )
open import Groups.Finite.Subset          using  ( DecSubset ; subsetoid
                                                 ; module Counting )
open import Groups.Finite.Sum             using  ( module Partition ; sumOn
                                                 ; sumOn-1 )
open import Groups.Permutations.Actions   using  ( Action ; Equivalent
                                                 ; toRightAction ; onSubsets
                                                 ; module Actions )
open import Groups.Subgroups.Basic        using  ( module Subgroups )
open import Groups.Subgroups.Cosets       using  ( module Cosets )

private variable α ρ ξ ℓ : Level

open FiniteSetoid using ( size ; enum ; idx ; enum-idx ; idx-cong ; idx-enum
                        ; idx-inj )
```
-->

#### Stabilizers and fixed points

Everything in this part is about one action `A` of a finite group `𝔾` on a
setoid `X` with a decidable equality, the parameters of the module
`Stabilizers`; a finite setoid has one (`FiniteSetoid`'s `_≟_`), and so does the
setoid of the decidable subsets of a finite setoid (its `_≐?_`).

<!--
```agda
module Stabilizers
  {𝔾    : FiniteGroup α ρ}
  {X    : Setoid ξ ℓ}
  (A    : Action 𝔾 X)
  (_≟_  : Decidable (Setoid._≈_ X))
  where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using ( all? ) renaming ( Carrier to G )
  open Setoid (FiniteGroup.setoid 𝔾)
                      using () renaming  ( _≈_ to _≈ᴳ_ ; refl to ≈ᴳrefl
                                         ; sym to ≈ᴳsym )
  open Group-Op 𝒢     using ( _∙_ ; ε ; _⁻¹ )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using ( //-rightDividesˡ )
  open Subgroups 𝔾    using ( set ; preimage )
  open Action A       using ( _·_ ; ·-cong ; ·-ε ; ·-∙ ; ·-⁻¹ )
  open Setoid X       using ( Carrier ; _≈_ )
                      renaming ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans )
  open ≈-Reasoning X  using ( begin_ ; step-≈-⟩ ; step-≈-⟨ ; _∎ )

  private variable p : Level
```
-->

The stabilizer `G_x` of `x` is the set of the `g` with `x · g ≈ x`, a subgroup
by the action's laws, decided by `X`'s equality.  Equal points have equal
stabilizers.

```agda
  -- The stabilizer of x: the g with x · g ≈ x.
  stabilizer : Carrier → DecSubgroup 𝒢 ℓ
  stabilizer x = (P , mkIsSubgroup 𝒢 resp ∙-c ε-c ⁻¹-c) , λ g → (x · g) ≟ x
    where
    P : Pred G ℓ
    P g = x · g ≈ x

    resp : ∀ {g h} → g ≈ᴳ h → P g → P h
    resp g≈h p = ≈trans (·-cong ≈refl (≈ᴳsym g≈h)) p

    ∙-c : ∀ {g h} → P g → P h → P (g ∙ h)
    ∙-c {g} {h} p q = ≈trans (·-∙ x g h) (≈trans (·-cong p ≈ᴳrefl) q)

    ε-c : P ε
    ε-c = ·-ε x

    ⁻¹-c : ∀ {g} → P g → P (g ⁻¹)
    ⁻¹-c {g} p = ≈trans (·-cong (≈sym p) ≈ᴳrefl) (·-⁻¹ x g)

  -- Equal points have equal stabilizers.
  stabilizer-cong : ∀ {x y} → x ≈ y → set (stabilizer x) ≐ set (stabilizer y)
  stabilizer-cong {x} {y} x≈y =
    (λ {g} p → ≈trans (·-cong (≈sym x≈y) ≈ᴳrefl) (≈trans p x≈y)) ,
    (λ {g} p → ≈trans (·-cong x≈y ≈ᴳrefl) (≈trans p (≈sym x≈y)))
```

The fixed points of a decidable subset `S` of `G`, `Fix(S)`, are the `x` with
`x · s ≈ x` for every `s` in `S`, that is, the `x` whose stabilizer holds `S`;
they are decided by a search of `G`'s enumeration.  The fixed points of the
action are `Fix(G)`, the `x` fixed by every element.

```agda
  -- The fixed points of S: the x with x · s ≈ x for every s in S.
  Fix : DecSubset (FiniteGroup.setoid 𝔾) p → DecSubset X (α ⊔ ℓ ⊔ p)
  Fix S = record
    { set       = λ x → ∀ g → g ∈ DecSubset.set S → x · g ≈ x
    ; respects  = λ {x} {y} x≈y h g m
                  → ≈trans (·-cong (≈sym x≈y) ≈ᴳrefl) (≈trans (h g m) x≈y)
    ; decide    = λ x
                  → all? (resp x) (λ g → DecSubset.decide S g →? ((x · g) ≟ x))
    }
    where
    resp : ∀ x → (λ g → g ∈ DecSubset.set S → x · g ≈ x) Respects _≈ᴳ_
    resp x g≈h f m = ≈trans  (·-cong ≈refl (≈ᴳsym g≈h))
                             (f (DecSubset.respects S (≈ᴳsym g≈h) m))

  -- x is a fixed point of S exactly when its stabilizer holds S.
  ∈Fix⇔ : (S : DecSubset (FiniteGroup.setoid 𝔾) p) (x : Carrier)
    → x ∈ DecSubset.set (Fix S) ⇔ DecSubset.set S ⊆ set (stabilizer x)
  ∈Fix⇔ S x = mk⇔ (λ h {g} → h g) (λ h g → h {g})

  -- The fixed points of the action: the x fixed by every element.
  fixedPoints : DecSubset X (α ⊔ ℓ)
  fixedPoints = record
    { set       = λ x → ∀ g → x · g ≈ x
    ; respects  = λ {x} {y} x≈y h g
                  → ≈trans (·-cong (≈sym x≈y) ≈ᴳrefl) (≈trans (h g) x≈y)
    ; decide    = λ x → all? (resp x) (λ g → (x · g) ≟ x)
    }
    where
    resp : ∀ x → (λ g → x · g ≈ x) Respects _≈ᴳ_
    resp x g≈h f = ≈trans (·-cong ≈refl (≈ᴳsym g≈h)) f
```

The stabilizer of `x · g` is the conjugate of the stabilizer of `x` by `g`,
`G_{x g} = (G_x)^g = g⁻¹ G_x g` (Aschbacher (5.6)), stated as inclusions.  The
conjugate is `Groups.Subgroups.Basic`'s `preimage g`, the set of the `h` with
`h ^ g = g h g⁻¹` in `G_x`: `(x g) h = x g` exactly when `x (g h g⁻¹) = x`.

```agda
  -- G_{x g} = (G_x)^g (Aschbacher (5.6)).
  stabilizer-· : (x : Carrier) (g : G)
    → set (stabilizer (x · g)) ≐ set (preimage g (stabilizer x))
  stabilizer-· x g = to , from
    where
    to : ∀ {h} → (x · g) · h ≈ x · g → x · (g ∙ h ∙ g ⁻¹) ≈ x
    to {h} p = begin
      x · (g ∙ h ∙ g ⁻¹)    ≈⟨ ·-∙ x (g ∙ h) (g ⁻¹) ⟩
      x · (g ∙ h) · g ⁻¹    ≈⟨ ·-cong (·-∙ x g h) ≈ᴳrefl ⟩
      x · g · h · g ⁻¹      ≈⟨ ·-cong p ≈ᴳrefl ⟩
      x · g · g ⁻¹          ≈⟨ ·-⁻¹ x g ⟩
      x                     ∎

    from : ∀ {h} → x · (g ∙ h ∙ g ⁻¹) ≈ x → (x · g) · h ≈ x · g
    from {h} q = begin
      x · g · h             ≈⟨ ·-∙ x g h ⟨
      x · (g ∙ h)           ≈⟨ ·-cong ≈refl (//-rightDividesˡ g (g ∙ h)) ⟨
      x · (g ∙ h ∙ g ⁻¹ ∙ g) ≈⟨ ·-∙ x (g ∙ h ∙ g ⁻¹) g ⟩
      x · (g ∙ h ∙ g ⁻¹) · g ≈⟨ ·-cong q ≈ᴳrefl ⟩
      x · g                 ∎
```

#### Orbits

From here on the setoid is finite: everything is about one action `A` of a
finite group `𝔾` on a finite setoid `X` with a decision procedure `_≟_` for its
equality, the parameters of the module `OrbitsBy`, which re-exports the
stabilizers and fixed points above.  The module `Orbits A F`, at the end of this
part, is `OrbitsBy` with the equality that `X`'s enumeration decides,
`FiniteSetoid`'s `_≟_`, which compares positions.  For a coset space, or the
conjugates of a subgroup, that equality finds the first member of a class at
each comparison, a search of `G`'s enumeration, while the relation itself costs
one membership test (`Groups.Permutations.Actions`' `sameRightCoset?` and
`sameConjugate?`); a computation passes those to `OrbitsBy`.  The sets, and so
every theorem, are the same with any decider.

<!--
```agda
module OrbitsBy
  {𝔾    : FiniteGroup α ρ}
  {X    : Setoid ξ ℓ}
  (A    : Action 𝔾 X)
  (F    : FiniteSetoid X)
  (_≟_  : Decidable (Setoid._≈_ X))
  where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using ( order ; any? ) renaming ( Carrier to G )
  open Setoid (FiniteGroup.setoid 𝔾)
                      using () renaming  ( _≈_ to _≈ᴳ_ ; refl to ≈ᴳrefl
                                         ; sym to ≈ᴳsym )
  open Group-Op 𝒢     using ( _∙_ ; ε ; _⁻¹ )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using ( //-rightDividesˡ )
  open Subgroups 𝔾    using ( set ; trivial ; _⊆?_ )
                      renaming ( ∣_∣ to ∣_∣ᴳ )
  open Cosets 𝔾       using  ( rightCosetSetoid ; rightCosets ; indexʳ ; index
                             ; index≡indexʳ ; lagrangeʳ ; index∣∣G∣
                             ; index≡1⇒∈H )
  open Actions 𝔾      using ( cosetAction )
  open Action A       using ( _·_ ; ·-cong ; ·-ε ; ·-∙ ; ·-⁻¹ )
  open Setoid X       using ( Carrier ; _≈_ )
                      renaming  ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans
                                ; reflexive to ≈reflexive )
  open FiniteSetoid F using ( all? )
  open Counting F     using ( ∣_∣ ; ∈⇒0<∣P∣ ) renaming ( finite to finiteˢ )
  open ≈-Reasoning X  using ( begin_ ; step-≈-⟩ ; step-≈-⟨ ; _∎ )

  open Stabilizers A _≟_ public
    using ( stabilizer ; stabilizer-cong ; Fix ; ∈Fix⇔ ; fixedPoints
          ; stabilizer-· )
```
-->

`y` lies in the orbit of `x` when `x · g ≈ y` for some `g`.  This is an
equivalence, by the identity, inverses and products of `G`, and it is coarser
than `≈`; it is decided by a search of `G`'s enumeration.  So `Partition`
applies: the orbits are its classes, the orbit of `x` is the class of `x`, and
the orbits form a finite setoid enumerated by their first members.

```agda
  -- y is in the orbit of x: x · g ≈ y for some g.
  SameOrbit : Carrier → Carrier → Type (α ⊔ ℓ)
  SameOrbit x y = ∃[ g ] x · g ≈ y

  -- It is an equivalence.
  orbit-equivalence : Equivalence Carrier {α ⊔ ℓ}
  orbit-equivalence = SameOrbit , record
    { refl   = λ {x} → ε , ·-ε x
    ; sym    = λ {x} {y} (g , p)
               → g ⁻¹ , ≈trans (·-cong (≈sym p) ≈ᴳrefl) (·-⁻¹ x g)
    ; trans  = λ {x} {y} {z} (g , p) (h , q)
               → g ∙ h , ≈trans (·-∙ x g h) (≈trans (·-cong p ≈ᴳrefl) q)
    }

  -- It is decided by a search of G.
  sameOrbit? : Decidable SameOrbit
  sameOrbit? x y = any? (λ g≈h p → ≈trans (·-cong ≈refl (≈ᴳsym g≈h)) p)
                        (λ g → (x · g) ≟ y)

  -- Equal points lie in one orbit.
  ≈⇒sameOrbit : ∀ {x y} → x ≈ y → SameOrbit x y
  ≈⇒sameOrbit {x} x≈y = ε , ≈trans (·-ε x) x≈y

  private
    module O = Partition F orbit-equivalence sameOrbit? ≈⇒sameOrbit

  -- The setoid of the orbits: X under SameOrbit.
  orbitSetoid : Setoid ξ (α ⊔ ℓ)
  orbitSetoid = O.classSetoid

  -- The orbit of x, decided.
  orbit : Carrier → DecSubset X (α ⊔ ℓ)
  orbit = O.class

  -- The orbits, a finite setoid enumerated by their first members.
  orbits : FiniteSetoid orbitSetoid
  orbits = O.classes
```

#### Transitive and regular actions

`G` is *transitive* on `X` when any point is carried to any other (Aschbacher,
§ 5: for each `x` and `y` there is `g` with `x g = y`), and *regular* when it is
transitive and every stabilizer is trivial.  Both are decided by searches of
`X`'s enumeration.

```agda
  -- G is transitive on X.
  Transitive : Type (α ⊔ ξ ⊔ ℓ)
  Transitive = ∀ x y → SameOrbit x y

  -- G is regular on X.
  Regular : Type (α ⊔ ρ ⊔ ξ ⊔ ℓ)
  Regular = Transitive × (∀ x → set (stabilizer x) ⊆ set trivial)

  -- Transitivity is decidable ...
  transitive? : Dec Transitive
  transitive? =
    all? resp (λ x → all? (DecSubset.respects (orbit x)) (sameOrbit? x))
    where
    resp : (λ x → ∀ y → SameOrbit x y) Respects _≈_
    resp {x} {x′} x≈x′ h y with h y
    ... | g , p = g , ≈trans (·-cong (≈sym x≈x′) ≈ᴳrefl) p

  -- ... and so is regularity.
  regular? : Dec Regular
  regular? = transitive? ×? all? resp (λ x → stabilizer x ⊆? trivial)
    where
    resp : (λ x → set (stabilizer x) ⊆ set trivial) Respects _≈_
    resp x≈y h {g} p = h {g} (stabilizer-cong x≈y .proj₂ {g} p)
```

#### The orbit-stabilizer theorem

`x · g ≈ x · h` exactly when `g h⁻¹` fixes `x`, that is, when `g` and `h` lie in
one right coset of `G_x`.  So `G_x g ↦ x · g` is a bijection of the right coset
space of `G_x` with the orbit of `x`; its inverse sends a member `y` of the
orbit, with its witness `g`, to the coset of `g`, the element that the search
found.

```agda
  private
    -- If g h⁻¹ fixes x, then x · g ≈ x · h ...
    ∼ʳ⇒· : ∀ x {g h} → g ∙ h ⁻¹ ∈ set (stabilizer x) → x · g ≈ x · h
    ∼ʳ⇒· x {g} {h} s = begin
      x · g                 ≈⟨ ·-cong ≈refl (//-rightDividesˡ h g) ⟨
      x · (g ∙ h ⁻¹ ∙ h)    ≈⟨ ·-∙ x (g ∙ h ⁻¹) h ⟩
      x · (g ∙ h ⁻¹) · h    ≈⟨ ·-cong s ≈ᴳrefl ⟩
      x · h                 ∎

    -- ... and conversely.
    ·⇒∼ʳ : ∀ x {g h} → x · g ≈ x · h → g ∙ h ⁻¹ ∈ set (stabilizer x)
    ·⇒∼ʳ x {g} {h} e = begin
      x · (g ∙ h ⁻¹)    ≈⟨ ·-∙ x g (h ⁻¹) ⟩
      x · g · h ⁻¹      ≈⟨ ·-cong e ≈ᴳrefl ⟩
      x · h · h ⁻¹      ≈⟨ ·-⁻¹ x h ⟩
      x                 ∎

  -- G_x g ↦ x · g, a bijection of the right cosets of G_x with the orbit of x.
  cosets↔orbit : (x : Carrier)
    → Inverse (rightCosetSetoid (stabilizer x)) (subsetoid (orbit x))
  cosets↔orbit x = record
    { to         = λ g → x · g , g , ≈refl
    ; from       = λ u → proj₁ (proj₂ u)
    ; to-cong    = ∼ʳ⇒· x
    ; from-cong  = λ {u} {v} e
                   → ·⇒∼ʳ x (≈trans  (proj₂ (proj₂ u))
                                     (≈trans e (≈sym (proj₂ (proj₂ v)))))
    ; inverse    =  (λ {u} {g} g∼ → ≈trans (∼ʳ⇒· x g∼) (proj₂ (proj₂ u))) ,
                    (λ {g} {u} e → ·⇒∼ʳ x (≈trans (proj₂ (proj₂ u)) e))
    }
```

So the orbit of `x` has `|G : G_x|` elements, counted as right cosets
(Aschbacher's index) or as left cosets (the library's `index`, by
`Groups.Subgroups.Cosets`' `index≡indexʳ`); so `|G| = |xG| |G_x|`, by Lagrange's
theorem, and `|xG|` divides `|G|`.

```agda
  -- The orbit of x has as many elements as G_x has right cosets ...
  ∣orbit∣≡indexʳ : (x : Carrier) → ∣ orbit x ∣ ≡ indexʳ (stabilizer x)
  ∣orbit∣≡indexʳ x =
    sym (inverse⇒≡  (rightCosets (stabilizer x)) (finiteˢ (orbit x))
                    (cosets↔orbit x))

  -- ... so |xG| = |G : G_x|, the orbit-stabilizer theorem (Aschbacher
  -- (5.11)) ...
  orbit-stabilizer : (x : Carrier) → ∣ orbit x ∣ ≡ index (stabilizer x)
  orbit-stabilizer x =
    trans (∣orbit∣≡indexʳ x) (sym (index≡indexʳ (stabilizer x)))

  -- ... so |G| = |xG| |G_x| ...
  ∣G∣≡∣orbit∣*∣stabilizer∣ : (x : Carrier)
    → order ≡ ∣ orbit x ∣ * ∣ stabilizer x ∣ᴳ
  ∣G∣≡∣orbit∣*∣stabilizer∣ x =
    trans  (lagrangeʳ (stabilizer x))
           (cong (_* ∣ stabilizer x ∣ᴳ) (sym (∣orbit∣≡indexʳ x)))

  -- ... and |xG| divides |G|.
  ∣orbit∣∣∣G∣ : (x : Carrier) → ∣ orbit x ∣ ∣ order
  ∣orbit∣∣∣G∣ x =
    subst (_∣ order) (sym (orbit-stabilizer x)) (index∣∣G∣ (stabilizer x))
```

#### The orbit equation

The orbits partition `X`, so `|X|` is the sum of the sizes of the orbits
(`Partition`'s `size≡∑∣class∣`), for any finite structure `C` on the orbits, and
so the sum of `|G : G_x|` over the orbits' representatives, the elements of `X`
that `C` enumerates.  With `C` the first members, `orbits`, these are the least
positions of the orbits.  A later module splits the sum by `Groups.Finite.Sum`'s
`sumOn`, whose sums are agda-stdlib's `sum` of a function on `Fin (size C)`,
which `∑[ c < size C ]` is.

```agda
  module _ (C : FiniteSetoid orbitSetoid) where

    -- |X| is the sum of the sizes of the orbits ...
    size≡∑∣orbit∣ : size F ≡ ∑[ c < size C ] ∣ orbit (enum C c) ∣
    size≡∑∣orbit∣ = O.size≡∑∣class∣ C

    -- ... that is, the sum of the indices of the stabilizers of their
    -- representatives: the orbit equation.
    orbit-equation : size F ≡ ∑[ c < size C ] index (stabilizer (enum C c))
    orbit-equation =
      trans size≡∑∣orbit∣ (sum-cong-≗ (orbit-stabilizer ∘ enum C))
```

The fixed points are the orbits of size 1 (Aschbacher, proof of (5.14)).  The
orbit of a fixed point `x` holds only `x`, and holds `x`, so it has one element;
and if the orbit of `x` has one element, then `G_x` has index 1, so it is `G`,
by `Groups.Subgroups.Cosets`' `index≡1⇒∈H`.

```agda
  -- x is a fixed point exactly when its orbit has one element.
  fixed⇔∣orbit∣≡1 : (x : Carrier)
    → x ∈ DecSubset.set fixedPoints ⇔ ∣ orbit x ∣ ≡ 1
  fixed⇔∣orbit∣≡1 x = mk⇔ to from
    where
    to : (∀ g → x · g ≈ x) → ∣ orbit x ∣ ≡ 1
    to fix = ≤-antisym
      (injective⇒≤ (finiteˢ (orbit x)) (Finᶠ 1) (λ _ → zero)
                   (λ {u} {v} _ → ≈trans  (only u) (≈sym (only v))))
      (∈⇒0<∣P∣ (orbit x) {x} (ε , ·-ε x))
      where
      only : (u : _) → proj₁ u ≈ x
      only (y , g , p) = ≈trans (≈sym p) (fix g)

    from : ∣ orbit x ∣ ≡ 1 → ∀ g → x · g ≈ x
    from e = index≡1⇒∈H (stabilizer x) (trans (sym (orbit-stabilizer x)) e)
```

So the orbits of one point number `|Fix(G)|`.  With the orbits counted by their
first members, the c-th orbit is a fixed point when its first member is one,
decided by the fixed points' decider.  The first member of the orbit of a fixed
point `x` is `x` itself, since that orbit holds only `x`; so `c ↦` the c-th
first member is a bijection of the orbits whose first member is fixed with the
fixed points, whose inverse sends `x` to the position of its orbit.  Counted by
`Groups.Finite.Sum`'s `sumOn`, the orbits of one point number `|Fix(G)|`: in a
sum over the orbits, the terms of the fixed points are split off by
`sumOn fixedOrbit?`.

```agda
  -- The c-th orbit is a fixed point: its first member is fixed.
  FixedOrbit : Fin (size orbits) → Type (α ⊔ ℓ)
  FixedOrbit c = enum orbits c ∈ DecSubset.set fixedPoints

  -- It is decided by the fixed points' decider.
  fixedOrbit? : U.Decidable FixedOrbit
  fixedOrbit? c = DecSubset.decide fixedPoints (enum orbits c)

  private
    -- The fixed orbits, a decidable subset of the positions of the orbits.
    fixedOrbits : DecSubset (≡.setoid (Fin (size orbits))) (α ⊔ ℓ)
    fixedOrbits = record  { set       = FixedOrbit
                          ; respects  = λ { refl f → f }
                          ; decide    = fixedOrbit? }

    -- The first member of the orbit of a fixed point x is x.
    first≈ : ∀ {x} → x ∈ DecSubset.set fixedPoints
      → enum orbits (idx orbits x) ≈ x
    first≈ {x} f = ≈trans (≈sym (s .proj₂)) (f (s .proj₁))
      where
      s : SameOrbit x (enum orbits (idx orbits x))
      s = Setoid.sym orbitSetoid (enum-idx orbits x)

    -- The fixed orbits, as the carrier of their subsetoid.
    Orbitᶠ : Type (α ⊔ ℓ)
    Orbitᶠ = Σ (Fin (size orbits)) FixedOrbit

    -- The fixed points, as the carrier of their subsetoid.
    Pointᶠ : Type (α ⊔ ξ ⊔ ℓ)
    Pointᶠ = Σ Carrier (DecSubset.set fixedPoints)

    -- A fixed orbit to its first member ...
    toᶠ : Orbitᶠ → Pointᶠ
    toᶠ (c , f) = enum orbits c , f

    -- ... and a fixed point to its orbit.
    fromᶠ : Pointᶠ → Orbitᶠ
    fromᶠ (x , f) =
      idx orbits x , DecSubset.respects fixedPoints (≈sym (first≈ {x} f)) f

    -- The first member respects the orbits' equality ...
    to-congᶠ : {u v : Orbitᶠ} → proj₁ u ≡ proj₁ v
      → enum orbits (proj₁ u) ≈ enum orbits (proj₁ v)
    to-congᶠ e = ≈reflexive (cong (enum orbits) e)

    -- ... the orbit respects the points' equality ...
    from-congᶠ : {u v : Pointᶠ} → proj₁ u ≈ proj₁ v
      → idx orbits (proj₁ u) ≡ idx orbits (proj₁ v)
    from-congᶠ e = idx-cong orbits (≈⇒sameOrbit e)

    -- ... the first member of the orbit of a fixed point x is x ...
    inverseˡᶠ : {u : Pointᶠ} {v : Orbitᶠ} → proj₁ v ≡ idx orbits (proj₁ u)
      → enum orbits (proj₁ v) ≈ proj₁ u
    inverseˡᶠ {u} e = ≈trans  (≈reflexive (cong (enum orbits) e))
                              (first≈ {proj₁ u} (proj₂ u))

    -- ... and the orbit of the first member of an orbit is that orbit.
    inverseʳᶠ : {v : Orbitᶠ} {u : Pointᶠ} → proj₁ u ≈ enum orbits (proj₁ v)
      → idx orbits (proj₁ u) ≡ proj₁ v
    inverseʳᶠ {v} e = trans  (idx-cong orbits (≈⇒sameOrbit e))
                             (idx-enum orbits (proj₁ v))

    -- c ↦ its first member, a bijection of the fixed orbits with Fix(G).
    fixed↔Fix : Inverse (subsetoid fixedOrbits) (subsetoid fixedPoints)
    fixed↔Fix = record
      { to         = toᶠ
      ; from       = fromᶠ
      ; to-cong    = λ {u} {v} → to-congᶠ {u} {v}
      ; from-cong  = λ {u} {v} → from-congᶠ {u} {v}
      ; inverse    =  (λ {u} {v} → inverseˡᶠ {u} {v}) ,
                      (λ {v} {u} → inverseʳᶠ {v} {u})
      }

  -- The orbits of one point number |Fix(G)|.
  #fixedOrbits≡∣Fix∣ : sumOn fixedOrbit? (λ _ → 1) ≡ ∣ fixedPoints ∣
  #fixedOrbits≡∣Fix∣ =
    trans  (sumOn-1 fixedOrbit?)
           (inverse⇒≡  (Counting.finite (Finᶠ (size orbits)) fixedOrbits)
                       (finiteˢ fixedPoints) fixed↔Fix)
```

#### Transitive actions are coset actions

When `G` is transitive on `X`, the orbit of any point `x` is `X`, and the
bijection of the orbit-stabilizer theorem is an equivalence of `G`'s action on
the right cosets of `G_x` (Aschbacher (5.4)) with the given one: `G_x g ↦ x · g`
commutes with the actions, since `x · (g k) ≈ (x · g) · k` (Aschbacher (5.8); so
every transitive action is equivalent to a coset action, (5.9)(1); Gorenstein
2.7.1).  Its inverse sends `y` to the `g` that transitivity gives for `x` and
`y`.  So `|X| = |G : G_x|` (Aschbacher (5.11)).

```agda
  module _ (tr : Transitive) (x : Carrier) where

    -- A transitive action is equivalent to the action on the cosets of G_x.
    transitive⇒≃coset : Equivalent (cosetAction (stabilizer x)) A
    transitive⇒≃coset = record
      { bijection    = record
        { to         = x ·_
        ; from       = λ y → proj₁ (tr x y)
        ; to-cong    = ∼ʳ⇒· x
        ; from-cong  = λ {y} {y′} e
                       → ·⇒∼ʳ x (≈trans  (proj₂ (tr x y))
                                         (≈trans e (≈sym (proj₂ (tr x y′)))))
        ; inverse    =  (λ {y} {g} g∼ → ≈trans (∼ʳ⇒· x g∼) (proj₂ (tr x y))) ,
                        (λ {g} {y} e → ·⇒∼ʳ x (≈trans (proj₂ (tr x y)) e))
        }
      ; equivariant  = ·-∙ x
      }

    -- So |X| = |G : G_x| (Aschbacher (5.11)).
    transitive⇒size≡index : size F ≡ index (stabilizer x)
    transitive⇒size≡index =
      trans  (sym (inverse⇒≡  (rightCosets (stabilizer x)) F
                              (Equivalent.bijection transitive⇒≃coset)))
             (sym (index≡indexʳ (stabilizer x)))
```

The Agda Universal Algebra Library states a coset action as `IsCosetAction`, for
a right action on a bare type: a basepoint whose stabilizer is `H`, from which
every point is reached.  A transitive action on `X`, read on the positions of
`X`'s enumeration (`Groups.Permutations.Actions`' `toRightAction`), is one, with
the position of `x` as the basepoint and `H = G_x`.

```agda
    -- On the positions of X, it is agda-algebras' coset action of G_x.
    isCosetAction : IsCosetAction (toRightAction A F) (set (stabilizer x))
    isCosetAction = record
      { basepoint  = idx F x
      ; stab-in    = λ {g} m
                     → idx-cong F (≈trans (·-cong (enum-idx F x) ≈ᴳrefl) m)
      ; stab-out   = λ {g} e
                     → ≈trans  (·-cong (≈sym (enum-idx F x)) ≈ᴳrefl)
                               (idx-inj F e)
      ; reach      = λ i
                     → proj₁ (tr x (enum F i)) ,
                       trans  (idx-cong F
                                (≈trans  (·-cong (enum-idx F x) ≈ᴳrefl)
                                         (proj₂ (tr x (enum F i)))))
                              (idx-enum F i)
      }
```

The orbits of `A` on the finite setoid `X`, decided by the equality that `X`'s
enumeration decides.

```agda
-- The orbits, with X's equality decided by its enumeration.
module Orbits
  {α ρ ξ ℓ : Level}
  {𝔾  : FiniteGroup α ρ}
  {X  : Setoid ξ ℓ}
  (A  : Action 𝔾 X)
  (F  : FiniteSetoid X)
  = OrbitsBy A F (FiniteSetoid._≟_ F)
```

#### The coset action and the conjugates

Everything in this part and the next is about one finite group `𝔾`, the
parameter of the modules `OnCosets` and `SetStabilizers`, and here one decidable
subgroup `H` of it.

<!--
```agda
module OnCosets (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using ( Carrier ; setoid )
  open Setoid setoid  using ( _≈_ ) renaming ( refl to ≈refl ; sym to ≈sym )
  open Group-Op 𝒢     using ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; idˡ-law ; idʳ-law )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using ( ε⁻¹≈ε ; \\-leftDividesˡ )
  open Subgroups 𝔾    using ( set ; isSubgroup ; normalizer )
  open Cosets 𝔾       using ( rightCosets )
  open Actions 𝔾      using  ( cosetAction ; conjugateAction ; conjugates
                             ; ≈⇒sameConjugate ; sameConjugate⇒normalizes
                             ; normalizes⇒sameConjugate )
  open GroupCongruences 𝒢  using ( module SubgroupRel )

  private variable ℓ₀ : Level

  private
    -- (ε g) ε⁻¹ ≈ g.
    ε-sandwich : ∀ g → (ε ∙ g) ∙ ε ⁻¹ ≈ g
    ε-sandwich g =
      Setoid.trans setoid (∙-cong (idˡ-law g) ε⁻¹≈ε) (idʳ-law g)
```
-->

`G` is transitive on the right cosets of `H`, since `H x · x⁻¹ y = H y`, and the
stabilizer of the coset `H` itself, the coset of 1, is `H` (Aschbacher (5.4)).
`G` is transitive on the conjugates of `H` the same way, and the stabilizer of
`H`, the conjugate by 1, is the set of the `g` with `H^g ≐ H`, which is
`N_G(H)`, by `sameConjugate⇔` (Aschbacher (5.5): the global stabilizer of a
subset under conjugation is its normalizer).

```agda
  module _ (H : DecSubgroup 𝒢 ℓ₀) where
    open IsSubgroup (isSubgroup H)  using ( respects )
    open SubgroupRel (set H) (isSubgroup H)
                                    using () renaming ( ≈⇒∼ to ≈⇒∼ʳ )
    open Orbits (cosetAction H) (rightCosets H)
                                    using ( Transitive ; stabilizer )

    -- G is transitive on the right cosets of H ...
    cosetAction-transitive : Transitive
    cosetAction-transitive x y = x ⁻¹ ∙ y , ≈⇒∼ʳ (\\-leftDividesˡ x y)

    -- ... and H is the stabilizer of the coset H (Aschbacher (5.4)).
    stabilizer-coset : set (stabilizer ε) ≐ set H
    stabilizer-coset =  (λ {g} m → respects (ε-sandwich g) m)
                     ,  (λ {g} m → respects (≈sym (ε-sandwich g)) m)

  module _ (H : DecSubgroup 𝒢 ℓ₀) where
    open IsSubgroup (isSubgroup (normalizer H))  using ( respects )
    open Orbits (conjugateAction H) (conjugates H)
      using ( Transitive ; stabilizer )

    -- G is transitive on the conjugates of H ...
    conjugateAction-transitive : Transitive
    conjugateAction-transitive x y =
      x ⁻¹ ∙ y , ≈⇒sameConjugate H (\\-leftDividesˡ x y)

    -- ... and N_G(H) is the stabilizer of H (Aschbacher (5.5)).
    stabilizer-conjugate : set (stabilizer ε) ≐ set (normalizer H)
    stabilizer-conjugate =
      (λ {g} m → respects  (ε-sandwich g)
                           (sameConjugate⇒normalizes H (ε ∙ g) ε m)) ,
      (λ {g} m → normalizes⇒sameConjugate H (ε ∙ g) ε
                   (respects (≈sym (ε-sandwich g)) m))
```

#### A transitive action counts the group

For a transitive action, `|X| = |G : G_x|` above and Lagrange's theorem give
`|G| = |X| |G_x|`.  The lemma is stated outside `OrbitsBy`, at the top level, so
that its type names `OrbitsBy`'s definitions in full, as a statement of it at a
concrete group can write them (ADR 0003, § 6).

```agda
-- For a transitive action, |G| = |X| |G_x| (the orbit-stabilizer theorem
-- and Lagrange's theorem).
transitive⇒order : {𝔾 : FiniteGroup α ρ} {X : Setoid ξ ℓ}
  (A : Action 𝔾 X) (F : FiniteSetoid X) (_≟_ : Decidable (Setoid._≈_ X))
  → OrbitsBy.Transitive A F _≟_ → ∀ x
  → FiniteGroup.order 𝔾
    ≡ size F * Subgroups.∣_∣ 𝔾 (OrbitsBy.stabilizer A F _≟_ x)
transitive⇒order {𝔾 = 𝔾} A F _≟_ tr x =
  trans  (Cosets.lagrange 𝔾 (OrbitsBy.stabilizer A F _≟_ x))
         (cong (_* Subgroups.∣_∣ 𝔾 (OrbitsBy.stabilizer A F _≟_ x))
               (sym (OrbitsBy.transitive⇒size≡index A F _≟_ tr x)))
```

#### The stabilizer of a subset

`G` acts on its decidable subsets by right multiplication: the action that its
right regular action induces (`Groups.Permutations.Actions`' `onSubsets`,
Aschbacher (5.3)), `S · g = S g`, the set of the `s g` for `s` in `S`.  The
textbook's stabilizer of `S` is the set of the `g` with `S g ≐ S`, its
stabilizer in that action, decided by the equality of decidable subsets of a
finite setoid (`Groups.Finite.Subset`'s `_≐?_`).  The decided form is the set of
the `g` with `s g ∈ S` and `s g⁻¹ ∈ S` for every `s` in `S`, by a search of
`G`'s enumeration; the theorems `Stabilizes⇔` and `setStabilizerᵈ-≐` say that it
agrees with the textbook's, and so it is a decidable subgroup for every finite
group.

<!--
```agda
module SetStabilizers (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using ( Carrier ; setoid ; finite ; all? )
  open Setoid setoid  using ( _≈_ )
                      renaming ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans )
  open Group-Op 𝒢     using ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; ⁻¹-cong ; idʳ-law )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using  ( \\-leftDividesˡ ; \\-leftDividesʳ
                                       ; //-rightDividesˡ ; //-rightDividesʳ )
  open Subgroups 𝔾    using ( set ; subset ; ≐-isSubgroup ; ∣_∣ )
  open Actions 𝔾      using ( rightRegular )
  open Counting finite  using ( _≐?_ ; ∈⇒0<∣P∣ )
                        renaming ( ∣_∣ to ∣_∣ˢ ; finite to finiteˢ )
  open DecSubset      using () renaming  ( set to setˢ ; respects to respectsˢ
                                         ; decide to decideˢ )

  private variable p : Level
```
-->

```agda
  -- The textbook's stabilizer of S: the g with S g ≐ S.
  setStabilizer : DecSubset setoid p → DecSubgroup 𝒢 (α ⊔ p)
  setStabilizer {p = p} =
    Stabilizers.stabilizer (onSubsets rightRegular {p = p}) (λ S T → S ≐? T)

  -- The decided form: s g and s g⁻¹ lie in S for every s in S.
  Stabilizes : DecSubset setoid p → Pred Carrier (α ⊔ p)
  Stabilizes S g = ∀ {s} → s ∈ setˢ S → (s ∙ g ∈ setˢ S) × (s ∙ g ⁻¹ ∈ setˢ S)
```

The decided form agrees with the textbook's `S g ≐ S`: if `s g` and `s g⁻¹` lie
in `S` for every `s` in `S`, then `S g ⊆ S`, and `s = (s g⁻¹) g` gives
`S ⊆ S g`; conversely `S g ⊆ S` puts `s g` in `S`, and `S ⊆ S g` writes `s` as
`t g` with `t` in `S`, so that `s g⁻¹ ≈ t`.  It agrees with the stabilizer in
the action as well, whose `S · g` is decided as the set of the `z` with `z g⁻¹`
in `S`.

```agda
  -- g stabilizes S exactly when S g ≐ S, the textbook's condition.
  Stabilizes⇔ : (S : DecSubset setoid p) (g : Carrier)
    → Stabilizes S g ⇔ (λ z → ∃[ s ] (s ∈ setˢ S × z ≈ s ∙ g)) ≐ setˢ S
  Stabilizes⇔ S g = mk⇔ to from
    where
    to : Stabilizes S g → (λ z → ∃[ s ] (s ∈ setˢ S × z ≈ s ∙ g)) ≐ setˢ S
    to st =  (λ (s , s∈S , z≈sg) → respectsˢ S (≈sym z≈sg) (st s∈S .proj₁))
          ,  (λ {z} z∈S
                → z ∙ g ⁻¹ , st z∈S .proj₂ , ≈sym (//-rightDividesˡ g z))

    from : (λ z → ∃[ s ] (s ∈ setˢ S × z ≈ s ∙ g)) ≐ setˢ S → Stabilizes S g
    from (Sg⊆S , S⊆Sg) {s} s∈S with S⊆Sg s∈S
    ... | t , t∈S , s≈tg =
      Sg⊆S (s , s∈S , ≈refl) ,
      respectsˢ S (≈sym (≈trans (∙-cong s≈tg ≈refl) (//-rightDividesʳ g t))) t∈S

  -- The decided form has the elements of the textbook's stabilizer.
  setStabilizerᵈ-≐ : (S : DecSubset setoid p)
    → Stabilizes S ≐ set (setStabilizer S)
  setStabilizerᵈ-≐ S =
    (λ {g} st →  (λ {z} m → respectsˢ S (//-rightDividesˡ g z) (st m .proj₁))
              ,  (λ {z} m → st m .proj₂)) ,
    (λ {g} (S·g⊆S , S⊆S·g) {s} s∈S →
       S·g⊆S {s ∙ g} (respectsˢ S (≈sym (//-rightDividesʳ g s)) s∈S) ,
       S⊆S·g s∈S)
```

So the decided form is a subgroup, by `≐-isSubgroup`, and decided by a search of
`G`'s enumeration, as the normalizer's textbook decider is.

```agda
  -- The elements that stabilize S form a subgroup.
  stabilizes-isSubgroup : (S : DecSubset setoid p) → IsSubgroup 𝒢 (Stabilizes S)
  stabilizes-isSubgroup S = ≐-isSubgroup (setStabilizer S) (setStabilizerᵈ-≐ S)

  -- The decider: test every enumerated element of S.
  stabilizes? : (S : DecSubset setoid p) (g : Carrier) → Dec (Stabilizes S g)
  stabilizes? S g =
    map′  (λ t {s} → t s)
          (λ st s → st {s})
          (all? resp λ s
             → decideˢ S s →? (decideˢ S (s ∙ g) ×? decideˢ S (s ∙ g ⁻¹)))
    where
    resp : (λ s → s ∈ setˢ S → (s ∙ g ∈ setˢ S) × (s ∙ g ⁻¹ ∈ setˢ S))
           Respects _≈_
    resp s≈t f t∈S with f (respectsˢ S (≈sym s≈t) t∈S)
    ... | a , b =  respectsˢ S (∙-cong s≈t ≈refl) a
                ,  respectsˢ S (∙-cong s≈t ≈refl) b

  -- The stabilizer of S, with the decided form and its decider.
  setStabilizerᵈ : DecSubset setoid p → DecSubgroup 𝒢 (α ⊔ p)
  setStabilizerᵈ S = (Stabilizes S , stabilizes-isSubgroup S) , stabilizes? S
```

`S` is the union of the cosets `s D` of its stabilizer `D`, for `s` in `S`: each
`s d` lies in `S`, and each `s` in `S` is `s 1`.  Two members `s` and `t` of `S`
lie in one coset of `D` when `s⁻¹ t ∈ D`, agda-algebras' coset relation, an
equivalence on `S`'s members decided by `D`'s decider; so they are partitioned
by it (`Partition`), and the class of `s` is `s D`, which `h ↦ s⁻¹ h` maps one
to one onto `D`.  So `|S|` is `|D|` times the number of cosets, and `|D|`
divides `|S|`; when `S` is not empty, `|D| ≤ |S|`.

```agda
  module _ (S : DecSubset setoid p) where
    private
      -- The stabilizer D of S, in the decided form.
      D : DecSubgroup 𝒢 (α ⊔ p)
      D = setStabilizerᵈ S

    open IsSubgroup (stabilizes-isSubgroup S)  using ( respects ; ε-closed )
    open Coset 𝒢 (Stabilizes S) (stabilizes-isSubgroup S)
                                               using ( ∼-equivalence ; ≈⇒∼ )

    -- S is the union of the cosets s D, s in S.
    S≐⋃sD : setˢ S
      ≐ (λ x → ∃[ s ] (s ∈ setˢ S × ∃[ d ] (Stabilizes S d × x ≈ s ∙ d)))
    S≐⋃sD =
      (λ {x} x∈S → x , x∈S , ε , (λ {s} → ε-closed {s}) , ≈sym (idʳ-law x)) ,
      (λ (s , s∈S , d , d∈D , x≈sd)
         → respectsˢ S (≈sym x≈sd) (d∈D s∈S .proj₁))

    private
      -- The members of S.
      Mem : Type (α ⊔ p)
      Mem = Σ Carrier (setˢ S)

      -- Two members s and t of S in one coset of D: s⁻¹ t ∈ D.
      sameCoset : Equivalence Mem {α ⊔ p}
      sameCoset =  (λ u v → proj₁ u ⁻¹ ∙ proj₁ v ∈ Stabilizes S)
                ,  On.isEquivalence proj₁ (proj₂ ∼-equivalence)

      -- It is decided by D's decider.
      sameCoset? : Decidable (proj₁ sameCoset)
      sameCoset? u v = stabilizes? S (proj₁ u ⁻¹ ∙ proj₁ v)

      module P = Partition  (finiteˢ S) sameCoset sameCoset?
                            (λ {u} {v} → ≈⇒∼ {proj₁ u} {proj₁ v})

      -- h ↦ s⁻¹ h, a bijection of the coset s D with D.
      sD↔D : (u : Mem) → Inverse (subsetoid (P.class u)) (subsetoid (subset D))
      sD↔D (s , s∈S) = record
        { to         = λ ((t , _) , r) → s ⁻¹ ∙ t , (λ {z} → r {z})
        ; from       = λ (d , d∈D)
                       → (s ∙ d , d∈D s∈S .proj₁) ,
                         (λ {z} → respects (≈sym (\\-leftDividesʳ s d)) d∈D {z})
        ; to-cong    = ∙-cong ≈refl
        ; from-cong  = ∙-cong ≈refl
        ; inverse    =  (λ {d} {v} e
                         → ≈trans  (∙-cong ≈refl e)
                                   (\\-leftDividesʳ s (proj₁ d))) ,
                        (λ {v} {d} e
                         → ≈trans  (∙-cong ≈refl e)
                                   (\\-leftDividesˡ s (proj₁ (proj₁ v))))
        }

      -- Each coset of D in S has |D| elements.
      ∣sD∣≡∣D∣ : (u : Mem) → Counting.∣_∣ (finiteˢ S) (P.class u) ≡ ∣ D ∣
      ∣sD∣≡∣D∣ u = inverse⇒≡  (Counting.finite (finiteˢ S) (P.class u))
                              (finiteˢ (subset D))
                              (sD↔D u)

    -- So |S| is |D| times the number of cosets, and |D| divides |S| ...
    ∣D∣∣∣S∣ : ∣ setStabilizerᵈ S ∣ ∣ ∣ S ∣ˢ
    ∣D∣∣∣S∣ = divides (size P.classes) (P.size≡#classes*k P.classes ∣sD∣≡∣D∣)

    -- ... and |D| ≤ |S| when S is not empty.
    ∣D∣≤∣S∣ : ∀ {s} → s ∈ setˢ S → ∣ setStabilizerᵈ S ∣ ≤ ∣ S ∣ˢ
    ∣D∣≤∣S∣ s∈S = ∣⇒≤ ⦃ >-nonZero (∈⇒0<∣P∣ S s∈S) ⦄ ∣D∣∣∣S∣
```
