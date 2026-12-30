---
layout: default
file: "src/Groups/Permutations/CosetRepresentations.lagda.md"
title: "Groups.Permutations.CosetRepresentations module"
date: "2026-12-22"
author: "the agda-groups development team"
---

### The representation on the cosets of a subgroup

This is the `Groups.Permutations.CosetRepresentations` module of the
agda-groups library.

A finite group `G` acts on the right cosets of a subgroup `H` by right
multiplication, `H x · g = H x g` (`Groups.Permutations.Actions`'
`cosetAction`), and most transitive groups of permutations are given so: as `G`
on the cosets of a subgroup.  This module applies
`Groups.Permutations.Representations` and `Groups.Permutations.Induced` to that
action, and gives the following:

+  **the kernel is the core** (Dixon and Mortimer, *Permutation Groups*, Example
   1.3.4 and Exercise 1.3.3; Aschbacher (5.7); Cameron, *Permutation Groups*,
   § 1.4; Isaacs, p. 3; Rose, *A Course on Group Theory*, 4.13; Kurzweil and
   Stellmacher 3.1.2; Rotman, Exercise 3.26, for left cosets).  `g` fixes the
   coset `H x` exactly when `x g x⁻¹` lies in `H`, so `g` fixes every coset
   exactly when every conjugate of `g` lies in `H`, which is membership in the
   *core* of `H`, the intersection of the conjugates of `H` and the largest
   normal subgroup of `G` that lies in `H` (the Agda Universal Algebra Library's
   `Core`).  That library's core is a predicate; the kernel is a decidable
   subgroup, the *decided core* `coreᵈ H`, whose decider tests one member of
   each coset, `|G : H|` elements where a search of the conjugates would test
   `|G|`.  The textbook's form is the library's, and `coreᵈ-≐` says that the two
   have the same elements (ADR 0001, § 5);
+  **faithful exactly when core-free**: the action on the cosets of `H` is
   faithful exactly when the core of `H` is trivial (Cameron, § 1.4);
+  **the group of permutations of the cosets**: the image is a decidable
   subgroup of `Sym(n)`, `n` the number of right cosets, which is `|G : H|`;
   `|G| = |image| |core|`, and `G` modulo the core is isomorphic to the image
   (Isaacs 1.1; Rose 4.14; Kurzweil and Stellmacher 3.1.2: "`G/U_G` is
   isomorphic to a subgroup of `S_n`").  The image is transitive on the
   positions of the cosets, and the stabilizer of the position of the coset `H`
   is the image of `H` (Aschbacher (5.4): "`H` is the stabilizer of the coset
   `H`"); for a core-free `H`, `G` is isomorphic to the image.  So a core-free
   subgroup `H` gives a transitive group of permutations of the `n` positions,
   isomorphic to `G`, whose point stabilizer is the image of `H`.  That is one
   direction of a classification that Cameron states (§ 1.4): "the transitive
   permutation groups isomorphic to `G` (that is, the faithful transitive
   actions) are classified by the conjugacy classes of core free subgroups
   (those whose core is the identity)".  The other direction, that two such
   actions are isomorphic exactly when the subgroups are conjugate, is not
   proved here;
+  **Cayley's theorem again**: the case `H = 1`, on `G`'s own setoid with `G`'s
   enumeration, where the degree is `|G|` by definition.  `G` acts on itself by
   right multiplication, `x · k = x k`, and by `x · k = k⁻¹ x` (Dixon and
   Mortimer, Example 1.3.3 and Exercise 1.3.2: the right and the left regular
   representation), both faithfully.  Under the first, `φ(k)` is the right
   translation `x ↦ x k⁻¹` (Rotman, Exercise 3.27), and `G` is isomorphic to the
   group of the right translations: Cayley's theorem as Dixon and Mortimer,
   Isaacs (p. 2) and Rose (4.23, 4.24) prove it.  Under the second, `φ(k)` is
   the left translation `λ(k)` of `Groups.Permutations.Cayley`, and the image is
   the image there.  The two images are conjugate in `Sym(|G|)` by the inversion
   `x ↦ x⁻¹` of the points (Cameron, § 1.6: "the map `x ↦ x⁻¹` is an
   isomorphism" of the two regular actions; that the images are conjugate, with
   no element named, is Dixon and Mortimer's Exercise 4.2.2 and, for `S₃`,
   Rotman's Exercise 3.27 (ii)), and they are equal exactly when `G` is abelian.
   The regular actions are the coset actions of the trivial subgroup, up to
   equivalence.

**How the statements are spelled**.  A coset space is a concrete finite
setoid, enumerated by first members, and Agda compares a statement about
it with the lemma it instantiates as the two are written: where they
differ as written, it evaluates both, through the enumeration (ADR 0001,
§ 10; ADR 0003, § 6).  Three things made them differ, measured on
2026-12-23 under a 3 GB heap, as follows:

+  **In this module's own proofs, modules opened at the coset action**.  A name
   opened from a module applied to arguments is a copy, which Agda keeps in a
   type and replaces by the original in a proof.  The first version of this
   module opened `RepresentationBy`, `InducedBy` and the induced action's
   `OrbitsBy` at the coset action, itself named through `Actions 𝔾`, and stated
   each result through the names so opened: the isomorphism of `G` modulo the
   core with the image then took 11 s, and the module exhausted the heap after
   30 s.  So the types below name each action, its finite structure and its
   decider by the library's own names (`cosetAction 𝔾 H`, `rightCosets 𝔾 H` and
   `sameRightCoset? 𝔾 H`, from modules opened without their parameters),
   abbreviated by a `let`, which Agda expands in place; the slowest statement
   then takes a third of a second.
+  **In a restatement, the quotient by the core**.  With the group still a
   variable, five theorems were restated through names opened at `𝔾`: the
   quotient, the transitivity of the image, the isomorphism for a core-free
   subgroup, the order, and faithful exactly when core-free.  Each takes 20 ms
   or less, but for the quotient: a statement whose quotient is by `coreᵈ` and
   `coreᵈ-normal` from `open CosetRepresentations 𝔾` takes 12 to 18 s, and one
   that writes `CosetRepresentations.coreᵈ 𝔾 H` in full under 20 ms, whether it
   applies `quotient≅cosetImage` or `Groups.Permutations.Representations`'
   general form, `≐kernel⇒quotient≅image`.
+  **At a concrete group, the level of the core**.  The level of `coreᵈ H` is
   `α ⊔ ℓ₀`, from the levels of `G` and of `H`, and it is the level that
   `Quotients.quotientAlgebra` takes as an implicit argument.  At a group over
   the levels `0ℓ`, as a group of permutations is, `quotient≅cosetImage` took a
   written type only when the type gave that argument, spelled as the group's
   own type spells its levels (`Quotients.quotientAlgebra {ℓ = 0ℓ} …`): 16 ms at
   the dihedral group of order 8 on the cosets of a point stabilizer.  Left for
   Agda to solve, the level is not the one of the theorem's instance as far as
   the comparison goes, and Agda compares the two quotients by evaluating them:
   12 to 13 s for an arbitrary group over such levels, and a heap exhausted in 4
   to 5 s at that group.  What the two types print does not tell: with
   `--show-implicit` they show `0ℓ` against `Level.zero` at a group over `0ℓ`,
   and the same level at a group over `Level.zero`, where the cost is the same.
   The level in the other spelling does not do (13 s), and where the level of
   `H` is a variable no spelling that was tried did.  The general form takes the
   subgroup that the statement writes, with its level: 30 to 40 ms at the same
   written type, in every case tried.  The same difference of levels is cheap
   outside a quotient: `∣G∣≡∣image∣*∣core∣` takes a written type at that group
   in 30 ms.

So a statement of these results at a concrete group writes the library's own
names, in full; and for `G` modulo the core it applies `≐kernel⇒quotient≅image`
at `coreᵈ H`, or gives the level of the quotient, or gives `quotient≅cosetImage`
the type `_` (`Groups.Permutations.Examples.CosetRepresentations` does all
three).  The image as a group is written
`FiniteGroup.algebra (inducedGroup A F d)` in every type below: with
`Groups.Subgroups.Group`'s `asGroup` of the image written in its place, each of
two statements at `Sym(3)` exhausted the heap in 6 s
(`Groups.Permutations.Examples.Representations`).

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.CosetRepresentations where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base                using  ( Fin )
open import Data.Fin.Permutation         using  ()
                                         renaming ( permutation to mkPerm )
open import Data.Fin.Properties          using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.Nat.Base                using  ( _*_ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ ; _×_
                                                ; ∃-syntax )
open import Data.Vec.Base                using  ( lookup ; tabulate )
open import Data.Vec.Properties          using  ( lookup∘tabulate
                                                ; tabulate-cong )
open import Function.Base                using  ( id )
open import Function.Bundles             using  ( Func ; _⇔_ ; mk⇔
                                                ; Equivalence )
open import Level                        using  ( Level ; _⊔_ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl ; sym ; trans
                                                ; cong ; module ≡-Reasoning )
open import Relation.Unary               using  ( Pred ; _∈_ ; _⊆_ ; _≐_ )

import Algebra.Properties.Group as GroupProperties

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group  using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )
open import Classical.Structures.Group.NormalCore
                                     using  ( module Core )
open import Classical.Structures.Group.Subgroups
                                     using  ( DecSubgroup )
open import Classical.Structures.Group.TableGroup
                                     using  ( _⨁_ )
open import Setoid.Homomorphisms.Isomorphisms
                                     using  ( _≅_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Finite.Setoid           using  ( FiniteSetoid ; Finᶠ )
open import Groups.Homomorphisms.Quotients
                                           using  ( module Quotients )
open import Groups.Permutations.Actions    using  ( Action ; Equivalent
                                                  ; module Actions )
open import Groups.Permutations.Cayley     using  ( module Cayley )
open import Groups.Permutations.Induced    using  ( module InducedBy )
open import Groups.Permutations.Orbits     using  ( module OrbitsBy
                                                  ; module OnCosets )
open import Groups.Permutations.Representations
                                           using  ( module RepresentationBy )
open import Groups.Permutations.Symmetric  using  ( Perm ; _∘ₚ_ ; symGroup
                                                  ; Sym ; _⟨$⟩_ ; _∙ₛ_
                                                  ; tabulateₚ )
                                           renaming ( _≈_ to _≈ₚ_ )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Cosets        using  ( module Cosets )
open import Groups.Subgroups.Notions       using  ( module Notions )

private variable α ρ : Level

open FiniteSetoid using ( size ; idx )
open Func using () renaming ( to to _⟨$⟩ᶠ_ )
open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; _∎ )

-- The names below are opened without their modules' parameters, so that
-- each is the library's own name, and takes the group, or the action, its
-- finite structure and its decider, as arguments.
open Actions           using  ( cosetAction ; sameRightCoset? ; rightRegular
                              ; leftCosetAction )
open Cosets            using  ( rightCosets )
open Cayley            using  ( leftRegular ) renaming ( image to cayleyImage )
open RepresentationBy  using  ( represent ; represent-⟨$⟩ ; image ; kernel
                              ; kernel-normal ; Faithful ; toImage
                              ; ∣G∣≡∣image∣*∣kernel∣ ; ≐kernel⇒quotient≅image
                              ; faithful⇒≅ )
open InducedBy         using  ( inducedGroup ; inducedAction
                              ; induced-transitive⇔ ; induced-stabilizer )
```
-->

Everything below is about one finite group `𝔾`, the parameter of the module
`CosetRepresentations`, and, in the first two parts, one decidable subgroup `H`
of it.

<!--
```agda
module CosetRepresentations (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using  ( Carrier ; setoid ; order ; enum ; enum-idx
                             ; idx-cong ; idx-enum ; idx-inj )
                      renaming ( idx to idxᴳ )
  open Setoid setoid  using  ( _≈_ )
                      renaming ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans )
  open Group-Op 𝒢     using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; ⁻¹-cong ; assoc-law
                             ; idˡ-law ; idʳ-law ; invˡ-law )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ
                      using  ( ε⁻¹≈ε ; ⁻¹-involutive ; ⁻¹-anti-homo-∙
                             ; x∙y⁻¹≈ε⇒x≈y ; x≈y⇒x∙y⁻¹≈ε ; inverseʳ-unique )
  open Conjugate 𝒢    using ( IsNormal )
  open Subgroups 𝔾    using ( set ; isSubgroup ; trivial ; ∣_∣ )
  open Cosets 𝔾       using ( index ; index≡indexʳ )
  open Notions 𝔾      using ( IsAbelian )
  open OnCosets 𝔾     using ( cosetAction-transitive ; stabilizer-coset )

  private variable ℓ₀ ℓ′ : Level
```
-->

#### The kernel is the core

The action on the right cosets of `H` is given the equality of the coset space
that `H`'s decider decides, `x y⁻¹ ∈ H` (`sameRightCoset?`), not the one its
enumeration decides, which finds first members.  Its kernel is then the set of
the `g` with `(x g) x⁻¹` in `H` for every `x`, decided at the first member of
each coset; and `(x g) x⁻¹` is the conjugate `g ^ x` of the Agda Universal
Algebra Library, so that library's `conj-mem-core` and `core-mem-conj` are the
two inclusions.

<!--
```agda
  module _ (H : DecSubgroup 𝒢 ℓ₀) where
    open Core 𝒢 (set H) (isSubgroup H)
      using ( core ; core-mem-conj ; conj-mem-core ; core-⊆ ; core-greatest )
```
-->

```agda
    -- The core of H, decided: the kernel of the action of G on the right
    -- cosets of H, the elements that fix every coset.
    coreᵈ : DecSubgroup 𝒢 (α ⊔ ℓ₀)
    coreᵈ = kernel (cosetAction 𝔾 H) (rightCosets 𝔾 H) (sameRightCoset? 𝔾 H)

    -- It has the elements of the core of H, the intersection of the
    -- conjugates of H.
    coreᵈ-≐ : set coreᵈ ≐ proj₁ core
    coreᵈ-≐ =  (λ {g} f → conj-mem-core {g} f)
            ,  (λ {g} c → core-mem-conj {g} c)
```

So the decided core has the properties of the core: it is normal, as the kernel
of an action is; it lies in `H`; and it holds every normal subgroup that lies in
`H` (Dixon and Mortimer, Exercise 1.3.3; Aschbacher (5.7): "the largest normal
subgroup of `G` contained in `H`").  The last is stated for a predicate `N` that
is closed under conjugation, as the Agda Universal Algebra Library's
`core-greatest` is: no more of a normal subgroup is used, and `N` need not be
decidable.

```agda
    -- It is normal ...
    coreᵈ-normal : IsNormal (set coreᵈ)
    coreᵈ-normal =
      kernel-normal (cosetAction 𝔾 H) (rightCosets 𝔾 H) (sameRightCoset? 𝔾 H)

    -- ... it lies in H ...
    coreᵈ⊆H : set coreᵈ ⊆ set H
    coreᵈ⊆H {g} f = core-⊆ (proj₁ coreᵈ-≐ {g} f)

    -- ... and it holds every normal subgroup that lies in H: every set
    -- that is closed under conjugation and lies in H.
    coreᵈ-greatest : (N : Pred Carrier ℓ′)
      → IsNormal N → N ⊆ set H → N ⊆ set coreᵈ
    coreᵈ-greatest N N◁G N⊆H {g} g∈N =
      proj₂ coreᵈ-≐ {g} (core-greatest N◁G (λ {y} → N⊆H {y}) g∈N)
```

`H` is *core-free* when its core is trivial (Cameron, § 1.4: "those whose core
is the identity"), stated for the library's core, the textbook's form.  The
action on the cosets of `H` is faithful exactly when `H` is core-free, since the
kernel has the elements of the core.  (The Agda Universal Algebra Library proves
the same of any right action that satisfies its `IsCosetAction`, as
`coreFree→faithful` and `faithful→coreFree`.  The proof here does not go through
them: it reads the two inclusions of `coreᵈ-≐`.)

```agda
    -- H is core-free: its core is trivial.
    CoreFree : Type (α ⊔ ρ ⊔ ℓ₀)
    CoreFree = proj₁ core ⊆ set trivial

    -- The action on the cosets of H is faithful exactly when H is
    -- core-free.
    coreFree⇔faithful :
      let A = cosetAction 𝔾 H ; F = rightCosets 𝔾 H ; d = sameRightCoset? 𝔾 H in
      CoreFree ⇔ Faithful A F d
    coreFree⇔faithful =
      mk⇔  (λ cf {g} f → cf {g} (proj₁ coreᵈ-≐ {g} f))
           (λ fa {g} c → fa {g} (proj₂ coreᵈ-≐ {g} c))
```

#### The group of permutations of the cosets

The image of the representation is a decidable subgroup of `Sym(n)`, `n` the
number of right cosets of `H`, which is the index `|G : H|`
(`Groups.Subgroups.Cosets`' `index≡indexʳ`).  Its order is that of
`Groups.Permutations.Representations`, at this action; the induced group and its
natural action on `Fin n` are those of `Groups.Permutations.Induced`.

```agda
    -- |G| = |image| |core|.
    ∣G∣≡∣image∣*∣core∣ :
      let A = cosetAction 𝔾 H ; F = rightCosets 𝔾 H ; d = sameRightCoset? 𝔾 H in
      order ≡ Subgroups.∣_∣ (Sym (size F)) (image A F d) * ∣ coreᵈ ∣
    ∣G∣≡∣image∣*∣core∣ =
      let A = cosetAction 𝔾 H ; F = rightCosets 𝔾 H ; d = sameRightCoset? 𝔾 H in
      ∣G∣≡∣image∣*∣kernel∣ A F d

    -- The cosets number |G : H|.
    degree : size (rightCosets 𝔾 H) ≡ index H
    degree = sym (index≡indexʳ H)
```

`G` modulo the core is isomorphic to the image (Isaacs 1.1; Rose 4.14; Kurzweil
and Stellmacher 3.1.2).  This is the first isomorphism theorem of
`Groups.Permutations.Representations`, with the quotient taken by `coreᵈ H`: its
general form, `≐kernel⇒quotient≅image`, at the subgroup `coreᵈ H`, which is the
kernel.  The general form is applied, not `quotient≅image`, so that Agda never
compares the quotient by `coreᵈ H` with the quotient by the kernel under its own
name, which took 13 to 16 s.

```agda
    -- G modulo the core of H is isomorphic to the image, a group of
    -- permutations of the |G : H| cosets.
    quotient≅cosetImage :
      let A = cosetAction 𝔾 H ; F = rightCosets 𝔾 H ; d = sameRightCoset? 𝔾 H in
      Quotients.quotientAlgebra 𝔾 coreᵈ coreᵈ-normal
      ≅ FiniteGroup.algebra (inducedGroup A F d)
    quotient≅cosetImage =
      let A = cosetAction 𝔾 H ; F = rightCosets 𝔾 H ; d = sameRightCoset? 𝔾 H in
      ≐kernel⇒quotient≅image A F d coreᵈ coreᵈ-normal (id , id)
```

`G` is transitive on the cosets of `H`, and `H` is the stabilizer of the coset
`H` (`Groups.Permutations.Orbits`' `cosetAction-transitive` and
`stabilizer-coset`, Aschbacher (5.4)); both pass to the induced group, across
the equivalence of the two actions.  For a core-free `H` the action is faithful,
so `G` is isomorphic to the induced group.

```agda
    -- The image is transitive on the positions of the cosets ...
    cosetImage-transitive :
      let A = cosetAction 𝔾 H ; F = rightCosets 𝔾 H ; d = sameRightCoset? 𝔾 H in
      OrbitsBy.Transitive (inducedAction A F d) (Finᶠ (size F)) _≟ᶠ_
    cosetImage-transitive =
      let A = cosetAction 𝔾 H ; F = rightCosets 𝔾 H ; d = sameRightCoset? 𝔾 H in
      Equivalence.to (induced-transitive⇔ A F d) (cosetAction-transitive H)

    -- ... and the stabilizer of the position of the coset H is the image
    -- of H.
    cosetImage-stabilizer :
      let A = cosetAction 𝔾 H ; F = rightCosets 𝔾 H ; d = sameRightCoset? 𝔾 H in
      Subgroups.set (inducedGroup A F d)
        (OrbitsBy.stabilizer  (inducedAction A F d) (Finᶠ (size F)) _≟ᶠ_
                              (idx F ε))
      ≐ (λ s → ∃[ h ]
           (h ∈ set H
           × Setoid._≈_  (FiniteGroup.setoid (inducedGroup A F d))
                         (toImage A F d ⟨$⟩ᶠ h) s))
    cosetImage-stabilizer =
      let A = cosetAction 𝔾 H ; F = rightCosets 𝔾 H ; d = sameRightCoset? 𝔾 H in
      (λ {s} m → let (g , g∈ , e) = proj₁ (induced-stabilizer A F d ε) {s} m in
                 g , proj₁ (stabilizer-coset H) {g} g∈ , e) ,
      (λ {s} (h , h∈H , e) → proj₂ (induced-stabilizer A F d ε) {s}
                               (h , proj₂ (stabilizer-coset H) {h} h∈H , e))

    -- For a core-free H, G is isomorphic to the image.
    coreFree⇒≅ :
      let A = cosetAction 𝔾 H ; F = rightCosets 𝔾 H ; d = sameRightCoset? 𝔾 H in
      CoreFree
      → FiniteGroup.algebra 𝔾 ≅ FiniteGroup.algebra (inducedGroup A F d)
    coreFree⇒≅ cf =
      let A = cosetAction 𝔾 H ; F = rightCosets 𝔾 H ; d = sameRightCoset? 𝔾 H in
      faithful⇒≅ A F d (λ {g} → Equivalence.to coreFree⇔faithful cf {g})
```

#### Cayley's theorem again

The regular actions are the case `H = 1`.  Their coset spaces are enumerated by
first members, on `Fin |G : 1|`, while `Groups.Permutations.Cayley` works on
`G`'s own setoid with `G`'s enumeration, on `Fin |G|`; so the two regular
actions are taken on `G`'s setoid, where the degree is `|G|` by definition, and
related to the coset actions of the trivial subgroup at the end.  `G` acts on
itself by right multiplication (`Groups.Permutations.Actions`' `rightRegular`)
and by `x · k = k⁻¹ x`, the formula of `leftCosetAction`, which Dixon and
Mortimer (Exercise 1.3.2) call the left regular representation.  Both are
faithful: an element that fixes 1 is 1.  The types name `G`'s enumeration and
its decider as `F` and `d`.

```agda
  -- G acting on itself by x · k = k⁻¹ x.
  leftMultiplication : Action 𝔾 setoid
  leftMultiplication = record
    { _·_     = λ x k → k ⁻¹ ∙ x
    ; ·-cong  = λ x≈y g≈h → ∙-cong (⁻¹-cong g≈h) x≈y
    ; ·-ε     = λ x → ≈trans (∙-cong ε⁻¹≈ε ≈refl) (idˡ-law x)
    ; ·-∙     = λ x g h → ≈trans  (∙-cong (⁻¹-anti-homo-∙ g h) ≈refl)
                                  (assoc-law (h ⁻¹) (g ⁻¹) x)
    }

  -- Right multiplication is faithful ...
  rightRegular-faithful :
    let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F in
    Faithful (rightRegular 𝔾) F d
  rightRegular-faithful {g} f = ≈trans (≈sym (idˡ-law g)) (f ε)

  -- ... and so is x · k = k⁻¹ x.
  leftMultiplication-faithful :
    let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F in
    Faithful leftMultiplication F d
  leftMultiplication-faithful {g} f =
    ≈trans  (≈sym (⁻¹-involutive g))
            (≈trans  (⁻¹-cong (≈trans (≈sym (idʳ-law (g ⁻¹))) (f ε)))
                     ε⁻¹≈ε)
```

Under right multiplication, `φ(k)` sends the position of `x` to the position of
`x k⁻¹`: it is the right translation by `k⁻¹`, Rotman's `R_k` (Exercise 3.27).
Under `x · k = k⁻¹ x` it sends the position of `x` to that of `(k⁻¹)⁻¹ x`, so it
is the left translation `λ(k)` of `Groups.Permutations.Cayley`, and the image is
the image there, found here by a search of `G` and there by reading `k` off one
point.

```agda
  -- The permutation that represents k under right multiplication is the
  -- right translation by k⁻¹ ...
  rightTranslation : (k x : Carrier) →
    let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F in
    represent (rightRegular 𝔾) F d k ⟨$⟩ idx F x ≡ idx F (x ∙ k ⁻¹)
  rightTranslation =
    let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F in
    represent-⟨$⟩ (rightRegular 𝔾) F d

  -- ... and under x · k = k⁻¹ x it is the left translation λ(k) of
  -- Cayley's theorem.
  represent≈leftRegular : (k : Carrier) →
    let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F in
    represent leftMultiplication F d k ≈ₚ leftRegular 𝔾 k
  represent≈leftRegular k =
    tabulate-cong λ _ → idx-cong (∙-cong (⁻¹-involutive k) ≈refl)

  -- So that image is the image of Cayley's theorem.
  leftImage≐cayley :
    let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F in
    Subgroups.set (Sym (size F)) (image leftMultiplication F d)
    ≐ Subgroups.set (Sym (size F)) (cayleyImage 𝔾)
  leftImage≐cayley =
    (λ (k , p) → k , trans (sym (represent≈leftRegular k)) p) ,
    (λ (k , p) → k , trans (represent≈leftRegular k) p)

  -- Cayley's theorem by right translations: G is isomorphic to the image
  -- of its right regular representation.
  cayleyʳ :
    let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F in
    FiniteGroup.algebra 𝔾
    ≅ FiniteGroup.algebra (inducedGroup (rightRegular 𝔾) F d)
  cayleyʳ =
    let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F in
    faithful⇒≅ (rightRegular 𝔾) F d (λ {g} → rightRegular-faithful {g})
```

The *inversion* of the points sends the position of `x` to the position of
`x⁻¹`; it is its own inverse, so it is a bijection of `Fin |G|` with itself,
stored as a permutation by `Groups.Permutations.Symmetric`'s `tabulateₚ`.
Conjugating a left translation by it gives a right translation:
`x ↦ x⁻¹ ↦ k x⁻¹ ↦ (k x⁻¹)⁻¹ = x k⁻¹`.

```agda
  private
    -- The position of the inverse of the element at a position.
    invert : Fin order → Fin order
    invert i = idxᴳ (enum i ⁻¹)

    -- Inverting twice gives the position back.
    invert-invert : ∀ p → invert (invert p) ≡ p
    invert-invert p =
      trans  (idx-cong (≈trans  (⁻¹-cong (enum-idx (enum p ⁻¹)))
                                (⁻¹-involutive (enum p))))
             (idx-enum p)

  -- The inversion of the points: the position of x goes to that of x⁻¹.
  inversion : Perm (size (FiniteGroup.finite 𝔾))
  inversion =
    tabulateₚ (mkPerm invert invert invert-invert invert-invert)

  -- The right translations are the conjugates of the left translations by
  -- the inversion ...
  represent-conjugate : (k : Carrier) →
    let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F in
    represent (rightRegular 𝔾) F d k
    ≈ₚ inversion ∘ₚ represent leftMultiplication F d k ∘ₚ inversion
  represent-conjugate k = tabulate-cong λ p → sym (begin
    lookup (tabulate invert ⨁ L) (lookup (tabulate invert) p)
      ≡⟨ cong (lookup (tabulate invert ⨁ L)) (lookup∘tabulate invert p) ⟩
    lookup (tabulate invert ⨁ L) (invert p)
      ≡⟨ lookup∘tabulate _ (invert p) ⟩
    lookup (tabulate invert) (lookup L (invert p))
      ≡⟨ lookup∘tabulate invert _ ⟩
    invert (lookup L (invert p))
      ≡⟨ cong invert (lookup∘tabulate left (invert p)) ⟩
    invert (left (invert p))
      ≡⟨ idx-cong (step p) ⟩
    idxᴳ (enum p ∙ k ⁻¹)
      ∎)
    where
    -- The left translation by (k⁻¹)⁻¹, on the positions.
    left : Fin order → Fin order
    left i = idxᴳ ((k ⁻¹) ⁻¹ ∙ enum i)

    -- Its vector of images, the images of φ(k) for x · k = k⁻¹ x.
    L = tabulate left

    -- (k x⁻¹)⁻¹ ≈ x k⁻¹, read through the enumeration.
    step : ∀ p → enum (left (invert p)) ⁻¹ ≈ enum p ∙ k ⁻¹
    step p =
      ≈trans  (⁻¹-cong (≈trans  (enum-idx _)
                                (∙-cong  (⁻¹-involutive k)
                                         (enum-idx (enum p ⁻¹)))))
              (≈trans  (⁻¹-anti-homo-∙ k (enum p ⁻¹))
                       (∙-cong (⁻¹-involutive (enum p)) ≈refl))
```

So the image of the right regular representation is the conjugate of the image
of the left one by the inversion, in `Sym(|G|)` (`Groups.Subgroups.Basic`'s
decided conjugate, with its theorem that it is the textbook's).  The conjugate
there is written with the opaque operations of the group `Sym(|G|)`, so one
equation that reads them is proved in a block that unfolds them, and the proof
of the inclusions stays transparent.

```agda
  private opaque
    unfolding _∙ₛ_
    -- The conjugate of τ by the inversion, in the group Sym(|G|), is the
    -- permutation inversion ∘ τ ∘ inversion.
    conjugate-by-inversion : (τ : Perm (size (FiniteGroup.finite 𝔾)))
      → Conjugate.conj (symGroup (size (FiniteGroup.finite 𝔾))) inversion τ
        ≈ₚ inversion ∘ₚ τ ∘ₚ inversion
    conjugate-by-inversion τ = refl

  -- ... so the two images are conjugate in Sym(|G|) ...
  rightImage≐conjugate :
    let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F ; 𝕊 = Sym (size F) in
    Subgroups.set 𝕊 (image (rightRegular 𝔾) F d)
    ≐ Subgroups.set 𝕊
        (Subgroups.conjugateᵈ 𝕊 inversion (image leftMultiplication F d))
  rightImage≐conjugate =
    let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F ; 𝕊 = Sym (size F) in
    (λ {σ} (k , p) →
       proj₂ (Subgroups.conjugateᵈ-≐ 𝕊 inversion (image leftMultiplication F d))
         {σ}
         ( represent leftMultiplication F d k , (k , refl)
         , trans  (sym p)
                  (trans  (represent-conjugate k)
                          (sym (conjugate-by-inversion
                                 (represent leftMultiplication F d k)))) )) ,
    (λ {σ} m →
       let (τ , (k , q) , e) =
             proj₁ (Subgroups.conjugateᵈ-≐ 𝕊 inversion
                     (image leftMultiplication F d)) {σ} m
       in k , trans  (represent-conjugate k)
                     (trans  (cong (λ v → (tabulate invert ⨁ v)
                                          ⨁ tabulate invert) q)
                             (trans  (sym (conjugate-by-inversion τ))
                                     (sym e))))
```

The two images are equal exactly when `G` is abelian.  If `G` is abelian, the
right translation by `k` is the left translation by `k`, so each `φ(k)` of one
representation is `φ(k⁻¹)` of the other.  Conversely, if the left translation
`λ(k)` is a right translation, `x ↦ x h⁻¹`, then at `x = 1` it gives `h⁻¹ = k`,
so `x k = k x` for every `x`.

```agda
  private
    -- If φ(h) for right multiplication is φ(k) for x · k = k⁻¹ x, then
    -- x h⁻¹ ≈ k x for every x.
    translations : (h k : Carrier) →
      let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F in
      represent (rightRegular 𝔾) F d h ≈ₚ represent leftMultiplication F d k
      → ∀ x → x ∙ h ⁻¹ ≈ k ∙ x
    translations h k p x =
      let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F in
      ≈trans  (idx-inj (trans  (sym (rightTranslation h x))
                               (trans  (cong (λ v → lookup v (idx F x)) p)
                                       (represent-⟨$⟩ leftMultiplication F d
                                                      k x))))
              (∙-cong (⁻¹-involutive k) ≈refl)

    -- If the left translation λ(k) is a right translation, then k commutes
    -- with every element: at x = 1 the right translation is by k.
    commutes : (k : Carrier) →
      let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F in
      represent leftMultiplication F d k
        ∈ Subgroups.set (Sym (size F)) (image (rightRegular 𝔾) F d)
      → ∀ x → x ∙ k ≈ k ∙ x
    commutes k (h , p) x =
      ≈trans (∙-cong ≈refl (≈sym h⁻¹≈k)) (translations h k p x)
      where
      h⁻¹≈k : h ⁻¹ ≈ k
      h⁻¹≈k = ≈trans  (≈sym (idˡ-law (h ⁻¹)))
                      (≈trans (translations h k p ε) (idʳ-law k))

    -- So G is abelian if every left translation is a right translation.
    abelian :
      let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F
          𝕊 = Sym (size F)
      in
      Subgroups.set 𝕊 (image leftMultiplication F d)
        ≐ Subgroups.set 𝕊 (image (rightRegular 𝔾) F d)
      → IsAbelian
    abelian (L⊆R , _) x k =
      let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F in
      commutes k (L⊆R {represent leftMultiplication F d k} (k , refl)) x

  -- ... and they are equal exactly when G is abelian.
  leftImage≐rightImage⇔ :
    let F = FiniteGroup.finite 𝔾 ; d = FiniteSetoid._≟_ F ; 𝕊 = Sym (size F) in
    (Subgroups.set 𝕊 (image leftMultiplication F d)
      ≐ Subgroups.set 𝕊 (image (rightRegular 𝔾) F d))
    ⇔ IsAbelian
  leftImage≐rightImage⇔ =
    mk⇔ abelian
      (λ ab →
         (λ (k , p) → k ⁻¹
            , trans  (tabulate-cong λ i →
                       idx-cong (ab (enum i) ((k ⁻¹) ⁻¹)))
                     p) ,
         (λ (k , p) → k ⁻¹
            , trans  (tabulate-cong λ i →
                       idx-cong (≈trans  (∙-cong (⁻¹-involutive (k ⁻¹)) ≈refl)
                                         (ab (k ⁻¹) (enum i))))
                     p))
```

The regular actions are the coset actions of the trivial subgroup: the right
coset space of 1 is `G`'s carrier with `x` and `y` the same when `x y⁻¹ ≈ 1`,
that is, when `x ≈ y`, so the identity map is an equivalence of the action on it
with right multiplication; and likewise on the left coset space, with
`x · k = k⁻¹ x`.  The images of the coset actions are subgroups of
`Sym(|G : 1|)`, on first members, and those above subgroups of `Sym(|G|)`, on
`G`'s enumeration; an equality between them would need a transport along
`|G : 1| = |G|`, so the actions are compared, not the images.

```agda
  -- The regular actions are the coset actions of the trivial subgroup.
  cosetAction-trivial : Equivalent (cosetAction 𝔾 trivial) (rightRegular 𝔾)
  cosetAction-trivial = record
    { bijection    = record
      { to         = id
      ; from       = id
      ; to-cong    = λ {x} {y} → x∙y⁻¹≈ε⇒x≈y x y
      ; from-cong  = x≈y⇒x∙y⁻¹≈ε
      ; inverse    = (λ {x} {y} → x∙y⁻¹≈ε⇒x≈y y x) , x≈y⇒x∙y⁻¹≈ε
      }
    ; equivariant  = λ _ _ → ≈refl
    }

  -- ... on the left cosets too.
  leftCosetAction-trivial :
    Equivalent (leftCosetAction 𝔾 trivial) leftMultiplication
  leftCosetAction-trivial = record
    { bijection    = record
      { to         = id
      ; from       = id
      ; to-cong    = λ {x} {y} → there x y
      ; from-cong  = back
      ; inverse    = (λ {x} {y} → there y x) , back
      }
    ; equivariant  = λ _ _ → ≈refl
    }
    where
    there : ∀ x y → x ⁻¹ ∙ y ≈ ε → x ≈ y
    there x y e =
      ≈sym (≈trans (inverseʳ-unique (x ⁻¹) y e) (⁻¹-involutive x))

    back : ∀ {x y} → x ≈ y → x ⁻¹ ∙ y ≈ ε
    back {x} {y} x≈y = ≈trans (∙-cong (⁻¹-cong x≈y) ≈refl) (invˡ-law y)
```
