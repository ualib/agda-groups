---
layout: default
file: "src/Groups/Permutations/Examples/Representations.lagda.md"
title: "Groups.Permutations.Examples.Representations module"
date: "2026-12-23"
author: "the agda-groups development team"
---

### Permutation representations, evaluated

This is the `Groups.Permutations.Examples.Representations` module of the
agda-groups library.

It evaluates `Groups.Permutations.Representations` on `Sym(3)` acting on the
three right cosets of `ℍ = ⟨(0 1)⟩ = {1, (0 1)}`
(`Groups.Permutations.Examples.Actions`' `Sym₃-on-points`), by right
multiplication.  In the factorial numbering of `Sym(3)` the cosets are
`ℍ = {1, (0 1)}`, `ℍ (1 2) = {(1 2), (0 1 2)}` and
`ℍ (0 2 1) = {(0 2 1), (0 2)}`, at the positions 0, 1 and 2 by their first
members.  The 3-cycle `σ = (0 1 2)` carries them round, `0 ↦ 1 ↦ 2 ↦ 0`, so
`π(σ)` has the images 1, 2, 0, and `φ(σ) = π(σ)⁻¹` the images 2, 0, 1.  The
action is faithful, since `ℍ` holds no normal subgroup of `Sym(3)` but 1; so the
kernel has order 1 and the image order 6, and the image is all of `Sym(3)`.

Each check is a named definition, so that `--profile=definitions` reports its
time; what computes through the operations of `Sym(3)` sits in an `opaque` block
that unfolds them, and each lemma is given its elements.  The action, the finite
structure of the coset space and the decider of its equality are named once,
`C`, `F` and `d`, and every statement is written with those names and the
library's own (`CONTRIBUTING.md`, "Sym(n) computes inside `opaque` blocks"; ADR
0003, § 6).

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.Representations where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true ; false )
open import Data.Fin.Base                using  ( Fin ; toℕ )
open import Data.List.Base               using  ( List ; [] ; _∷_ )
open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( _,_ ; proj₁ )
open import Function.Base                using  ( id )
open import Data.Vec.Base                using  ( Vec ; toList )
                                         renaming ( map to mapᵛ )
open import Function.Bundles             using  ( Func ; Inverse ; Equivalence )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.Definitions  using  ( Decidable )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( does ; from-yes )
open import Relation.Unary               using  ( _∈_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic
                                     using  ( module Group-Op )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )
open import Classical.Structures.Group.IndexAction
                                     using  ( RightAction )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; DecSubgroup )
open import Setoid.Functions.Injective
                                     using  ( IsInjective )
open import Setoid.Functions.Surjective
                                     using  ( IsSurjective )
open import Setoid.Homomorphisms.Basic
                                     using  ( hom ; mon ; epi )
open import Setoid.Homomorphisms.Isomorphisms
                                     using  ( _≅_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Finite.Setoid           using  ( FiniteSetoid )
open import Groups.Homomorphisms.Quotients
                                           using  ( module Quotients )
open import Groups.Permutations.Actions    using  ( Action ; toRightAction
                                                  ; module Actions )
open import Groups.Permutations.Examples.Actions
                                           using  ( module Sym₃-on-points )
open import Groups.Permutations.Induced    using  ( module InducedBy )
open import Groups.Permutations.Orbits     using  ( module Stabilizers )
open import Groups.Permutations.Representations
                                           using  ( module RepresentationOf
                                                  ; module RepresentationBy
                                                  ; module Representation )
open import Groups.Permutations.Symmetric  using  ( images ; symGroup ; Sym
                                                  ; _∙ₛ_ )
                                           renaming ( _≈_ to _≈ₚ_ )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Cosets        using  ( module Cosets )
open import Groups.Subgroups.Generated     using  ( module Generated )

open FiniteSetoid using ( size ; idx )
open Func using () renaming ( to to _⟨$⟩ᶠ_ )

-- The library's own names, each taking the action, its finite structure
-- and its decider as arguments.
open RepresentationBy
  using  ( permutation ; permutation-⟨$⟩ ; permutation-cong ; permutation-ε
         ; permutation-∙ ; permutation≈⇔ ; represent ; represent≈
         ; represent-⟨$⟩ ; natural-represent ; represent-cong ; represent-ε
         ; represent-∙ ; representᶠ ; represent-∙ₛ ; representation ; InImage
         ; inImage-isSubgroup ; inImage? ; image ; Fixes ; fixes-isSubgroup
         ; fixes? ; kernel ; kernel⇔stabilizers ; kernel-normal
         ; kernel⇔represent ; represent≈⇔ ; cosets↔image ; ∣image∣≡indexʳ
         ; ∣image∣≡index ; ∣G∣≡∣image∣*∣kernel∣ ; ∣image∣∣∣G∣ ; toImage
         ; toImage-∙ ; toImage-onto ; toImage-epi ; ≐kernel⇒quotient≅image
         ; quotient≅image ; Faithful ; faithful? ; faithful⇔
         ; represent-injective ; representation-mon ; faithful⇒≅
         ; faithful⇒∣image∣≡∣G∣ )
```
-->

A vector of positions is compared as the list of its numbers, since the
length of the vectors here is the number of cosets, which no type
signature evaluates.

```agda
private
  -- The numbers of a vector of positions.
  numbers : ∀ {m n} → Vec (Fin m) n → List ℕ
  numbers v = toList (mapᵛ toℕ v)
```

#### Sym(3) on the cosets of ⟨(0 1)⟩

```agda
module Sym₃-on-cosets where
  open Sym₃-on-points  using  ( ℍ ; t∈ℍ ; σ )
  open Group-Op (FiniteGroup.group (Sym 3))  using  ( _∙_ ; ε ; _⁻¹ )

  -- ⟨(0 1)⟩, as a decidable subgroup of Sym(3).
  H : DecSubgroup (symGroup 3) 0ℓ
  H = Generated.⟨_⟩ (Sym 3) ℍ

  -- Sym(3) acting on the right cosets of ⟨(0 1)⟩ ...
  C : Action (Sym 3) _
  C = Actions.cosetAction (Sym 3) H

  -- ... the cosets, enumerated by their first members ...
  F : FiniteSetoid _
  F = Cosets.rightCosets (Sym 3) H

  -- ... and the equality of the coset space, decided by ⟨(0 1)⟩'s decider.
  d : Decidable _
  d = Actions.sameRightCoset? (Sym 3) H

  opaque
    unfolding _∙ₛ_ t∈ℍ
    -- There are three cosets.
    degree : size F ≡ 3
    degree = refl

  opaque
    unfolding _∙ₛ_ degree
    -- π(σ) has the images 1, 2, 0, and φ(σ) the images 2, 0, 1.
    images-σ :  numbers (images (permutation C F d σ))
                ∷ numbers (images (represent C F d σ)) ∷ []
                ≡ (1 ∷ 2 ∷ 0 ∷ []) ∷ (2 ∷ 0 ∷ 1 ∷ []) ∷ []
    images-σ = refl
```

The action is faithful, which a search of `Sym(3)` decides; the kernel has order
1 and the image order 6; `φ(σ)` is in the image, found by the search; and `σ`
does not fix every coset, while 1 does.

```agda
  opaque
    unfolding _∙ₛ_ images-σ
    -- The action is faithful.
    faithful : Faithful C F d
    faithful {g} = from-yes (faithful? C F d) {g}

  opaque
    unfolding _∙ₛ_ faithful
    -- The kernel has order 1 and the image order 6.
    orders :  Subgroups.∣_∣ (Sym 3) (kernel C F d)
              ∷ Subgroups.∣_∣ (Sym (size F)) (image C F d) ∷ [] ≡ 1 ∷ 6 ∷ []
    orders = refl

  opaque
    unfolding _∙ₛ_ orders
    -- φ(σ) is in the image; σ does not fix every coset, and 1 does.
    decisions :  does (inImage? C F d (represent C F d σ))
                 ∷ does (fixes? C F d σ) ∷ does (fixes? C F d ε) ∷ []
                 ≡ true ∷ false ∷ true ∷ []
    decisions = refl
```

The laws of `π` and of `φ`, at `σ` and at the coset of 1: each is the lemma
applied to its elements, and none evaluates.  Where a statement would name an
element of `Sym(3)` or a product of two (1, `σ⁻¹`, `σ σ`), the definition takes
the lemma's own type, `_`: written again here, through this module's opening of
the group, the type would differ from the lemma's as written, and Agda would
compare the two by evaluating the index map of the coset space at both (over
45 s for the first of them).

```agda
  -- π(σ) sends the position of the coset of σ to that of σ σ ...
  position : _
  position = permutation-⟨$⟩ C F d σ σ

  -- ... π respects equality ...
  respects : permutation C F d σ ≈ₚ permutation C F d σ
  respects = permutation-cong C F d {σ} {σ} refl

  -- ... π(1) is the identity, and π(σ σ) = π(σ) ∘ π(σ).
  identity : _
  identity = permutation-ε C F d

  -- ... π reverses products (here the two factors are one).
  product : _
  product = permutation-∙ C F d σ σ

  -- Equal permutations act alike on every coset ...
  alike : _
  alike = Equivalence.to (permutation≈⇔ C F d σ σ) respects

  -- ... and elements that act alike give one permutation.
  alike′ : permutation C F d σ ≈ₚ permutation C F d σ
  alike′ = Equivalence.from (permutation≈⇔ C F d σ σ) alike

  -- φ(σ) has the images of π(σ⁻¹) ...
  inverse : _
  inverse = represent≈ C F d σ

  -- ... so it sends the position of the coset of 1 to that of σ⁻¹.
  position′ : _
  position′ = represent-⟨$⟩ C F d σ ε

  -- The natural action of Sym(3) at φ(σ) is σ acting on the positions.
  natural-σ : _
  natural-σ = natural-represent C F d (idx F ε) σ

  -- φ respects equality, φ(1) is the identity, and φ(σ σ) = φ(σ) ∘ φ(σ).
  respects′ : represent C F d σ ≈ₚ represent C F d σ
  respects′ = represent-cong C F d {σ} {σ} refl

  -- ... φ(1) is the identity ...
  identity′ : _
  identity′ = represent-ε C F d

  -- ... and φ(σ σ) = φ(σ) ∘ φ(σ).
  product′ : _
  product′ = represent-∙ C F d σ σ

  -- φ as a map of setoids, at σ ...
  as-func : representᶠ C F d ⟨$⟩ᶠ σ ≡ represent C F d σ
  as-func = refl

  -- ... preserves the product of the group Sym(3) ...
  product″ : _
  product″ = represent-∙ₛ C F d σ σ

  -- ... and is a homomorphism of Sym(3) into Sym(3).
  the-hom : hom  (FiniteGroup.algebra (Sym 3))
                 (proj₁ (symGroup (size F)))
  the-hom = representation C F d
```

The image and the kernel.  `φ(σ)` is in the image, with `σ` as its witness; 1
fixes every coset, so it lies in every point stabilizer, and `φ(1)` is the
identity of `Sym(3)`; and `σ σ⁻¹` lies in the kernel, as `φ(σ) = φ(σ)` says.

```agda
  -- φ(σ) is in the image, a subgroup of Sym(3).
  in-image : represent C F d σ ∈ InImage C F d
  in-image = σ , refl

  -- The image is a subgroup.
  image-subgroup : IsSubgroup (symGroup (size F)) (InImage C F d)
  image-subgroup = inImage-isSubgroup C F d

  -- 1 fixes every coset, since the kernel is a subgroup ...
  ε-fixes : ε ∈ Fixes C F d
  ε-fixes = IsSubgroup.ε-closed (fixes-isSubgroup C F d)

  -- ... so it lies in every point stabilizer ...
  ε-stabilizes : ∀ x → ε ∈ Subgroups.set (Sym 3) (Stabilizers.stabilizer C d x)
  ε-stabilizes = Equivalence.to (kernel⇔stabilizers C F d ε) ε-fixes

  -- ... and back.
  ε-fixes′ : ε ∈ Subgroups.set (Sym 3) (kernel C F d)
  ε-fixes′ = Equivalence.from (kernel⇔stabilizers C F d ε) ε-stabilizes

  -- The kernel is normal.
  normal : Conjugate.IsNormal  (FiniteGroup.group (Sym 3))
                               (Subgroups.set (Sym 3) (kernel C F d))
  normal = kernel-normal C F d

  -- φ(1) is the identity of the group Sym(3) ...
  identity″ : _
  identity″ = Equivalence.to (kernel⇔represent C F d ε) ε-fixes

  -- ... which puts 1 in the kernel again.
  ε-fixes″ : ε ∈ Fixes C F d
  ε-fixes″ = Equivalence.from (kernel⇔represent C F d ε) identity″

  -- φ(σ) = φ(σ) puts σ σ⁻¹ in the kernel ...
  one-coset : σ ∙ σ ⁻¹ ∈ Subgroups.set (Sym 3) (kernel C F d)
  one-coset = Equivalence.to (represent≈⇔ C F d σ σ) respects′

  -- ... and back.
  one-image : represent C F d σ ≈ₚ represent C F d σ
  one-image = Equivalence.from (represent≈⇔ C F d σ σ) one-coset
```

The order of the image, and the isomorphisms.  The right cosets of the kernel
are in bijection with the image, so `|image| = |G : K|` and `6 = |image| |K|`;
`G/K` is isomorphic to the image; and, the action being faithful, `φ` is
one-to-one, `Sym(3)` is isomorphic to the image, and the image has order
`|Sym(3)|`.  The statements that name the quotient group, the image as a group,
or an order or an index are heavy at a concrete group, so each takes the lemma's
own type.  The first isomorphism theorem is stated three ways: at its own type;
by its general form at the kernel, with the type written out; and by the theorem
with the type written out and the level of the quotient given.  Without that
level the last exhausted a 3 GB heap in 6 to 7 s
(`Groups.Permutations.CosetRepresentations`, "How the statements are spelled",
has the measurements).  The image as a group is written there as
`Groups.Permutations.Induced`'s `inducedGroup`: with `Groups.Subgroups.Group`'s
`asGroup` of the image written out in its place, the second statement, and the
isomorphism of `Sym(3)` with the image, each exhausted a 3 GB heap in 6 s.

```agda
  -- The right cosets of the kernel, in bijection with the image.
  bijection : Inverse _ _
  bijection = cosets↔image C F d

  -- |image| = |G : K|, counting right cosets ...
  count : _
  count = ∣image∣≡indexʳ C F d

  -- ... and left cosets.
  count′ : _
  count′ = ∣image∣≡index C F d

  -- |G| = |image| |K| ...
  lagrange : _
  lagrange = ∣G∣≡∣image∣*∣kernel∣ C F d

  -- ... so |image| divides |G|.
  divides : _
  divides = ∣image∣∣∣G∣ C F d

  -- σ goes to φ(σ), an element of the image ...
  to-image : proj₁ (toImage C F d ⟨$⟩ᶠ σ) ≡ represent C F d σ
  to-image = refl

  -- ... a map that preserves the product ...
  to-image-∙ : _
  to-image-∙ = toImage-∙ C F d σ σ

  -- ... onto the image ...
  onto : IsSurjective (toImage C F d)
  onto {u} = toImage-onto C F d {u}

  -- ... so an epimorphism.
  the-epi : epi (FiniteGroup.algebra (Sym 3)) _
  the-epi = toImage-epi C F d

  -- G/K is isomorphic to the image: the theorem, at its own type ...
  first-isomorphism : _
  first-isomorphism = quotient≅image C F d

  -- ... and its general form at the kernel, stated.
  first-isomorphism′ :
    Quotients.quotientAlgebra (Sym 3) (kernel C F d) (kernel-normal C F d)
    ≅ FiniteGroup.algebra (InducedBy.inducedGroup C F d)
  first-isomorphism′ =
    ≐kernel⇒quotient≅image C F d (kernel C F d) (kernel-normal C F d) (id , id)

  -- ... and the theorem, stated with the level of the quotient given.
  first-isomorphism″ :
    Quotients.quotientAlgebra {ℓ = 0ℓ} (Sym 3) (kernel C F d)
                              (kernel-normal C F d)
    ≅ FiniteGroup.algebra (InducedBy.inducedGroup C F d)
  first-isomorphism″ = quotient≅image C F d

  -- The action on the positions is faithful, in agda-algebras' sense ...
  faithful′ : RightAction.Faithful (toRightAction C F)
  faithful′ {g} = Equivalence.to (faithful⇔ C F d) (λ {h} → faithful {h}) {g}

  -- ... and back.
  faithful″ : Faithful C F d
  faithful″ {g} =
    Equivalence.from (faithful⇔ C F d) (λ {h} → faithful′ {h}) {g}

  -- φ is one-to-one ...
  injective : IsInjective (representᶠ C F d)
  injective = represent-injective C F d (λ {g} → faithful {g})

  -- ... a monomorphism ...
  the-mon : mon  (FiniteGroup.algebra (Sym 3))
                 (proj₁ (symGroup (size F)))
  the-mon = representation-mon C F d (λ {g} → faithful {g})

  -- ... Sym(3) is isomorphic to the image ...
  isomorphism : _
  isomorphism = faithful⇒≅ C F d (λ {g} → faithful {g})

  -- ... and the image has the order of Sym(3).
  order-image : _
  order-image = faithful⇒∣image∣≡∣G∣ C F d (λ {g} → faithful {g})
```

A subgroup of `Sym(3)` of order 6 is `Sym(3)`: the image holds every permutation
of the three positions, which a comparison with the whole group decides.

```agda
  opaque
    unfolding _∙ₛ_ decisions
    -- The image is all of Sym(3).
    image-full : does (Subgroups._≐?_  (Sym (size F)) (image C F d)
                                       (Subgroups.whole (Sym (size F)) 0ℓ))
                 ≡ true
    image-full = refl
```

With the equality of the coset space decided by its enumeration, the
kernel is the same subgroup: `Representation C F` is `RepresentationBy`
at that decider, which finds the first member of a coset at each
comparison.  The image asks no decider: at either one it is
`RepresentationOf`'s image, the same term.

```agda
  -- The kernel, with the enumeration's decider.
  kernelᵉ : DecSubgroup (symGroup 3) 0ℓ
  kernelᵉ = Representation.kernel C F

  opaque
    unfolding _∙ₛ_ image-full
    -- It has order 1 as well.
    order-kernelᵉ : Subgroups.∣_∣ (Sym 3) kernelᵉ ≡ 1
    order-kernelᵉ = refl

  -- The image at the coset space's decider is the image that asks none ...
  same-image : image C F d ≡ RepresentationOf.image C F
  same-image = refl

  -- ... and so is the image at the enumeration's.
  same-imageᵉ : Representation.image C F ≡ RepresentationOf.image C F
  same-imageᵉ = refl
```
