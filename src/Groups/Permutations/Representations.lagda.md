---
layout: default
file: "src/Groups/Permutations/Representations.lagda.md"
title: "Groups.Permutations.Representations module"
date: "2026-12-22"
author: "the agda-groups development team"
---

### Permutation representations

This is the `Groups.Permutations.Representations` module of the agda-groups
library.

Let a finite group G act on a finite setoid X with n points
(`Groups.Permutations.Actions`, x · g, a right action).  Each g in G
gives a permutation of X, x ↦ x · g, with x ↦ x · g⁻¹ as its inverse, and
g ↦ that permutation is a homomorphism of G into the symmetric group on
X, the *permutation representation* of the action (Dixon and Mortimer,
*Permutation Groups*, § 1.3; Aschbacher, § 5; Isaacs, Chapter 1; Kurzweil
and Stellmacher, § 3.1; Rotman 3.18).  Its image is a group of
permutations, *the permutation group induced on X by G* (Cameron,
*Permutation Groups*, § 1.2), and its kernel is the *kernel of the
action*, the elements that fix every point.  The action is *faithful* when
the kernel is trivial, and then G is isomorphic to the image (Dixon and
Mortimer, § 1.3; Cameron, § 1.2; Aschbacher, § 4).

Here the points are read through X's enumeration e, so the symmetric
group is Sym(n) of `Groups.Permutations.Symmetric`, on the positions
`Fin n`, and the module gives the following:

+  **the permutation of an element**: π(g) sends the position i to the
   position of e(i) · g, the operation g of
   `Groups.Permutations.Actions`' `toRightAction`, and it is stored with
   π(g⁻¹) as its inverse;
+  **the homomorphism**: φ(g) = π(g)⁻¹, whose images are those of
   π(g⁻¹).  The books write permutations on the right and compose them
   from left to right, so that g ↦ π(g) is their homomorphism.  The
   product of Sym(n) applies its right factor first, so there
   π(g h) = π(h) ∘ π(g), since g h acts by g first, and the homomorphism
   is g ↦ π(g)⁻¹, as it is wherever a right action is read as a left one
   (Rotman, footnote to the definition of a G-set, p. 55; Kurzweil and
   Stellmacher, after 3.1.1, for the left cosets).  The natural action of
   Sym(n) on `Fin n` is i · σ = σ⁻¹(i), for the same reason, so that
   i · φ(g) is π(g) at i: the action of G on the positions;
+  **the image**, the set of the φ(g), a decidable subgroup of Sym(n),
   decided by a search of G that compares vectors of images.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Representations where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base                using  ( Fin )
open import Data.Nat.Base                using  ( _*_ )
open import Data.Nat.Divisibility        using  ( _∣_ ; divides )
open import Data.Nat.Properties          using  ( *-comm ; *-identityʳ )
open import Data.Product.Base            using  ( Σ-syntax ; _,_ ; proj₁
                                                ; proj₂ )
open import Data.Vec.Base                using  ( lookup ; tabulate )
open import Data.Vec.Properties          using  ( lookup∘tabulate
                                                ; tabulate-cong )
open import Function.Base                using  ( id )
open import Function.Bundles             using  ( Func ; Inverse ; _⇔_ ; mk⇔
                                                ; Equivalence )
open import Level                        using  ( Level ; _⊔_ ; 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.Definitions  using  ( Decidable )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl ; sym ; trans
                                                ; cong ; cong₂ )
open import Relation.Nullary.Decidable   using  ( Dec )
open import Relation.Unary               using  ( Pred ; _∈_ ; _⊆_ ; _≐_ )

import Algebra.Properties.Group as GroupProperties
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group  using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )
open import Classical.Structures.Group.IndexAction
                                     using  ( RightAction )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; mkIsSubgroup
                                            ; DecSubgroup )
open import Classical.Structures.Group.TableGroup
                                     using  ( _⨁_ )
open import Setoid.Algebras.Basic    using  ( Algebra ; 𝔻[_] )
open import Setoid.Functions.Injective
                                     using  ( IsInjective )
open import Setoid.Functions.Inverses
                                     using  ( eq )
open import Setoid.Functions.Surjective
                                     using  ( IsSurjective )
open import Setoid.Homomorphisms.Basic
                                     using  ( hom ; mon ; epi )
open import Setoid.Homomorphisms.Isomorphisms
                                     using  ( _≅_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Finite.Setoid           using  ( FiniteSetoid ; inverse⇒≡ )
open import Groups.Finite.Subset           using  ( subsetoid
                                                  ; module Counting )
open import Groups.Homomorphisms.Basic     using  ( module Homomorphisms
                                                  ; module Isomorphisms )
open import Groups.Homomorphisms.Quotients
                                           using  ( module Quotients )
open import Groups.Permutations.Actions    using  ( Action ; toRightAction
                                                  ; natural )
open import Groups.Permutations.Orbits     using  ( module Stabilizers )
open import Groups.Permutations.Symmetric  using  ( Perm ; perm ; images
                                                  ; _∘ₚ_ ; idₚ ; symGroup
                                                  ; Sym ; ι ; _⟨$⟩_ ; _∙ₛ_
                                                  ; εₛ ; ∙ₛ≡∘ₚ ; εₛ≡idₚ
                                                  ; ⁻¹ₛ≡⁻¹ )
                                           renaming ( setoid to permSetoid
                                                    ; _≈_ to _≈ₚ_
                                                    ; _≟_ to _≟ₚ_
                                                    ; _⁻¹ to _⁻¹ₚ
                                                    ; ⁻¹-cong to ⁻¹ₚ-cong )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Cosets        using  ( module Cosets )
open import Groups.Subgroups.Group         using  ( module AsGroup )

private variable α ρ ξ ℓ : Level

open FiniteSetoid using ( size ; enum ; idx ; enum-idx ; idx-cong ; idx-enum )
open Func using () renaming ( to to _⟨$⟩ᶠ_ )
```
-->

Everything below is about one action A of a finite group 𝔾 on a finite
setoid X with a decision procedure `_≟_` for its equality, the
parameters of the module `RepresentationBy`, as they are of
`Groups.Permutations.Orbits`' `OrbitsBy`.  The module `Representation A
F`, at the end, is `RepresentationBy` with the equality that X's
enumeration decides.

<!--
```agda
module RepresentationBy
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
  open Group-Op 𝒢     using ( _∙_ ; ε ; _⁻¹ ; ⁻¹-cong )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ
                      using  ( ε⁻¹≈ε ; ⁻¹-involutive ; ⁻¹-anti-homo-∙
                             ; x∙y⁻¹≈ε⇒x≈y )
  open Conjugate 𝒢    using ( IsNormal )
  open Subgroups 𝔾    using  ( set ; trivial ; ∣_∣ ; _⊆?_ ; H≐K⇒∣H∣≡∣K∣
                             ; ∣trivial∣≡1 )
  open Cosets 𝔾       using  ( rightCosetSetoid ; rightCosets ; indexʳ ; index
                             ; index≡indexʳ ; lagrangeʳ )
  open Action A       using ( _·_ ; ·-cong ; ·-ε ; ·-∙ ; ·-⁻¹ ; ⁻¹-· )
  open Setoid X       using ( Carrier ; _≈_ )
                      renaming  ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans
                                ; reflexive to ≈reflexive )
  open FiniteSetoid F using () renaming ( all? to allˣ? )
  open RightAction (toRightAction A F)
                      using  ( act ; act-cong ; act-ε ; act-∙ ; act-invˡ
                             ; act-invʳ )
  open Stabilizers A _≟_  using ( stabilizer )
  open Subgroups (Sym (size F))
                      using () renaming ( subset to subsetˢ ; ∣_∣ to ∣_∣ˢ )
  open Counting (FiniteGroup.finite (Sym (size F)))
                      using () renaming ( finite to finiteˢ )
  open AsGroup (Sym (size F))
                      using ( asGroup )
  open ≈-Reasoning X  using ( begin_ ; step-≈-⟩ ; step-≈-⟨ ; _∎ )
```
-->

#### The permutation of an element

`toRightAction A F` reads the action on the positions of X's
enumeration: `act g i` is the position of e(i) · g.  π(g) is that map,
stored as a permutation of `Fin n`: its images are `act g`, and the
images of its inverse are `act (g ⁻¹)`, the two composing to the
identity by the Agda Universal Algebra Library's `act-invʳ` and
`act-invˡ`.

```agda
  private
    -- Maps a and b of the positions with a ∘ b the identity compose to ι.
    cancel : (a b : Fin (size F) → Fin (size F)) → (∀ p → a (b p) ≡ p)
      → tabulate a ⨁ tabulate b ≡ ι
    cancel a b ab = tabulate-cong λ p →
      trans (lookup∘tabulate a _) (trans (cong a (lookup∘tabulate b p)) (ab p))

  -- The permutation π(g) of the positions that g gives: i ↦ the position
  -- of e(i) · g, with the one that g⁻¹ gives as its inverse.
  permutation : G → Perm (size F)
  permutation g = perm  (tabulate (act g)) (tabulate (act (g ⁻¹)))
                        (cancel (act g) (act (g ⁻¹)) (act-invʳ g))
                        (cancel (act (g ⁻¹)) (act g) (act-invˡ g))

  -- π(g) sends the position of x to the position of x · g.
  permutation-⟨$⟩ : (g : G) (x : Carrier)
    → permutation g ⟨$⟩ idx F x ≡ idx F (x · g)
  permutation-⟨$⟩ g x =
    trans  (lookup∘tabulate (act g) (idx F x))
           (idx-cong F (·-cong (enum-idx F x) ≈ᴳrefl))
```

π respects equality, π(1) is the identity, and π(g h) = π(h) ∘ π(g): the
product of Sym(n) applies its right factor first, and g h acts by g
first, by the law of a right action.

```agda
  -- π respects equality ...
  permutation-cong : {g h : G} → g ≈ᴳ h → permutation g ≈ₚ permutation h
  permutation-cong g≈h = tabulate-cong (act-cong g≈h)

  -- ... π(1) is the identity ...
  permutation-ε : permutation ε ≈ₚ idₚ
  permutation-ε = tabulate-cong act-ε

  -- ... and π(g h) = π(h) ∘ π(g).
  permutation-∙ : (g h : G)
    → permutation (g ∙ h) ≈ₚ permutation h ∘ₚ permutation g
  permutation-∙ g h = tabulate-cong λ p →
    trans  (act-∙ g h p)
           (sym (trans  (lookup∘tabulate (act h) _)
                        (cong (act h) (lookup∘tabulate (act g) p))))
```

Two elements give one permutation exactly when they act alike on every
point, since the enumeration reaches every point.

```agda
  private
    -- Elements that act alike on the points act alike on the positions ...
    ·≈⇒act : ∀ {a b} → (∀ x → x · a ≈ x · b) → ∀ i → act a i ≡ act b i
    ·≈⇒act h i = idx-cong F (h (enum F i))

    -- ... and conversely.
    act⇒·≈ : ∀ {a b} → (∀ i → act a i ≡ act b i) → ∀ x → x · a ≈ x · b
    act⇒·≈ {a} {b} h x = begin
      x · a                  ≈⟨ ·-cong (enum-idx F x) ≈ᴳrefl ⟨
      enum F (idx F x) · a   ≈⟨ enum-idx F _ ⟨
      enum F (act a (idx F x))
        ≈⟨ ≈reflexive (cong (enum F) (h (idx F x))) ⟩
      enum F (act b (idx F x))
                             ≈⟨ enum-idx F _ ⟩
      enum F (idx F x) · b   ≈⟨ ·-cong (enum-idx F x) ≈ᴳrefl ⟩
      x · b                  ∎

    -- Equal vectors of images are equal at each position.
    pointwise : ∀ {a b} → tabulate (act a) ≡ tabulate (act b)
      → ∀ i → act a i ≡ act b i
    pointwise {a} {b} e i =
      trans  (sym (lookup∘tabulate (act a) i))
             (trans (cong (λ v → lookup v i) e) (lookup∘tabulate (act b) i))

  -- π(a) and π(b) are equal exactly when a and b act alike on every point.
  permutation≈⇔ : (a b : G)
    → permutation a ≈ₚ permutation b ⇔ (∀ x → x · a ≈ x · b)
  permutation≈⇔ a b =
    mk⇔  (λ e → act⇒·≈ (pointwise e)) (λ h → tabulate-cong (·≈⇒act h))
```

#### The homomorphism into Sym(n)

φ(g) is the inverse of π(g), the permutation with the two vectors of
π(g) exchanged, so its images are those of π(g⁻¹), by definition.  The
natural action of Sym(n) reads the vector of preimages, which for φ(g)
is the vector of images of π(g): so i · φ(g) is `act g i`, the action of
g on the positions.

```agda
  -- The permutation that represents g: φ(g) = π(g)⁻¹.
  represent : G → Perm (size F)
  represent g = permutation g ⁻¹ₚ

  -- Its images are those of π(g⁻¹).
  represent≈ : (g : G) → represent g ≈ₚ permutation (g ⁻¹)
  represent≈ g = refl

  -- φ(g) sends the position of x to the position of x · g⁻¹.
  represent-⟨$⟩ : (g : G) (x : Carrier)
    → represent g ⟨$⟩ idx F x ≡ idx F (x · g ⁻¹)
  represent-⟨$⟩ g = permutation-⟨$⟩ (g ⁻¹)

  -- The natural action of Sym(n), i · σ = σ⁻¹(i), at φ(g), is the action
  -- of g on the positions.
  natural-represent : (i : Fin (size F)) (g : G)
    → Action._·_ (natural (size F)) i (represent g) ≡ act g i
  natural-represent i g = lookup∘tabulate (act g) i
```

φ respects equality, φ(1) is the identity, and φ(g h) = φ(g) ∘ φ(h),
since (g h)⁻¹ = h⁻¹ g⁻¹ and π reverses products.

```agda
  -- φ respects equality ...
  represent-cong : {g h : G} → g ≈ᴳ h → represent g ≈ₚ represent h
  represent-cong g≈h = permutation-cong (⁻¹-cong g≈h)

  -- ... φ(1) is the identity ...
  represent-ε : represent ε ≈ₚ idₚ
  represent-ε = trans (permutation-cong ε⁻¹≈ε) permutation-ε

  -- ... and φ(g h) = φ(g) ∘ φ(h).
  represent-∙ : (g h : G)
    → represent (g ∙ h) ≈ₚ represent g ∘ₚ represent h
  represent-∙ g h =
    trans  (permutation-cong (⁻¹-anti-homo-∙ g h))
           (permutation-∙ (h ⁻¹) (g ⁻¹))
```

So φ is a homomorphism of G into Sym(n), in the Agda Universal Algebra
Library's sense.  The product of the group Sym(n) is opaque
(`Groups.Permutations.Symmetric`, `_∙ₛ_`), so the proof that φ preserves
it unfolds it in a block of its own, as `Groups.Permutations.Cayley`'s
does.

```agda
  -- φ as a map of setoids.
  representᶠ : Func (FiniteGroup.setoid 𝔾) (permSetoid {size F})
  representᶠ = record { to = represent ; cong = represent-cong }

  opaque
    unfolding _∙ₛ_
    -- φ(g h) = φ(g) ∙ₛ φ(h), the product of the group Sym(n).
    represent-∙ₛ :
      Homomorphisms.PreservesProduct 𝒢 (symGroup (size F)) representᶠ
    represent-∙ₛ = represent-∙

  -- The permutation representation of the action, a homomorphism into
  -- Sym(n).
  representation : hom (FiniteGroup.algebra 𝔾) (proj₁ (symGroup (size F)))
  representation =
    Homomorphisms.groupHom 𝒢 (symGroup (size F)) representᶠ represent-∙ₛ
```

#### The image

The image of φ is the set of the permutations φ(g), g in G: the
textbook's predicate.  It is a subgroup of Sym(n), since φ preserves
products, the identity and inverses; its proof steps through `∙ₛ≡∘ₚ`,
`εₛ≡idₚ` and `⁻¹ₛ≡⁻¹` and stays transparent, as
`Groups.Permutations.Cayley`'s does, so that its witnesses can be read.
Its decider searches G for a g with φ(g) = σ, comparing
vectors of images: only for a regular action can g be read off σ at one
point, as `Groups.Permutations.Cayley`'s decider reads it.

```agda
  -- The image of φ: the permutations φ(g).
  InImage : Pred (Perm (size F)) α
  InImage σ = Σ[ g ∈ G ] (represent g ≈ₚ σ)

  -- It is a subgroup of Sym(n).
  inImage-isSubgroup : IsSubgroup (symGroup (size F)) InImage
  inImage-isSubgroup = mkIsSubgroup (symGroup (size F))
    (λ σ≈τ (g , p) → g , trans p σ≈τ)
    (λ {σ} {τ} (g , p) (h , q) → g ∙ h
      , trans (represent-∙ g h)
              (trans (cong₂ _⨁_ p q) (sym (cong images (∙ₛ≡∘ₚ σ τ)))))
    (ε , trans represent-ε (sym (cong images εₛ≡idₚ)))
    (λ {σ} (g , p) → g ⁻¹
      , trans (permutation-cong (⁻¹-involutive g))
              (trans (⁻¹ₚ-cong (represent g) σ p)
                     (sym (cong images (⁻¹ₛ≡⁻¹ σ)))))

  -- Membership in the image, decided by a search of G.
  inImage? : (σ : Perm (size F)) → Dec (InImage σ)
  inImage? σ = any?  (λ g≈h p → trans (represent-cong (≈ᴳsym g≈h)) p)
                     (λ g → represent g ≟ₚ σ)

  -- The image of φ, a decidable subgroup of Sym(n): the permutation group
  -- that the action induces.
  image : DecSubgroup (symGroup (size F)) α
  image = (InImage , inImage-isSubgroup) , inImage?
```

The representation of A on the finite setoid X, with the equality that
X's enumeration decides.

```agda
-- The representation, with X's equality decided by its enumeration.
module Representation
  {α ρ ξ ℓ : Level}
  {𝔾  : FiniteGroup α ρ}
  {X  : Setoid ξ ℓ}
  (A  : Action 𝔾 X)
  (F  : FiniteSetoid X)
  = RepresentationBy A F (FiniteSetoid._≟_ F)
```
