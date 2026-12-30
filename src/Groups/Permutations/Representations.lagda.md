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

Let a finite group `G` act on a finite setoid `X` with `n` points
(`Groups.Permutations.Actions`, `x · g`, a right action).  Each `g` in `G` gives
a permutation of `X`, `x ↦ x · g`, with `x ↦ x · g⁻¹` as its inverse, and `g ↦`
that permutation is a homomorphism of `G` into the symmetric group on `X`, the
*permutation representation* of the action (Dixon and Mortimer, *Permutation
Groups*, § 1.3; Aschbacher, § 5; Isaacs, Chapter 1; Kurzweil and Stellmacher,
§ 3.1; Rotman 3.18, for left actions).  Its image is a group of permutations,
*the permutation group induced on `X` by `G`* (Cameron, *Permutation Groups*,
§ 1.2), and its kernel is the *kernel of the action*, the elements that fix
every point.  The action is *faithful* when the kernel is trivial, and then `G`
is isomorphic to the image (Dixon and Mortimer, § 1.3; Cameron, § 1.2;
Aschbacher, § 4).

Here the points are read through `X`'s enumeration `e`, so the symmetric group
is `Sym(n)` of `Groups.Permutations.Symmetric`, on the positions `Fin n`, and
the module gives the following:

+  **the permutation of an element**: `π(g)` sends the position `i` to the
   position of `e(i) · g`, the operation `g` of `Groups.Permutations.Actions`'
   `toRightAction`, and it is stored with `π(g⁻¹)` as its inverse;
+  **the homomorphism**: `φ(g) = π(g)⁻¹`, whose images are those of `π(g⁻¹)`.
   Dixon and Mortimer, Cameron, Aschbacher, Isaacs, Kurzweil and Stellmacher,
   and Rose write permutations on the right and compose them from left to right,
   so that `g ↦ π(g)` is their homomorphism.  The product of `Sym(n)` applies
   its right factor first, so there `π(g h) = π(h) ∘ π(g)`, since `g h` acts by
   `g` first, and the homomorphism is `g ↦ π(g)⁻¹`, as it is wherever an action
   on one side is read on the other.  Rotman's G-sets are left actions; the
   footnote to their definition (p. 55) makes a left G-set of a right one by
   `g x = x g⁻¹`, and `φ` is the homomorphism of his Theorem 3.18 for that
   G-set.  Kurzweil and Stellmacher (after 3.1.1) read the left multiplication
   of the left cosets as a right action the same way, by `gU ↦ x⁻¹gU`.  The
   natural action of `Sym(n)` on `Fin n` is `i · σ = σ⁻¹(i)`, for the same
   reason, so that `i · φ(g)` is `π(g)` at `i`: the action of `G` on the
   positions;
+  **the image**, the set of the `φ(g)`, a decidable subgroup of `Sym(n)`,
   decided by a search of `G` that compares vectors of images;
+  **the kernel**, a normal decidable subgroup of `G`, decided at the enumerated
   points; it is the intersection of the point stabilizers (Rose, *A Course on
   Group Theory*, 4.9), and it is the kernel of `φ`;
+  **the order of the image**: `g` and `h` have one image exactly when they lie
   in one right coset of the kernel `K`, so the right cosets of `K` are in
   bijection with the image, `|image| = |G : K|`, and by Lagrange's theorem
   `|G| = |image| |K|`;
+  **the first isomorphism theorem for `φ`**: `G/K` is isomorphic to the image
   (Kurzweil and Stellmacher, § 3.1, p. 56; Dixon and Mortimer, § 1.6, for the
   action on an invariant subset), with `G/K` the quotient group of
   `Groups.Homomorphisms.Quotients`; and so is `G/N` for every normal decidable
   subgroup `N` with the elements of `K`, the form to state at a concrete group;
+  **faithful actions**: faithfulness is decided, it is the Agda Universal
   Algebra Library's `Faithful` for the action on the positions, and for a
   faithful action `φ` is one-to-one, `G` is isomorphic to the image, and the
   image has the order of `G`.

`Groups.Permutations.Cayley` is the case of `G` acting on itself by left
translations, with an image decided without a search;
`Groups.Permutations.CosetRepresentations` relates the two, and applies this
module to `G` acting on the cosets of a subgroup.  `Groups.Permutations.Induced`
compares the action of `G` on `X` with the natural action of the image.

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
                                                  ; εₛ ; _⁻¹ₛ ; εₛ≡idₚ )
                                           renaming ( setoid to permSetoid
                                                    ; _≈_ to _≈ₚ_
                                                    ; _≟_ to _≟ₚ_
                                                    ; _⁻¹ to _⁻¹ₚ
                                                    ; ⁻¹-cong to ⁻¹ₚ-cong )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Cosets        using  ( module Cosets )
open import Groups.Subgroups.Group         using  ( module AsGroup )

private variable α ρ ξ ℓ : Level

open FiniteSetoid using ( size ; enum ; idx ; enum-idx ; idx-cong )
open Func using () renaming ( to to _⟨$⟩ᶠ_ )
```
-->

Everything below is about one action `A` of a finite group `𝔾` on a finite
setoid `X`, in two modules.  `RepresentationOf A F` holds what asks no decision
of `X`'s equality: `π`, `φ`, the homomorphism, the image and the map of `G` onto
it.  `RepresentationBy A F _≟_` takes a decision procedure `_≟_` for `X`'s
equality besides, as `Groups.Permutations.Orbits`' `OrbitsBy` does; it opens
`RepresentationOf A F` publicly, as `OrbitsBy` opens `Stabilizers`, and adds
what asks the decider or rests on it: the kernel as a decidable subgroup, the
orders, the quotient and faithful actions.  So the image, and the group it is
taken as, do not depend on the decider: `RepresentationBy.image A F d` is
`RepresentationOf.image A F`, whatever `d` is.  The module `Representation A F`,
at the end, is `RepresentationBy` with the equality that `X`'s enumeration
decides; for a coset space a cheaper decider than the enumeration's is at hand
(`Groups.Permutations.Actions`' `sameRightCoset?`).

<!--
```agda
module RepresentationOf
  {𝔾  : FiniteGroup α ρ}
  {X  : Setoid ξ ℓ}
  (A  : Action 𝔾 X)
  (F  : FiniteSetoid X)
  where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using ( any? ) renaming ( Carrier to G )
  open Setoid (FiniteGroup.setoid 𝔾)
                      using () renaming  ( _≈_ to _≈ᴳ_ ; refl to ≈ᴳrefl
                                         ; sym to ≈ᴳsym )
  open Group-Op 𝒢     using ( _∙_ ; ε ; _⁻¹ ; ⁻¹-cong )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ
                      using ( ε⁻¹≈ε ; ⁻¹-involutive ; ⁻¹-anti-homo-∙ )
  open Action A       using ( _·_ ; ·-cong )
  open Setoid X       using ( Carrier ; _≈_ )
                      renaming ( reflexive to ≈reflexive )
  open RightAction (toRightAction A F)
                      using  ( act ; act-cong ; act-ε ; act-∙ ; act-invˡ
                             ; act-invʳ )
  open AsGroup (Sym (size F))
                      using ( asGroup )
  open ≈-Reasoning X  using ( begin_ ; step-≈-⟩ ; step-≈-⟨ ; _∎ )
```
-->

#### The permutation of an element

`toRightAction A F` reads the action on the positions of `X`'s enumeration:
`act g i` is the position of `e(i) · g`.  `π(g)` is that map, stored as a
permutation of `Fin n`: its images are `act g`, and the images of its inverse
are `act (g ⁻¹)`, the two composing to the identity by the Agda Universal
Algebra Library's `act-invʳ` and `act-invˡ`.  It is
`Groups.Permutations.Symmetric`'s `tabulateₚ` of the bijection that the two maps
give, by `refl`, and it is written out here for what the other spelling costs:
defined through `tabulateₚ` and agda-stdlib's `permutation`, the probes at the
induced group (`probes/Scratch/Induced.agda`) took up to 40% longer (`a⁻¹b`
116 ms against 83, `∼-congˡ` 3.0 s against 2.6; 2026-12-23, the least of three
passes each).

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

`π` respects equality, `π(1)` is the identity, and `π(g h) = π(h) ∘ π(g)`: the
product of `Sym(n)` applies its right factor first, and `g h` acts by `g` first,
by the law of a right action.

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

`φ(g)` is the inverse of `π(g)`, the permutation with the two vectors of `π(g)`
exchanged, so its images are those of `π(g⁻¹)`, by definition.  The natural
action of `Sym(n)` reads the vector of preimages, which for `φ(g)` is the vector
of images of `π(g)`: so `i · φ(g)` is `act g i`, the action of `g` on the
positions.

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

`φ` respects equality, `φ(1)` is the identity, and `φ(g h) = φ(g) ∘ φ(h)`, since
`(g h)⁻¹ = h⁻¹ g⁻¹` and `π` reverses products.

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

So `φ` is a homomorphism of `G` into `Sym(n)`, in the Agda Universal Algebra
Library's sense.  The product of the group `Sym(n)` is opaque
(`Groups.Permutations.Symmetric`, `_∙ₛ_`), so the lemmas that read it unfold it
in three blocks of their own, as `Groups.Permutations.Cayley`'s do: that `φ`
preserves it, here; the three closure laws of the image; and that `g ↦ φ(g)`
preserves the product of the image, below.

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

The image of `φ` is the set of the permutations `φ(g)`, `g` in `G`: the
textbook's predicate.  It is a subgroup of `Sym(n)`, since `φ` preserves
products, the identity and inverses.  A member of the image is a pair of a
witness `g` and the equation `φ(g) = σ`, and the image is taken as a group
below, whose elements carry those pairs: so the witness of a product is the
product of the witnesses, transparent, since it is read below, and the equation
of a product is one opaque lemma applied to the equations of the factors.  With
the equations written out (a chain of `trans` and `cong` through `∙ₛ≡∘ₚ`), Agda
compared two spellings of `a⁻¹b` in the image by the chains, and gave no answer
in a minute (`probes/README.md`); with a name for each law it compares the
elements.  Its decider searches `G` for a `g` with `φ(g) = σ`, comparing vectors
of images: only for a regular action can `g` be read off `σ` at one point, as
`Groups.Permutations.Cayley`'s decider reads it.

```agda
  -- The image of φ: the permutations φ(g).
  InImage : Pred (Perm (size F)) α
  InImage σ = Σ[ g ∈ G ] (represent g ≈ₚ σ)

  private opaque
    unfolding _∙ₛ_
    -- The image's three laws, in the operations of the group Sym(n): the
    -- equation of a product ...
    image-∙ : (σ τ : Perm (size F)) (g h : G)
      → represent g ≈ₚ σ → represent h ≈ₚ τ → represent (g ∙ h) ≈ₚ σ ∙ₛ τ
    image-∙ σ τ g h p q = trans (represent-∙ g h) (cong₂ _⨁_ p q)

    -- ... of the identity ...
    image-ε : represent ε ≈ₚ εₛ
    image-ε = represent-ε

    -- ... and of an inverse.
    image-⁻¹ : (σ : Perm (size F)) (g : G)
      → represent g ≈ₚ σ → represent (g ⁻¹) ≈ₚ σ ⁻¹ₛ
    image-⁻¹ σ g p =
      trans (permutation-cong (⁻¹-involutive g)) (⁻¹ₚ-cong (represent g) σ p)

  -- It is a subgroup of Sym(n).
  inImage-isSubgroup : IsSubgroup (symGroup (size F)) InImage
  inImage-isSubgroup = mkIsSubgroup (symGroup (size F))
    (λ σ≈τ (g , p) → g , trans p σ≈τ)
    (λ {σ} {τ} (g , p) (h , q) → g ∙ h , image-∙ σ τ g h p q)
    (ε , image-ε)
    (λ {σ} (g , p) → g ⁻¹ , image-⁻¹ σ g p)

  -- Membership in the image, decided by a search of G.
  inImage? : (σ : Perm (size F)) → Dec (InImage σ)
  inImage? σ = any?  (λ g≈h p → trans (represent-cong (≈ᴳsym g≈h)) p)
                     (λ g → represent g ≟ₚ σ)

  -- The image of φ, a decidable subgroup of Sym(n): the permutation group
  -- that the action induces.
  image : DecSubgroup (symGroup (size F)) α
  image = (InImage , inImage-isSubgroup) , inImage?
```

#### The map onto the image

The image is a group (`Groups.Subgroups.Group`), and `g ↦ φ(g)` is a
homomorphism of `G` onto it: `g` goes to the triple `(φ(g), g, refl)`, and an
element `(σ, g, p)` of the image is the image of its witness `g`.

```agda
  -- g goes to φ(g), an element of the image.
  toImage : Func (FiniteGroup.setoid 𝔾) 𝔻[ proj₁ (asGroup image) ]
  toImage = record  { to = λ g → represent g , g , refl
                    ; cong = represent-cong }

  opaque
    unfolding _∙ₛ_
    -- g ↦ φ(g) preserves the product of the image, taken as a group.
    toImage-∙ : Homomorphisms.PreservesProduct 𝒢 (asGroup image) toImage
    toImage-∙ = represent-∙

  -- It is onto the image ...
  toImage-onto : IsSurjective toImage
  toImage-onto {u} = eq (proj₁ (proj₂ u)) (sym (proj₂ (proj₂ u)))

  -- ... so it is a homomorphism of G onto the image.
  toImage-epi : epi (FiniteGroup.algebra 𝔾) (proj₁ (asGroup image))
  toImage-epi = toImage , record
    { isHom         = proj₂ (Homomorphisms.groupHom  𝒢 (asGroup image) toImage
                                                     toImage-∙)
    ; isSurjective  = λ {u} → toImage-onto {u}
    }
```

The rest is about the same action with a decision procedure `_≟_` for `X`'s
equality, the third parameter of `RepresentationBy`.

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

  open FiniteGroup 𝔾  using ( order ) renaming ( Carrier to G )
  open Setoid (FiniteGroup.setoid 𝔾)
                      using () renaming ( refl to ≈ᴳrefl ; sym to ≈ᴳsym )
  open Group-Op 𝒢     using ( _∙_ ; ε ; _⁻¹ )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ
                      using ( ⁻¹-involutive ; x∙y⁻¹≈ε⇒x≈y )
  open Conjugate 𝒢    using ( IsNormal )
  open Subgroups 𝔾    using  ( set ; trivial ; ∣_∣ ; _⊆?_ ; H≐K⇒∣H∣≡∣K∣
                             ; ∣trivial∣≡1 )
  open Cosets 𝔾       using  ( rightCosetSetoid ; rightCosets ; indexʳ ; index
                             ; index≡indexʳ ; lagrangeʳ )
  open Action A       using ( _·_ ; ·-cong ; ·-ε ; ·-∙ ; ·-⁻¹ ; ⁻¹-· )
  open Setoid X       using ( _≈_ )
                      renaming ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans )
  open FiniteSetoid F using () renaming ( all? to allˣ? )
  open RightAction (toRightAction A F)
                      using ( act-ε )
  open Stabilizers A _≟_  using ( stabilizer ; stabilizer-· )
  open Subgroups (Sym (size F))
                      using () renaming ( subset to subsetˢ ; ∣_∣ to ∣_∣ˢ )
  open Counting (FiniteGroup.finite (Sym (size F)))
                      using () renaming ( finite to finiteˢ )
  open AsGroup (Sym (size F))
                      using ( asGroup )
  open ≈-Reasoning X  using ( begin_ ; step-≈-⟩ ; step-≈-⟨ ; _∎ )

  open RepresentationOf A F public
```
-->

#### The kernel

The kernel of the action is the set of the `g` that fix every point (Isaacs,
p. 2: "the set of elements `g ∈ G` that act trivially on `Ω`").  It is a
subgroup by the action's laws, decided at the enumerated points by `X`'s
equality, and it is the intersection of the point stabilizers (Rose 4.9), by
definition: `g` is in `G_x` when `x · g ≈ x`.

```agda
  -- g fixes every point.
  Fixes : Pred G (ξ ⊔ ℓ)
  Fixes g = ∀ x → x · g ≈ x

  -- The elements that fix every point form a subgroup.
  fixes-isSubgroup : IsSubgroup 𝒢 Fixes
  fixes-isSubgroup = mkIsSubgroup 𝒢
    (λ g≈h f x → ≈trans (·-cong ≈refl (≈ᴳsym g≈h)) (f x))
    (λ {g} {h} p q x → ≈trans (·-∙ x g h) (≈trans (·-cong (p x) ≈ᴳrefl) (q x)))
    ·-ε
    (λ {g} p x → ≈trans (·-cong (≈sym (p x)) ≈ᴳrefl) (·-⁻¹ x g))

  -- Whether g fixes every point, decided at the enumerated points.
  fixes? : (g : G) → Dec (Fixes g)
  fixes? g = allˣ?  (λ x≈y p → ≈trans (·-cong (≈sym x≈y) ≈ᴳrefl) (≈trans p x≈y))
                    (λ x → (x · g) ≟ x)

  -- The kernel of the action.
  kernel : DecSubgroup 𝒢 (ξ ⊔ ℓ)
  kernel = (Fixes , fixes-isSubgroup) , fixes?

  -- It is the intersection of the point stabilizers (Rose 4.9).
  kernel⇔stabilizers : (g : G)
    → g ∈ set kernel ⇔ (∀ x → g ∈ set (stabilizer x))
  kernel⇔stabilizers g = mk⇔ id id
```

The kernel is normal: an element `k` of the kernel fixes `x · g`, so `g k g⁻¹`
fixes `x`, which is `Groups.Permutations.Orbits`' `stabilizer-·` (the stabilizer
of `x · g` is the conjugate of the stabilizer of `x`; Aschbacher (5.6)) at each
point.  And it is the kernel of `φ`, the set of the `g` with `φ(g)` the identity
of `Sym(n)`, since `φ(g)` is the identity exactly when `g⁻¹` acts as 1 does.

```agda
  -- The kernel is normal.
  kernel-normal : IsNormal (set kernel)
  kernel-normal g {k} f x = proj₁ (stabilizer-· x g) {k} (f (x · g))

  private
    open IsSubgroup fixes-isSubgroup
      using () renaming  ( respects to K-respects ; ε-closed to K-ε
                         ; ⁻¹-closed to K-⁻¹ )

    -- g acts as 1 does exactly when g fixes every point.
    ε-step : ∀ {g} → (∀ x → x · g ≈ x · ε) ⇔ Fixes g
    ε-step = mk⇔  (λ h x → ≈trans (h x) (·-ε x))
                  (λ f x → ≈trans (f x) (≈sym (·-ε x)))

    -- g fixes every point exactly when g⁻¹ does.
    ⁻¹-step : ∀ {g} → Fixes (g ⁻¹) ⇔ Fixes g
    ⁻¹-step {g} = mk⇔  (λ f → K-respects (⁻¹-involutive g) (K-⁻¹ f)) K-⁻¹

  -- The kernel of the action is the kernel of φ: g fixes every point
  -- exactly when φ(g) is the identity of Sym(n).
  kernel⇔represent : (g : G) → g ∈ set kernel ⇔ represent g ≈ₚ εₛ
  kernel⇔represent g = mk⇔ to from
    where
    to : Fixes g → represent g ≈ₚ εₛ
    to f = trans
      (Equivalence.from (permutation≈⇔ (g ⁻¹) ε)
        (Equivalence.from ε-step (Equivalence.from ⁻¹-step f)))
      (trans permutation-ε (sym (cong images εₛ≡idₚ)))

    from : represent g ≈ₚ εₛ → Fixes g
    from e = Equivalence.to ⁻¹-step (Equivalence.to ε-step
      (Equivalence.to (permutation≈⇔ (g ⁻¹) ε)
        (trans e (trans (cong images εₛ≡idₚ) (sym permutation-ε)))))
```

`φ(g) = φ(h)` exactly when `g` and `h` lie in one right coset of the kernel,
that is, when `g h⁻¹` fixes every point: `x · g⁻¹ ≈ x · h⁻¹` for every `x` says
that `(x · g) · h⁻¹ ≈ x` for every `x`.

```agda
  -- g and h have one image exactly when they lie in one right coset of
  -- the kernel.
  represent≈⇔ : (g h : G)
    → represent g ≈ₚ represent h ⇔ g ∙ h ⁻¹ ∈ set kernel
  represent≈⇔ g h = mk⇔ (λ e → to (Equivalence.to (permutation≈⇔ _ _) e))
                        (λ f → Equivalence.from (permutation≈⇔ _ _) (from f))
    where
    to : (∀ x → x · g ⁻¹ ≈ x · h ⁻¹) → Fixes (g ∙ h ⁻¹)
    to e x = begin
      x · (g ∙ h ⁻¹)    ≈⟨ ·-∙ x g (h ⁻¹) ⟩
      x · g · h ⁻¹      ≈⟨ e (x · g) ⟨
      x · g · g ⁻¹      ≈⟨ ·-⁻¹ x g ⟩
      x                 ∎

    from : Fixes (g ∙ h ⁻¹) → ∀ x → x · g ⁻¹ ≈ x · h ⁻¹
    from f x = begin
      x · g ⁻¹                  ≈⟨ f (x · g ⁻¹) ⟨
      x · g ⁻¹ · (g ∙ h ⁻¹)     ≈⟨ ·-∙ (x · g ⁻¹) g (h ⁻¹) ⟩
      x · g ⁻¹ · g · h ⁻¹       ≈⟨ ·-cong (⁻¹-· x g) ≈ᴳrefl ⟩
      x · h ⁻¹                  ∎
```

#### The order of the image

So `K g ↦ φ(g)` is a bijection of the right coset space of the kernel `K` with
the image; its inverse sends a member `(σ, g, p)` of the image, with its witness
`g`, to the coset of `g`.  The image has as many elements as `K` has right
cosets, `|image| = |G : K|`, and by Lagrange's theorem `|G| = |image| |K|`: the
order of the image is `|G|` divided by the order of the kernel, stated without
the division.

```agda
  -- K g ↦ φ(g), a bijection of the right cosets of the kernel with the
  -- image.
  cosets↔image : Inverse (rightCosetSetoid kernel) (subsetoid (subsetˢ image))
  cosets↔image = record
    { to         = λ g → represent g , g , refl
    ; from       = λ u → proj₁ (proj₂ u)
    ; to-cong    = λ {g} {h} → Equivalence.from (represent≈⇔ g h)
    ; from-cong  = λ {u} {v} e
                   → Equivalence.to (represent≈⇔ _ _)
                       (trans  (proj₂ (proj₂ u))
                               (trans e (sym (proj₂ (proj₂ v)))))
    ; inverse    =
        (λ {u} {g} g∼ → trans  (Equivalence.from (represent≈⇔ g _) g∼)
                               (proj₂ (proj₂ u))) ,
        (λ {g} {u} e → Equivalence.to (represent≈⇔ _ g)
                         (trans (proj₂ (proj₂ u)) e))
    }

  -- The image has as many elements as the kernel has right cosets ...
  ∣image∣≡indexʳ : ∣ image ∣ˢ ≡ indexʳ kernel
  ∣image∣≡indexʳ =
    sym (inverse⇒≡ (rightCosets kernel) (finiteˢ (subsetˢ image)) cosets↔image)

  -- ... which is the index of the kernel ...
  ∣image∣≡index : ∣ image ∣ˢ ≡ index kernel
  ∣image∣≡index = trans ∣image∣≡indexʳ (sym (index≡indexʳ kernel))

  -- ... so |G| = |image| |kernel| ...
  ∣G∣≡∣image∣*∣kernel∣ : order ≡ ∣ image ∣ˢ * ∣ kernel ∣
  ∣G∣≡∣image∣*∣kernel∣ =
    trans (lagrangeʳ kernel) (cong (_* ∣ kernel ∣) (sym ∣image∣≡indexʳ))

  -- ... and the order of the image divides the order of G.
  ∣image∣∣∣G∣ : ∣ image ∣ˢ ∣ order
  ∣image∣∣∣G∣ = divides ∣ kernel ∣
    (trans ∣G∣≡∣image∣*∣kernel∣ (*-comm ∣ image ∣ˢ ∣ kernel ∣))
```

#### G modulo the kernel is isomorphic to the image

`g ↦ φ(g)`, the map of `G` onto the image above, respects the congruence of the
kernel `K`, and an element `(σ, g, p)` of the image goes back to the coset of
`g`; so the quotient group `G/K` of `Groups.Homomorphisms.Quotients` is
isomorphic to the image: the first isomorphism theorem for `φ` (Kurzweil and
Stellmacher, § 3.1, p. 56: "`G/Ker π` is isomorphic to a subgroup of `S_Ω`").
The quotient is that module's, by a normal decidable subgroup: its elements are
enumerated, and its order is the index.  The Agda Universal Algebra Library has
the first isomorphism theorem for algebras (`Setoid.Homomorphisms.Noether`,
`FirstIsoTheorem`), which applies to the map of `G` onto the image
(`toImage-epi`) and gives an isomorphism with the image of that library's
`kerquo`, the quotient of `G` by the kernel congruence of the map, `g` and `h`
related when `φ(g) = φ(h)`.  That congruence relates the pairs that the
congruence of `K` relates (`represent≈⇔`), but the two quotients are different
terms, so the isomorphism here is proved for the quotient group, not taken from
there.

It is proved for every normal decidable subgroup `N` with the elements of the
kernel (`≐kernel⇒quotient≅image`), and `quotient≅image` is the case `N = K`.
The general form is the one to state at a concrete group: at `Sym(3)` on the
cosets of a subgroup, `quotient≅image` took the type `_`, or a written type that
gives the level of the kernel at the quotient, and the general form took a
written type as it stands.  `Groups.Permutations.CosetRepresentations` ("How the
statements are spelled") has the measurements.

```agda
  private
    variable ℓ′ : Level

    -- The algebra of the image, as a group.
    𝑰 : Algebra α 0ℓ
    𝑰 = proj₁ (asGroup image)

  -- G/N is isomorphic to the image, for every normal decidable subgroup N
  -- with the elements of the kernel ...
  ≐kernel⇒quotient≅image : (N : DecSubgroup 𝒢 ℓ′) (N◁G : IsNormal (set N))
    → set N ≐ set kernel → Quotients.quotientAlgebra 𝔾 N N◁G ≅ 𝑰
  ≐kernel⇒quotient≅image N N◁G (N⊆K , K⊆N) =
    Isomorphisms.groupIso (Quotients.quotientGroup 𝔾 N N◁G) (asGroup image)
      (record  { to = toImage ⟨$⟩ᶠ_
               ; cong = λ {g} {h} m
                        → Equivalence.from (represent≈⇔ g h) (N⊆K m) })
      (record  { to = λ u → proj₁ (proj₂ u)
               ; cong = λ {u} {v} e
                        → K⊆N (Inverse.from-cong cosets↔image {u} {v} e) })
      toImage-∙
      (λ u → proj₂ (proj₂ u))
      (λ g → Setoid.refl (rightCosetSetoid N) {g})

  -- ... and so the first isomorphism theorem for φ: G/K is isomorphic to
  -- the image, K the kernel.
  quotient≅image :
    Quotients.quotientAlgebra 𝔾 kernel kernel-normal ≅ 𝑰
  quotient≅image = ≐kernel⇒quotient≅image kernel kernel-normal (id , id)
```

#### Faithful actions

The action is *faithful* when its kernel is trivial: an element that
fixes every point is 1 (Dixon and Mortimer, § 1.3; Cameron, § 1.2;
Isaacs, p. 2).  It is decided as an inclusion of subgroups, and it is
the Agda Universal Algebra Library's `Faithful` for the action on the
positions, since an element fixes every point exactly when it fixes
every position.

```agda
  -- The action is faithful: its kernel is trivial.
  Faithful : Type (α ⊔ ρ ⊔ ξ ⊔ ℓ)
  Faithful = set kernel ⊆ set trivial

  -- Faithfulness is decidable.
  faithful? : Dec Faithful
  faithful? = kernel ⊆? trivial

  -- It is agda-algebras' faithfulness of the action on the positions.
  faithful⇔ : Faithful ⇔ RightAction.Faithful (toRightAction A F)
  faithful⇔ = mk⇔
    (λ f {g} h → f {g} (Equivalence.to ε-step
       (Equivalence.to (permutation≈⇔ g ε)
         (tabulate-cong λ i → trans (h i) (sym (act-ε i))))))
    (λ f {g} p → f {g} (λ i →
       trans  (idx-cong F (Equivalence.from ε-step p (enum F i)))
              (act-ε i)))
```

For a faithful action `φ` is one-to-one, since `φ(g) = φ(h)` puts `g h⁻¹` in the
kernel; so `φ` is a monomorphism, `G` is isomorphic to its image (Dixon and
Mortimer, § 1.3: "when the action is faithful, the image `Im ρ` is isomorphic to
`G`"; Aschbacher, § 4), `g` going to `φ(g)` and `(σ, g, p)` back to `g`, and the
image has the order of `G`.

```agda
  module _ (faithful : Faithful) where

    -- φ is one-to-one ...
    represent-injective : IsInjective representᶠ
    represent-injective {g} {h} e =
      x∙y⁻¹≈ε⇒x≈y g h (faithful (Equivalence.to (represent≈⇔ g h) e))

    -- ... so the representation is a monomorphism ...
    representation-mon : mon (FiniteGroup.algebra 𝔾) (proj₁ (symGroup (size F)))
    representation-mon =
      Homomorphisms.groupMon  𝒢 (symGroup (size F)) representᶠ represent-∙ₛ
                              represent-injective

    -- ... G is isomorphic to the image ...
    faithful⇒≅ : FiniteGroup.algebra 𝔾 ≅ 𝑰
    faithful⇒≅ = Isomorphisms.groupIso 𝒢 (asGroup image) toImage
      (record  { to = λ u → proj₁ (proj₂ u)
               ; cong = λ {u} {v} e → represent-injective
                   (trans  (proj₂ (proj₂ u))
                           (trans e (sym (proj₂ (proj₂ v))))) })
      toImage-∙
      (λ u → proj₂ (proj₂ u))
      (λ _ → ≈ᴳrefl)

    -- ... and the image has the order of G.
    faithful⇒∣image∣≡∣G∣ : ∣ image ∣ˢ ≡ order
    faithful⇒∣image∣≡∣G∣ =
      trans  (sym (*-identityʳ ∣ image ∣ˢ))
             (trans (cong (∣ image ∣ˢ *_) (sym ∣kernel∣≡1))
                    (sym ∣G∣≡∣image∣*∣kernel∣))
      where
      ∣kernel∣≡1 : ∣ kernel ∣ ≡ 1
      ∣kernel∣≡1 =
        trans  (H≐K⇒∣H∣≡∣K∣ kernel trivial
                 (faithful , λ g≈ε → K-respects (≈ᴳsym g≈ε) K-ε))
               ∣trivial∣≡1
```

The representation of `A` on the finite setoid `X`, with the equality that `X`'s
enumeration decides.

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
