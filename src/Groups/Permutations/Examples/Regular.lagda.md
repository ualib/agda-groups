---
layout: default
file: "src/Groups/Permutations/Examples/Regular.lagda.md"
title: "Groups.Permutations.Examples.Regular module"
date: "2026-12-23"
author: "the agda-groups development team"
---

### The two regular representations, evaluated

This is the `Groups.Permutations.Examples.Regular` module of the
agda-groups library.

It evaluates the last part of `Groups.Permutations.CosetRepresentations`,
Cayley's theorem again, on `S₃` and `V₄` (`Groups.Examples.Small`, each by its
table), in `Sym(6)` and `Sym(4)`.  In the encoding `e`, `r`, `r²`, `s`, `rs`,
`r²s` of `S₃` on 0 to 5: under right multiplication `φ(r)` is the right
translation by `r⁻¹`, `x ↦ x r²`, with the images 2, 0, 1, 4, 5, 3; under
`x · k = k⁻¹ x` it is the left translation `λ(r)` of
`Groups.Permutations.Cayley`, with the images 1, 2, 0, 4, 5, 3; and the
inversion of the points exchanges `r` and `r²` and fixes the rest, so that
conjugating the second by it gives the first.  `S₃` is not abelian, so the two
images are different subgroups of `Sym(6)`; `V₄` is abelian, so its two images
are equal.

Each check is a named definition, so that `--profile=definitions` reports its
time.  The groups compute by their tables, and no operation of `Sym(6)` or
`Sym(4)` is evaluated, so nothing here needs an `opaque` block; a lemma applied
at `S₃` or `V₄` takes its own type, `_`
(`Groups.Permutations.Examples.Representations` says why).

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.Regular where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true ; false )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F ; 4F ; 5F )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ )
open import Data.Vec.Base                using  ()
                                         renaming  ( [] to []ᵛ
                                                   ; _∷_ to infixr 5 _∷ᵛ_ )
open import Function.Bundles             using  ( Inverse ; Equivalence )
open import Relation.Binary.Definitions  using  ( Decidable )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( does ; from-yes ; from-no )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.KleinFour
                                           using  ( v4 )
open import Groups.Examples.Small.Symmetric3
                                           using  ( s3 )
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Finite.Setoid           using  ( FiniteSetoid )
open import Groups.Permutations.Actions    using  ( Action ; Equivalent
                                                  ; module Actions )
open import Groups.Permutations.CosetRepresentations
  using  ( module CosetRepresentations )
open import Groups.Permutations.Representations
                                           using  ( module RepresentationBy )
open import Groups.Permutations.Symmetric  using  ( images )
open import Groups.Subgroups.Notions       using  ( module Notions )

-- The library's own names, each taking its group, or the action, its
-- finite structure and its decider, as arguments.
open Actions               using  ( rightRegular )
open RepresentationBy      using  ( represent ; inImage? ; faithful? )
open CosetRepresentations  using  ( leftMultiplication ; rightRegular-faithful
                                  ; leftMultiplication-faithful
                                  ; rightTranslation ; represent≈leftRegular
                                  ; leftImage≐cayley ; cayleyʳ ; inversion
                                  ; represent-conjugate ; rightImage≐conjugate
                                  ; leftImage≐rightImage⇔ ; cosetAction-trivial
                                  ; leftCosetAction-trivial )
```
-->

#### S₃ on itself

```agda
module S₃-regular where

  -- The elements of S₃, enumerated as they are given ...
  F : FiniteSetoid _
  F = FiniteGroup.finite s3

  -- ... and their equality, decided by the enumeration.
  d : Decidable _
  d = FiniteSetoid._≟_ F

  -- Under x · k = k⁻¹ x, s · r = r⁻¹ s = r²s.
  left-action : Action._·_ (leftMultiplication s3) 3F 1F ≡ 5F
  left-action = refl

  -- φ(r) under right multiplication, φ(r) under x · k = k⁻¹ x, and the
  -- inversion of the points.
  vectors :  images (represent (rightRegular s3) F d 1F)
             ∷ images (represent (leftMultiplication s3) F d 1F)
             ∷ images (inversion s3) ∷ []
             ≡ (2F ∷ᵛ 0F ∷ᵛ 1F ∷ᵛ 4F ∷ᵛ 5F ∷ᵛ 3F ∷ᵛ []ᵛ)
             ∷ (1F ∷ᵛ 2F ∷ᵛ 0F ∷ᵛ 4F ∷ᵛ 5F ∷ᵛ 3F ∷ᵛ []ᵛ)
             ∷ (0F ∷ᵛ 2F ∷ᵛ 1F ∷ᵛ 3F ∷ᵛ 4F ∷ᵛ 5F ∷ᵛ []ᵛ) ∷ []
  vectors = refl

  -- Both actions are faithful, as a search decides; the right translation
  -- by r⁻¹ is in the image of right multiplication, and the left
  -- translation by r is not.
  decisions :  does (faithful? (rightRegular s3) F d)
               ∷ does (faithful? (leftMultiplication s3) F d)
               ∷ does (inImage?  (rightRegular s3) F d
                                 (represent (rightRegular s3) F d 1F))
               ∷ does (inImage?  (rightRegular s3) F d
                                 (represent (leftMultiplication s3) F d 1F))
               ∷ [] ≡ true ∷ true ∷ true ∷ false ∷ []
  decisions = refl
```

The lemmas, at `S₃`: faithfulness by the theorems; the right translation at the
position of `s`; `φ(r)` as the left translation of Cayley's theorem, and that
image as Cayley's; Cayley's theorem by right translations; and the conjugacy of
the two images by the inversion.

```agda
  -- Right multiplication is faithful ...
  faithfulʳ : _
  faithfulʳ = λ {g} → rightRegular-faithful s3 {g}

  -- ... and so is x · k = k⁻¹ x.
  faithfulˡ : _
  faithfulˡ = λ {g} → leftMultiplication-faithful s3 {g}

  -- φ(r) sends the position of s to that of s r⁻¹.
  translation : _
  translation = rightTranslation s3 1F 3F

  -- Under x · k = k⁻¹ x, φ(r) is Cayley's λ(r) ...
  cayley-λ : _
  cayley-λ = represent≈leftRegular s3 1F

  -- ... so it lies in Cayley's image ...
  in-cayley : _
  in-cayley =
    proj₁ (leftImage≐cayley s3) {represent (leftMultiplication s3) F d 1F}
      (1F , refl)

  -- ... and back.
  from-cayley : _
  from-cayley =
    proj₂ (leftImage≐cayley s3) {represent (leftMultiplication s3) F d 1F}
      in-cayley

  -- S₃ is isomorphic to its group of right translations.
  cayley-right : _
  cayley-right = cayleyʳ s3

  -- φ(r) for right multiplication is the conjugate of λ(r) by the
  -- inversion ...
  conjugate : _
  conjugate = represent-conjugate s3 1F

  -- ... so it lies in the conjugate of the other image ...
  in-conjugate : _
  in-conjugate =
    proj₁ (rightImage≐conjugate s3) {represent (rightRegular s3) F d 1F}
      (1F , refl)

  -- ... and back.
  from-conjugate : _
  from-conjugate =
    proj₂ (rightImage≐conjugate s3) {represent (rightRegular s3) F d 1F}
      in-conjugate
```

`S₃` is not abelian, which a search decides, so its two images are not equal;
and the regular actions are the coset actions of the trivial subgroup, the
identity map being the equivalence.

```agda
  -- The two images of S₃ are different subgroups of Sym(6).
  not-equal : _
  not-equal = λ eq →
    from-no (Notions.isAbelian? s3)
            (Equivalence.to (leftImage≐rightImage⇔ s3) eq)

  -- Right multiplication is the action on the right cosets of 1 ...
  on-cosets : _
  on-cosets = cosetAction-trivial s3

  -- ... by the identity map ...
  identity-map : Inverse.to (Equivalent.bijection on-cosets) 1F ≡ 1F
  identity-map = refl

  -- ... and x · k = k⁻¹ x is the action on the left cosets of 1.
  on-left-cosets : _
  on-left-cosets = leftCosetAction-trivial s3
```

#### V₄ on itself

`V₄` is abelian, so the right translations are the left translations: the two
images are equal.  The other half of the criterion gives that `V₄` is abelian
back, from the equality of the images.

```agda
module V₄-regular where

  -- The two images of V₄ are one subgroup of Sym(4).
  equal : _
  equal = Equivalence.from  (leftImage≐rightImage⇔ v4)
                            (from-yes (Notions.isAbelian? v4))

  -- And from the equality of the two images, V₄ is abelian again.
  abelian : _
  abelian = Equivalence.to (leftImage≐rightImage⇔ v4) equal
```
