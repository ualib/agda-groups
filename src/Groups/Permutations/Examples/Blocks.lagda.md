---
layout: default
file: "src/Groups/Permutations/Examples/Blocks.lagda.md"
title: "Groups.Permutations.Examples.Blocks module"
date: "2026-12-04"
author: "the agda-groups development team"
---

### The square's symmetries, evaluated

This is the `Groups.Permutations.Examples.Blocks` module of the
agda-groups library.

It evaluates the congruences and blocks of
`Groups.Permutations.Primitivity` on the dihedral group of order 8,
D₄ = ⟨(0 1 2 3), (0 2)⟩ in Sym(4), acting on the vertices 0, 1, 2, 3 of
a square, in that cyclic order (Sym(4)'s natural action, restricted).
The diagonals {0, 2} and {1, 3} are the classes of a congruence, so D₄ is
imprimitive.  The congruence is built as Aschbacher (5.18)(2) builds it:
H, the stabilizer of the diagonal {0, 2} (`Groups.Permutations.Pairs`'
`pairStabilizer`), of order 4, holds G₀ = {1, (1 3)}, and the orbit 0H =
{0, 2} is a block, whose translates are the diagonals.  Each check is a
named definition, so that `--profile=definitions` reports its time.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.Blocks where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true ; false )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F )
open import Data.Fin.Properties          using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.List.Base               using  ( [] ; _∷_ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ ; _×_ )
open import Data.Sum.Base                using  ( inj₁ ; inj₂ ; [_,_]′ )
open import Data.Vec.Base                using  ()
                                         renaming  ( [] to []ᵛ
                                                   ; _∷_ to infixr 5 _∷ᵛ_ )
open import Function.Bundles             using  ( Equivalence )
open import Level                        using  ( 0ℓ )
                                         renaming ( suc to lsuc )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Binary.Structures   using  ( IsEquivalence )
open import Relation.Nullary.Decidable   using  ( does ; from-yes ; from-no )
open import Relation.Nullary.Negation    using  ( ¬_ )
open import Relation.Unary               using  ( _∈_ ; _⊆_ ; _≐_ )

-- Imports from agda-groups ----------------------------------------------------
open import Classical.Structures.Group.Subgroups
                                           using  ( DecSubgroup )
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Finite.Setoid           using  ( FiniteSetoid ; Finᶠ )
open import Groups.Finite.Subset           using  ( DecSubset
                                                  ; module Counting )
open import Groups.Permutations.Actions    using  ( Action ; natural
                                                  ; module Actions )
open import Groups.Permutations.Orbits     using  ( module OrbitsBy )
open import Groups.Permutations.Pairs      using  ( module Pairs )
open import Groups.Permutations.Primitivity
                                           using  ( module Primitivity )
open import Groups.Permutations.Symmetric  using  ( Perm ; fromImages ; _∘ₚ_
                                                  ; Sym ; _∙ₛ_ )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Generated     using  ( module Generated )
open import Groups.Subgroups.Group         using  ( module AsGroup )
open import Groups.Subgroups.Notions       using  ( module Notions )

open FiniteSetoid using ( size )
```
-->

#### D₄ on the square

```agda
module D₄-on-square where
  open Generated (Sym 4)  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open AsGroup (Sym 4)    using  ( asFiniteGroup )
  open Actions (Sym 4)    using  ( restrict )

  -- (0 1 2 3) and (0 2).
  c₄ r : Perm 4
  c₄  = fromImages (1F ∷ᵛ 2F ∷ᵛ 3F ∷ᵛ 0F ∷ᵛ []ᵛ) refl refl
  r   = fromImages (2F ∷ᵛ 1F ∷ᵛ 0F ∷ᵛ 3F ∷ᵛ []ᵛ) refl refl

  opaque
    unfolding _∙ₛ_
    -- D₄ = ⟨(0 1 2 3), (0 2)⟩, with its certificate checked here.
    𝔻₄ : Generators
    𝔻₄ = mkGenerators (c₄ ∷ r ∷ []) _

  -- D₄ as a finite group ...
  D₄ : FiniteGroup 0ℓ 0ℓ
  D₄ = asFiniteGroup ⟨ 𝔻₄ ⟩

  -- ... acting on the vertices.
  A : Action D₄ _
  A = restrict ⟨ 𝔻₄ ⟩ (natural 4)

  open Subgroups (Sym 4)  using  ( _∈?_ )

  -- (1 3).
  t₁₃ : Perm 4
  t₁₃ = fromImages (0F ∷ᵛ 3F ∷ᵛ 2F ∷ᵛ 1F ∷ᵛ []ᵛ) refl refl

  opaque
    unfolding _∙ₛ_ 𝔻₄
    -- (0 1 2 3), (0 2)(1 3) and (1 3), as elements of D₄.
    ρ ρ² τ : FiniteGroup.Carrier D₄
    ρ   = c₄ , from-yes (c₄ ∈? ⟨ 𝔻₄ ⟩)
    ρ²  = c₄ ∘ₚ c₄ , from-yes ((c₄ ∘ₚ c₄) ∈? ⟨ 𝔻₄ ⟩)
    τ   = t₁₃ , from-yes (t₁₃ ∈? ⟨ 𝔻₄ ⟩)
```

#### The diagonals

```agda
module Diagonals where
  open D₄-on-square  using ( 𝔻₄ ; D₄ ; A ; ρ ; ρ² ; τ )
  open OrbitsBy A (Finᶠ 4) _≟ᶠ_  using ( Transitive ; transitive? ; stabilizer )
  open Pairs A (Finᶠ 4) _≟ᶠ_     using ( pairStabilizer )
  open Primitivity A (Finᶠ 4) _≟ᶠ_
    using  ( Congruence ; class ; classSetoid ; classes ; onClasses
           ; IsEquality ; IsUniversal ; Trivial ; NonTrivial
           ; trivial⊎nonTrivial ; nonTrivial⇒¬trivial ; Primitive ; Imprimitive
           ; imprimitive⇒¬primitive ; relevel ; relevel-⇔ ; _·ˢ_ ; IsBlock
           ; class-isBlock ; InTranslate ; blockCongruence ; class≐block
           ; classStabilizer ; classStabilizerᵈ ; classStabilizer-≐
           ; stabilizer⊆classStabilizer ; x₀∈x₀H ; orbit⇒∈ ; orbit-isBlock
           ; overgroupCongruence ; class≐orbit ; classStabilizer-overgroup
           ; overgroup-classStabilizer ; maximal⇒primitive )
  open Subgroups D₄  using ( ∣_∣ ; _∈?_ ; _⊆?_ ; set )
  open Actions D₄    using ( restrict )
  open Notions D₄    using ( Maximal )
  open Counting (Finᶠ 4)  using () renaming ( ∣_∣ to ∣_∣ˢ )

  opaque
    unfolding _∙ₛ_ ρ
    -- D₄ is transitive on the vertices.
    tr : Transitive
    tr = from-yes transitive?

  -- H, the stabilizer of the diagonal {0, 2} ...
  H : DecSubgroup (FiniteGroup.group D₄) 0ℓ
  H = pairStabilizer 0F 2F (λ ())

  opaque
    unfolding _∙ₛ_ tr
    -- ... holds G₀.
    G₀⊆H : set (stabilizer 0F) ⊆ set H
    G₀⊆H {g} = from-yes (stabilizer 0F ⊆? H) {g}

  opaque
    unfolding _∙ₛ_ G₀⊆H
    -- The orders of G₀ and H: 2 and 4.
    orders : ∣ stabilizer 0F ∣ ∷ ∣ H ∣ ∷ [] ≡ 2 ∷ 4 ∷ []
    orders = refl

  open OrbitsBy (restrict H A) (Finᶠ 4) _≟ᶠ_
    using () renaming ( orbit to orbitᴴ )

  opaque
    unfolding _∙ₛ_ orders
    -- The orbit 0H holds 2 ...
    2∈0H : 2F ∈ DecSubset.set (orbitᴴ 0F)
    2∈0H = from-yes (DecSubset.decide (orbitᴴ 0F) 2F)

  opaque
    unfolding _∙ₛ_ 2∈0H
    -- ... and not 1.
    1∉0H : ¬ 1F ∈ DecSubset.set (orbitᴴ 0F)
    1∉0H = from-no (DecSubset.decide (orbitᴴ 0F) 1F)

  -- It holds 0 ...
  0∈0H : 0F ∈ DecSubset.set (orbitᴴ 0F)
  0∈0H = x₀∈x₀H 0F H (λ {g} → G₀⊆H {g})

  -- ... and is a block, which ρ carries off itself and ρ² onto itself.
  0H-block : IsBlock (orbitᴴ 0F)
  0H-block = orbit-isBlock 0F H (λ {g} → G₀⊆H {g})

  opaque
    unfolding _∙ₛ_ 1∉0H
    -- The two cases, decided by H's decider.
    0H-cases :  [ (λ _ → true) , (λ _ → false) ]′ (0H-block ρ)
                ∷ [ (λ _ → true) , (λ _ → false) ]′ (0H-block ρ²) ∷ []
             ≡  false ∷ true ∷ []
    0H-cases = refl

  opaque
    unfolding _∙ₛ_ 0H-cases
    -- 0 · ρ² = 2 lies in 0H, so ρ² lies in H.
    ρ²∈H : ρ² ∈ set H
    ρ²∈H = orbit⇒∈ 0F H (λ {g} → G₀⊆H {g}) ρ² 2∈0H

  -- The congruence of the block 0H (Aschbacher (5.18)(2)): the diagonals.
  diagonals : Congruence 0ℓ
  diagonals = overgroupCongruence 0F H (λ {g} → G₀⊆H {g}) tr

  -- Its class of 0 is 0H ...
  class-0 : DecSubset.set (class diagonals 0F) ≐ DecSubset.set (orbitᴴ 0F)
  class-0 = class≐orbit 0F H (λ {g} → G₀⊆H {g}) tr

  -- ... so it relates 0 and 2 ...
  0∼2 : Congruence._∼_ diagonals 0F 2F
  0∼2 = class-0 .proj₂ 2∈0H

  -- ... and not 0 and 1: it is nontrivial ...
  nontrivial : NonTrivial diagonals
  nontrivial =
    (0F , 2F , 0∼2 , λ ()) , (0F , 1F , λ e → 1∉0H (class-0 .proj₁ e))

  -- ... neither equality nor universal ...
  not-equality : ¬ IsEquality diagonals
  not-equality eq = nonTrivial⇒¬trivial diagonals nontrivial (inj₁ eq)

  -- ... nor universal ...
  not-universal : ¬ IsUniversal diagonals
  not-universal un = nonTrivial⇒¬trivial diagonals nontrivial (inj₂ un)

  -- ... so not trivial ...
  not-trivial : ¬ Trivial diagonals
  not-trivial = nonTrivial⇒¬trivial diagonals nontrivial

  -- ... and D₄ is imprimitive ...
  imprimitive : Imprimitive 0ℓ
  imprimitive = diagonals , nontrivial

  -- ... not primitive ...
  not-primitive : ¬ Primitive 0ℓ
  not-primitive = imprimitive⇒¬primitive imprimitive

  -- ... and G₀ is not maximal: H lies strictly between G₀ and D₄.
  G₀-not-maximal : ¬ Maximal 0ℓ (stabilizer 0F)
  G₀-not-maximal m = not-primitive (maximal⇒primitive 0F tr m)
```

#### The correspondence and the blocks

The stabilizer of the class of 0 is H again (Aschbacher (5.18)), in the
decided form and the textbook's, so ρ² lies in it, as does (1 3), which
fixes 0; and the congruence of that stabilizer relates 0 and 2, as the
diagonals do.  The class of 0 is a block, and its congruence by
translates (Cameron, § 1.9) has the class as its class of 0.  D₄ acts on
the two classes: ρ carries the class of 0 to that of 3, which is the
class of 1.

```agda
  -- The stabilizer of the class of 0, in the decided form, is H ...
  class-stabilizer : set (classStabilizerᵈ diagonals 0F) ≐ set H
  class-stabilizer = classStabilizer-overgroup 0F H (λ {g} → G₀⊆H {g}) tr

  -- ... so ρ² lies in it, in the textbook's form too ...
  ρ²-stabilizes : ρ² ∈ set (classStabilizer diagonals 0F)
  ρ²-stabilizes =
    classStabilizer-≐ diagonals 0F .proj₂ {ρ²}
      (class-stabilizer .proj₂ {ρ²} ρ²∈H)

  opaque
    unfolding _∙ₛ_ ρ²∈H
    -- ... and so does τ, which fixes 0.
    τ-stabilizes : τ ∈ set (classStabilizerᵈ diagonals 0F)
    τ-stabilizes =
      stabilizer⊆classStabilizer diagonals 0F {τ}
        (from-yes (τ ∈? stabilizer 0F))

  -- The congruence of the stabilizer of the class of 0 relates 0 and 2.
  again : Congruence._∼_
            (overgroupCongruence
              0F (classStabilizerᵈ diagonals 0F)
              (λ {g} → stabilizer⊆classStabilizer diagonals 0F {g}) tr)
            0F 2F
  again = Equivalence.to (overgroup-classStabilizer tr diagonals 0F 0F 2F) 0∼2

  -- The class of 0 is a block ...
  class-block : IsBlock (class diagonals 0F)
  class-block = class-isBlock diagonals 0F

  opaque
    unfolding _∙ₛ_ τ-stabilizes
    -- ... which ρ² carries onto itself: 2 lies in its translate.
    2∈translate : 2F ∈ DecSubset.set (class diagonals 0F ·ˢ ρ²)
    2∈translate = Congruence.∼refl diagonals

  -- Its congruence by translates ...
  by-translates : Congruence 0ℓ
  by-translates =
    blockCongruence tr (class diagonals 0F) class-block
                    (Congruence.∼refl diagonals)

  -- ... in which 0 and 2 lie in one translate of the class.
  0-2-translate : InTranslate tr (class diagonals 0F) class-block
                              (Congruence.∼refl diagonals) 0F 2F
  0-2-translate =
    class≐block tr (class diagonals 0F) class-block (Congruence.∼refl diagonals)
      .proj₂ 0∼2

  opaque
    unfolding _∙ₛ_ 2∈translate
    -- D₄ acts on the classes: ρ carries the class of 0 to that of 3 ...
    on-classes : Action._·_ (onClasses diagonals) 0F ρ ≡ 3F
    on-classes = refl

  opaque
    unfolding _∙ₛ_ on-classes
    -- ... which is the class of 1, as ρ carries 0 ∼ 2 to 3 ∼ 1 ...
    3∼1 : Setoid._≈_ (classSetoid diagonals) 3F 1F
    3∼1 = Congruence.∼-· diagonals ρ 0∼2

  opaque
    unfolding _∙ₛ_ 3∼1
    -- ... and back.
    0∼2′ : Congruence._∼_ diagonals 0F 2F
    0∼2′ = Congruence.∼-cancel diagonals {0F} {2F} ρ 3∼1

  -- The relation and its laws: 2 ∼ 0, 0 ∼ 0 by transitivity and by equality.
  laws :  Congruence._∼_ diagonals 2F 0F
       ×  proj₁ (Congruence.equivalence diagonals) 0F 0F
       ×  Congruence._∼_ diagonals 0F 0F
  laws =  Congruence.∼sym diagonals 0∼2
       ,  Congruence.∼trans diagonals 0∼2 (Congruence.∼sym diagonals 0∼2)
       ,  Congruence.≈⇒∼ diagonals refl

  -- 0 ∼ 0, by the reflexivity in its proof of equivalence.
  0∼0 : Congruence._∼_ diagonals 0F 0F
  0∼0 = IsEquivalence.refl (Congruence.isEquivalence diagonals)

  -- The diagonals at the next level ...
  diagonals₁ : Congruence (lsuc 0ℓ)
  diagonals₁ = relevel (lsuc 0ℓ) diagonals

  -- ... relate 0 and 2 as well.
  0∼₁2 : Congruence._∼_ diagonals₁ 0F 2F
  0∼₁2 = Equivalence.to (relevel-⇔ (lsuc 0ℓ) diagonals 0F 2F) 0∼2
```
