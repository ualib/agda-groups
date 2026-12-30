---
layout: default
file: "src/Groups/Permutations/Examples/Actions.lagda.md"
title: "Groups.Permutations.Examples.Actions module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### Actions, evaluated

This is the `Groups.Permutations.Examples.Actions` module of the
agda-groups library.

It evaluates the actions of `Groups.Permutations.Actions` and applies each of
its theorems: `Sym(3)` on the points 0, 1, 2, with the laws of an action at
`σ = (0 1 2)`; `S₃` (`Groups.Examples.Small.Symmetric3`, `e`, `r`, `r²`, `s`,
`rs`, `r²s` on 0 to 5) on itself by right multiplication and by conjugation, on
the right and the left cosets of `⟨s⟩`, read as an Agda Universal Algebra
Library right action on the positions of the cosets, on the conjugates of `⟨s⟩`,
on its decidable subsets, and by conjugation on its normal subgroup `A₃`; and
the subgroup `⟨(0 1)⟩` of `Sym(3)` on the points, by restriction.  Each check is
a named definition proved by `refl` (or by a theorem whose instance Agda reduces
to an equation of points), so that `--profile=definitions` reports its time; a
membership that a theorem needs is supplied by its decider, through
agda-stdlib's `toWitness`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.Actions where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true ; false )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F ; 4F ; 5F )
open import Data.List.Base               using  ( [] ; _∷_ ; tabulate )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ ; _×_
                                                ; ∃-syntax )
open import Data.Unit.Base               using  ( tt )
open import Data.Vec.Base                using  ()
                                         renaming  ( [] to []ᵛ
                                                   ; _∷_ to infixr 5 _∷ᵛ_ )
open import Function.Bundles             using  ( Inverse ; Equivalence )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Binary.Structures   using  ( IsEquivalence )
open import Relation.Nullary.Decidable   using  ( does ; toWitness ; from-yes )
open import Relation.Unary               using  ( _∈_ ; _⊆_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic
                                       using  ( module Group-Op )
open import Classical.Structures.Group.Conjugation
                                       using  ( module Conjugate )
open import Classical.Structures.Group.IndexAction
                                       using  ( RightAction )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Symmetric3
                                       using  ( s3 )
open import Groups.Finite.Group        using  ( FiniteGroup )
open import Groups.Finite.Setoid       using  ( FiniteSetoid ; Finᶠ )
open import Groups.Finite.Subset       using  ( DecSubset ; module Counting )
open import Groups.Permutations.Actions
                                       using  ( Action ; Equivalent
                                              ; fromRightAction ; toRightAction
                                              ; toRightAction-≃ ; natural
                                              ; subsetSetoid ; onSubsets
                                              ; onSubsets-≐ ; onInvariant
                                              ; module Actions )
open import Groups.Permutations.Symmetric
                                       using  ( Perm ; images ; Sym ; _∙ₛ_ )
open import Groups.Subgroups.Basic     using  ( module Subgroups )
open import Groups.Subgroups.Cosets    using  ( module Cosets )
open import Groups.Subgroups.Generated using  ( module Generated )
open import Groups.Subgroups.Group     using  ( module AsGroup )
open import Groups.Subgroups.Notions   using  ( module Notions )

open FiniteSetoid using ( enum )
```
-->

#### Sym(3) on three points

`Sym(3)` acts on the points by `i · σ = σ⁻¹(i)`.  With `σ = (0 1 2)`, the
permutation at position 3 of the numbering, whose images are 1, 2, 0:
`0 · σ = 2`, `0 · σ² = 1`, and the laws of an action at 0 and `σ`, each an
equation of points that Agda checks by reducing both sides.  The subgroup
`⟨(0 1)⟩`, taken as a finite group, acts by restriction, so that `(0 1)` sends 0
to 1.

```agda
module Sym₃-on-points where
  open FiniteGroup (Sym 3)  using  () renaming ( enum to perm )
  open Group-Op (FiniteGroup.group (Sym 3))  using  ( _∙_ ; ε ; _⁻¹ )
  open Action (natural 3)   using  ( _·_ ; ·-cong ; ·-ε ; ·-∙ ; ·-⁻¹ ; ⁻¹-·
                                   ; ·-injective ; ·-move )

  -- σ = (0 1 2), the permutation at position 3.
  σ : Perm 3
  σ = perm 3F

  opaque
    unfolding _∙ₛ_
    -- 0 · σ = σ⁻¹(0) = 2, and 0 · σ² = 1.
    images-of-0 : 0F · σ ∷ 0F · (σ ∙ σ) ∷ [] ≡ 2F ∷ 1F ∷ []
    images-of-0 = refl

  -- The laws at 0 and σ: 0 · 1 = 0, 0 · σσ = (0 · σ) · σ, ...
  identity-law : 0F · ε ≡ 0F
  identity-law = ·-ε 0F

  -- ... the law of a right action ...
  right-law : 0F · (σ ∙ σ) ≡ (0F · σ) · σ
  right-law = ·-∙ 0F σ σ

  -- ... the inverse laws ...
  inverse-laws : (0F · σ) · σ ⁻¹ ≡ 0F
  inverse-laws = ·-⁻¹ 0F σ

  -- ... and its other half ...
  inverse-laws′ : (0F · σ ⁻¹) · σ ≡ 0F
  inverse-laws′ = ⁻¹-· 0F σ

  -- ... and their consequences: 0 · σ = 2 · σ would give 0 = 2 ...
  injective : 0F · σ ≡ 0F · σ → 0F ≡ 0F
  injective = ·-injective σ

  -- ... and 0 · σ = 2 gives 0 = 2 · σ⁻¹.
  move : 0F ≡ 2F · σ ⁻¹
  move = ·-move σ refl

  -- The action respects equality.
  respects : 1F · σ ≡ 1F · σ
  respects = ·-cong {1F} {1F} {σ} {σ} refl refl

  open Generated (Sym 3)  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Subgroups (Sym 3)  using  ( _∈?_ )
  open AsGroup (Sym 3)    using  ( asFiniteGroup )
  open Actions (Sym 3)    using  ( restrict )

  opaque
    unfolding _∙ₛ_ images-of-0
    -- ⟨(0 1)⟩, the transposition at position 2.
    ℍ : Generators
    ℍ = mkGenerators (perm 2F ∷ []) _

  opaque
    unfolding _∙ₛ_ ℍ
    -- (0 1) is a member of ⟨(0 1)⟩, as the decider says ...
    t∈ℍ : perm 2F ∈ Subgroups.set (Sym 3) ⟨ ℍ ⟩
    t∈ℍ = from-yes (perm 2F ∈? ⟨ ℍ ⟩)

  -- ... and, as a member, it sends 0 to 1.
  restricted : Action._·_ (restrict ⟨ ℍ ⟩ (natural 3)) 0F (perm 2F , t∈ℍ) ≡ 1F
  restricted = refl
```

#### S₃ on itself and on cosets

`S₃` acts on itself by right multiplication, `r · s = rs`, and by conjugation,
`s · r = r⁻¹ s r = rs`.  It acts on the right cosets of `⟨s⟩`, `{e, s}`,
`{r, r²s}` and `{r², rs}`, by right multiplication, and so by permutations of
their positions 0, 1, 2 (the first members `e`, `r` and `r²`): `r` sends them to
1, 2, 0, and `s` to 0, 2, 1; the positions' action is an Agda Universal Algebra
Library right action, and back again, equivalent to the action on the cosets
through the index map.  On the left cosets, agda-algebras' coset space,
`g ⟨s⟩ · k = k⁻¹ g ⟨s⟩`, so that `⟨s⟩ · r = r² ⟨s⟩`, and inversion, which sends
`r ⟨s⟩` to `⟨s⟩ r²`, is an equivalence of the two coset actions.

```agda
module S₃-on-itself-and-cosets where
  open Generated s3  using  ( Generators ; mkGenerators ; ⟨_⟩ )

  -- ⟨s⟩.
  𝕊 : Generators
  𝕊 = mkGenerators (3F ∷ []) _

  open Actions s3  using  ( rightRegular ; conjugation ; cosetAction
                          ; sameRightCoset? ; leftCosetAction
                          ; leftCosetAction-≃ )
  open Cosets s3   using  ( rightCosets )

  -- r · s = rs by right multiplication, and s · r = rs by conjugation.
  on-itself :  Action._·_ rightRegular 1F 3F ∷ Action._·_ conjugation 3F 1F ∷ []
               ≡ 4F ∷ 4F ∷ []
  on-itself = refl

  -- ⟨s⟩ r · r = ⟨s⟩ r², on representatives.
  on-cosets : Action._·_ (cosetAction ⟨ 𝕊 ⟩) 1F 1F ≡ 2F
  on-cosets = refl

  -- ⟨s⟩ r = ⟨s⟩ r²s, since r (r²s)⁻¹ = s, and ⟨s⟩ r ≠ ⟨s⟩ rs.
  same-cosets :  does (sameRightCoset? ⟨ 𝕊 ⟩ 1F 5F)
                 ∷ does (sameRightCoset? ⟨ 𝕊 ⟩ 1F 4F) ∷ [] ≡ true ∷ false ∷ []
  same-cosets = refl

  -- The right action on the positions of the cosets.
  positions : RightAction _ (FiniteGroup.group s3)
  positions = toRightAction (cosetAction ⟨ 𝕊 ⟩) (rightCosets ⟨ 𝕊 ⟩)

  -- r permutes the positions as 1, 2, 0, and s as 0, 2, 1.
  permutations :  tabulate (RightAction.act positions 1F)
                  ∷ tabulate (RightAction.act positions 3F) ∷ []
               ≡  (1F ∷ 2F ∷ 0F ∷ []) ∷ (0F ∷ 2F ∷ 1F ∷ []) ∷ []
  permutations = refl

  -- Read back as an action on the positions, s sends 1 to 2 ...
  read-back : Action._·_ (fromRightAction {𝔾 = s3} positions) 1F 3F ≡ 2F
  read-back = refl

  -- ... and the index map sends the coset of r · s = rs to position 2.
  equivariant : Inverse.to (Equivalent.bijection
                  (toRightAction-≃ (cosetAction ⟨ 𝕊 ⟩) (rightCosets ⟨ 𝕊 ⟩)))
                  (Action._·_ (cosetAction ⟨ 𝕊 ⟩) 1F 3F)
              ≡ 2F
  equivariant = refl

  -- The index map commutes with the actions at r and s.
  commutes : _
  commutes =
    Equivalent.equivariant
      (toRightAction-≃ (cosetAction ⟨ 𝕊 ⟩) (rightCosets ⟨ 𝕊 ⟩)) 1F 3F

  -- On the left cosets, ⟨s⟩ · r = r² ⟨s⟩, and inversion sends r to r².
  on-left-cosets :
    Action._·_ (leftCosetAction ⟨ 𝕊 ⟩) 0F 1F
    ∷ Inverse.to (Equivalent.bijection (leftCosetAction-≃ ⟨ 𝕊 ⟩)) 1F ∷ []
    ≡ 2F ∷ 2F ∷ []
  on-left-cosets = refl

  -- Inversion commutes with the two coset actions.
  inversion-commutes : _
  inversion-commutes = Equivalent.equivariant (leftCosetAction-≃ ⟨ 𝕊 ⟩) 1F 3F
```

#### S₃ on the conjugates of ⟨s⟩

`e` and `s` give the same conjugate of `⟨s⟩`, since `s` normalizes `⟨s⟩`, and
`e` and `r` do not: `⟨s⟩^r = r⁻¹ ⟨s⟩ r = ⟨rs⟩`.  The decisions are the
normalizer's; the two directions of `sameConjugate⇔` turn each into the other;
the relation is an equivalence; equal elements give one conjugate; and the
conjugate by `r s` is the conjugate by `s` of the conjugate by `r`.  There are
three conjugates, and `S₃` acts on them by right multiplication on
representatives.

```agda
module S₃-conjugates where
  open Generated s3  using  ( Generators ; mkGenerators ; ⟨_⟩ )

  -- ⟨s⟩.
  𝕊 : Generators
  𝕊 = mkGenerators (3F ∷ []) _

  open Actions s3
    using  ( SameConjugate ; conjugate-∙ ; normalizes⇒sameConjugate
           ; sameConjugate⇒normalizes ; sameConjugate⇔
           ; sameConjugate-equivalence ; sameConjugate? ; ≈⇒sameConjugate
           ; conjugateSetoid ; conjugates ; conjugateAction )
  open Subgroups s3  using  ( set ; preimage ; normalizer ; _∈?_ )
  open Group-Op (FiniteGroup.group s3)  using  ( _∙_ ; _⁻¹ )

  -- e and s give the same conjugate, e and r do not.
  decisions :  does (sameConjugate? ⟨ 𝕊 ⟩ 0F 3F)
               ∷ does (sameConjugate? ⟨ 𝕊 ⟩ 0F 1F) ∷ [] ≡ true ∷ false ∷ []
  decisions = refl

  -- e s⁻¹ = s normalizes ⟨s⟩ ...
  s-normalizes : 0F ∙ 3F ⁻¹ ∈ set (normalizer ⟨ 𝕊 ⟩)
  s-normalizes {x} = toWitness {a? = 0F ∙ 3F ⁻¹ ∈? normalizer ⟨ 𝕊 ⟩} tt {x}

  -- ... so ⟨s⟩^e ≐ ⟨s⟩^s ...
  same : SameConjugate ⟨ 𝕊 ⟩ 0F 3F
  same = normalizes⇒sameConjugate ⟨ 𝕊 ⟩ 0F 3F (λ {x} → s-normalizes {x})

  -- ... and back.
  back : 0F ∙ 3F ⁻¹ ∈ set (normalizer ⟨ 𝕊 ⟩)
  back {x} = Equivalence.to (sameConjugate⇔ ⟨ 𝕊 ⟩ 0F 3F) same {x}

  -- ... and once more, by the other lemma.
  back′ : 0F ∙ 3F ⁻¹ ∈ set (normalizer ⟨ 𝕊 ⟩)
  back′ {x} = sameConjugate⇒normalizes ⟨ 𝕊 ⟩ 0F 3F same {x}

  -- The relation is symmetric.
  same′ : SameConjugate ⟨ 𝕊 ⟩ 3F 0F
  same′ =
    IsEquivalence.sym (proj₂ (sameConjugate-equivalence ⟨ 𝕊 ⟩)) {0F} {3F} same

  -- Equal elements give one conjugate.
  r≈r : SameConjugate ⟨ 𝕊 ⟩ 1F 1F
  r≈r = ≈⇒sameConjugate ⟨ 𝕊 ⟩ {1F} {1F} refl

  -- The conjugate by rs is the conjugate by s of the conjugate by r.
  conjugate-rs : set (preimage (1F ∙ 3F) ⟨ 𝕊 ⟩)
                 ⊆ set (preimage 3F (preimage 1F ⟨ 𝕊 ⟩))
  conjugate-rs {x} = conjugate-∙ ⟨ 𝕊 ⟩ 1F 3F .proj₁ {x}

  -- Three conjugates ...
  three : FiniteSetoid.size (conjugates ⟨ 𝕊 ⟩) ≡ 3
  three = refl

  -- r · r = r², on representatives.
  r·r : Action._·_ (conjugateAction ⟨ 𝕊 ⟩) 1F 1F ≡ 2F
  r·r = refl

  -- r, as a point of the setoid of the conjugates.
  conjugate-by-r : Setoid.Carrier (conjugateSetoid ⟨ 𝕊 ⟩)
  conjugate-by-r = 1F
```

#### S₃ on its subsets

The action on the decidable subsets that right multiplication induces
(Aschbacher (5.3)) sends `⟨s⟩ = {e, s}` to `⟨s⟩ r = {r, r²s}`, decided as the
set of the `z` with `z r⁻¹` in `⟨s⟩`, which `onSubsets-≐` says is the textbook's
set of the `h r`, `h` in `⟨s⟩`.

```agda
module S₃-on-subsets where
  open Actions s3  using  ( rightRegular )
  open Counting (FiniteGroup.finite s3)  using  ( fromTable )
  open Group-Op (FiniteGroup.group s3)  using  ( _∙_ )
  open Setoid (FiniteGroup.setoid s3)   using  ( _≈_ )

  -- ⟨s⟩ = {e, s}, as a decidable subset.
  S : Setoid.Carrier (subsetSetoid (FiniteGroup.setoid s3) 0ℓ)
  S = fromTable (true ∷ᵛ false ∷ᵛ false ∷ᵛ true ∷ᵛ false ∷ᵛ false ∷ᵛ []ᵛ)

  -- ⟨s⟩ r, decided.
  Sr : DecSubset (FiniteGroup.setoid s3) 0ℓ
  Sr = Action._·_ (onSubsets rightRegular) S 1F

  -- ⟨s⟩ r = {r, r²s}.
  translate :  tabulate (λ k → does (DecSubset.decide Sr k))
               ≡ false ∷ true ∷ false ∷ false ∷ false ∷ true ∷ []
  translate = refl

  -- r²s lies in ⟨s⟩ r, so it is h r for some h in ⟨s⟩ ...
  r²s∈⟨s⟩r : ∃[ h ] (h ∈ DecSubset.set S × 5F ≈ h ∙ 1F)
  r²s∈⟨s⟩r = onSubsets-≐ rightRegular S 1F .proj₁ {5F}
               (toWitness {a? = DecSubset.decide Sr 5F} tt)

  -- ... namely s.
  h≡s : proj₁ r²s∈⟨s⟩r ≡ 3F
  h≡s = refl
```

#### S₃ on A₃ by conjugation

`A₃ = ⟨r⟩ = {e, r, r²}` is normal in `S₃`, which its generator decides, so `S₃`
acts on `A₃`'s members by conjugation (`conjugationOn`), the action on an
invariant subset (`onInvariant`): `s` sends `r` to `s⁻¹ r s = r²`, and `r` fixes
`r`.

```agda
module S₃-on-A₃ where
  open Generated s3  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Notions s3    using  ( normalGen? )
  open Subgroups s3  using  ( set ; subset ; _∈?_ )
  open Actions s3    using  ( conjugation ; conjugationOn )
  open Group-Op (FiniteGroup.group s3)  using  ( _⁻¹ )
  open Conjugate (FiniteGroup.group s3)  using  ( IsNormal )

  -- A₃ = ⟨r⟩.
  𝔸₃ : Generators
  𝔸₃ = mkGenerators (1F ∷ []) _

  -- A₃ is normal, by its generator.
  A₃◁S₃ : IsNormal (set ⟨ 𝔸₃ ⟩)
  A₃◁S₃ = from-yes (normalGen? 𝔸₃)

  -- r, as a member of A₃.
  r∈A₃ : 1F ∈ set ⟨ 𝔸₃ ⟩
  r∈A₃ = from-yes (1F ∈? ⟨ 𝔸₃ ⟩)

  -- s sends r to r², and r fixes r.
  on-A₃ :  proj₁ (Action._·_ (conjugationOn ⟨ 𝔸₃ ⟩ A₃◁S₃) (1F , r∈A₃) 3F)
           ∷ proj₁ (Action._·_ (conjugationOn ⟨ 𝔸₃ ⟩ A₃◁S₃) (1F , r∈A₃) 1F)
           ∷ [] ≡ 2F ∷ 1F ∷ []
  on-A₃ = refl

  -- The same action, from conjugation and the invariance of A₃.
  invariant :  proj₁ (Action._·_  (onInvariant  conjugation (subset ⟨ 𝔸₃ ⟩)
                                                (λ g → A₃◁S₃ (g ⁻¹)))
                                  (1F , r∈A₃) 3F)
               ≡ 2F
  invariant = refl
```
