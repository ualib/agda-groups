---
layout: default
file: "src/Groups/Permutations/Examples/Orbits.lagda.md"
title: "Groups.Permutations.Examples.Orbits module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### Orbits and stabilizers, evaluated

This is the `Groups.Permutations.Examples.Orbits` module of the
agda-groups library.

It evaluates the orbits, stabilizers and fixed points of
`Groups.Permutations.Orbits` on actions of `S₃`, and applies each of its
theorems: `Sym(3)` on the points 0, 1, 2 (the issue's acceptance check) and the
subgroup `⟨(0 1)⟩` on them; `S₃` (`Groups.Examples.Small.Symmetric3`, `e`, `r`,
`r²`, `s`, `rs`, `r²s` on 0 to 5) on the right cosets of `⟨s⟩`, on itself by
conjugation, and on the conjugates of `⟨s⟩`; and the stabilizer of a subset of
`S₃`.  Each check is a named definition proved by `refl` (or by a theorem whose
instance Agda reduces to numbers), so that `--profile=definitions` reports its
time; a membership or a decision that a theorem needs is supplied by its
decider, through agda-stdlib's `toWitness`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Examples.Orbits where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true ; false )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 3F ; 4F ; 5F )
open import Data.Fin.Properties          using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.List.Base               using  ( [] ; _∷_ ; tabulate )
open import Data.Nat.Base                using  ( _+_ ; _*_ ; _≤_ )
open import Data.Nat.Divisibility        using  ( _∣_ ; quotient )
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
open import Relation.Nullary.Decidable   using  ( does ; toWitness
                                                ; toWitnessFalse ; from-yes )
open import Relation.Nullary.Negation    using  ( ¬_ )
open import Relation.Unary               using  ( _∈_ ; _⊆_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic
                                       using  ( module Group-Op )
open import Classical.Structures.Group.IndexAction
                                       using  ( IsCosetAction )
open import Classical.Structures.Group.Subgroups
                                       using  ( IsSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Symmetric3
                                       using  ( s3 )
open import Groups.Finite.Group        using  ( FiniteGroup )
open import Groups.Finite.Setoid       using  ( FiniteSetoid ; Finᶠ )
open import Groups.Finite.Subset       using  ( DecSubset ; module Counting )
open import Groups.Finite.Sum          using  ( sumOn )
open import Groups.Permutations.Actions
                                       using  ( Equivalent ; natural
                                              ; module Actions )
open import Groups.Permutations.Orbits
                                       using  ( module Stabilizers
                                              ; module OrbitsBy ; module Orbits
                                              ; module OnCosets
                                              ; module SetStabilizers )
open import Groups.Permutations.Symmetric
                                       using  ( Perm ; images ; Sym ; _∙ₛ_ )
open import Groups.Subgroups.Basic     using  ( module Subgroups )
open import Groups.Subgroups.Cosets    using  ( module Cosets )
open import Groups.Subgroups.Generated using  ( module Generated )
open import Groups.Subgroups.Group     using  ( module AsGroup )

open FiniteSetoid using ( size ; enum )
```
-->

#### Sym(3) on three points

`Sym(3)` acts on the points 0, 1, 2 by `i · σ = σ⁻¹(i)`
(`Groups.Permutations.Actions`' `natural`).  The acceptance check of the issue:
one orbit, whose first member is 0, of three points; the stabilizer of each
point has two permutations, the identity and the transposition of the other two
points, listed over the six permutations in the order of the numbering, whose
images are 0 1 2, 0 2 1, 1 0 2, 1 2 0, 2 0 1 and 2 1 0.  The action is
transitive and not regular, and it has no fixed point.

```agda
module S₃-on-points where
  open Orbits (natural 3) (Finᶠ 3)
    using  ( SameOrbit ; orbit-equivalence ; sameOrbit? ; ≈⇒sameOrbit
           ; orbitSetoid ; orbit ; orbits ; stabilizer ; stabilizer-cong
           ; stabilizer-· ; fixedPoints ; Transitive ; Regular ; transitive?
           ; regular? ; cosets↔orbit ; ∣orbit∣≡indexʳ ; orbit-stabilizer
           ; ∣G∣≡∣orbit∣*∣stabilizer∣ ; ∣orbit∣∣∣G∣ ; size≡∑∣orbit∣
           ; orbit-equation ; transitive⇒≃coset ; transitive⇒size≡index
           ; isCosetAction )
  open Subgroups (Sym 3)    using  ( set ; ∣_∣ ; _∈?_ ; preimage )
  open Counting (Finᶠ 3)    using  () renaming ( ∣_∣ to ∣_∣ˢ )
  open FiniteGroup (Sym 3)  using  () renaming ( enum to perm )

  -- One orbit, whose first member is 0.
  one-orbit : tabulate (enum orbits) ≡ 0F ∷ []
  one-orbit = refl

  -- Each orbit has three points, and each stabilizer two permutations.
  sizes : ∣ orbit 0F ∣ˢ ∷ ∣ orbit 1F ∣ˢ ∷ ∣ orbit 2F ∣ˢ
          ∷ ∣ stabilizer 0F ∣ ∷ ∣ stabilizer 1F ∣ ∷ ∣ stabilizer 2F ∣ ∷ []
        ≡ 3 ∷ 3 ∷ 3 ∷ 2 ∷ 2 ∷ 2 ∷ []
  sizes = refl

  -- The stabilizers, over the six permutations in the order of the numbering.
  stabilizers :  tabulate (λ k → does (perm k ∈? stabilizer 0F))
                 ∷ tabulate (λ k → does (perm k ∈? stabilizer 1F))
                 ∷ tabulate (λ k → does (perm k ∈? stabilizer 2F)) ∷ []
              ≡  (true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ [])
                 ∷ (true ∷ false ∷ false ∷ false ∷ false ∷ true ∷ [])
                 ∷ (true ∷ false ∷ true ∷ false ∷ false ∷ false ∷ []) ∷ []
  stabilizers = refl

  opaque
    unfolding _∙ₛ_
    -- Transitive and not regular ...
    decisions : does transitive? ∷ does regular? ∷ [] ≡ true ∷ false ∷ []
    decisions = refl

  -- ... with no fixed point.
  no-fixed-point : ∣ fixedPoints ∣ˢ ≡ 0
  no-fixed-point = refl

  -- A stabilizer needs only a decidable equality: with agda-stdlib's on
  -- Fin 3, G₀ has the same two permutations.
  G₀-by-≟ : ∣ Stabilizers.stabilizer (natural 3) _≟ᶠ_ 0F ∣ ≡ 2
  G₀-by-≟ = refl
```

The decisions as proofs, and the orbit relation: 0 and 2 lie in one
orbit, found by the search; the relation is symmetric, as an
equivalence; and equal points lie in one orbit.

```agda
  -- Sym(3) is transitive on the points, by the decider ...
  tr : Transitive
  tr = toWitness {a? = transitive?} tt

  opaque
    unfolding _∙ₛ_ decisions
    -- ... and not regular.
    not-regular : ¬ Regular
    not-regular = toWitnessFalse {a? = regular?} tt

  -- 0 and 2 lie in one orbit ...
  0∼2 : SameOrbit 0F 2F
  0∼2 = toWitness {a? = sameOrbit? 0F 2F} tt

  -- ... so 2 and 0 do.
  2∼0 : SameOrbit 2F 0F
  2∼0 = IsEquivalence.sym (proj₂ orbit-equivalence) 0∼2

  -- Equal points lie in one orbit.
  1∼1 : SameOrbit 1F 1F
  1∼1 = ≈⇒sameOrbit refl

  -- The point 1, as a point of the setoid of the orbits.
  orbit-of-1 : Setoid.Carrier orbitSetoid
  orbit-of-1 = 1F
```

The theorems, applied to the point 0 and to `σ = (0 1 2)`, the permutation at
position 3, whose images are 1, 2, 0, so that `0 · σ = σ⁻¹(0) = 2`.  The
orbit-stabilizer theorem says `3 = |S₃ : G₀|`, counted as left and as right
cosets, and `6 = 3 · 2`; the orbit equation, over one orbit, says `3 = 3`; `G₂`
lies in the conjugate of `G₀` by `σ` (5.6); the bijection of the cosets of `G₀`
with the orbit sends the coset of `σ` to 2; transitivity carries 0 to 1 by
`(0 1)`, the first permutation of the numbering that does, whose images are 1,
0, 2; and on the positions of the points, the action is agda-algebras' coset
action of `G₀`, with basepoint 0, and 2 reached by `(0 1 2)`.

```agda
  -- σ = (0 1 2), the permutation at position 3.
  σ : Perm 3
  σ = perm 3F

  opaque
    unfolding _∙ₛ_ not-regular
    -- |0 G| = |G : G₀| = 3, as left and as right cosets ...
    orbit-stabilizer-0 orbit-stabilizerʳ-0 : 3 ≡ 3
    orbit-stabilizer-0   = orbit-stabilizer 0F
    orbit-stabilizerʳ-0  = ∣orbit∣≡indexʳ 0F

  -- ... so 6 = 3 · 2 ...
  lagrange-0 : 6 ≡ 3 * 2
  lagrange-0 = ∣G∣≡∣orbit∣*∣stabilizer∣ 0F

  -- ... and 3 divides 6.
  ∣0G∣∣6 : 3 ∣ 6
  ∣0G∣∣6 = ∣orbit∣∣∣G∣ 0F

  -- The orbit equation, over the first members: 3 = 3, as sizes of orbits
  -- ...
  equationˢ : 3 ≡ 3
  equationˢ = size≡∑∣orbit∣ orbits

  opaque
    unfolding _∙ₛ_ orbit-stabilizer-0
    -- ... and as indices.
    equation : 3 ≡ 3
    equation = orbit-equation orbits

  -- G₂ = G_{0 σ} lies in the conjugate of G₀ by σ (Aschbacher (5.6)).
  conjugate-stabilizer : set (stabilizer 2F) ⊆ set (preimage σ (stabilizer 0F))
  conjugate-stabilizer {g} = stabilizer-· 0F σ .proj₁ {g}

  -- Equal points have equal stabilizers.
  G₁⊆G₁ : set (stabilizer 1F) ⊆ set (stabilizer 1F)
  G₁⊆G₁ {g} = stabilizer-cong refl .proj₁ {g}

  -- The coset of σ goes to 2.
  coset-of-σ : proj₁ (Inverse.to (cosets↔orbit 0F) σ) ≡ 2F
  coset-of-σ = refl

  private
    -- The bijection of the action's equivalence with the coset action of G₀.
    β = Equivalent.bijection (transitive⇒≃coset tr 0F)

  opaque
    unfolding _∙ₛ_ equation
    -- Transitivity carries 0 to 1 by (0 1), images 1, 0, 2.
    to-1 : images (Inverse.from β 1F) ≡ 1F ∷ᵛ 0F ∷ᵛ 2F ∷ᵛ []ᵛ
    to-1 = refl

  opaque
    unfolding _∙ₛ_ to-1
    -- 3 = |S₃ : G₀| (Aschbacher (5.11)).
    size-3 : 3 ≡ 3
    size-3 = transitive⇒size≡index tr 0F

  -- On the positions, the basepoint is 0 ...
  basepoint-0 : IsCosetAction.basepoint (isCosetAction tr 0F) ≡ 0F
  basepoint-0 = refl

  opaque
    unfolding _∙ₛ_ size-3
    -- ... and 2 is reached by (0 1 2), images 1, 2, 0.
    reach-2 : images (proj₁ (IsCosetAction.reach (isCosetAction tr 0F) 2F))
              ≡ 1F ∷ᵛ 2F ∷ᵛ 0F ∷ᵛ []ᵛ
    reach-2 = refl
```

#### ⟨(0 1)⟩ on three points

The subgroup `H = ⟨(0 1)⟩` of `Sym(3)`, taken as a finite group, acts on the
points by restriction (`Actions`' `restrict`).  Its orbits are `{0, 1}` and
`{2}`, with first members 0 and 2; `G₀` in `H` is trivial, and `G₂` is `H`; the
one fixed point is 2, whose orbit has one point; and the fixed points of `H`, as
a subset of `Sym(3)` acting on the points, are the same.

```agda
module Transposition-on-points where
  open Generated (Sym 3)    using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open FiniteGroup (Sym 3)  using  () renaming ( enum to perm )

  opaque
    unfolding _∙ₛ_
    -- H = ⟨(0 1)⟩, the transposition at position 2.
    ℍ : Generators
    ℍ = mkGenerators (perm 2F ∷ []) _

  open AsGroup (Sym 3)  using  ( asFiniteGroup )
  open Actions (Sym 3)  using  ( restrict )
  open Orbits (restrict ⟨ ℍ ⟩ (natural 3)) (Finᶠ 3)
    using  ( orbit ; orbits ; stabilizer ; fixedPoints ; transitive?
           ; fixed⇔∣orbit∣≡1 )
  open Orbits (natural 3) (Finᶠ 3)
    using  ( Fix ; ∈Fix⇔ ) renaming ( stabilizer to stabilizerᴳ )
  open Subgroups (Sym 3)                using  ( set ; subset )
  open Subgroups (asFiniteGroup ⟨ ℍ ⟩)  using  ( ∣_∣ )
  open Counting (Finᶠ 3)                using  () renaming ( ∣_∣ to ∣_∣ˢ )

  opaque
    unfolding _∙ₛ_ ℍ
    -- Two orbits, with first members 0 and 2.
    two-orbits : tabulate (enum orbits) ≡ 0F ∷ 2F ∷ []
    two-orbits = refl

  opaque
    unfolding _∙ₛ_ two-orbits
    -- Their sizes 2 and 1, and the orders of G₀ and G₂ in H, 1 and 2.
    sizes : ∣ orbit 0F ∣ˢ ∷ ∣ orbit 2F ∣ˢ ∷ ∣ stabilizer 0F ∣
            ∷ ∣ stabilizer 2F ∣ ∷ [] ≡ 2 ∷ 1 ∷ 1 ∷ 2 ∷ []
    sizes = refl

  opaque
    unfolding _∙ₛ_ sizes
    -- One fixed point, in H and in Fix(H).
    fixed : ∣ fixedPoints ∣ˢ ∷ ∣ Fix (subset ⟨ ℍ ⟩) ∣ˢ ∷ [] ≡ 1 ∷ 1 ∷ []
    fixed = refl

  opaque
    unfolding _∙ₛ_ fixed
    -- H is not transitive.
    not-transitive : does transitive? ≡ false
    not-transitive = refl

  opaque
    unfolding _∙ₛ_ not-transitive
    -- 2 is fixed, so its orbit has one point.
    ∣2H∣≡1 : ∣ orbit 2F ∣ˢ ≡ 1
    ∣2H∣≡1 =
      Equivalence.to (fixed⇔∣orbit∣≡1 2F)
        (toWitness {a? = DecSubset.decide fixedPoints 2F} tt)

  opaque
    unfolding _∙ₛ_ ∣2H∣≡1
    -- 2 is a fixed point of H in Sym(3), so its stabilizer holds H.
    H⊆G₂ : set ⟨ ℍ ⟩ ⊆ set (stabilizerᴳ 2F)
    H⊆G₂ {g} =
      Equivalence.to (∈Fix⇔ (subset ⟨ ℍ ⟩) 2F)
        (toWitness {a? = DecSubset.decide (Fix (subset ⟨ ℍ ⟩)) 2F} tt) {g}
```

#### S₃ on the cosets of ⟨s⟩

`S₃` acts on the right cosets of `⟨s⟩`, `{e, s}`, `{r, r²s}` and `{r², rs}`, by
right multiplication (Aschbacher (5.4)), computed by `OrbitsBy` with the coset
space's equality decided by `⟨s⟩`'s decider.  It is transitive, with one orbit,
of three cosets; the stabilizer of the coset `⟨s⟩` is `⟨s⟩ = {e, s}`, of order
2, as `stabilizer-coset` says.

```agda
module S₃-on-cosets where
  open Generated s3  using  ( Generators ; mkGenerators ; ⟨_⟩ )

  -- ⟨s⟩.
  𝕊 : Generators
  𝕊 = mkGenerators (3F ∷ []) _

  open Actions s3    using  ( cosetAction ; sameRightCoset? )
  open OnCosets s3   using  ( cosetAction-transitive ; stabilizer-coset )
  open Subgroups s3  using  ( set ; ∣_∣ ; _∈?_ )
  open Cosets s3     using  ( rightCosets )
  open OrbitsBy (cosetAction ⟨ 𝕊 ⟩) (rightCosets ⟨ 𝕊 ⟩) (sameRightCoset? ⟨ 𝕊 ⟩)
    using  ( orbit ; orbits ; stabilizer ; transitive? )
  open Counting (rightCosets ⟨ 𝕊 ⟩)  using  () renaming ( ∣_∣ to ∣_∣ˢ )

  -- One orbit, whose first member is the coset ⟨s⟩ of e.
  coset-orbits : tabulate (enum orbits) ≡ 0F ∷ []
  coset-orbits = refl

  -- The orbit of the coset ⟨s⟩ has three cosets, and its stabilizer two
  -- elements.
  sizes : ∣ orbit 0F ∣ˢ ∷ ∣ stabilizer 0F ∣ ∷ [] ≡ 3 ∷ 2 ∷ []
  sizes = refl

  -- The stabilizer of the coset ⟨s⟩, over the elements of S₃.
  stabilizer-⟨s⟩ : tabulate (λ k → does (k ∈? stabilizer 0F))
                   ≡ true ∷ false ∷ false ∷ true ∷ false ∷ false ∷ []
  stabilizer-⟨s⟩ = refl

  -- Transitive, as `cosetAction-transitive` says.
  transitive : does transitive? ≡ true
  transitive = refl

  -- The coset of r is carried to the coset of rs by r⁻¹ rs = s.
  r→rs : proj₁ (cosetAction-transitive ⟨ 𝕊 ⟩ 1F 4F) ≡ 3F
  r→rs = refl

  -- The stabilizer of the coset ⟨s⟩ lies in ⟨s⟩.
  G⊆⟨s⟩ : set (stabilizer 0F) ⊆ set ⟨ 𝕊 ⟩
  G⊆⟨s⟩ {g} = stabilizer-coset ⟨ 𝕊 ⟩ .proj₁ {g}
```

#### S₃ by conjugation

`S₃` acts on itself by conjugation (Aschbacher (5.5)).  Its orbits are the three
conjugacy classes, `{e}`, `{r, r²}` and `{s, rs, r²s}`, with first members `e`,
`r` and `s` and sizes 1, 2 and 3; the stabilizers of `e`, `r` and `s` (their
centralizers) have orders 6, 3 and 2, and indices 1, 2 and 3, which sum to 6,
the orbit equation (the class equation of `S₃`); the one fixed point is `e` (the
center of `S₃` is trivial), so the one orbit of a single point is the first, and
the orbits of one point number 1.

```agda
module S₃-by-conjugation where
  open Actions s3    using  ( conjugation )
  open Orbits conjugation (FiniteGroup.finite s3)
    using  ( orbit ; orbits ; stabilizer ; fixedPoints ; orbit-equation
           ; FixedOrbit ; fixedOrbit? ; #fixedOrbits≡∣Fix∣ )
  open Subgroups s3  using  ( ∣_∣ )
  open Cosets s3     using  ( index )
  open Counting (FiniteGroup.finite s3)  using  () renaming ( ∣_∣ to ∣_∣ˢ )

  -- The first members of the classes: e, r and s.
  classes : tabulate (enum orbits) ≡ 0F ∷ 1F ∷ 3F ∷ []
  classes = refl

  -- Their sizes, 1, 2 and 3.
  class-sizes : tabulate (λ c → ∣ orbit (enum orbits c) ∣ˢ) ≡ 1 ∷ 2 ∷ 3 ∷ []
  class-sizes = refl

  -- The orders of the centralizers of e, r and s, and their indices.
  centralizers :  tabulate (λ c → ∣ stabilizer (enum orbits c) ∣)
                  ∷ tabulate (λ c → index (stabilizer (enum orbits c))) ∷ []
               ≡  (6 ∷ 3 ∷ 2 ∷ []) ∷ (1 ∷ 2 ∷ 3 ∷ []) ∷ []
  centralizers = refl

  -- The orbit equation: 6 = 1 + 2 + 3.
  class-equation : 6 ≡ 1 + (2 + (3 + 0))
  class-equation = orbit-equation orbits

  -- One fixed point, the identity.
  center : ∣ fixedPoints ∣ˢ ≡ 1
  center = refl

  -- The class of e is an orbit of one point, and the others are not ...
  fixed-orbits :  tabulate (λ c → does (fixedOrbit? c))
                  ≡ true ∷ false ∷ false ∷ []
  fixed-orbits = refl

  -- ... so the first orbit is fixed ...
  e-orbit : FixedOrbit 0F
  e-orbit = from-yes (fixedOrbit? 0F)

  -- ... and the orbits of one point number |Fix(G)| = 1.
  #fixed : sumOn fixedOrbit? (λ _ → 1) ≡ 1
  #fixed = #fixedOrbits≡∣Fix∣
```

#### S₃ on the conjugates of ⟨s⟩

The conjugates of `⟨s⟩` are `⟨s⟩`, `⟨rs⟩` and `⟨r²s⟩`: three, the elements of
`S₃` with `g` and `h` the same when `⟨s⟩^g ≐ ⟨s⟩^h`, counted by their first
members `e`, `r` and `r²`, which are the first members of the right cosets of
`N(⟨s⟩) = ⟨s⟩`.  `S₃` is transitive on them, and the stabilizer of `⟨s⟩` is
`N(⟨s⟩)`, of order 2; `OrbitsBy` computes them with the conjugates' equality
decided by the normalizer's decider.  `A₃ = ⟨r⟩` is normal, so it has one
conjugate.

```agda
module S₃-on-conjugates where
  open Generated s3  using  ( Generators ; mkGenerators ; ⟨_⟩ )

  -- ⟨s⟩ and A₃ = ⟨r⟩.
  𝕊 𝔸₃ : Generators
  𝕊   = mkGenerators (3F ∷ []) _
  𝔸₃  = mkGenerators (1F ∷ []) _

  open Actions s3    using  ( conjugateAction ; conjugates ; sameConjugate? )
  open OnCosets s3   using  ( conjugateAction-transitive
                            ; stabilizer-conjugate )
  open Subgroups s3  using  ( set ; ∣_∣ ; normalizer )
  open OrbitsBy  (conjugateAction ⟨ 𝕊 ⟩) (conjugates ⟨ 𝕊 ⟩)
                 (sameConjugate? ⟨ 𝕊 ⟩)
    using  ( orbits ; stabilizer ; transitive? )

  -- Three conjugates of ⟨s⟩, with first members e, r and r², and one of A₃.
  numbers :  tabulate (enum (conjugates ⟨ 𝕊 ⟩))
             ∷ tabulate (enum (conjugates ⟨ 𝔸₃ ⟩)) ∷ []
          ≡  (0F ∷ 1F ∷ 2F ∷ []) ∷ (0F ∷ []) ∷ []
  numbers = refl

  -- One orbit, and the stabilizer of ⟨s⟩ has order 2.
  orbit-and-stabilizer : size orbits ∷ ∣ stabilizer 0F ∣ ∷ [] ≡ 1 ∷ 2 ∷ []
  orbit-and-stabilizer = refl

  -- Transitive, as `conjugateAction-transitive` says ...
  transitive : does transitive? ≡ true
  transitive = refl

  -- ... carrying ⟨s⟩ = ⟨s⟩^e to ⟨s⟩^r by r.
  e→r : proj₁ (conjugateAction-transitive ⟨ 𝕊 ⟩ 0F 1F) ≡ 1F
  e→r = refl

  -- The stabilizer of ⟨s⟩ lies in N(⟨s⟩).
  G⊆N : set (stabilizer 0F) ⊆ set (normalizer ⟨ 𝕊 ⟩)
  G⊆N {g} = stabilizer-conjugate ⟨ 𝕊 ⟩ .proj₁ {g}
```

#### The stabilizer of a subset of S₃

`S = {e, r, s, rs}` is the union `⟨s⟩ ∪ r⟨s⟩`, so its stabilizer under right
multiplication is `D = ⟨s⟩ = {e, s}`, in both forms, the textbook's (the `g`
with `S g ≐ S`, decided as equality of decidable subsets) and the decided one
(`s g` and `s g⁻¹` in `S` for each `s` in `S`).  `|D| = 2` divides `|S| = 4`,
with quotient 2, the number of cosets `s D` in `S`, and `2 ≤ 4`.

```agda
module S₃-set-stabilizer where
  open SetStabilizers s3
    using  ( setStabilizer ; Stabilizes ; Stabilizes⇔ ; setStabilizerᵈ-≐
           ; stabilizes-isSubgroup ; stabilizes? ; setStabilizerᵈ ; S≐⋃sD
           ; ∣D∣∣∣S∣ ; ∣D∣≤∣S∣ )
  open Subgroups s3  using  ( set ; ∣_∣ ; _∈?_ )
  open Counting (FiniteGroup.finite s3)
                     using  ( fromTable ) renaming ( ∣_∣ to ∣_∣ˢ )
  open Group-Op (FiniteGroup.group s3)  using  ( _∙_ )
  open Setoid (FiniteGroup.setoid s3)   using  ( _≈_ )

  -- S = {e, r, s, rs}, by its table.
  S : DecSubset (FiniteGroup.setoid s3) 0ℓ
  S = fromTable (true ∷ᵛ true ∷ᵛ false ∷ᵛ true ∷ᵛ true ∷ᵛ false ∷ᵛ []ᵛ)

  -- D = {e, s}, in both forms.
  stabilizers :  tabulate (λ k → does (k ∈? setStabilizer S))
                 ∷ tabulate (λ k → does (k ∈? setStabilizerᵈ S)) ∷ []
              ≡  (true ∷ false ∷ false ∷ true ∷ false ∷ false ∷ [])
                 ∷ (true ∷ false ∷ false ∷ true ∷ false ∷ false ∷ []) ∷ []
  stabilizers = refl

  -- |S| = 4 and |D| = 2.
  orders : ∣ S ∣ˢ ∷ ∣ setStabilizer S ∣ ∷ ∣ setStabilizerᵈ S ∣ ∷ []
           ≡ 4 ∷ 2 ∷ 2 ∷ []
  orders = refl

  -- |D| divides |S| ...
  ∣D∣∣4 : 2 ∣ 4
  ∣D∣∣4 = ∣D∣∣∣S∣ S

  -- ... with quotient 2, the number of cosets s D in S.
  two-cosets : quotient ∣D∣∣4 ≡ 2
  two-cosets = refl

  -- 2 ≤ 4, since e lies in S.
  ∣D∣≤4 : 2 ≤ 4
  ∣D∣≤4 = ∣D∣≤∣S∣ S {0F} (toWitness {a? = DecSubset.decide S 0F} tt)

  -- s stabilizes S, by the decider ...
  s-stabilizes : Stabilizes S 3F
  s-stabilizes {s} = toWitness {a? = stabilizes? S 3F} tt {s}

  -- ... so S s ⊆ S, half of the textbook's condition ...
  Ss⊆S : (λ z → ∃[ t ] (t ∈ DecSubset.set S × z ≈ t ∙ 3F)) ⊆ DecSubset.set S
  Ss⊆S {z} =
    Equivalence.to (Stabilizes⇔ S 3F) (λ {t} → s-stabilizes {t}) .proj₁ {z}

  -- ... and s lies in the textbook's stabilizer.
  s∈D : 3F ∈ set (setStabilizer S)
  s∈D = setStabilizerᵈ-≐ S .proj₁ {3F} (λ {t} → s-stabilizes {t})

  -- e stabilizes S, since a subgroup holds e.
  e-stabilizes : Stabilizes S 0F
  e-stabilizes {s} = IsSubgroup.ε-closed (stabilizes-isSubgroup S) {s}

  -- rs lies in S, so in a coset s D, s in S.
  rs∈⋃sD : ∃[ t ] (t ∈ DecSubset.set S × ∃[ d ] (Stabilizes S d × 4F ≈ t ∙ d))
  rs∈⋃sD = S≐⋃sD S .proj₁ {4F} (toWitness {a? = DecSubset.decide S 4F} tt)
```
