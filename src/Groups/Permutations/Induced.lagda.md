---
layout: default
file: "src/Groups/Permutations/Induced.lagda.md"
title: "Groups.Permutations.Induced module"
date: "2026-12-22"
author: "the agda-groups development team"
---

### The permutation group induced by an action

This is the `Groups.Permutations.Induced` module of the agda-groups library.

Let a finite group `G` act on a finite setoid `X` with `n` points.  The image of
its permutation representation (`Groups.Permutations.Representations`) is a
group of permutations of `Fin n`, *the permutation group induced on `X` by `G`*
(Cameron, *Permutation Groups*, § 1.2), and it acts on `Fin n` by the natural
action of `Sym(n)`.  That action and the action of `G` on `X` are "the same"
action, of two groups on two sets, and a theorem about a transitive group of
permutations is applied to `G` acting on `X` through that sameness.  The books
state it for two groups that are isomorphic, as follows:

+  Rose (*A Course on Group Theory*, 4.19): actions of `G₁` on `X₁` and of `G₂`
   on `X₂` are *equivalent* if there are an isomorphism `φ` of `G₁` with `G₂`
   and a bijection `μ` of `X₁` with `X₂` such that `(x g)μ = (xμ)(gφ)`;
+  Dixon and Mortimer (*Permutation Groups*, § 1.6) call two groups of
   permutations so related *permutation isomorphic*, and Aschbacher
   (§ 4) calls two representations *quasiequivalent*.

`G` is isomorphic to its image only when the action is faithful, while
`g ↦ φ(g)` is always a homomorphism of `G` onto the image (Dixon and Mortimer,
§ 1.6, of the group induced on an invariant subset).  So the notion here names
the map between the groups and asks nothing of it: two actions are *equivalent
along* `ψ`, a map of `G` to `H`, when a bijection of `X` with `Y` sends `x · g`
to (the image of `x`) `· ψ(g)`.  An equivalence along the identity of `G` gives
a `Groups.Permutations.Actions`' `Equivalent`, Aschbacher's equivalence of two
representations of one group, and is given by one; with `ψ` an isomorphism it is
Rose's.  The module gives the following:

+  **what an equivalence carries along any map**: points in one orbit of `G`
   have their images in one orbit of `H`, so `H` is transitive if `G` is; `g`
   fixes `x` exactly when `ψ(g)` fixes the image of `x`; and a congruence of `H`
   on `Y` (`Groups.Permutations.Primitivity`) is carried back to one of `G` on
   `X`, so `H` is primitive if `G` is.  The inclusion of a subgroup is such a
   map, with the identity of the points as the bijection: so a group with a
   transitive subgroup is transitive, and one with a primitive subgroup is
   primitive.  The module does not state those two as lemmas;
   `Groups.Permutations.Examples.Induced` builds the equivalence for one
   subgroup;
+  **what it carries along a map onto `H`**: the converses.  Points lie in one
   orbit of `G` exactly when their images lie in one orbit of `H`, so `G` is
   transitive exactly when `H` is; the stabilizer of the image of `x` is the
   image of `G_x`; and a congruence of `G` on `X` is carried to one of `H` on
   `Y`, so `G` is primitive exactly when `H` is;
+  **the induced group**: the image as a finite group, its natural action on
   `Fin n`, and the equivalence of the action of `G` on `X` with it, along
   `g ↦ φ(g)` and the index map of `X`; so transitivity, the stabilizer of a
   point and primitivity pass between `G` on `X` and the induced group on
   `Fin n`;
+  **faithful actions**: the equivalence is then along an isomorphism of `G`
   with the induced group, Rose's equivalence.  His Exercise 198 says that a
   faithful action on `X` is equivalent to the natural action of a subgroup of
   the symmetric group on `Y`, for every set `Y` in bijection with `X`; this is
   its case at `Y` the positions `Fin n`, with the index map of `X` as the
   bijection.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Induced where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base                using  ( Fin )
open import Data.Fin.Properties          using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.Product.Base            using  ( Σ-syntax ; _,_ ; proj₁
                                                ; _×_ ; ∃-syntax )
open import Data.Sum.Base                using  ( inj₁ ; inj₂ )
open import Function.Bundles             using  ( Func ; Inverse ; Injection
                                                ; _⇔_ ; mk⇔ ; Equivalence )
open import Function.Properties.Inverse  using  ( Inverse⇒Injection )
open import Level                        using  ( Level ; _⊔_ ; 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.Definitions  using  ( Decidable )
open import Relation.Binary.PropositionalEquality
                                         using  ( sym )
open import Relation.Unary               using  ( _∈_ ; _≐_ )

import Function.Construct.Identity as Identity
import Relation.Binary.PropositionalEquality as ≡

-- Imports from agda-algebras --------------------------------------------------
open import Setoid.Functions.Inverses
                                     using  ( eq )
open import Setoid.Functions.Surjective
                                     using  ( IsSurjective )
open import Setoid.Homomorphisms.Isomorphisms
                                     using  ( _≅_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Finite.Setoid           using  ( FiniteSetoid ; Finᶠ )
open import Groups.Permutations.Actions    using  ( Action ; Equivalent
                                                  ; natural ; module Actions )
open import Groups.Permutations.Orbits     using  ( module OrbitsBy )
open import Groups.Permutations.Primitivity
                                           using  ( module Primitivity )
open import Groups.Permutations.Representations
                                           using  ( module RepresentationBy )
open import Groups.Permutations.Symmetric  using  ( Sym )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Group         using  ( module AsGroup )

private variable α ρ α′ ρ′ ξ ℓ ξ′ ℓ′ : Level

open FiniteSetoid using ( size ; idx )
open Func using () renaming ( to to _⟨$⟩_ )
```
-->

#### The same action of two groups

`EquivalentAlong ψ A B` is the structure of an equivalence of the action `A` of
`𝔾` on `X` with the action `B` of `ℍ` on `Y` along `ψ`, a map of the setoids of
the two groups: a bijection of `X` with `Y` that sends `x · g` to (the image of
`x`) `· ψ(g)`.  Nothing is asked of `ψ` here; the converses among what the
equivalence carries, below, need it onto, and the books' notion needs it an
isomorphism.

```agda
record EquivalentAlong
  {𝔾 : FiniteGroup α ρ} {ℍ : FiniteGroup α′ ρ′}
  {X : Setoid ξ ℓ} {Y : Setoid ξ′ ℓ′}
  (ψ : Func (FiniteGroup.setoid 𝔾) (FiniteGroup.setoid ℍ))
  (A : Action 𝔾 X) (B : Action ℍ Y)
  : Type (α ⊔ ξ ⊔ ℓ ⊔ ξ′ ⊔ ℓ′) where
  open Action A  using () renaming ( _·_ to _·₁_ )
  open Action B  using () renaming ( _·_ to _·₂_ )
  open Setoid Y  using () renaming ( _≈_ to _≈₂_ )
  field
    bijection    : Inverse X Y
    equivariant  : ∀ x g →  Inverse.to bijection (x ·₁ g)
                            ≈₂ Inverse.to bijection x ·₂ (ψ ⟨$⟩ g)
```

An equivalence of two actions of one group, `Equivalent`, gives one
along the identity map of the group, and one along the identity gives an
`Equivalent`: the two records have the same fields.

```agda
-- An equivalence of two actions of one group is one along the identity ...
equivalent⇒along : {𝔾 : FiniteGroup α ρ} {X : Setoid ξ ℓ} {Y : Setoid ξ′ ℓ′}
  {A : Action 𝔾 X} {B : Action 𝔾 Y}
  → Equivalent A B
  → EquivalentAlong (Identity.function (FiniteGroup.setoid 𝔾)) A B
equivalent⇒along E = record  { bijection    = Equivalent.bijection E
                             ; equivariant  = Equivalent.equivariant E }

-- ... and one along the identity is an equivalence of the two actions.
along⇒equivalent : {𝔾 : FiniteGroup α ρ} {X : Setoid ξ ℓ} {Y : Setoid ξ′ ℓ′}
  {A : Action 𝔾 X} {B : Action 𝔾 Y}
  → EquivalentAlong (Identity.function (FiniteGroup.setoid 𝔾)) A B
  → Equivalent A B
along⇒equivalent E = record  { bijection    = EquivalentAlong.bijection E
                             ; equivariant  = EquivalentAlong.equivariant E }
```

#### What an equivalence carries along any map

Everything in this part and the next is about one equivalence `E` of an action
`A` of `𝔾` on `X` with an action `B` of `ℍ` on `Y`, along a map `ψ`, the
parameter of the module `Along`, with a finite structure and a decision
procedure for the equality of `X` and of `Y`, as `Groups.Permutations.Orbits`'
`OrbitsBy` and `Groups.Permutations.Primitivity`'s `Primitivity` take them.  The
primed names are those of `B`.  This part asks nothing of `ψ`, so it holds along
the inclusion of a subgroup as it does along a map onto `ℍ`.

<!--
```agda
module Along
  {𝔾    : FiniteGroup α ρ}
  {ℍ    : FiniteGroup α′ ρ′}
  {X    : Setoid ξ ℓ}
  {Y    : Setoid ξ′ ℓ′}
  {ψ    : Func (FiniteGroup.setoid 𝔾) (FiniteGroup.setoid ℍ)}
  {A    : Action 𝔾 X}
  {B    : Action ℍ Y}
  (E    : EquivalentAlong ψ A B)
  (F    : FiniteSetoid X)
  (_≟_  : Decidable (Setoid._≈_ X))
  (F′   : FiniteSetoid Y)
  (_≟′_ : Decidable (Setoid._≈_ Y))
  where
  open FiniteGroup 𝔾  using () renaming ( Carrier to G )
  open FiniteGroup ℍ  using () renaming ( Carrier to H )
  open Setoid (FiniteGroup.setoid ℍ)
                      using () renaming  ( _≈_ to _≈ᴴ_ ; refl to ≈ᴴrefl
                                         ; sym to ≈ᴴsym )
  open Setoid X       using ( Carrier )
                      renaming ( _≈_ to _≈₁_ ; sym to ≈₁sym ; trans to ≈₁trans )
  open Setoid Y       using ()
                      renaming  ( Carrier to Carrier′ ; _≈_ to _≈₂_
                                ; refl to ≈₂refl ; sym to ≈₂sym
                                ; trans to ≈₂trans )
  open Action A       using () renaming ( _·_ to _·₁_ )
  open Action B       using () renaming ( _·_ to _·₂_ ; ·-cong to ·₂-cong )
  open Subgroups 𝔾    using ( set )
  open Subgroups ℍ    using () renaming ( set to set′ )
  open OrbitsBy A F _≟_
                      using ( SameOrbit ; Transitive ; stabilizer )
  open OrbitsBy B F′ _≟′_
                      using () renaming  ( SameOrbit to SameOrbit′
                                         ; Transitive to Transitive′
                                         ; stabilizer to stabilizer′ )
  open Primitivity A F _≟_
                      using ( Congruence ; Primitive )
  open Primitivity B F′ _≟′_
                      using () renaming  ( Congruence to Congruence′
                                         ; Primitive to Primitive′ )
  open EquivalentAlong E  using ( bijection ; equivariant )
  open Inverse bijection  using  ( to ; from ; to-cong ; from-cong
                                 ; strictlyInverseˡ ; strictlyInverseʳ )

  private
    variable ℓ″ : Level

    -- The relation of a congruence of A ...
    rel : Congruence ℓ″ → Carrier → Carrier → Type ℓ″
    rel = Primitivity.Congruence._∼_

    -- ... and of a congruence of B.
    rel′ : Congruence′ ℓ″ → Carrier′ → Carrier′ → Type ℓ″
    rel′ = Primitivity.Congruence._∼_

    module C  = Primitivity.Congruence {A = A} {F = F} {_≟_ = _≟_}
    module C′ = Primitivity.Congruence {A = B} {F = F′} {_≟_ = _≟′_}

    -- The bijection is one-to-one.
    to-injective : ∀ {x y} → to x ≈₂ to y → x ≈₁ y
    to-injective = Injection.injective (Inverse⇒Injection bijection)
```
-->

Orbits and transitivity, from `G` to `H`.  If `x · g ≈ y`, then `ψ(g)` carries
the image of `x` to the image of `y`.  So points in one orbit of `G` have their
images in one orbit of `H`; and if `G` is transitive on `X` then `H` is
transitive on `Y`, every point of `Y` being the image of a point of `X`.

```agda
  -- If x and y lie in one orbit of G, their images lie in one orbit of H.
  sameOrbit⇒ : (x y : Carrier) → SameOrbit x y → SameOrbit′ (to x) (to y)
  sameOrbit⇒ x y (g , p) =
    ψ ⟨$⟩ g , ≈₂trans (≈₂sym (equivariant x g)) (to-cong p)

  -- If G is transitive on X, then H is transitive on Y.
  transitive⇒ : Transitive → Transitive′
  transitive⇒ tr y y′ with sameOrbit⇒ _ _ (tr (from y) (from y′))
  ... | h , q =
    h , ≈₂trans  (·₂-cong (≈₂sym (strictlyInverseˡ y)) ≈ᴴrefl)
                 (≈₂trans q (strictlyInverseˡ y′))
```

Stabilizers.  `g` fixes `x` exactly when `ψ(g)` fixes the image of `x`, since
the bijection is one-to-one.

```agda
  -- g fixes x exactly when ψ(g) fixes the image of x.
  stabilizer⇔ : (x : Carrier) (g : G)
    → g ∈ set (stabilizer x) ⇔ ψ ⟨$⟩ g ∈ set′ (stabilizer′ (to x))
  stabilizer⇔ x g =
    mk⇔  (λ p → ≈₂trans (≈₂sym (equivariant x g)) (to-cong p))
         (λ q → to-injective (≈₂trans (equivariant x g) q))
```

Congruences, from `H` to `G`.  A congruence of `H` on `Y` is carried back to `X`
along the bijection: `x` and `x′` are related when their images are.  It is
G-invariant, since the image of `x · g` is (the image of `x`) `· ψ(g)`.

```agda
  -- A congruence of H on Y, carried back to X.
  carryBack : Congruence′ ℓ″ → Congruence ℓ″
  carryBack θ = record
    { _∼_            = λ x x′ → rel′ θ (to x) (to x′)
    ; isEquivalence  = record  { refl   = C′.∼refl θ
                               ; sym    = C′.∼sym θ
                               ; trans  = C′.∼trans θ }
    ; _∼?_           = λ x x′ → C′._∼?_ θ (to x) (to x′)
    ; ≈⇒∼            = λ e → C′.≈⇒∼ θ (to-cong e)
    ; ∼-·            = λ {x} {x′} g r
                       → C′.∼trans θ  (C′.≈⇒∼ θ (equivariant x g))
                           (C′.∼trans θ  (C′.∼-· θ (ψ ⟨$⟩ g) r)
                                         (C′.≈⇒∼ θ (≈₂sym (equivariant x′ g))))
    }
```

Primitivity, from `G` to `H`.  Let `G` be primitive on `X`, and `θ` a congruence
of `H` on `Y`.  The congruence it is carried back to is equality or the
universal relation; and then so is `θ`, since every point of `Y` is the image of
its preimage and the bijection respects equality.  So `H` is primitive on `Y`.

```agda
  -- If G is primitive on X, then H is primitive on Y.
  primitive⇒ : Primitive ℓ″ → Primitive′ ℓ″
  primitive⇒ (tr , triv) = transitive⇒ tr , λ θ → trivial θ
    where
    trivial : (θ : Congruence′ _) → Primitivity.Trivial B F′ _≟′_ θ
    trivial θ with triv (carryBack θ)
    ... | inj₁ equality = inj₁ λ y y′ r →
      ≈₂trans  (≈₂sym (strictlyInverseˡ y))
               (≈₂trans  (to-cong (equality (from y) (from y′)
                           (C′.∼trans θ  (C′.≈⇒∼ θ (strictlyInverseˡ y))
                             (C′.∼trans θ r
                               (C′.≈⇒∼ θ (≈₂sym (strictlyInverseˡ y′)))))))
                         (strictlyInverseˡ y′))
    ... | inj₂ universal = inj₂ λ y y′ →
      C′.∼trans θ  (C′.≈⇒∼ θ (≈₂sym (strictlyInverseˡ y)))
                   (C′.∼trans θ  (universal (from y) (from y′))
                                 (C′.≈⇒∼ θ (strictlyInverseˡ y′)))
```

#### What it carries along a map onto

When `ψ` is onto `ℍ` (the Agda Universal Algebra Library's `IsSurjective`), each
of these has its converse; `onto` is the hypothesis of the rest of the module
`Along`, an argument of each of its names.

Orbits and transitivity.  If `h` carries the image of `x` to the image of `y`,
then `h` is `ψ(g)` for some `g`, and `g` carries `x` to `y`, since the bijection
is one-to-one.

```agda
  module _ (onto : IsSurjective ψ) where

    -- x and y lie in one orbit of G exactly when their images lie in one
    -- orbit of H.
    sameOrbit⇔ : (x y : Carrier) → SameOrbit x y ⇔ SameOrbit′ (to x) (to y)
    sameOrbit⇔ x y = mk⇔ (sameOrbit⇒ x y) back
      where
      back : SameOrbit′ (to x) (to y) → SameOrbit x y
      back (h , q) with onto {h}
      ... | eq g h≈ψg =
        g , to-injective
              (≈₂trans  (equivariant x g)
                        (≈₂trans (·₂-cong ≈₂refl (≈ᴴsym h≈ψg)) q))

    -- G is transitive on X exactly when H is transitive on Y.
    transitive⇔ : Transitive ⇔ Transitive′
    transitive⇔ = mk⇔ transitive⇒
      (λ tr′ x y → Equivalence.from (sameOrbit⇔ x y) (tr′ (to x) (to y)))
```

Stabilizers.  Every element of `H` is `ψ(g)` for some `g`, so the stabilizer of
the image of `x` is the image under `ψ` of the stabilizer of `x`, the set of the
`h` with `ψ(g) ≈ h` for some `g` in `G_x`.

```agda
    -- The stabilizer of the image of x is the image of the stabilizer of
    -- x.
    stabilizer-image : (x : Carrier)
      → set′ (stabilizer′ (to x))
        ≐ (λ h → ∃[ g ] (g ∈ set (stabilizer x) × ψ ⟨$⟩ g ≈ᴴ h))
    stabilizer-image x = (λ {h} → there {h}) , (λ {h} → back {h})
      where
      there : ∀ {h} → h ∈ set′ (stabilizer′ (to x))
        → ∃[ g ] (g ∈ set (stabilizer x) × ψ ⟨$⟩ g ≈ᴴ h)
      there {h} q with onto {h}
      ... | eq g h≈ψg =
        g ,
        Equivalence.from (stabilizer⇔ x g)
          (≈₂trans (·₂-cong ≈₂refl (≈ᴴsym h≈ψg)) q) ,
        ≈ᴴsym h≈ψg

      back : ∀ {h} → ∃[ g ] (g ∈ set (stabilizer x) × ψ ⟨$⟩ g ≈ᴴ h)
        → h ∈ set′ (stabilizer′ (to x))
      back (g , p , ψg≈h) =
        ≈₂trans  (·₂-cong ≈₂refl (≈ᴴsym ψg≈h))
                 (Equivalence.to (stabilizer⇔ x g) p)
```

Congruences, from `G` to `H`.  A congruence `θ` of `G` on `X` is carried to `Y`:
`y` and `y′` are related when their preimages are.  It is H-invariant since each
`h` is `ψ(g)` for some `g`, and the preimage of `y · ψ(g)` is (the preimage of
`y`) `· g`.

```agda
    private
      -- With h ≈ ψ(g), the preimage of y · h is (the preimage of y) · g.
      from-· : ∀ y {h} g → h ≈ᴴ ψ ⟨$⟩ g → from (y ·₂ h) ≈₁ from y ·₁ g
      from-· y {h} g h≈ψg =
        ≈₁trans
          (from-cong (≈₂trans  (·₂-cong (≈₂sym (strictlyInverseˡ y)) h≈ψg)
                               (≈₂sym (equivariant (from y) g))))
          (strictlyInverseʳ (from y ·₁ g))

      -- The carried relation is H-invariant.
      carry-· : (θ : Congruence ℓ″) {y y′ : Carrier′} (h : H)
        → rel θ (from y) (from y′) → rel θ (from (y ·₂ h)) (from (y′ ·₂ h))
      carry-· θ {y} {y′} h r with onto {h}
      ... | eq g h≈ψg =
        C.∼trans θ  (C.≈⇒∼ θ (from-· y g h≈ψg))
                    (C.∼trans θ  (C.∼-· θ g r)
                                 (C.≈⇒∼ θ (≈₁sym (from-· y′ g h≈ψg))))

    -- A congruence of G on X, carried to Y.
    carry : Congruence ℓ″ → Congruence′ ℓ″
    carry θ = record
      { _∼_            = λ y y′ → rel θ (from y) (from y′)
      ; isEquivalence  = record  { refl   = C.∼refl θ
                                 ; sym    = C.∼sym θ
                                 ; trans  = C.∼trans θ }
      ; _∼?_           = λ y y′ → C._∼?_ θ (from y) (from y′)
      ; ≈⇒∼            = λ e → C.≈⇒∼ θ (from-cong e)
      ; ∼-·            = λ {y} {y′} → carry-· θ {y} {y′}
      }
```

Primitivity.  Let `H` be primitive on `Y`, and `θ` a congruence of `G` on `X`.
The congruence it is carried to is equality or the universal relation, and then
so is `θ`, as before with the two sides exchanged.  With `primitive⇒`, `G` is
primitive on `X` exactly when `H` is primitive on `Y`.  Each direction uses one
carried congruence; that carrying a congruence there and back gives it again is
not stated, nor used.

```agda
    -- G is primitive on X exactly when H is primitive on Y.
    primitive⇔ : Primitive ℓ″ ⇔ Primitive′ ℓ″
    primitive⇔ = mk⇔ primitive⇒ back
      where
      back : Primitive′ ℓ″ → Primitive ℓ″
      back (tr′ , triv′) = Equivalence.from transitive⇔ tr′ , λ θ → trivial θ
        where
        trivial : (θ : Congruence _) → Primitivity.Trivial A F _≟_ θ
        trivial θ with triv′ (carry θ)
        ... | inj₁ equality = inj₁ λ x x′ r →
          to-injective (equality (to x) (to x′)
            (C.∼trans θ  (C.≈⇒∼ θ (strictlyInverseʳ x))
                         (C.∼trans θ r
                           (C.≈⇒∼ θ (≈₁sym (strictlyInverseʳ x′))))))
        ... | inj₂ universal = inj₂ λ x x′ →
          C.∼trans θ  (C.≈⇒∼ θ (≈₁sym (strictlyInverseʳ x)))
                      (C.∼trans θ  (universal (to x) (to x′))
                                   (C.≈⇒∼ θ (strictlyInverseʳ x′)))
```

#### The induced group and its natural action

Everything in this part is about one action `A` of a finite group `𝔾` on a
finite setoid `X` with a decision procedure `_≟_` for its equality, the
parameters of the module `InducedBy`, as they are of
`Groups.Permutations.Representations`' `RepresentationBy`; the module
`Induced A F`, at the end, takes the equality that `X`'s enumeration decides.

The *induced group* is the image of the permutation representation, taken as a
finite group (`Groups.Subgroups.Group`): its elements are the permutations
`φ(g)`, each with an element `g` that it is the image of.  It acts on `Fin n` by
the natural action of `Sym(n)`, restricted (`Groups.Permutations.Actions`'
`restrict` and `natural`), as every group of permutations of `Fin n` does.

<!--
```agda
module InducedBy
  {𝔾    : FiniteGroup α ρ}
  {X    : Setoid ξ ℓ}
  (A    : Action 𝔾 X)
  (F    : FiniteSetoid X)
  (_≟_  : Decidable (Setoid._≈_ X))
  where
  open FiniteGroup 𝔾  using () renaming ( Carrier to G )
  open Setoid X       using ( Carrier )
  open Subgroups 𝔾    using ( set )
  open RepresentationBy A F _≟_
                      using  ( image ; permutation-⟨$⟩ ; toImage ; toImage-onto
                             ; Faithful ; faithful⇒≅ )
  open OrbitsBy A F _≟_
                      using ( Transitive ; stabilizer )
  open Primitivity A F _≟_
                      using ( Primitive )
```
-->

```agda
  -- The image as a finite group: the permutation group that the action
  -- induces.
  inducedGroup : FiniteGroup α 0ℓ
  inducedGroup = AsGroup.asFiniteGroup (Sym (size F)) image

  -- Its natural action on the positions.
  inducedAction : Action inducedGroup (≡.setoid (Fin (size F)))
  inducedAction = Actions.restrict (Sym (size F)) image (natural (size F))
```

<!--
```agda
  open Setoid (FiniteGroup.setoid inducedGroup)
                      using () renaming ( _≈_ to _≈ᴵ_ )
  open Subgroups inducedGroup
                      using () renaming ( set to setᴵ )
  open OrbitsBy inducedAction (Finᶠ (size F)) _≟ᶠ_
                      using () renaming  ( Transitive to Transitiveᴵ
                                         ; stabilizer to stabilizerᴵ )
  open Primitivity inducedAction (Finᶠ (size F)) _≟ᶠ_
                      using () renaming ( Primitive to Primitiveᴵ )

  private variable ℓ″ : Level
```
-->

The action of `G` on `X` is equivalent to the natural action of the induced
group along `g ↦ φ(g)`, which is onto it (`Groups.Permutations.Representations`'
`toImage` and `toImage-onto`): the bijection is the index map of `X`, and the
position of `x · g` is the position of `x` acted on by `φ(g)`, which is `π(g)`
at the position of `x`.

```agda
  -- The action of G on X is the natural action of the induced group, along
  -- g ↦ φ(g) and the index map of X.
  induced-≃ : EquivalentAlong toImage A inducedAction
  induced-≃ = record
    { bijection    = FiniteSetoid.↔Fin F
    ; equivariant  = λ x g → sym (permutation-⟨$⟩ g x)
    }
```

So transitivity, the stabilizer of a point and primitivity pass between `G` on
`X` and the induced group on `Fin n`: the lemmas of `Along`, at this equivalence
and this map onto.  An element of the induced group is a triple `(σ, g, p)`, and
`toImage` sends `g` to `(φ(g), g, refl)`.

```agda
  private
    module I = Along induced-≃ F _≟_ (Finᶠ (size F)) _≟ᶠ_

  -- G is transitive on X exactly when the induced group is transitive.
  induced-transitive⇔ : Transitive ⇔ Transitiveᴵ
  induced-transitive⇔ = I.transitive⇔ (λ {u} → toImage-onto {u})

  -- g fixes x exactly when φ(g) fixes the position of x ...
  induced-stabilizer⇔ : (x : Carrier) (g : G)
    → g ∈ set (stabilizer x) ⇔ toImage ⟨$⟩ g ∈ setᴵ (stabilizerᴵ (idx F x))
  induced-stabilizer⇔ = I.stabilizer⇔

  -- ... so the stabilizer of the position of x in the induced group is the
  -- image of the stabilizer of x.
  induced-stabilizer : (x : Carrier)
    → setᴵ (stabilizerᴵ (idx F x))
      ≐ (λ s → ∃[ g ] (g ∈ set (stabilizer x) × toImage ⟨$⟩ g ≈ᴵ s))
  induced-stabilizer = I.stabilizer-image (λ {u} → toImage-onto {u})

  -- G is primitive on X exactly when the induced group is primitive.
  induced-primitive⇔ : Primitive ℓ″ ⇔ Primitiveᴵ ℓ″
  induced-primitive⇔ = I.primitive⇔ (λ {u} → toImage-onto {u})
```

For a faithful action `g ↦ φ(g)` is an isomorphism of `G` with the induced group
(`faithful⇒≅`), and the equivalence above is along it: Rose's equivalence of the
two actions (4.19).  His Exercise 198 states it for every set in bijection with
`X`; this is its case at the positions.

```agda
  -- A faithful action is the natural action of the induced group along an
  -- isomorphism of the groups.
  faithful⇒equivalent : Faithful
    → Σ[ φ ∈ FiniteGroup.algebra 𝔾 ≅ FiniteGroup.algebra inducedGroup ]
        EquivalentAlong (proj₁ (_≅_.to φ)) A inducedAction
  faithful⇒equivalent faithful = faithful⇒≅ faithful , induced-≃
```

The induced group of `A` on the finite setoid `X`, with the equality that `X`'s
enumeration decides.

```agda
-- The induced group, with X's equality decided by its enumeration.
module Induced
  {α ρ ξ ℓ : Level}
  {𝔾  : FiniteGroup α ρ}
  {X  : Setoid ξ ℓ}
  (A  : Action 𝔾 X)
  (F  : FiniteSetoid X)
  = InducedBy A F (FiniteSetoid._≟_ F)
```
