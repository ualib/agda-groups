---
layout: default
file: "src/Groups/Permutations/Pairs.lagda.md"
title: "Groups.Permutations.Pairs module"
date: "2026-12-04"
author: "the agda-groups development team"
---

### Pairs of points

This is the `Groups.Permutations.Pairs` module of the agda-groups library.

An action of a finite group `G` on a setoid `X` (`Groups.Permutations.Actions`,
`x · g`, a right action) induces actions on the pairs of distinct points of `X`,
ordered and unordered, and these define two degrees of transitivity (Cameron,
*Permutation Groups*, 1999, § 1.8 and § 5.2), as follows:

+  **the ordered pairs** `(x, y)` of points with `x ≠ y`, compared
   componentwise, on which `G` acts by `(x, y) · g = (x · g, y · g)`; `G` is
   *2-transitive* on `X` when it is transitive on them (Cameron, § 1.8);
+  **the unordered pairs** `{x, y}` of distinct points: the same pairs, with
   `(x, y)` and `(y, x)` the same, on which `G` acts by the same rule; `G` is
   *2-homogeneous* on `X` when it is transitive on them, which Cameron (§ 5.2)
   calls 2-set-transitive, the number `f₂(G)` of orbits on the 2-element subsets
   being 1;
+  **the setwise stabilizer** `G_{a,b}` of the pair `{a, b}`: its stabilizer in
   the action on unordered pairs, the `g` that fix `a` and `b` or exchange them,
   a decidable subgroup.

Both setoids are finite: the ordered pairs are a decidable subset of `X × X`
(`Groups.Finite.Sum`'s `_×ᶠ_`), and the unordered pairs are its classes under
"the same pair" (`Partition`), enumerated by first members.  Both transitivities
are decided by `Groups.Permutations.Orbits`' searches.  A 2-transitive group is
2-homogeneous, since an ordered pair carried to another carries its unordered
pair along (Cameron, § 5.2: `f₂(G) ≤ F₂(G)`), and transitive, since `(x, y)`
carried to `(y, x)` carries `x` to `y`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Pairs where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Product.Base            using  ( Σ ; _,_ ; _×_ )
open import Data.Product.Relation.Binary.Pointwise.NonDependent
                                         using  ( _×ₛ_ )
open import Data.Sum.Base                using  ( _⊎_ ; inj₁ ; inj₂ )
open import Level                        using  ( Level ; _⊔_ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.Definitions  using  ( Decidable )
open import Relation.Nullary.Decidable   using  ( Dec ; yes ; no ; ¬? ; _×?_
                                                ; _⊎?_ )
open import Relation.Nullary.Negation    using  ( ¬_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Subgroups
                                     using  ( DecSubgroup )
open import Overture.Relations       using  ( Equivalence )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group          using  ( FiniteGroup )
open import Groups.Finite.Setoid         using  ( FiniteSetoid )
open import Groups.Finite.Subset         using  ( DecSubset ; subsetoid
                                                ; module Counting )
open import Groups.Finite.Sum            using  ( _×ᶠ_ ; module Partition )
open import Groups.Permutations.Actions  using  ( Action )
open import Groups.Permutations.Orbits   using  ( module OrbitsBy )

private variable α ρ ξ ℓ : Level
```
-->

Everything below is about one action `A` of a finite group `𝔾` on a finite
setoid `X` with a decision procedure `_≟_` for its equality, the parameters of
the module `Pairs`, as they are of `Groups.Permutations.Orbits`' `OrbitsBy`;
`FiniteSetoid`'s `_≟_` is one.

<!--
```agda
module Pairs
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

  open FiniteGroup 𝔾  using () renaming ( Carrier to G )
  open Group-Op 𝒢     using ( ε )
  open Action A       using ( _·_ ; ·-cong ; ·-ε ; ·-∙ ; ·-injective )
  open Setoid X       using ( Carrier ; _≈_ )
                      renaming ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans )
  open OrbitsBy A F _≟_  using ( Transitive )
```
-->

#### Ordered pairs

The pairs `(x, y)` with `x ≠ y` are a decidable subset of `X × X`, and so a
finite setoid, compared componentwise.  `G` acts on them componentwise: `x · g`
and `y · g` are distinct, since each element acts one to one.

```agda
  -- The pairs (x, y) of X × X with x ≠ y.
  distinct : DecSubset (X ×ₛ X) ℓ
  distinct = record
    { set       = λ (x , y) → ¬ x ≈ y
    ; respects  = λ (x≈u , y≈v) x≉y u≈v
                  → x≉y (≈trans x≈u (≈trans u≈v (≈sym y≈v)))
    ; decide    = λ (x , y) → ¬? (x ≟ y)
    }

  -- A pair of distinct points.
  Pair : Type (ξ ⊔ ℓ)
  Pair = Σ (Carrier × Carrier) (DecSubset.set distinct)

  -- The pair (x, y), for x ≠ y.
  pair : (x y : Carrier) → ¬ x ≈ y → Pair
  pair x y x≉y = (x , y) , x≉y

  -- The ordered pairs, compared componentwise ...
  orderedSetoid : Setoid (ξ ⊔ ℓ) ℓ
  orderedSetoid = subsetoid distinct

  -- ... a finite setoid ...
  ordered : FiniteSetoid orderedSetoid
  ordered = Counting.finite (F ×ᶠ F) distinct

  -- ... whose equality is decided componentwise.
  _≟ᵒ_ : Decidable (Setoid._≈_ orderedSetoid)
  ((x , y) , _) ≟ᵒ ((u , v) , _) = (x ≟ u) ×? (y ≟ v)

  -- The action on pairs: (x, y) · g = (x · g, y · g).
  _·ᵖ_ : Pair → G → Pair
  ((x , y) , x≉y) ·ᵖ g = (x · g , y · g) , λ e → x≉y (·-injective g e)

  -- G acting on the ordered pairs.
  orderedAction : Action 𝔾 orderedSetoid
  orderedAction = record
    { _·_     = _·ᵖ_
    ; ·-cong  = λ (x≈u , y≈v) g≈h → ·-cong x≈u g≈h , ·-cong y≈v g≈h
    ; ·-ε     = λ ((x , y) , _) → ·-ε x , ·-ε y
    ; ·-∙     = λ ((x , y) , _) g h → ·-∙ x g h , ·-∙ y g h
    }
```

#### Unordered pairs

Two pairs are the same unordered pair when they agree componentwise or
crosswise.  This is an equivalence, decided by four comparisons and coarser than
the componentwise equality, so the unordered pairs are the classes of the
ordered ones (`Partition`), a finite setoid enumerated by first members.  `G`
acts on them by the same rule, since it carries crosswise agreement to crosswise
agreement.

```agda
  -- (x, y) and (u, v) are the same unordered pair.
  SamePair : Pair → Pair → Type ℓ
  SamePair ((x , y) , _) ((u , v) , _) = (x ≈ u × y ≈ v) ⊎ (x ≈ v × y ≈ u)

  -- It is an equivalence ...
  samePair-equivalence : Equivalence Pair {ℓ}
  samePair-equivalence = SamePair , record
    { refl   = inj₁ (≈refl , ≈refl)
    ; sym    = λ  { (inj₁ (x≈u , y≈v)) → inj₁ (≈sym x≈u , ≈sym y≈v)
                  ; (inj₂ (x≈v , y≈u)) → inj₂ (≈sym y≈u , ≈sym x≈v) }
    ; trans  = λ  { (inj₁ (a , b)) (inj₁ (c , d))
                    → inj₁ (≈trans a c , ≈trans b d)
                  ; (inj₁ (a , b)) (inj₂ (c , d))
                    → inj₂ (≈trans a c , ≈trans b d)
                  ; (inj₂ (a , b)) (inj₁ (c , d))
                    → inj₂ (≈trans a d , ≈trans b c)
                  ; (inj₂ (a , b)) (inj₂ (c , d))
                    → inj₁ (≈trans a d , ≈trans b c) }
    }

  -- ... decided by four comparisons.
  samePair? : Decidable SamePair
  samePair? ((x , y) , _) ((u , v) , _) =
    ((x ≟ u) ×? (y ≟ v)) ⊎? ((x ≟ v) ×? (y ≟ u))

  private
    module U = Partition ordered samePair-equivalence samePair? inj₁

  -- The unordered pairs: the pairs under SamePair ...
  pairSetoid : Setoid (ξ ⊔ ℓ) ℓ
  pairSetoid = U.classSetoid

  -- ... a finite setoid, enumerated by first members.
  pairs : FiniteSetoid pairSetoid
  pairs = U.classes

  -- G acting on the unordered pairs.
  unorderedAction : Action 𝔾 pairSetoid
  unorderedAction = record
    { _·_     = _·ᵖ_
    ; ·-cong  = λ  { (inj₁ (a , b)) g≈h → inj₁ (·-cong a g≈h , ·-cong b g≈h)
                   ; (inj₂ (a , b)) g≈h → inj₂ (·-cong a g≈h , ·-cong b g≈h) }
    ; ·-ε     = λ ((x , y) , _) → inj₁ (·-ε x , ·-ε y)
    ; ·-∙     = λ ((x , y) , _) g h → inj₁ (·-∙ x g h , ·-∙ y g h)
    }
```

#### 2-transitivity, 2-homogeneity and the stabilizer of a pair

`G` is 2-transitive when it is transitive on the ordered pairs, and
2-homogeneous when it is transitive on the unordered pairs; both are
`OrbitsBy`'s `Transitive`, decided by its `transitive?`.  The setwise stabilizer
`G_{a,b}` of `{a, b}` is the stabilizer of the pair in the action on unordered
pairs: `g` lies in it when `a · g ≈ a` and `b · g ≈ b`, or `a · g ≈ b` and
`b · g ≈ a`.

```agda
  private
    module O₂ = OrbitsBy orderedAction ordered _≟ᵒ_
    module U₂ = OrbitsBy unorderedAction pairs samePair?

  -- G is 2-transitive on X: transitive on the ordered pairs ...
  2-Transitive : Type (α ⊔ ξ ⊔ ℓ)
  2-Transitive = O₂.Transitive

  -- ... which a search decides.
  2-transitive? : Dec 2-Transitive
  2-transitive? = O₂.transitive?

  -- G is 2-homogeneous on X: transitive on the unordered pairs ...
  2-Homogeneous : Type (α ⊔ ξ ⊔ ℓ)
  2-Homogeneous = U₂.Transitive

  -- ... which a search decides.
  2-homogeneous? : Dec 2-Homogeneous
  2-homogeneous? = U₂.transitive?

  -- The setwise stabilizer G_{a,b} of the pair {a, b}.
  pairStabilizer : (a b : Carrier) → ¬ a ≈ b → DecSubgroup 𝒢 ℓ
  pairStabilizer a b a≉b = U₂.stabilizer (pair a b a≉b)
```

A 2-transitive group is 2-homogeneous: the `g` that carries `(x, y)` to `(u, v)`
componentwise carries `{x, y}` to `{u, v}`.  And it is transitive: `x` is
carried to `x` by 1, and, when `x ≠ y`, to `y` by the `g` that carries `(x, y)`
to `(y, x)`.

```agda
  -- A 2-transitive group is 2-homogeneous ...
  2-transitive⇒2-homogeneous : 2-Transitive → 2-Homogeneous
  2-transitive⇒2-homogeneous t p q with t p q
  ... | g , e = g , inj₁ e

  -- ... and transitive.
  2-transitive⇒transitive : 2-Transitive → Transitive
  2-transitive⇒transitive t x y with x ≟ y
  ... | yes x≈y  = ε , ≈trans (·-ε x) x≈y
  ... | no x≉y   with t (pair x y x≉y) (pair y x (λ e → x≉y (≈sym e)))
  ...   | g , (xg≈y , _) = g , xg≈y
```
