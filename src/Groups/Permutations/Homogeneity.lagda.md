---
layout: default
file: "src/Groups/Permutations/Homogeneity.lagda.md"
title: "Groups.Permutations.Homogeneity module"
date: "2026-12-04"
author: "the agda-groups development team"
---

### A criterion for 2-homogeneity

This is the `Groups.Permutations.Homogeneity` module of the agda-groups
library.

It proves one criterion for a primitive group to be 2-homogeneous
(`Groups.Permutations.Pairs`; Cameron, *Permutation Groups*, 1999,
§ 5.2, says 2-set-transitive), from the definitions alone, as follows.

**Lemma.**  Let `G` act primitively on a finite set `X` with at least 3 points,
and let `a` and `b` be distinct points of `X`.  If some subgroup `H` of `G` maps
`{a, b}` to itself and is transitive on `X ∖ {a, b}`, then `G` is 2-homogeneous.
In particular, `G` is 2-homogeneous when the setwise stabilizer `G_{a,b}` is
transitive on `X ∖ {a, b}`.

The proof follows the idea of Higman's theorem (Cameron, Theorem 1.9), that a
connected component of an orbital graph is a block.  Let `Γ` be the graph on `X`
whose edges are the images under `G` of `{a, b}`: `x` and `y` are *adjacent*
when `{x, y}` is an image of `{a, b}`, that is, when it lies in the orbit of
`{a, b}` in the action on unordered pairs.  `G` acts on `Γ`, transitively on its
vertices, so every vertex has the same degree `d`: an element that carries `x`
to `y` carries the neighbors of `x` one to one onto those of `y`.  `H` maps
`{a, b}` to itself and is transitive on the other points, so each point `c`
outside `{a, b}` has the same number `t` of neighbors in `{a, b}`: an element of
`H` that carries `c` to `x` carries its neighbors in `{a, b}` to those of `x`.
The three cases are as follows:

1.  **`t = 0`**: `a` and `b` have no neighbor but each other, so every vertex
    has exactly one neighbor, and "`x = y`, or `x` and `y` are adjacent" is a
    congruence whose classes are the edges.  It relates `a` and `b`, and not a
    third point to `a`, so it is nontrivial, and `G` is not primitive.
2.  **`t = 1`**: no point is adjacent to both `a` and `b`, so the edge `{a, b}`,
    and with it every edge, lies in no triangle.  The neighbors `N(a)` and
    `N(b)` are disjoint, cover `X`, and hold no edge.  A point of `N(b)` has its
    `d` neighbors in `N(a)`, which has `d` points, so it is adjacent to all of
    `N(a)`: `Γ` is the complete bipartite graph with parts `N(a)` and `N(b)`,
    and "`x = y`, or `x` and `y` are not adjacent" is a congruence with those
    two classes, nontrivial, so `G` is not primitive.
3.  **`t = 2`**: every point other than `a` is adjacent to `a`.  An element that
    carries `a` to `x` carries this to `x`, so every two distinct points are
    adjacent: every pair is an image of `{a, b}`, and `G` is 2-homogeneous.

So in a primitive group only `t = 2` occurs.  The congruences of cases 1 and 2
are given explicitly, as `matching` and `bipartition`, each decided by a search
of `G`.  The counting is in case 2 alone, by `Groups.Finite.Subset`'s
`P⊆Q∧∣Q∣≤∣P∣⇒Q⊆P` (a decidable subset that holds another and is no larger lies
inside it), with `P` the neighbors of a point of `N(b)` and `Q = N(a)`; case 3
needs no counting, since the element that carries `a` to `x` does the work.

The graph is not a structure of its own: adjacency, the neighbors of a point and
its degree, on the one finite setoid `X`, are all that the proof needs.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Homogeneity where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Empty                   using  ( ⊥ ; ⊥-elim )
open import Data.Fin.Base                using  ( Fin ; zero ; suc )
open import Data.Fin.Properties          using  ( 0≢1+n )
open import Data.Nat.Base                using  ( ℕ ; _≤_ )
open import Data.Nat.Properties          using  ( <⇒≱ ; ≤-reflexive )
open import Data.Product.Base            using  ( Σ ; _,_ ; proj₁ ; proj₂ ; _×_
                                                ; ∃-syntax )
open import Data.Sum.Base                using  ( _⊎_ ; inj₁ ; inj₂ )
open import Function.Base                using  ( id )
open import Function.Bundles             using  ( Inverse ; _⇔_ ; mk⇔ )
open import Level                        using  ( Level ; _⊔_ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.Definitions  using  ( Decidable ; _Respects_ )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; sym )
open import Relation.Binary.Structures   using  ( IsEquivalence )
open import Relation.Nullary.Decidable   using  ( Dec ; yes ; no ; ¬? ; _×?_
                                                ; _⊎?_ ; _→?_
                                                ; decidable-stable )
open import Relation.Nullary.Negation    using  ( ¬_ )
open import Relation.Unary               using  ( _∈_ ; _⊆_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; DecSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group           using  ( FiniteGroup )
open import Groups.Finite.Setoid          using  ( FiniteSetoid ; Finᶠ
                                                 ; injective⇒≤ ; inverse⇒≡ )
open import Groups.Finite.Subset          using  ( DecSubset ; subsetoid
                                                 ; module Counting )
open import Groups.Permutations.Actions   using  ( Action )
open import Groups.Permutations.Orbits    using  ( module OrbitsBy )
open import Groups.Permutations.Pairs     using  ( module Pairs )
open import Groups.Permutations.Primitivity
                                          using  ( module Primitivity )
open import Groups.Subgroups.Basic        using  ( module Subgroups )

private variable α ρ ξ ℓ : Level
```
-->

Everything below is about one action `A` of a finite group `𝔾` on a finite
setoid `X` with a decision procedure `_≟_` for its equality, the parameters of
the module `Homogeneity`, and two distinct points `a` and `b`, the parameters of
the module inside it.

<!--
```agda
module Homogeneity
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

  open FiniteGroup 𝔾  using ( any? ) renaming ( Carrier to G )
  open Setoid (FiniteGroup.setoid 𝔾)
                      using () renaming  ( _≈_ to _≈ᴳ_ ; refl to ≈ᴳrefl
                                         ; sym to ≈ᴳsym )
  open Group-Op 𝒢     using ( _∙_ ; ε ; _⁻¹ )
  open Action A       using ( _·_ ; ·-cong ; ·-ε ; ·-∙ ; ·-⁻¹ ; ⁻¹-·
                            ; ·-injective )
  open Setoid X       using ( Carrier ; _≈_ )
                      renaming ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans )
  open FiniteSetoid F using ( size ) renaming ( any? to anyˣ? ; all? to allˣ? )
  open Counting F     using ( ∣_∣ ; finite ; P⊆Q∧∣Q∣≤∣P∣⇒Q⊆P )
  open Subgroups 𝔾    using ( set ; isSubgroup ; _∈?_ )
  open OrbitsBy A F _≟_  using ( Transitive )
  open Pairs A F _≟_     using  ( pair ; pairs ; samePair? ; unorderedAction
                                ; 2-Homogeneous ; pairStabilizer )
  open Primitivity A F _≟_
                      using  ( Congruence ; Primitive ; Imprimitive
                             ; imprimitive⇒¬primitive ; primitive-relevel )
  open OrbitsBy unorderedAction pairs samePair?
    using () renaming  ( SameOrbit to SamePairOrbit
                       ; orbit-equivalence to pair-equivalence )

  private variable ℓ′ ℓ₀ : Level
```
-->

#### Adjacency

`x` and `y` are adjacent when some `g` carries `{a, b}` to `{x, y}`, a search of
`G`.  This is, by definition, "`{x, y}` lies in the orbit of `{a, b}`" in the
action on unordered pairs (`adjacent⇔`).  Adjacency is symmetric, irreflexive
(`a · g` and `b · g` are distinct), respects equality, and is preserved and
reflected by `G`.

```agda
  module _ (a b : Carrier) (a≉b : ¬ a ≈ b) where

    -- x and y are adjacent: some g carries {a, b} to {x, y}.
    Adjacent : Carrier → Carrier → Type (α ⊔ ℓ)
    Adjacent x y = ∃[ g ] ((a · g ≈ x × b · g ≈ y) ⊎ (a · g ≈ y × b · g ≈ x))

    -- It is the orbit of the pair {a, b}.
    adjacent⇔ : ∀ {x y} (x≉y : ¬ x ≈ y)
      → Adjacent x y ⇔ SamePairOrbit (pair a b a≉b) (pair x y x≉y)
    adjacent⇔ _ = mk⇔ id id

    -- a and b are adjacent.
    adjacent-ab : Adjacent a b
    adjacent-ab = ε , inj₁ (·-ε a , ·-ε b)

    -- Adjacency is symmetric ...
    adjacent-sym : ∀ {x y} → Adjacent x y → Adjacent y x
    adjacent-sym (g , inj₁ e) = g , inj₂ e
    adjacent-sym (g , inj₂ e) = g , inj₁ e

    -- ... irreflexive ...
    adjacent-≉ : ∀ {x y} → Adjacent x y → ¬ x ≈ y
    adjacent-≉ (g , inj₁ (p , q)) x≈y =
      a≉b (·-injective g (≈trans p (≈trans x≈y (≈sym q))))
    adjacent-≉ (g , inj₂ (p , q)) x≈y =
      a≉b (·-injective g (≈trans p (≈trans (≈sym x≈y) (≈sym q))))

    -- ... respects equality ...
    adjacent-resp : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′
      → Adjacent x y → Adjacent x′ y′
    adjacent-resp x≈x′ y≈y′ (g , inj₁ (p , q)) =
      g , inj₁ (≈trans p x≈x′ , ≈trans q y≈y′)
    adjacent-resp x≈x′ y≈y′ (g , inj₂ (p , q)) =
      g , inj₂ (≈trans p y≈y′ , ≈trans q x≈x′)

    -- ... is preserved by G ...
    adjacent-· : ∀ {x y} k → Adjacent x y → Adjacent (x · k) (y · k)
    adjacent-· k (g , inj₁ (p , q)) =
      g ∙ k , inj₁ ( ≈trans (·-∙ a g k) (·-cong p ≈ᴳrefl)
                   , ≈trans (·-∙ b g k) (·-cong q ≈ᴳrefl) )
    adjacent-· k (g , inj₂ (p , q)) =
      g ∙ k , inj₂ ( ≈trans (·-∙ a g k) (·-cong p ≈ᴳrefl)
                   , ≈trans (·-∙ b g k) (·-cong q ≈ᴳrefl) )

    -- ... and reflected.
    adjacent-cancel : ∀ {x y} k → Adjacent (x · k) (y · k) → Adjacent x y
    adjacent-cancel {x} {y} k e =
      adjacent-resp (·-⁻¹ x k) (·-⁻¹ y k) (adjacent-· (k ⁻¹) e)

    -- Adjacency is decided by a search of G.
    adjacent? : Decidable Adjacent
    adjacent? x y = any? resp λ g
      → (((a · g) ≟ x) ×? ((b · g) ≟ y)) ⊎? (((a · g) ≟ y) ×? ((b · g) ≟ x))
      where
      resp : (λ g → (a · g ≈ x × b · g ≈ y) ⊎ (a · g ≈ y × b · g ≈ x))
             Respects _≈ᴳ_
      resp g≈h (inj₁ (p , q)) =
        inj₁ ( ≈trans (·-cong ≈refl (≈ᴳsym g≈h)) p
             , ≈trans (·-cong ≈refl (≈ᴳsym g≈h)) q )
      resp g≈h (inj₂ (p , q)) =
        inj₂ ( ≈trans (·-cong ≈refl (≈ᴳsym g≈h)) p
             , ≈trans (·-cong ≈refl (≈ᴳsym g≈h)) q )

    -- An edge {x, y} is carried onto {a, b}.
    pull : ∀ {x y} → Adjacent x y
      → ∃[ g ] ((x · g ≈ a × y · g ≈ b) ⊎ (x · g ≈ b × y · g ≈ a))
    pull (g , inj₁ (p , q)) = g ⁻¹ , inj₁ (back p , back q)
      where
      back : ∀ {u v} → u · g ≈ v → v · g ⁻¹ ≈ u
      back {u} e = ≈trans (·-cong (≈sym e) ≈ᴳrefl) (·-⁻¹ u g)
    pull (g , inj₂ (p , q)) = g ⁻¹ , inj₂ (back q , back p)
      where
      back : ∀ {u v} → u · g ≈ v → v · g ⁻¹ ≈ u
      back {u} e = ≈trans (·-cong (≈sym e) ≈ᴳrefl) (·-⁻¹ u g)
```

#### Neighbors and degrees

The neighbors of `x` are a decidable subset of `X`, and the degree of `x` is
their number.  An element `g` with `x · g ≈ y` maps the neighbors of `x` one to
one onto those of `y`, so in a transitive group every point has the same degree.

```agda
    -- The neighbors of x.
    neighbors : Carrier → DecSubset X (α ⊔ ℓ)
    neighbors x = record
      { set       = Adjacent x
      ; respects  = adjacent-resp ≈refl
      ; decide    = adjacent? x
      }

    -- The degree of x.
    degree : Carrier → ℕ
    degree x = ∣ neighbors x ∣

    -- g with x · g ≈ y maps the neighbors of x onto those of y.
    neighbors↔ : ∀ {x y} g → x · g ≈ y
      → Inverse (subsetoid (neighbors x)) (subsetoid (neighbors y))
    neighbors↔ {x} {y} g e = record
      { to         = λ (z , x~z)
                     → z · g , adjacent-resp e ≈refl (adjacent-· g x~z)
      ; from       = λ (w , y~w)
                     → w · g ⁻¹
                     , adjacent-resp yg⁻¹≈x ≈refl (adjacent-· (g ⁻¹) y~w)
      ; to-cong    = λ z≈z′ → ·-cong z≈z′ ≈ᴳrefl
      ; from-cong  = λ w≈w′ → ·-cong w≈w′ ≈ᴳrefl
      ; inverse    =  (λ {w} z≈ → ≈trans (·-cong z≈ ≈ᴳrefl) (⁻¹-· (proj₁ w) g))
                   ,  (λ {z} w≈ → ≈trans (·-cong w≈ ≈ᴳrefl) (·-⁻¹ (proj₁ z) g))
      }
      where
      yg⁻¹≈x : y · g ⁻¹ ≈ x
      yg⁻¹≈x = ≈trans (·-cong (≈sym e) ≈ᴳrefl) (·-⁻¹ x g)

    -- In a transitive G every point has the same degree.
    degree-regular : Transitive → ∀ x y → degree x ≡ degree y
    degree-regular tr x y with tr x y
    ... | g , e = inverse⇒≡ (finite (neighbors x)) (finite (neighbors y))
                            (neighbors↔ g e)
```

#### The points outside {a, b}

A point is *outside* `{a, b}` when it is neither `a` nor `b`.  When `X` has at
least three points there is one, found by a search: if every point were `a` or
`b`, then sending `a` to 0 and every other point to 1 would map `X` one to one
into `Fin 2`.  `H` is transitive outside `{a, b}` when it carries any point
outside `{a, b}` to any other, decided by searches of `X` and `G`.

```agda
    -- x is outside {a, b}.
    Outside : Carrier → Type ℓ
    Outside x = ¬ x ≈ a × ¬ x ≈ b

    private
      -- 0 for a point equal to a, 1 for any other.
      side : Carrier → Fin 2
      side z with z ≟ a
      ... | yes _  = zero
      ... | no _   = suc zero

      -- If every point other than a is b, side is one to one.
      side-inj : (∀ z → ¬ z ≈ a → z ≈ b) → ∀ {x y} → side x ≡ side y → x ≈ y
      side-inj only-b {x} {y} e with x ≟ a | y ≟ a
      ... | yes x≈a  | yes y≈a  = ≈trans x≈a (≈sym y≈a)
      ... | yes _    | no _     = ⊥-elim (0≢1+n e)
      ... | no _     | yes _    = ⊥-elim (0≢1+n (sym e))
      ... | no x≉a   | no y≉a   = ≈trans (only-b x x≉a) (≈sym (only-b y y≉a))

      -- Outside respects equality.
      outside-resp : Outside Respects _≈_
      outside-resp x≈y (x≉a , x≉b) =
        (λ e → x≉a (≈trans x≈y e)) , (λ e → x≉b (≈trans x≈y e))

      -- Outside is decided.
      outside? : ∀ x → Dec (Outside x)
      outside? x = ¬? (x ≟ a) ×? ¬? (x ≟ b)

    -- A point outside {a, b}, when X has at least three points.
    third-point : 3 ≤ size → ∃[ c ] Outside c
    third-point three with anyˣ? outside-resp outside?
    ... | yes w    = w
    ... | no none  =
      ⊥-elim (<⇒≱ three (injective⇒≤ F (Finᶠ 2) side (side-inj only-b)))
      where
      only-b : ∀ z → ¬ z ≈ a → z ≈ b
      only-b z z≉a = decidable-stable (z ≟ b) λ z≉b → none (z , z≉a , z≉b)

    -- H is transitive on the points outside {a, b} ...
    TransitiveOutside : DecSubgroup 𝒢 ℓ₀ → Type (α ⊔ ξ ⊔ ℓ ⊔ ℓ₀)
    TransitiveOutside H = ∀ x y → Outside x → Outside y
      → ∃[ h ] (h ∈ set H × x · h ≈ y)

    -- ... which searches decide.
    transitiveOutside? : (H : DecSubgroup 𝒢 ℓ₀) → Dec (TransitiveOutside H)
    transitiveOutside? H =
      allˣ? respˣ λ x → allˣ? (respʸ x) λ y
        → outside? x →? (outside? y →? any? (respᴴ x y) λ h
             → (h ∈? H) ×? ((x · h) ≟ y))
      where
      respᴴ : ∀ x y → (λ h → h ∈ set H × x · h ≈ y) Respects _≈ᴳ_
      respᴴ x y g≈h (g∈H , xg≈y) =
        IsSubgroup.respects (isSubgroup H) g≈h g∈H ,
        ≈trans (·-cong ≈refl (≈ᴳsym g≈h)) xg≈y

      respʸ : ∀ x → (λ y → Outside x → Outside y
                          → ∃[ h ] (h ∈ set H × x · h ≈ y)) Respects _≈_
      respʸ x y≈y′ f out-x out-y′ with f out-x (outside-resp (≈sym y≈y′) out-y′)
      ... | h , h∈H , e = h , h∈H , ≈trans e y≈y′

      respˣ : (λ x → ∀ y → Outside x → Outside y
                     → ∃[ h ] (h ∈ set H × x · h ≈ y)) Respects _≈_
      respˣ x≈x′ f y out-x′ out-y
        with f y (outside-resp (≈sym x≈x′) out-x′) out-y
      ... | h , h∈H , e = h , h∈H , ≈trans (·-cong (≈sym x≈x′) ≈ᴳrefl) e
```

#### The three cases

Let `H` map `{a, b}` to itself (`H ⊆ G_{a,b}`) and be transitive outside
`{a, b}`, and let `c` be a point outside `{a, b}`.  Whether `c` is adjacent to
`a` and to `b` is decided, and an `h` in `H` that carries `c` to another point
`x` outside `{a, b}` fixes `a` and `b` or exchanges them, so carries the
neighbors of `c` in `{a, b}` to those of `x`.  So the number `t` of neighbors in
`{a, b}` is the same for every point outside `{a, b}`, and one of three
statements holds: no such point is adjacent to `a` or to `b` (`t = 0`), each is
adjacent to exactly one of them (`t = 1`), or each is adjacent to both
(`t = 2`).

```agda
    -- t = 0: no point outside {a, b} is adjacent to a or to b ...
    NoneAdjacent : Type (α ⊔ ξ ⊔ ℓ)
    NoneAdjacent = ∀ x → Outside x → ¬ Adjacent x a × ¬ Adjacent x b

    -- ... t = 1: each is adjacent to exactly one of them ...
    OneAdjacent : Type (α ⊔ ξ ⊔ ℓ)
    OneAdjacent = ∀ x → Outside x
      → (Adjacent x a × ¬ Adjacent x b) ⊎ (¬ Adjacent x a × Adjacent x b)

    -- ... t = 2: each is adjacent to both.
    BothAdjacent : Type (α ⊔ ξ ⊔ ℓ)
    BothAdjacent = ∀ x → Outside x → Adjacent x a × Adjacent x b

    private
      -- If c · h ≈ x and u · h ≈ v, then c ~ u gives x ~ v ...
      carry : ∀ {c x u v} h → c · h ≈ x → u · h ≈ v
        → Adjacent c u → Adjacent x v
      carry h e₁ e₂ adj = adjacent-resp e₁ e₂ (adjacent-· h adj)

      -- ... and x ~ v gives c ~ u.
      carry⁻ : ∀ {c x u v} h → c · h ≈ x → u · h ≈ v
        → Adjacent x v → Adjacent c u
      carry⁻ h e₁ e₂ adj =
        adjacent-cancel h (adjacent-resp (≈sym e₁) (≈sym e₂) adj)

    -- With H as above, t is the same for every point outside {a, b}.
    adjacent-cases : (H : DecSubgroup 𝒢 ℓ₀)
      → set H ⊆ set (pairStabilizer a b a≉b) → TransitiveOutside H
      → ∀ c → Outside c → NoneAdjacent ⊎ OneAdjacent ⊎ BothAdjacent
    adjacent-cases H H⊆ trH c out-c with adjacent? c a | adjacent? c b
    ... | no ¬ca | no ¬cb = inj₁ none
      where
      none : NoneAdjacent
      none x out-x with trH c x out-c out-x
      ... | h , h∈H , e with H⊆ h∈H
      ...   | inj₁ (ah≈a , bh≈b) =  (λ xa → ¬ca (carry⁻ h e ah≈a xa))
                                 ,  (λ xb → ¬cb (carry⁻ h e bh≈b xb))
      ...   | inj₂ (ah≈b , bh≈a) =  (λ xa → ¬cb (carry⁻ h e bh≈a xa))
                                 ,  (λ xb → ¬ca (carry⁻ h e ah≈b xb))
    ... | yes ca | no ¬cb = inj₂ (inj₁ one)
      where
      one : OneAdjacent
      one x out-x with trH c x out-c out-x
      ... | h , h∈H , e with H⊆ h∈H
      ...   | inj₁ (ah≈a , bh≈b) =
        inj₁ (carry h e ah≈a ca , λ xb → ¬cb (carry⁻ h e bh≈b xb))
      ...   | inj₂ (ah≈b , bh≈a) =
        inj₂ ((λ xa → ¬cb (carry⁻ h e bh≈a xa)) , carry h e ah≈b ca)
    ... | no ¬ca | yes cb = inj₂ (inj₁ one)
      where
      one : OneAdjacent
      one x out-x with trH c x out-c out-x
      ... | h , h∈H , e with H⊆ h∈H
      ...   | inj₁ (ah≈a , bh≈b) =
        inj₂ ((λ xa → ¬ca (carry⁻ h e ah≈a xa)) , carry h e bh≈b cb)
      ...   | inj₂ (ah≈b , bh≈a) =
        inj₁ (carry h e bh≈a cb , λ xb → ¬ca (carry⁻ h e ah≈b xb))
    ... | yes ca | yes cb = inj₂ (inj₂ both)
      where
      both : BothAdjacent
      both x out-x with trH c x out-c out-x
      ... | h , h∈H , e with H⊆ h∈H
      ...   | inj₁ (ah≈a , bh≈b) = carry h e ah≈a ca , carry h e bh≈b cb
      ...   | inj₂ (ah≈b , bh≈a) = carry h e bh≈a cb , carry h e ah≈b ca
```

#### Case t = 0: a perfect matching

If no point outside `{a, b}` is adjacent to `a` or to `b`, the only neighbor of
`a` is `b` and the only neighbor of `b` is `a`.  An edge `{x, y}` is carried
onto `{a, b}`, so `y` has no neighbor but `x`: two neighbors of `y` are equal.
So "`x = y`, or `x` and `y` are adjacent" is transitive, a congruence whose
classes are the edges; it relates `a` and `b`, and not `c` and `a`.

```agda
    module _ (none : NoneAdjacent) where
      private
        -- A neighbor of b is a ...
        only-a : ∀ {w} → Adjacent w b → w ≈ a
        only-a {w} adj =
          decidable-stable (w ≟ a)
            λ w≉a → proj₂ (none w (w≉a , adjacent-≉ adj)) adj

        -- ... and a neighbor of a is b.
        only-b : ∀ {w} → Adjacent w a → w ≈ b
        only-b {w} adj =
          decidable-stable (w ≟ b)
            λ w≉b → proj₁ (none w (adjacent-≉ adj , w≉b)) adj

        -- Two neighbors of y are equal.
        unique : ∀ {x y z} → Adjacent x y → Adjacent z y → x ≈ z
        unique {x} {y} {z} xy zy with pull xy
        ... | k , inj₁ (xk≈a , yk≈b) =
          ·-injective k (≈trans xk≈a (≈sym (only-a (adjacent-resp ≈refl yk≈b
                                                     (adjacent-· k zy)))))
        ... | k , inj₂ (xk≈b , yk≈a) =
          ·-injective k (≈trans xk≈b (≈sym (only-b (adjacent-resp ≈refl yk≈a
                                                     (adjacent-· k zy)))))

      -- "x = y, or x and y are adjacent", a congruence ...
      matching : Congruence (α ⊔ ℓ)
      matching = record
        { _∼_            = λ x y → x ≈ y ⊎ Adjacent x y
        ; isEquivalence  = record
          { refl   = inj₁ ≈refl
          ; sym    = λ  { (inj₁ e)    → inj₁ (≈sym e)
                        ; (inj₂ adj)  → inj₂ (adjacent-sym adj) }
          ; trans  = λ  { (inj₁ e) (inj₁ e′) → inj₁ (≈trans e e′)
                        ; (inj₁ e) (inj₂ adj)
                          → inj₂ (adjacent-resp (≈sym e) ≈refl adj)
                        ; (inj₂ adj) (inj₁ e)
                          → inj₂ (adjacent-resp ≈refl e adj)
                        ; (inj₂ xy) (inj₂ yz)
                          → inj₁ (unique xy (adjacent-sym yz)) }
          }
        ; _∼?_           = λ x y → (x ≟ y) ⊎? adjacent? x y
        ; ≈⇒∼            = inj₁
        ; ∼-·            = λ  { g (inj₁ e)    → inj₁ (·-cong e ≈ᴳrefl)
                              ; g (inj₂ adj)  → inj₂ (adjacent-· g adj) }
        }

      -- ... and a nontrivial one: G is imprimitive.
      noneAdjacent⇒imprimitive : ∀ c → Outside c → Imprimitive (α ⊔ ℓ)
      noneAdjacent⇒imprimitive c (c≉a , c≉b) =
        matching ,
        ((a , b , inj₂ adjacent-ab , a≉b) ,
         (c , a , λ  { (inj₁ e)    → c≉a e
                     ; (inj₂ adj)  → proj₁ (none c (c≉a , c≉b)) adj }))
```

#### Case t = 1: a complete bipartite graph

If each point outside `{a, b}` is adjacent to exactly one of `a` and `b`, then
no point is adjacent to both, so no edge lies in a triangle (an edge `{x, y}`
carried onto `{a, b}` would carry a common neighbor of `x` and `y` to one of `a`
and `b`).  Every point is a neighbor of `a` or of `b`, and two neighbors of one
point are not adjacent.  For `G` transitive, every point has the degree of `a`;
so a neighbor `y` of `b`, whose neighbors all lie in `N(a)`, has every point of
`N(a)` as a neighbor, by `P⊆Q∧∣Q∣≤∣P∣⇒Q⊆P` with `P = N(y)` and `Q = N(a)`.  So
"`x = y`, or `x` and `y` are not adjacent" holds exactly when `x` and `y` lie in
one of `N(a)` and `N(b)`: it is a congruence, which relates `c` to `a` or to
`b`, and not `a` to `b`.

```agda
    -- "x = y, or x and y are not adjacent".
    NotAdjacent : Carrier → Carrier → Type (α ⊔ ℓ)
    NotAdjacent x y = x ≈ y ⊎ ¬ Adjacent x y

    module _ (tr : Transitive) (one : OneAdjacent) where
      private
        -- No point is adjacent to both a and b.
        not-both : ∀ {z} → Adjacent z a → Adjacent z b → ⊥
        not-both {z} za zb with one z (adjacent-≉ za , adjacent-≉ zb)
        ... | inj₁ (_ , ¬zb)  = ¬zb zb
        ... | inj₂ (¬za , _)  = ¬za za

        -- No edge lies in a triangle.
        no-triangle : ∀ {x y z} → Adjacent x y → Adjacent y z → Adjacent x z → ⊥
        no-triangle {x} {y} {z} xy yz xz with pull xy
        ... | k , inj₁ (xk≈a , yk≈b) =
          not-both  (adjacent-resp ≈refl xk≈a (adjacent-· k (adjacent-sym xz)))
                    (adjacent-resp ≈refl yk≈b (adjacent-· k (adjacent-sym yz)))
        ... | k , inj₂ (xk≈b , yk≈a) =
          not-both  (adjacent-resp ≈refl yk≈a (adjacent-· k (adjacent-sym yz)))
                    (adjacent-resp ≈refl xk≈b (adjacent-· k (adjacent-sym xz)))

        -- Every point is a neighbor of a or of b.
        cover : ∀ x → Adjacent a x ⊎ Adjacent b x
        cover x with x ≟ a | x ≟ b
        ... | yes x≈a | _ =
          inj₂ (adjacent-resp ≈refl (≈sym x≈a) (adjacent-sym adjacent-ab))
        ... | no _ | yes x≈b = inj₁ (adjacent-resp ≈refl (≈sym x≈b) adjacent-ab)
        ... | no x≉a | no x≉b with one x (x≉a , x≉b)
        ...   | inj₁ (xa , _) = inj₁ (adjacent-sym xa)
        ...   | inj₂ (_ , xb) = inj₂ (adjacent-sym xb)

        -- Two neighbors of one point are not adjacent.
        independent : ∀ {u x y} → Adjacent u x → Adjacent u y → ¬ Adjacent x y
        independent ux uy xy = no-triangle ux xy uy

        -- A neighbor of b is adjacent to every neighbor of a.
        complete : ∀ {x y} → Adjacent b y → Adjacent a x → Adjacent y x
        complete {x} {y} by ax =
          P⊆Q∧∣Q∣≤∣P∣⇒Q⊆P (neighbors y) (neighbors a) (λ {z} → Ny⊆Na {z})
                          (≤-reflexive (degree-regular tr a y)) ax
          where
          Ny⊆Na : ∀ {z} → Adjacent y z → Adjacent a z
          Ny⊆Na {z} yz with cover z
          ... | inj₁ az  = az
          ... | inj₂ bz  = ⊥-elim (independent by bz yz)

        -- x and y are neighbors of a, or both of b.
        SamePart : Carrier → Carrier → Type (α ⊔ ℓ)
        SamePart x y =
          (Adjacent a x × Adjacent a y) ⊎ (Adjacent b x × Adjacent b y)

        -- NotAdjacent puts x and y in one part ...
        same-part : ∀ {x y} → NotAdjacent x y → SamePart x y
        same-part {x} {y} (inj₁ x≈y) with cover x
        ... | inj₁ ax = inj₁ (ax , adjacent-resp ≈refl x≈y ax)
        ... | inj₂ bx = inj₂ (bx , adjacent-resp ≈refl x≈y bx)
        same-part {x} {y} (inj₂ ¬xy) with cover x | cover y
        ... | inj₁ ax | inj₁ ay = inj₁ (ax , ay)
        ... | inj₂ bx | inj₂ by = inj₂ (bx , by)
        ... | inj₁ ax | inj₂ by = ⊥-elim (¬xy (adjacent-sym (complete by ax)))
        ... | inj₂ bx | inj₁ ay = ⊥-elim (¬xy (complete bx ay))

        -- ... and one part makes them not adjacent.
        part⇒ : ∀ {x y} → SamePart x y → NotAdjacent x y
        part⇒ (inj₁ (ax , ay)) = inj₂ (independent ax ay)
        part⇒ (inj₂ (bx , by)) = inj₂ (independent bx by)

        -- Lying in one part is transitive.
        part-trans : ∀ {x y z} → SamePart x y → SamePart y z → SamePart x z
        part-trans (inj₁ (ax , _)) (inj₁ (_ , az)) = inj₁ (ax , az)
        part-trans (inj₂ (bx , _)) (inj₂ (_ , bz)) = inj₂ (bx , bz)
        part-trans (inj₁ (_ , ay)) (inj₂ (by , _)) =
          ⊥-elim (not-both (adjacent-sym ay) (adjacent-sym by))
        part-trans (inj₂ (_ , by)) (inj₁ (ay , _)) =
          ⊥-elim (not-both (adjacent-sym ay) (adjacent-sym by))

        -- a and b are not related.
        ¬ab : ¬ NotAdjacent a b
        ¬ab (inj₁ e)  = a≉b e
        ¬ab (inj₂ n)  = n adjacent-ab

      -- "x = y, or x and y are not adjacent", a congruence ...
      bipartition : Congruence (α ⊔ ℓ)
      bipartition = record
        { _∼_            = NotAdjacent
        ; isEquivalence  = record
          { refl   = inj₁ ≈refl
          ; sym    = λ  { (inj₁ e)  → inj₁ (≈sym e)
                        ; (inj₂ n)  → inj₂ (λ yx → n (adjacent-sym yx)) }
          ; trans  = λ r s → part⇒ (part-trans (same-part r) (same-part s))
          }
        ; _∼?_           = λ x y → (x ≟ y) ⊎? ¬? (adjacent? x y)
        ; ≈⇒∼            = inj₁
        ; ∼-·            = λ  { g (inj₁ e)  → inj₁ (·-cong e ≈ᴳrefl)
                              ; g (inj₂ n)
                                → inj₂ (λ adj → n (adjacent-cancel g adj)) }
        }

      -- ... and a nontrivial one: G is imprimitive.
      oneAdjacent⇒imprimitive : ∀ c → Outside c → Imprimitive (α ⊔ ℓ)
      oneAdjacent⇒imprimitive c (c≉a , c≉b) with one c (c≉a , c≉b)
      ... | inj₁ (_ , ¬cb) =
        bipartition , ((c , b , inj₂ ¬cb , c≉b) , (a , b , ¬ab))
      ... | inj₂ (¬ca , _) =
        bipartition , ((c , a , inj₂ ¬ca , c≉a) , (a , b , ¬ab))
```

#### Case t = 2: a complete graph

If each point outside `{a, b}` is adjacent to both `a` and `b`, then every point
other than `a` is adjacent to `a`.  For distinct `x` and `y`, an element `g`
with `a · g ≈ x` carries `y · g⁻¹`, which is not `a`, so is adjacent to `a`, to
`y`, adjacent to `x`.  So every two distinct points are adjacent: every
unordered pair lies in the orbit of `{a, b}`, and `G` is 2-homogeneous.

```agda
    module _ (tr : Transitive) (both : BothAdjacent) where
      private
        -- Every point other than a is adjacent to a.
        to-a : ∀ z → ¬ z ≈ a → Adjacent z a
        to-a z z≉a with z ≟ b
        ... | yes z≈b  =
          adjacent-resp (≈sym z≈b) ≈refl (adjacent-sym adjacent-ab)
        ... | no z≉b   = proj₁ (both z (z≉a , z≉b))

      -- Every two distinct points are adjacent ...
      all-adjacent : ∀ x y → ¬ x ≈ y → Adjacent x y
      all-adjacent x y x≉y with tr a x
      ... | g , ag≈x =
        adjacent-sym (adjacent-resp (⁻¹-· y g) ag≈x
                       (adjacent-· g (to-a (y · g ⁻¹) yg⁻¹≉a)))
        where
        yg⁻¹≉a : ¬ y · g ⁻¹ ≈ a
        yg⁻¹≉a e =
          x≉y (≈trans (≈sym ag≈x) (≈trans (·-cong (≈sym e) ≈ᴳrefl) (⁻¹-· y g)))

      -- ... so G is 2-homogeneous.
      bothAdjacent⇒2-homogeneous : 2-Homogeneous
      bothAdjacent⇒2-homogeneous p@((x , y) , x≉y) q@((u , v) , u≉v) =
        IsEquivalence.trans (proj₂ pair-equivalence) {p} {ab} {q}
          (IsEquivalence.sym (proj₂ pair-equivalence) {ab} {p}
            (all-adjacent x y x≉y))
          (all-adjacent u v u≉v)
        where
        ab = pair a b a≉b
```

#### The lemma

In a primitive group the first two cases give nontrivial congruences, which
primitivity refutes (at any level, by `primitive-relevel`), so the third holds.
The lemma is stated with any subgroup `H` that maps `{a, b}` to itself, and with
`H` the setwise stabilizer `G_{a,b}`, the largest one.

```agda
    -- A primitive G on at least 3 points, with a subgroup H that maps {a, b}
    -- to itself and is transitive outside {a, b}, is 2-homogeneous ...
    primitive⇒2-homogeneous : Primitive ℓ′ → 3 ≤ size
      → (H : DecSubgroup 𝒢 ℓ₀) → set H ⊆ set (pairStabilizer a b a≉b)
      → TransitiveOutside H → 2-Homogeneous
    primitive⇒2-homogeneous prim three H H⊆ trH with third-point three
    ... | c , out-c with adjacent-cases H H⊆ trH c out-c
    ...   | inj₁ none =
      ⊥-elim (imprimitive⇒¬primitive (noneAdjacent⇒imprimitive none c out-c)
                                    (primitive-relevel prim))
    ...   | inj₂ (inj₁ one) =
      ⊥-elim (imprimitive⇒¬primitive
               (oneAdjacent⇒imprimitive (proj₁ prim) one c out-c)
               (primitive-relevel prim))
    ...   | inj₂ (inj₂ both) = bothAdjacent⇒2-homogeneous (proj₁ prim) both

    -- ... and so is one whose G_{a,b} is transitive outside {a, b}.
    pairStabilizer⇒2-homogeneous : Primitive ℓ′ → 3 ≤ size
      → TransitiveOutside (pairStabilizer a b a≉b) → 2-Homogeneous
    pairStabilizer⇒2-homogeneous prim three =
      primitive⇒2-homogeneous prim three (pairStabilizer a b a≉b) id
```
