---
layout: default
file: "src/Groups/Sylow/PGroups.lagda.md"
title: "Groups.Sylow.PGroups module"
date: "2026-12-08"
author: "the agda-groups development team"
---

### p-groups and their fixed points

This is the `Groups.Sylow.PGroups` module of the agda-groups library.

For a prime `p`, a *p-group* is a group whose order is a power of `p`, and a
*p-subgroup* of `G` is a subgroup whose order is (Aschbacher, § 1, p. 5;
Kurzweil and Stellmacher, § 1.1).  The module proves the following:

+  **p-groups and p-subgroups**, each decided, by one test of divisibility
   (`Groups.Sylow.PrimePowers`' `powerOf?`); a p-subgroup is a p-group as a
   group (`Groups.Subgroups.Group`'s `asFiniteGroup`), since the two orders
   agree by definition.  Subgroups and quotients of p-groups are p-groups, since
   their orders divide the group's (by Lagrange's theorem,
   `Groups.Subgroups.Cosets`, and `|G/N| = |G : N|`,
   `Groups.Homomorphisms.Quotients`), and a subgroup of a p-subgroup is a
   p-subgroup;
+  **the orbits of a p-group** (Aschbacher (5.13)): every orbit of a p-group `P`
   acting on a finite setoid `X` has a power of `p` as its size, by the
   orbit-stabilizer theorem (`Groups.Permutations.Orbits`); so the orbit of a
   point that `P` does not fix has a multiple of `p`;
+  **the count of fixed points** (Kurzweil and Stellmacher 3.1.7; Aschbacher
   (5.14)): `|X| ≡ |Fix(P)| (mod p)`.  The orbit equation writes `|X|` as the
   sum of the sizes of the orbits; the orbits of one point are the fixed points,
   and every other orbit has a multiple of `p`, so `Groups.Finite.Sum`'s
   `sum≡sumOn+q*p` reduces the sum to `|Fix(P)|`.  It is stated in the forms
   that Cauchy's and Sylow's theorems apply, as follows: `|X| = |Fix(P)| + q p`
   for some `q`; `|X| ≡ |Fix(P)| (mod p)`; `p` divides `|X|` exactly when it
   divides `|Fix(P)|`; (a) if `p` does not divide `|X|`, then `P` fixes a point;
   and (b) if `p` divides `|X|` and `P` fixes `x₀`, then `P` fixes a point `y`
   with `y ≠ x₀`.  Each fixed point of (a) and (b) is the one a search of `X`'s
   enumeration finds; the search's failure contradicts the count, so no point is
   found by contradiction.  Each form is stated twice, for a p-group acting on
   `X` (`PGroupAction`) and for a p-subgroup `H` of `G` acting by restriction of
   `G`'s action (`PSubgroupAction`), with `H`'s fixed points `Fix(H)`, the `x`
   with `x h = x` for every `h` in `H`;
+  **the center of a p-group** (Isaacs 1.19; Kurzweil and Stellmacher 3.1.11;
   Aschbacher (5.16); Gorenstein 1.2.11(i); Rotman 4.4): a p-group `P ≠ 1`
   acting on itself by conjugation fixes exactly `Z(P)`, and 1, so `p` divides
   `|Z(P)|`, and (b) gives an element of `Z(P)` other than 1.  Isaacs and
   Kurzweil and Stellmacher state the stronger form, proved the same way with
   `P` acting on `N` by conjugation: a normal subgroup `N ≠ 1` of `P` meets
   `Z(P)` in an element other than 1.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Sylow.PGroups where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Empty                   using  ( ⊥-elim )
open import Data.Fin.Base                using  ( Fin ; zero ; suc )
open import Data.Nat.Base                using  ( ℕ ; _+_ ; _*_ ; _%_ ; _≤_
                                                ; s≤s ; NonZero
                                                ; nonTrivial⇒≢1 )
open import Data.Nat.Divisibility        using  ( _∣_ ; _∤_ ; _∣0 ; ∣1⇒≡1
                                                ; m∣m*n )
open import Data.Nat.Primality           using  ( Prime ; prime⇒nonZero
                                                ; prime⇒nonTrivial )
open import Data.Nat.Properties          using  ( ≤-antisym
                                                ; +-0-commutativeMonoid )
open import Data.Product.Base            using  ( Σ ; _,_ ; proj₁ ; proj₂ ; _×_
                                                ; ∃-syntax ; map ; map₁ ; map₂ )
open import Function.Base                using  ( _∘′_ )
open import Function.Bundles             using  ( _⇔_ ; mk⇔ ; Equivalence )
open import Level                        using  ( Level ; _⊔_ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.Definitions  using  ( Decidable ; _Respects_ )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; _≢_ ; refl ; sym ; trans
                                                ; cong ; subst )
open import Relation.Nullary.Decidable   using  ( Dec ; yes ; no ; _×?_ ; ¬? )
open import Relation.Nullary.Negation    using  ( ¬_ )
open import Relation.Unary               using  ( _∈_ ; _∉_ ; _⊆_ ; _≐_ )

open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid
                                         using  ( sum )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; DecSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group             using  ( FiniteGroup )
open import Groups.Finite.Setoid            using  ( FiniteSetoid ; Finᶠ
                                                   ; injective⇒≤ )
open import Groups.Finite.Subset            using  ( DecSubset ; empty
                                                   ; subsetoid
                                                   ; module Counting )
open import Groups.Finite.Sum               using  ( sumOn ; sumOn-cong
                                                   ; sum≡sumOn+q*p
                                                   ; sum%p≡sumOn%p
                                                   ; p∣sum⇔p∣sumOn )
open import Groups.Homomorphisms.Quotients  using  ( module Quotients )
open import Groups.Permutations.Actions     using  ( Action ; module Actions )
open import Groups.Permutations.Conjugates  using  ( module Conjugates )
open import Groups.Permutations.Orbits      using  ( module Stabilizers
                                                   ; module OrbitsBy )
open import Groups.Subgroups.Basic          using  ( module Subgroups )
open import Groups.Subgroups.Cosets         using  ( module Cosets )
open import Groups.Subgroups.Group          using  ( module AsGroup )
open import Groups.Subgroups.Normalizers    using  ( module Normalizers )
open import Groups.Subgroups.Tower          using  ( module Tower )
open import Groups.Sylow.PrimePowers        using  ( PowerOf ; powerOf?
                                                   ; ∣-powerOf
                                                   ; powerOf∧≢1⇒p∣ )

private variable α ρ ξ ℓ ℓ′ ℓ₀ a ℓˢ : Level

open FiniteSetoid using ( size ; enum ; idx ; idx-inj )
```
-->

#### p-groups and p-subgroups

A finite group is a p-group when its order is a power of `p`, and a subgroup `H`
of `G` is a p-subgroup when its order is.  `H` is then a p-group as a group: the
order of `asFiniteGroup H` is `|H|` by definition (`Groups.Subgroups.Group`'s
`∣asFiniteGroup∣≡∣H∣`, proved by `refl`), so a proof of `IsPSubgroup p 𝔾 H` is a
proof of `IsPGroup p (asFiniteGroup H)`.

```agda
-- 𝔾 is a p-group: its order is a power of p.
IsPGroup : ℕ → FiniteGroup α ρ → Type
IsPGroup p 𝔾 = PowerOf p (FiniteGroup.order 𝔾)

-- H is a p-subgroup of 𝔾: its order is a power of p.
IsPSubgroup : ℕ → (𝔾 : FiniteGroup α ρ) → DecSubgroup (FiniteGroup.group 𝔾) ℓ
  → Type
IsPSubgroup p 𝔾 H = PowerOf p (Subgroups.∣_∣ 𝔾 H)
```

Everything in this part is about one prime `p` and one finite group `𝔾`, the
parameters of the module `PGroups`.

<!--
```agda
module PGroups {p : ℕ} (pr : Prime p) (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using ( order )
  open Subgroups 𝔾    using ( set ; ∣_∣ )
  open Cosets 𝔾       using ( ∣H∣∣∣G∣ )
  open AsGroup 𝔾      using ( asFiniteGroup ) renaming ( restrict to restrictᴴ )
  open Tower 𝔾        using ( ∣K∣H∣≡∣K∣ )
  open Conjugate 𝒢    using ( IsNormal )
```
-->

Being a p-group, and being a p-subgroup, are decided by one test of
divisibility each, `Groups.Sylow.PrimePowers`' `powerOf?`.

```agda
  -- Being a p-group is decidable ...
  isPGroup? : Dec (IsPGroup p 𝔾)
  isPGroup? = powerOf? pr order

  -- ... and so is being a p-subgroup.
  isPSubgroup? : (H : DecSubgroup 𝒢 ℓ) → Dec (IsPSubgroup p 𝔾 H)
  isPSubgroup? H = powerOf? pr ∣ H ∣
```

A subgroup of a p-group is a p-subgroup, since its order divides the group's
(Lagrange's theorem, `∣H∣∣∣G∣`), and a divisor of a power of `p` is a power of
`p`.  A subgroup `K` of a p-subgroup `H` is a p-subgroup: `K`, as a subgroup of
`H` taken as a group, has the order of `K` (`Groups.Subgroups.Tower`'
`∣K∣H∣≡∣K∣`), which divides `|H|` by Lagrange's theorem in `H`.  A quotient
`G/N` of a p-group is a p-group: `|G| = |G/N| |N|`
(`Groups.Homomorphisms.Quotients`' `∣G∣≡∣G/N∣*∣N∣`), so `|G/N|` divides `|G|`.

```agda
  -- A subgroup of a p-group is a p-subgroup ...
  pGroup⇒pSubgroup : IsPGroup p 𝔾 → (H : DecSubgroup 𝒢 ℓ) → IsPSubgroup p 𝔾 H
  pGroup⇒pSubgroup pg H = ∣-powerOf pr pg (∣H∣∣∣G∣ H)

  -- ... a subgroup of a p-subgroup is a p-subgroup ...
  pSubgroup-⊆ : (H : DecSubgroup 𝒢 ℓ) (K : DecSubgroup 𝒢 ℓ′)
    → IsPSubgroup p 𝔾 H → set K ⊆ set H → IsPSubgroup p 𝔾 K
  pSubgroup-⊆ H K pH K⊆H = ∣-powerOf pr pH
    (subst  (_∣ ∣ H ∣) (∣K∣H∣≡∣K∣ H K K⊆H)
            (Cosets.∣H∣∣∣G∣ (asFiniteGroup H) (restrictᴴ H K)))

  -- ... and a quotient of a p-group is a p-group.
  pGroup⇒quotient : IsPGroup p 𝔾
    → (N : DecSubgroup 𝒢 ℓ) (N◁G : IsNormal (set N))
    → IsPGroup p (Quotients.quotient 𝔾 N N◁G)
  pGroup⇒quotient pg N N◁G =
    ∣-powerOf pr pg  (subst  (FiniteGroup.order Q.quotient ∣_)
                             (sym Q.∣G∣≡∣G/N∣*∣N∣) (m∣m*n _))
    where module Q = Quotients 𝔾 N N◁G
```

#### The fixed points of a p-group

Everything in this part is about one prime `p`, a p-group `𝔾`, and an action `A`
of `𝔾` on a finite setoid `X` with a decision procedure `_≟_` for its equality,
the parameters of the module `PGroupAction`, which takes the orbits and fixed
points of `Groups.Permutations.Orbits`' `OrbitsBy A F _≟_`.  For a coset space,
pass its cheap decider (`Groups.Permutations.Actions`' `sameRightCoset?`), as
`OrbitsBy` says.

<!--
```agda
module PGroupAction
  {p    : ℕ}
  (pr   : Prime p)
  {𝔾    : FiniteGroup α ρ}
  (pg   : IsPGroup p 𝔾)
  {X    : Setoid ξ ℓ}
  (A    : Action 𝔾 X)
  (F    : FiniteSetoid X)
  (_≟_  : Decidable (Setoid._≈_ X))
  where
  open Setoid X       using ( Carrier ; _≈_ )
                      renaming ( sym to ≈sym ; trans to ≈trans )
  open FiniteSetoid F using ( any? )
  open Counting F     using  ( ∣_∣ ; ∣empty∣≡0 ; P≐Q⇒∣P∣≡∣Q∣ ; ∈⇒0<∣P∣ )
                      renaming ( finite to finiteˢ )
  open OrbitsBy A F _≟_
    using  ( orbit ; orbits ; fixedPoints ; ∣orbit∣∣∣G∣ ; fixed⇔∣orbit∣≡1
           ; size≡∑∣orbit∣ ; FixedOrbit ; fixedOrbit? ; #fixedOrbits≡∣Fix∣ )
  open DecSubset      using ( set ; respects ; decide )

  private
    instance
      -- p is not 0.
      p≢0 : NonZero p
      p≢0 = prime⇒nonZero pr
```
-->

Every orbit has a power of `p` as its size, since its size divides `|P|`
(Aschbacher (5.13), from the orbit-stabilizer theorem, (5.11), and Lagrange's
theorem); the orbit of a point `x` has one element exactly when `x` is fixed
(`fixed⇔∣orbit∣≡1`), so `p` divides the size of the orbit of a point that `P`
does not fix.

```agda
  -- Every orbit has a power of p as its size (Aschbacher (5.13)) ...
  ∣orbit∣-powerOf : (x : Carrier) → PowerOf p ∣ orbit x ∣
  ∣orbit∣-powerOf x = ∣-powerOf pr pg (∣orbit∣∣∣G∣ x)

  -- ... so p divides the size of the orbit of a point that is not fixed.
  p∣∣orbit∣ : (x : Carrier) → x ∉ set fixedPoints → p ∣ ∣ orbit x ∣
  p∣∣orbit∣ x x∉Fix =
    powerOf∧≢1⇒p∣ pr  (∣orbit∣-powerOf x)
                      (x∉Fix ∘′ Equivalence.from (fixed⇔∣orbit∣≡1 x))
```

The orbit equation (`size≡∑∣orbit∣`, over the first members of the orbits)
writes `|X|` as the sum of the sizes `f(c)` of the orbits.  The orbits whose
first member is fixed have one element each, and there are `|Fix(P)|` of them
(`#fixedOrbits≡∣Fix∣`); `p` divides each other term.  So `Groups.Finite.Sum`'s
`sum≡sumOn+q*p`, `sum%p≡sumOn%p` and `p∣sum⇔p∣sumOn`, with the fixed orbits as
the set of indices, give the first three forms.

```agda
  private
    -- The size of the c-th orbit.
    f : Fin (size orbits) → ℕ
    f c = ∣ orbit (enum orbits c) ∣

    -- p divides the size of every orbit whose first member is not fixed.
    p∣f : ∀ c → ¬ FixedOrbit c → p ∣ f c
    p∣f c = p∣∣orbit∣ (enum orbits c)

    -- |X| is the sum of the sizes of the orbits.
    size≡sum : size F ≡ sum f
    size≡sum = size≡∑∣orbit∣ orbits

    -- The fixed orbits, of one point each, contribute |Fix(P)|.
    sumOn≡∣Fix∣ : sumOn fixedOrbit? f ≡ ∣ fixedPoints ∣
    sumOn≡∣Fix∣ = trans
      (sumOn-cong  fixedOrbit? {g = λ _ → 1}
                   (λ c → Equivalence.to (fixed⇔∣orbit∣≡1 (enum orbits c))))
      #fixedOrbits≡∣Fix∣

  -- |X| = |Fix(P)| + q p for some q, ...
  size≡∣Fix∣+q*p : ∃[ q ] size F ≡ ∣ fixedPoints ∣ + q * p
  size≡∣Fix∣+q*p =
    map₂  (λ {q} e → trans size≡sum (trans e (cong (_+ q * p) sumOn≡∣Fix∣)))
          (sum≡sumOn+q*p fixedOrbit? f p∣f)

  -- ... so |X| ≡ |Fix(P)| (mod p) (Kurzweil and Stellmacher 3.1.7; Aschbacher
  -- (5.14)), ...
  size%p≡∣Fix∣%p : size F % p ≡ ∣ fixedPoints ∣ % p
  size%p≡∣Fix∣%p =
    trans  (cong (_% p) size≡sum)
           (trans (sum%p≡sumOn%p fixedOrbit? f p∣f) (cong (_% p) sumOn≡∣Fix∣))

  -- ... and p divides |X| exactly when it divides |Fix(P)|.
  p∣size⇔p∣∣Fix∣ : (p ∣ size F) ⇔ (p ∣ ∣ fixedPoints ∣)
  p∣size⇔p∣∣Fix∣ = mk⇔
    (λ h → subst (p ∣_) sumOn≡∣Fix∣ (to (subst (p ∣_) size≡sum h)))
    (λ h → subst  (p ∣_) (sym size≡sum)
                  (from (subst (p ∣_) (sym sumOn≡∣Fix∣) h)))
    where open Equivalence (p∣sum⇔p∣sumOn fixedOrbit? f p∣f) using ( to ; from )
```

The last two forms find a fixed point by a search of `X`'s enumeration
(`FiniteSetoid`'s `any?`), which returns the first point it finds.  If the
search fails, the count is contradicted: in (a), no point is fixed, so
`|Fix(P)| = 0`, which `p` divides, and so `p` divides `|X|`; in (b), every fixed
point equals `x₀`, so `|Fix(P)| = 1`, by a map into `Fin 1` that is one to one,
and `p` would divide 1.

```agda
  private
    -- If no point is fixed, then |Fix(P)| = 0.
    ∣Fix∣≡0 : ¬ (∃[ x ] x ∈ set fixedPoints) → ∣ fixedPoints ∣ ≡ 0
    ∣Fix∣≡0 none =
      trans  (P≐Q⇒∣P∣≡∣Q∣  fixedPoints empty
                          ((λ {x} m → ⊥-elim (none (x , m))) , λ {_} ()))
             ∣empty∣≡0

    -- y is fixed and is not x₀, a property that respects ≈.
    other-resp : (x₀ : Carrier)
      → (λ y → y ∈ set fixedPoints × ¬ y ≈ x₀) Respects _≈_
    other-resp x₀ y≈z (m , y≉x₀) =
      respects fixedPoints y≈z m , λ z≈x₀ → y≉x₀ (≈trans y≈z z≈x₀)

    -- If x₀ is fixed and no other point is, then |Fix(P)| = 1.
    ∣Fix∣≡1 : ∀ {x₀} → x₀ ∈ set fixedPoints
      → ¬ (∃[ y ] (y ∈ set fixedPoints × ¬ y ≈ x₀)) → ∣ fixedPoints ∣ ≡ 1
    ∣Fix∣≡1 {x₀} fix₀ none = ≤-antisym
      (injective⇒≤  (finiteˢ fixedPoints) (Finᶠ 1) (λ _ → zero)
                    (λ {u} {v} _ → ≈trans (only u) (≈sym (only v))))
      (∈⇒0<∣P∣ fixedPoints fix₀)
      where
      only : (u : Σ Carrier (set fixedPoints)) → proj₁ u ≈ x₀
      only (y , m) with y ≟ x₀
      ... | yes y≈x₀  = y≈x₀
      ... | no y≉x₀   = ⊥-elim (none (y , m , y≉x₀))

  -- (a) If p does not divide |X|, then P fixes a point, which a search finds.
  ¬p∣size⇒fixed : p ∤ size F → ∃[ x ] x ∈ set fixedPoints
  ¬p∣size⇒fixed p∤ with any? (respects fixedPoints) (decide fixedPoints)
  ... | yes found  = found
  ... | no none    = ⊥-elim (p∤ (Equivalence.from p∣size⇔p∣∣Fix∣
                                  (subst (p ∣_) (sym (∣Fix∣≡0 none)) (p ∣0))))

  -- (b) If p divides |X| and x₀ is fixed, then P fixes a point other than x₀,
  -- which a search finds.
  p∣size⇒fixed≉ : p ∣ size F → ∀ {x₀} → x₀ ∈ set fixedPoints
    → ∃[ y ] (y ∈ set fixedPoints × ¬ y ≈ x₀)
  p∣size⇒fixed≉ p∣ {x₀} fix₀
    with any? (other-resp x₀) (λ y → decide fixedPoints y ×? ¬? (y ≟ x₀))
  ... | yes found  = found
  ... | no none    = ⊥-elim (nonTrivial⇒≢1 ⦃ prime⇒nonTrivial pr ⦄ (∣1⇒≡1 p∣1))
    where
    p∣1 : p ∣ 1
    p∣1 = subst  (p ∣_) (∣Fix∣≡1 fix₀ none)
                 (Equivalence.to p∣size⇔p∣∣Fix∣ p∣)
```

#### The fixed points of a p-subgroup

A p-subgroup `H` of a finite group `G` acts on `X` by restriction of `G`'s
action (`Groups.Permutations.Actions`' `restrict`), as the p-group
`asFiniteGroup H`.  Its fixed points are `Fix(H)` of
`Groups.Permutations.Orbits`' `Stabilizers`: the `x` with `x h = x` for every
`h` in `H`, stated with `G`'s elements rather than `H`'s.  So each form of
`PGroupAction` holds with `Fix(H)` for the fixed points; this is the form that
Sylow's first and second theorems apply, to `H` acting on the cosets of `H` and
to one Sylow subgroup acting on the cosets of another.

<!--
```agda
module PSubgroupAction
  {p    : ℕ}
  (pr   : Prime p)
  {𝔾    : FiniteGroup α ρ}
  {X    : Setoid ξ ℓ}
  (A    : Action 𝔾 X)
  (F    : FiniteSetoid X)
  (_≟_  : Decidable (Setoid._≈_ X))
  (H    : DecSubgroup (FiniteGroup.group 𝔾) ℓ₀)
  (pH   : IsPSubgroup p 𝔾 H)
  where
  open Setoid X        using ( Carrier ; _≈_ )
  open Subgroups 𝔾     using ( subset )
  open AsGroup 𝔾       using ( asFiniteGroup )
  open Actions 𝔾       using ( restrict )
  open Stabilizers A _≟_  using ( Fix )
  open Counting F      using ( ∣_∣ ; P≐Q⇒∣P∣≡∣Q∣ )
  open DecSubset       using ( set )
  open OrbitsBy (restrict H A) F _≟_  using () renaming ( fixedPoints to Fixᴴ )

  private
    instance
      -- p is not 0.
      p≢0 : NonZero p
      p≢0 = prime⇒nonZero pr

    module R = PGroupAction pr {asFiniteGroup H} pH (restrict H A) F _≟_
```
-->

`Fix(H)` has the elements of the fixed points of `H`'s action, which are the `x`
with `x h = x` for every member `h` of `H`, a pair of an element and a proof of
membership; so they have the same size.

```agda
  private
    -- Fix(H) has the elements of the fixed points of H's action ...
    Fix≐ : set (Fix (subset H)) ≐ set Fixᴴ
    Fix≐ = (λ f (h , h∈H) → f h h∈H) , (λ f h h∈H → f (h , h∈H))

    -- ... so the same size.
    ∣Fix∣≡ : ∣ Fix (subset H) ∣ ≡ ∣ Fixᴴ ∣
    ∣Fix∣≡ = P≐Q⇒∣P∣≡∣Q∣ (Fix (subset H)) Fixᴴ Fix≐

  -- |X| = |Fix(H)| + q p for some q, ...
  size≡∣Fix∣+q*p : ∃[ q ] size F ≡ ∣ Fix (subset H) ∣ + q * p
  size≡∣Fix∣+q*p =
    map₂ (λ {q} e → trans e (cong (_+ q * p) (sym ∣Fix∣≡))) R.size≡∣Fix∣+q*p

  -- ... so |X| ≡ |Fix(H)| (mod p), ...
  size%p≡∣Fix∣%p : size F % p ≡ ∣ Fix (subset H) ∣ % p
  size%p≡∣Fix∣%p = trans R.size%p≡∣Fix∣%p (cong (_% p) (sym ∣Fix∣≡))

  -- ... and p divides |X| exactly when it divides |Fix(H)|.
  p∣size⇔p∣∣Fix∣ : (p ∣ size F) ⇔ (p ∣ ∣ Fix (subset H) ∣)
  p∣size⇔p∣∣Fix∣ = mk⇔
    (λ h → subst (p ∣_) (sym ∣Fix∣≡) (Equivalence.to R.p∣size⇔p∣∣Fix∣ h))
    (λ h → Equivalence.from R.p∣size⇔p∣∣Fix∣ (subst (p ∣_) ∣Fix∣≡ h))

  -- (a) If p does not divide |X|, then H fixes a point, which a search finds.
  ¬p∣size⇒fixed : p ∤ size F → ∃[ x ] x ∈ set (Fix (subset H))
  ¬p∣size⇒fixed p∤ = map₂ (λ {x} → Fix≐ .proj₂ {x}) (R.¬p∣size⇒fixed p∤)

  -- (b) If p divides |X| and H fixes x₀, then H fixes a point other than x₀,
  -- which a search finds.
  p∣size⇒fixed≉ : p ∣ size F → ∀ {x₀} → x₀ ∈ set (Fix (subset H))
    → ∃[ y ] (y ∈ set (Fix (subset H)) × ¬ y ≈ x₀)
  p∣size⇒fixed≉ p∣ {x₀} fix₀ =
    map₂  (λ {y} → map₁ (Fix≐ .proj₂ {y}))
          (R.p∣size⇒fixed≉ p∣ {x₀} (Fix≐ .proj₁ {x₀} fix₀))
```

#### The center of a p-group

Everything in this part is about one prime `p` and a p-group `𝔾`, the parameters
of the module `Centers`.

<!--
```agda
module Centers {p : ℕ} (pr : Prime p) (𝔾 : FiniteGroup α ρ) (pg : IsPGroup p 𝔾)
  where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using ( Carrier ; setoid ; finite ; _≟_ )
  open Setoid setoid  using ( _≈_ )
  open Group-Op 𝒢     using ( ε ; _⁻¹ )
  open Conjugate 𝒢    using ( IsNormal ; conj-ε )
  open Subgroups 𝔾    using ( set ; isSubgroup ; subset ; ∣_∣ )
  open Normalizers 𝔾  using ( center )
  open Actions 𝔾      using ( conjugation ; conjugationOn )
  open Conjugates 𝔾   using ( center≐fixedPoints )
  open PGroups pr 𝔾   using ( pGroup⇒pSubgroup )
  open Counting finite  using ( P≐Q⇒∣P∣≡∣Q∣ ) renaming ( ∣_∣ to ∣_∣ˢ )
  open OrbitsBy conjugation finite _≟_  using ( fixedPoints )
  open PGroupAction pr pg conjugation finite _≟_
    using ( p∣size⇔p∣∣Fix∣ ; p∣size⇒fixed≉ )

  private
    -- A finite setoid with two distinct elements does not have one element.
    size≢1 : {S : Setoid a ℓˢ} (D : FiniteSetoid S)
      → ∀ {x y} → ¬ Setoid._≈_ S x y → size D ≢ 1
    size≢1 {S = S} D {x} {y} x≉y e =
      ¬2≤1 (subst (2 ≤_) e (injective⇒≤ (Finᶠ 2) D two two-inj))
      where
      -- 2 ≰ 1.
      ¬2≤1 : ¬ 2 ≤ 1
      ¬2≤1 (s≤s ())

      -- 0 ↦ x and 1 ↦ y ...
      two : Fin 2 → Setoid.Carrier S
      two zero     = x
      two (suc _)  = y

      -- ... is one to one.
      two-inj : ∀ {i j} → Setoid._≈_ S (two i) (two j) → i ≡ j
      two-inj {zero}   {zero}   _  = refl
      two-inj {zero}   {suc _}  e  = ⊥-elim (x≉y e)
      two-inj {suc _}  {zero}   e  = ⊥-elim (x≉y (Setoid.sym S e))
      two-inj {suc zero} {suc zero} _ = refl

    -- 1 is fixed by conjugation.
    ε-fixed : ε ∈ DecSubset.set fixedPoints
    ε-fixed g = conj-ε (g ⁻¹)

    -- A p-group P ≠ 1 has order divisible by p.
    p∣∣G∣ : ∀ {g} → ¬ g ≈ ε → p ∣ size finite
    p∣∣G∣ g≉ε = powerOf∧≢1⇒p∣ pr pg (size≢1 finite g≉ε)
```
-->

`P` acts on itself by conjugation, and its fixed points are `Z(P)`
(`Groups.Permutations.Conjugates`' `center≐fixedPoints`).  If `P` has an element
other than 1, then `|P|` is a power of `p` other than 1, which `p` divides; so
`p` divides `|Z(P)|` (the count of fixed points), and since 1 is fixed, (b)
finds an element of `Z(P)` other than 1.

```agda
  -- If P ≠ 1, then p divides |Z(P)| ...
  p∣∣Z∣ : ∀ {g} → ¬ g ≈ ε → p ∣ ∣ center ∣
  p∣∣Z∣ g≉ε =
    subst  (p ∣_)
           (sym (P≐Q⇒∣P∣≡∣Q∣ (subset center) fixedPoints center≐fixedPoints))
           (Equivalence.to p∣size⇔p∣∣Fix∣ (p∣∣G∣ g≉ε))

  -- ... and Z(P) has an element other than 1 (Aschbacher (5.16); Gorenstein
  -- 1.2.11(i); Rotman 4.4).
  center-nontrivial : ∀ {g} → ¬ g ≈ ε → ∃[ z ] (z ∈ set center × ¬ z ≈ ε)
  center-nontrivial g≉ε with p∣size⇒fixed≉ (p∣∣G∣ g≉ε) {ε} ε-fixed
  ... | z , fix , z≉ε = z , center≐fixedPoints .proj₂ {z} fix , z≉ε
```

A normal subgroup `N` of `P` is invariant under conjugation, so `P` acts on
`N`'s members by conjugation (`Groups.Permutations.Actions`' `conjugationOn`), a
finite setoid of `|N|` elements, whose fixed points are the members of
`N ∩ Z(P)`.  If `N` has an element other than 1, then `|N|` is a power of `p`
other than 1, and 1 is fixed, so (b) finds an element of `N ∩ Z(P)` other than
1.

```agda
  module _ (N : DecSubgroup 𝒢 ℓ) (N◁G : IsNormal (set N)) where
    open IsSubgroup (isSubgroup N) using ( ε-closed )

    private
      -- The members of N, a finite setoid of |N| elements.
      Nᶠ : FiniteSetoid (subsetoid (subset N))
      Nᶠ = Counting.finite finite (subset N)

      -- Their equality, decided in P.
      _≟ᴺ_ : Decidable (Setoid._≈_ (subsetoid (subset N)))
      u ≟ᴺ v = proj₁ u ≟ proj₁ v

      module C = PGroupAction pr pg (conjugationOn N N◁G) Nᶠ _≟ᴺ_

      -- If N ≠ 1, then p divides |N|.
      p∣∣N∣ : ∀ {g} → g ∈ set N → ¬ g ≈ ε → p ∣ size Nᶠ
      p∣∣N∣ {g} g∈N g≉ε =
        powerOf∧≢1⇒p∣ pr  (pGroup⇒pSubgroup pg N)
                          (size≢1 Nᶠ {g , g∈N} {ε , ε-closed} g≉ε)

    -- A normal subgroup N ≠ 1 of a p-group meets Z(P) in an element other than
    -- 1 (Isaacs 1.19; Kurzweil and Stellmacher 3.1.11).
    normal∩center-nontrivial : ∀ {g} → g ∈ set N → ¬ g ≈ ε
      → ∃[ z ] (z ∈ set N × z ∈ set center × ¬ z ≈ ε)
    normal∩center-nontrivial g∈N g≉ε =
      map  proj₁
           (λ {u} (fix , u≉ε)
              → proj₂ u , center≐fixedPoints .proj₂ {proj₁ u} fix , u≉ε)
           (C.p∣size⇒fixed≉  (p∣∣N∣ g∈N g≉ε) {ε , ε-closed}
                             (λ h → conj-ε (h ⁻¹)))
```
