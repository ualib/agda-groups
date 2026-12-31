---
layout: default
file: "src/Groups/Permutations/Primitivity.lagda.md"
title: "Groups.Permutations.Primitivity module"
date: "2026-12-04"
author: "the agda-groups development team"
---

### Blocks and primitivity

This is the `Groups.Permutations.Primitivity` module of the agda-groups
library.

Let a finite group `G` act transitively on a finite setoid `X`
(`Groups.Permutations.Actions`, `x · g`, a right action).  Cameron (*Permutation
Groups*, 1999, § 1.9) defines the following:

+  **a congruence** is a G-invariant equivalence relation on `X`; here it is
   also decidable, and it respects `X`'s equality, since it holds between equal
   points.  The *trivial* congruences are equality and the universal relation;
+  **a block** is a subset `B` of `X` with `B g = B` or `B g ∩ B = ∅` for every
   `g` in `G`.  Every class of a congruence is a block, and every nonempty block
   is a class of a congruence (here, of the congruence "`x` and `y` lie in one
   translate of `B`", decided by a search of `G`);
+  `G` is **primitive** when it is transitive and every congruence is trivial,
   and **imprimitive** when some congruence is not.

Aschbacher (*Finite Group Theory*, § 5, p. 18) gives the same notions as
partitions: a partition of `X` is G-invariant when `G` permutes its members, and
a *system of imprimitivity* is a nontrivial G-invariant partition.  The classes
of a congruence are such a partition, here the finite setoid `classes θ`, and
`G` acts on it (`onClasses θ`); conversely, the members of a G-invariant
partition are the classes of "`x` and `y` lie in one member".  So the library
gives Cameron's congruences, which it computes with, and reads a system of
imprimitivity as the classes of a nontrivial congruence, not as a second type.

Then the theorems, as follows:

+  **Cameron's Theorem 1.7(a)**: a 2-transitive group
   (`Groups.Permutations.Pairs`) is primitive, since a congruence that
   relates two distinct points relates every two;
+  **Cameron's Theorem 1.7(b)**: the orbits of a normal subgroup `N` are the
   classes of a congruence, so in a primitive group `N` fixes every point or is
   transitive.  Cameron's groups act faithfully, where `N ≠ 1` moves a point;
   this action need not, so the first case is stated as it is;
+  **the correspondence of Aschbacher (5.18)**: for a point `x`, the stabilizer
   of the class of `x` is a subgroup between `G_x` and `G`, and for a subgroup
   `H` between them the orbit `xH` is a block (Cameron, proof of 1.7(c)), whose
   congruence has `H` as the stabilizer of its class of `x`; and the congruence
   of the stabilizer of the class of `x` is the congruence one started from;
+  **Cameron's Theorem 1.7(c)**, Aschbacher (5.19): a transitive `G` is
   primitive exactly when `G_x` is a maximal subgroup
   (`Groups.Subgroups.Notions`' `Maximal`).  The direction to maximality needs a
   second point: on one point every congruence is trivial, while `G_x = G` is
   not proper;
+  **Aschbacher (5.20)**: for `G` transitive and `H` a subgroup, `H` is
   transitive exactly when `G = G_x H`.

A congruence carries its decider, so it moves to any universe level
(`relevel`), and primitivity at one level gives it at every other
(`primitive-relevel`).

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Primitivity where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Empty                   using  ( ⊥-elim )
open import Data.Product.Base            using  ( Σ-syntax ; _,_ ; proj₁ ; proj₂
                                                ; _×_ ; ∃-syntax )
open import Data.Sum.Base                using  ( _⊎_ ; inj₁ ; inj₂ )
open import Data.Unit.Base               using  ( tt )
open import Function.Bundles             using  ( _⇔_ ; mk⇔ )
open import Level                        using  ( Level ; _⊔_ ; 0ℓ ; Lift
                                                ; lift ; lower )
                                         renaming ( suc to lsuc )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.Definitions  using  ( Decidable ; _Respects_ )
open import Relation.Binary.Structures   using  ( IsEquivalence )
open import Relation.Nullary.Decidable   using  ( Dec ; yes ; no ; True ; map′
                                                ; toWitness ; fromWitness
                                                ; decidable-stable ; ¬? ; _×?_ )
open import Relation.Nullary.Negation    using  ( ¬_ )
open import Relation.Unary               using  ( Pred ; _∈_ ; _∉_ ; _⊆_ ; _≐_ )

import Algebra.Properties.Group as GroupProperties

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group  using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; mkIsSubgroup
                                            ; DecSubgroup )
open import Overture.Relations       using  ( Equivalence )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group          using  ( FiniteGroup )
open import Groups.Finite.Setoid         using  ( FiniteSetoid )
open import Groups.Finite.Subset         using  ( DecSubset ; module Counting )
open import Groups.Finite.Sum            using  ( module Partition )
open import Groups.Permutations.Actions  using  ( Action ; onSubsets
                                                ; onSubsets-≐ ; module Actions )
open import Groups.Permutations.Orbits   using  ( module Stabilizers
                                                ; module OrbitsBy )
open import Groups.Permutations.Pairs    using  ( module Pairs )
open import Groups.Subgroups.Basic       using  ( module Subgroups )
open import Groups.Subgroups.Notions     using  ( module Notions )

private variable α ρ ξ ℓ : Level
```
-->

Everything below is about one action `A` of a finite group `𝔾` on a finite
setoid `X` with a decision procedure `_≟_` for its equality, the parameters of
the module `Primitivity`, as they are of `Groups.Permutations.Orbits`'
`OrbitsBy`.

<!--
```agda
module Primitivity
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
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ
                      using  ( ⁻¹-involutive ; //-rightDividesˡ
                             ; \\-leftDividesʳ )
  open Action A       using ( _·_ ; ·-cong ; ·-ε ; ·-∙ ; ·-⁻¹ ; ⁻¹-· )
  open Setoid X       using ( Carrier ; _≈_ )
                      renaming ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans )
  open FiniteSetoid F using () renaming ( any? to anyˣ? )
  open Counting F     using ( _≐?_ )
  open DecSubset      using () renaming  ( set to setˢ ; respects to respectsˢ
                                         ; decide to decideˢ )
  open Subgroups 𝔾    using ( set ; isSubgroup ; _∈?_ ; whole ; _∙ᵈ_ )
  open Notions 𝔾      using ( Maximal ; OnlyEnds )
  open Actions 𝔾      using ( restrict )
  open Conjugate 𝒢    using ( IsNormal )
  open OrbitsBy A F _≟_  using ( Transitive ; stabilizer )
  open Pairs A F _≟_     using ( 2-Transitive ; pair ; 2-transitive⇒transitive )

  private variable ℓ′ ℓ″ ℓ₀ p : Level

  private
    -- (u · g) · (g⁻¹ h) ≈ u · h.
    ·-cancel : ∀ u g h → (u · g) · (g ⁻¹ ∙ h) ≈ u · h
    ·-cancel u g h = ≈trans (·-∙ (u · g) (g ⁻¹) h) (·-cong (·-⁻¹ u g) ≈ᴳrefl)

    -- x · a ≈ x · b puts a b⁻¹ in G_x.
    ·≈·⇒∈stabilizer : ∀ x {a b} → x · a ≈ x · b → a ∙ b ⁻¹ ∈ set (stabilizer x)
    ·≈·⇒∈stabilizer x {a} {b} e =
      ≈trans (·-∙ x a (b ⁻¹)) (≈trans (·-cong e ≈ᴳrefl) (·-⁻¹ x b))

    -- For s in G_x, x · (s h) ≈ x · h.
    fixed-· : ∀ x {s} h → s ∈ set (stabilizer x) → x · (s ∙ h) ≈ x · h
    fixed-· x {s} h s∈ = ≈trans (·-∙ x s h) (·-cong s∈ ≈ᴳrefl)
```
-->

#### Congruences

`Congruence ℓ′` is the type of the congruences of the action, with the relation
at level `ℓ′`: a decidable equivalence relation `_∼_` that holds between equal
points and is G-invariant, `x ∼ y` giving `x · g ∼ y · g`.  Since it holds
between equal points, it respects `X`'s equality, so its classes are the classes
of `Groups.Finite.Sum`'s `Partition`.

The relation is decidable, as the library's subgroups are.  In classical logic
every relation on a finite set is decidable, so these are the books'
congruences.  Without the decider, no group acting on two distinct points could
be proved primitive: for any proposition `P`, the relation "`x ≈ y` or `P`" is a
congruence, and it is trivial exactly when `P` or `¬ P` holds.

```agda
  record Congruence (ℓ′ : Level) : Type (α ⊔ ξ ⊔ ℓ ⊔ lsuc ℓ′) where
    infix 4 _∼_ _∼?_
    field
      _∼_            : Carrier → Carrier → Type ℓ′
      isEquivalence  : IsEquivalence _∼_
      _∼?_           : Decidable _∼_
      ≈⇒∼            : ∀ {x y} → x ≈ y → x ∼ y
      ∼-·            : ∀ {x y} g → x ∼ y → x · g ∼ y · g

    open IsEquivalence isEquivalence public
      using () renaming ( refl to ∼refl ; sym to ∼sym ; trans to ∼trans )

    -- The relation with its proof of equivalence.
    equivalence : Equivalence Carrier {ℓ′}
    equivalence = _∼_ , isEquivalence

    -- x · g ∼ y · g gives x ∼ y.
    ∼-cancel : ∀ {x y} g → x · g ∼ y · g → x ∼ y
    ∼-cancel {x} {y} g e =
      ∼trans  (≈⇒∼ (≈sym (·-⁻¹ x g)))
              (∼trans (∼-· (g ⁻¹) e) (≈⇒∼ (·-⁻¹ y g)))

  open Congruence using ( _∼_ ; _∼?_ ; ≈⇒∼ ; ∼-· ; ∼refl ; ∼sym ; ∼trans
                        ; equivalence ; ∼-cancel )
```

The classes of a congruence `θ` are a partition of `X`, a finite setoid
enumerated by first members, and `G` acts on them, `[x] · g = [x · g]`: for a
nontrivial `θ`, this is Aschbacher's system of imprimitivity with its
permutation representation.

```agda
  module _ (θ : Congruence ℓ′) where
    private
      module C = Partition F (equivalence θ) (_∼?_ θ) (≈⇒∼ θ)

    -- The class of x: the y with x ∼ y.
    class : Carrier → DecSubset X ℓ′
    class = C.class

    -- The setoid of the classes: X under ∼ ...
    classSetoid : Setoid ξ ℓ′
    classSetoid = C.classSetoid

    -- ... a finite setoid, enumerated by first members.
    classes : FiniteSetoid classSetoid
    classes = C.classes

    -- G acting on the classes.
    onClasses : Action 𝔾 classSetoid
    onClasses = record
      { _·_     = _·_
      ; ·-cong  = λ {x} {y} {g} {h} x∼y g≈h
                  → ∼trans θ (∼-· θ g x∼y) (≈⇒∼ θ (·-cong ≈refl g≈h))
      ; ·-ε     = λ x → ≈⇒∼ θ (·-ε x)
      ; ·-∙     = λ x g h → ≈⇒∼ θ (·-∙ x g h)
      }
```

`θ` is *trivial* when it is equality (`x ∼ y` only for `x ≈ y`) or universal,
and *nontrivial* when it relates two distinct points and fails to relate two
points.  Two searches of `X` decide which: one for distinct points that `θ`
relates, one for points that it does not.

```agda
    -- θ is equality ...
    IsEquality : Type (ξ ⊔ ℓ ⊔ ℓ′)
    IsEquality = ∀ x y → _∼_ θ x y → x ≈ y

    -- ... or universal.
    IsUniversal : Type (ξ ⊔ ℓ′)
    IsUniversal = ∀ x y → _∼_ θ x y

    -- θ is trivial ...
    Trivial : Type (ξ ⊔ ℓ ⊔ ℓ′)
    Trivial = IsEquality ⊎ IsUniversal

    -- ... or nontrivial: it relates two distinct points, and not every two.
    NonTrivial : Type (ξ ⊔ ℓ ⊔ ℓ′)
    NonTrivial =  (∃[ x ] ∃[ y ] (_∼_ θ x y × ¬ x ≈ y))
               ×  (∃[ x ] ∃[ y ] ¬ _∼_ θ x y)

    private
      -- θ relates x to a point distinct from x.
      Split : Pred Carrier (ξ ⊔ ℓ ⊔ ℓ′)
      Split x = ∃[ y ] (_∼_ θ x y × ¬ x ≈ y)

      -- θ fails to relate x to some point.
      Apart : Pred Carrier (ξ ⊔ ℓ′)
      Apart x = ∃[ y ] ¬ _∼_ θ x y

      -- Split respects equality ...
      split-resp : Split Respects _≈_
      split-resp x≈x′ (y , x∼y , x≉y) =
        y , ∼trans θ (≈⇒∼ θ (≈sym x≈x′)) x∼y , λ e → x≉y (≈trans x≈x′ e)

      -- ... and so does Apart.
      apart-resp : Apart Respects _≈_
      apart-resp x≈x′ (y , ¬x∼y) = y , λ e → ¬x∼y (∼trans θ (≈⇒∼ θ x≈x′) e)

      -- Split is decided by a search ...
      split? : ∀ x → Dec (Split x)
      split? x = anyˣ? resp (λ y → (_∼?_ θ x y) ×? ¬? (x ≟ y))
        where
        resp : (λ y → _∼_ θ x y × ¬ x ≈ y) Respects _≈_
        resp y≈y′ (x∼y , x≉y) =
          ∼trans θ x∼y (≈⇒∼ θ y≈y′) , λ e → x≉y (≈trans e (≈sym y≈y′))

      -- ... and so is Apart.
      apart? : ∀ x → Dec (Apart x)
      apart? x = anyˣ? resp (λ y → ¬? (_∼?_ θ x y))
        where
        resp : (λ y → ¬ _∼_ θ x y) Respects _≈_
        resp y≈y′ ¬x∼y e = ¬x∼y (∼trans θ e (≈⇒∼ θ (≈sym y≈y′)))

    -- Every congruence is trivial or nontrivial, by two searches.
    trivial⊎nonTrivial : Trivial ⊎ NonTrivial
    trivial⊎nonTrivial with anyˣ? split-resp split? | anyˣ? apart-resp apart?
    ... | no none | _ =
      inj₁ (inj₁ λ x y x∼y
                 → decidable-stable (x ≟ y) λ x≉y → none (x , y , x∼y , x≉y))
    ... | yes w | no none =
      inj₁ (inj₂ λ x y
                 → decidable-stable (_∼?_ θ x y) λ ¬x∼y → none (x , y , ¬x∼y))
    ... | yes w | yes w′ = inj₂ (w , w′)

    -- A nontrivial congruence is not trivial.
    nonTrivial⇒¬trivial : NonTrivial → ¬ Trivial
    nonTrivial⇒¬trivial ((x , y , x∼y , x≉y) , _) (inj₁ eq) = x≉y (eq x y x∼y)
    nonTrivial⇒¬trivial (_ , (x , y , ¬x∼y)) (inj₂ un) = ¬x∼y (un x y)
```

#### Primitivity

`G` is *primitive* when it is transitive and every congruence, at the level
`ℓ′`, is trivial (Cameron, § 1.9; Aschbacher, § 5: transitive and not
imprimitive), and *imprimitive* when some congruence is nontrivial; a nontrivial
congruence with its proof is Aschbacher's system of imprimitivity.  Primitivity
quantifies over every congruence, which no search decides: a theorem refutes it
with a nontrivial congruence, and proves it through 1.7(a) or 1.7(c) below.

```agda
  -- G is primitive.
  Primitive : (ℓ′ : Level) → Type (α ⊔ ξ ⊔ ℓ ⊔ lsuc ℓ′)
  Primitive ℓ′ = Transitive × ((θ : Congruence ℓ′) → Trivial θ)

  -- G is imprimitive: some congruence is nontrivial.
  Imprimitive : (ℓ′ : Level) → Type (α ⊔ ξ ⊔ ℓ ⊔ lsuc ℓ′)
  Imprimitive ℓ′ = Σ[ θ ∈ Congruence ℓ′ ] NonTrivial θ

  -- An imprimitive group is not primitive ...
  imprimitive⇒¬primitive : Imprimitive ℓ′ → ¬ Primitive ℓ′
  imprimitive⇒¬primitive (θ , nt) (_ , triv) = nonTrivial⇒¬trivial θ nt (triv θ)

  -- ... and G is primitive exactly when it is transitive and not imprimitive
  -- (Aschbacher, § 5).
  primitive⇔ : Primitive ℓ′ ⇔ (Transitive × ¬ Imprimitive ℓ′)
  primitive⇔ =
    mk⇔  (λ prim → proj₁ prim , λ imp → imprimitive⇒¬primitive imp prim)
         (λ (tr , ¬imp) → tr , λ θ → triv θ ¬imp)
    where
    triv : (θ : Congruence _) → ¬ Imprimitive _ → Trivial θ
    triv θ ¬imp with trivial⊎nonTrivial θ
    ... | inj₁ t   = t
    ... | inj₂ nt  = ⊥-elim (¬imp (θ , nt))
```

A congruence moves to any level `ℓ″` through its decider: `x ∼ y` at `ℓ″` is the
proof, lifted to `ℓ″`, that the decider answers yes, which holds exactly when
`x ∼ y`.  So primitivity at one level gives it at every other.

```agda
  -- θ, with its relation at the level ℓ″.
  relevel : (ℓ″ : Level) → Congruence ℓ′ → Congruence ℓ″
  relevel ℓ″ θ = record
    { _∼_            = R
    ; isEquivalence  = record
      { refl   = λ {x} → into (∼refl θ)
      ; sym    = λ {x} {y} r → into (∼sym θ (out r))
      ; trans  = λ {x} {y} {z} r s → into (∼trans θ (out r) (out s))
      }
    ; _∼?_           = λ x y → map′ into out (_∼?_ θ x y)
    ; ≈⇒∼            = λ e → into (≈⇒∼ θ e)
    ; ∼-·            = λ g r → into (∼-· θ g (out r))
    }
    where
    R : Carrier → Carrier → Type ℓ″
    R x y = Lift ℓ″ (True (_∼?_ θ x y))

    into : ∀ {x y} → _∼_ θ x y → R x y
    into {x} {y} e = lift (fromWitness {a? = _∼?_ θ x y} e)

    out : ∀ {x y} → R x y → _∼_ θ x y
    out {x} {y} r = toWitness {a? = _∼?_ θ x y} (lower r)

  -- θ and relevel ℓ″ θ relate the same points.
  relevel-⇔ : (ℓ″ : Level) (θ : Congruence ℓ′) (x y : Carrier)
    → _∼_ θ x y ⇔ _∼_ (relevel ℓ″ θ) x y
  relevel-⇔ ℓ″ θ x y =
    mk⇔  (λ e → lift (fromWitness {a? = _∼?_ θ x y} e))
         (λ r → toWitness {a? = _∼?_ θ x y} (lower r))

  -- Primitivity at one level gives it at every other.
  primitive-relevel : Primitive ℓ′ → Primitive ℓ″
  primitive-relevel {ℓ′} (tr , triv) = tr , λ θ → back θ (triv (relevel ℓ′ θ))
    where
    back : (θ : Congruence _) → Trivial (relevel ℓ′ θ) → Trivial θ
    back θ (inj₁ eq) =
      inj₁ λ x y e → eq x y (lift (fromWitness {a? = _∼?_ θ x y} e))
    back θ (inj₂ un) =
      inj₂ λ x y → toWitness {a? = _∼?_ θ x y} (lower (un x y))
```

#### Blocks

The translate `B g` of a decidable subset `B` is its image under the action of
`G` on decidable subsets (`Groups.Permutations.Actions`' `onSubsets`, Aschbacher
(5.3)), decided as the set of the `z` with `z · g⁻¹` in `B`; its `onSubsets-≐`
says that it has the elements `y · g`, `y` in `B`.  `B` is a *block* when, for
every `g`, `B g ≐ B` or `B g` and `B` have no element in common.

```agda
  -- The translate B g of B.
  _·ˢ_ : DecSubset X p → G → DecSubset X p
  _·ˢ_ {p = p} B g = Action._·_ (onSubsets A {p = p}) B g

  -- B is a block.
  IsBlock : DecSubset X p → Type (α ⊔ ξ ⊔ p)
  IsBlock B = ∀ g → (setˢ (B ·ˢ g) ≐ setˢ B)
                  ⊎ (∀ x → x ∈ setˢ (B ·ˢ g) → x ∉ setˢ B)
```

Every class of a congruence is a block (Cameron, § 1.9): the translate of the
class of `x` by `g` is the class of `x · g`, which is the class of `x` when
`x ∼ x · g`, and otherwise meets it nowhere.  Which case holds is decided by
`θ`.

```agda
  -- Every class of a congruence is a block.
  class-isBlock : (θ : Congruence ℓ′) (x : Carrier) → IsBlock (class θ x)
  class-isBlock θ x g with _∼?_ θ x (x · g)
  ... | yes x∼xg = inj₁ (to , from)
    where
    to : ∀ {z} → _∼_ θ x (z · g ⁻¹) → _∼_ θ x z
    to {z} e =
      ∼trans θ x∼xg (∼trans θ (∼-· θ g e) (≈⇒∼ θ (⁻¹-· z g)))

    from : ∀ {z} → _∼_ θ x z → _∼_ θ x (z · g ⁻¹)
    from {z} e =
      ∼trans θ  (≈⇒∼ θ (≈sym (·-⁻¹ x g)))
                (∼-· θ (g ⁻¹) (∼trans θ (∼sym θ x∼xg) e))
  ... | no ¬x∼xg = inj₂ λ z z∈xg z∈x
    → ¬x∼xg (∼trans θ z∈x (∼sym θ (∼trans θ  (∼-· θ g z∈xg)
                                              (≈⇒∼ θ (⁻¹-· z g)))))
```

Conversely, every nonempty block `B` of a transitive group is a class of a
congruence (Cameron, § 1.9): `x ∼ y` when some `g` carries both `x` and `y` into
`B`, that is, when `x` and `y` lie in one translate of `B`, decided by a search
of `G`.  It is reflexive since `G` is transitive and `B` has a member `b`; it is
transitive since two translates that meet are equal, `B` being a block; and its
class of `b` is `B`.

```agda
  module _  (tr : Transitive) (B : DecSubset X p) (blk : IsBlock B)
            {b : Carrier} (b∈B : b ∈ setˢ B) where

    -- Some g carries x and y into B.
    InTranslate : Carrier → Carrier → Type (α ⊔ p)
    InTranslate x y = ∃[ g ] (x · g ∈ setˢ B × y · g ∈ setˢ B)

    private
      -- u · g in B puts u · k in the translate B (g⁻¹ k).
      into-translate : ∀ {u} g k → u · g ∈ setˢ B
        → u · k ∈ setˢ (B ·ˢ (g ⁻¹ ∙ k))
      into-translate {u} g k m =
        onSubsets-≐ A B (g ⁻¹ ∙ k) .proj₂ (u · g , m , ≈sym (·-cancel u g k))

      -- If g and k carry y into B, then k carries into B whatever g does:
      -- B (g⁻¹ k) meets B at y · k, so it is B.
      move : ∀ {y g k} → y · g ∈ setˢ B → y · k ∈ setˢ B
        → ∀ {x} → x · g ∈ setˢ B → x · k ∈ setˢ B
      move {y} {g} {k} yg∈B yk∈B {x} xg∈B with blk (g ⁻¹ ∙ k)
      ... | inj₁ (B′⊆B , _)  = B′⊆B (into-translate g k xg∈B)
      ... | inj₂ disjoint    =
        ⊥-elim (disjoint (y · k) (into-translate g k yg∈B) yk∈B)

      -- The g that transitivity gives to carry x to b ...
      reach : Carrier → G
      reach x = proj₁ (tr x b)

      -- ... carries x into B.
      reach-∈ : ∀ x → x · reach x ∈ setˢ B
      reach-∈ x = respectsˢ B (≈sym (proj₂ (tr x b))) b∈B

      -- InTranslate x y, for fixed x and y, respects G's equality.
      resp : ∀ x y → (λ g → x · g ∈ setˢ B × y · g ∈ setˢ B) Respects _≈ᴳ_
      resp x y g≈h (xg , yg) =  respectsˢ B (·-cong ≈refl g≈h) xg
                             ,  respectsˢ B (·-cong ≈refl g≈h) yg

    -- The congruence of B: x and y lie in one translate of B.
    blockCongruence : Congruence (α ⊔ p)
    blockCongruence = record
      { _∼_            = InTranslate
      ; isEquivalence  = record
        { refl   = λ {x} → reach x , reach-∈ x , reach-∈ x
        ; sym    = λ (g , xg , yg) → g , yg , xg
        ; trans  = λ (g , xg , yg) (k , yk , zk) → k , move yg yk xg , zk
        }
      ; _∼?_           = λ x y
                         → any? (resp x y) λ g
                           → decideˢ B (x · g) ×? decideˢ B (y · g)
      ; ≈⇒∼            = λ {x} {y} x≈y
                         → reach x , reach-∈ x
                         , respectsˢ B (·-cong x≈y ≈ᴳrefl) (reach-∈ x)
      ; ∼-·            = λ {x} {y} k (g , xg , yg)
                         → k ⁻¹ ∙ g
                         , respectsˢ B (≈sym (·-cancel x k g)) xg
                         , respectsˢ B (≈sym (·-cancel y k g)) yg
      }

    -- Its class of b is B.
    class≐block : setˢ (class blockCongruence b) ≐ setˢ B
    class≐block = to , from
      where
      b·ε∈B : b · ε ∈ setˢ B
      b·ε∈B = respectsˢ B (≈sym (·-ε b)) b∈B

      to : ∀ {y} → InTranslate b y → y ∈ setˢ B
      to {y} (g , bg∈B , yg∈B) = respectsˢ B (·-ε y) (move bg∈B b·ε∈B yg∈B)

      from : ∀ {y} → y ∈ setˢ B → InTranslate b y
      from {y} y∈B = ε , b·ε∈B , respectsˢ B (≈sym (·-ε y)) y∈B
```

#### Congruences and the subgroups above a point stabilizer

Fix a point `x₀`.  The stabilizer of the class of `x₀` under a congruence `θ` is
a subgroup between `G_{x₀}` and `G` (Aschbacher (5.18)(1): the stabilizer `H` of
the member `Y` that holds `x₀`).  It has two forms: the textbook's, the `g` with
(class of `x₀`) `g ≐` class of `x₀`, the stabilizer in the action on decidable
subsets, decided by `Counting`'s `_≐?_`; and the decided one, the `g` with
`x₀ · g ∼ x₀`, decided by `θ`.  `classStabilizer-≐` says that they agree.

```agda
  module _ (θ : Congruence ℓ′) (x₀ : Carrier) where

    -- The stabilizer of the class of x₀: the g with (class x₀) g ≐ class x₀.
    classStabilizer : DecSubgroup 𝒢 (ξ ⊔ ℓ′)
    classStabilizer =
      Stabilizers.stabilizer (onSubsets A) (λ S T → S ≐? T) (class θ x₀)

    -- The decided form: the g with x₀ · g ∼ x₀.
    classStabilizerᵈ : DecSubgroup 𝒢 ℓ′
    classStabilizerᵈ =
      (P , mkIsSubgroup 𝒢 resp ∙-c ε-c ⁻¹-c) , λ g → _∼?_ θ (x₀ · g) x₀
      where
      P : Pred G ℓ′
      P g = _∼_ θ (x₀ · g) x₀

      resp : ∀ {g h} → g ≈ᴳ h → P g → P h
      resp g≈h q = ∼trans θ (≈⇒∼ θ (·-cong ≈refl (≈ᴳsym g≈h))) q

      ∙-c : ∀ {g h} → P g → P h → P (g ∙ h)
      ∙-c {g} {h} q r = ∼trans θ (≈⇒∼ θ (·-∙ x₀ g h)) (∼trans θ (∼-· θ h q) r)

      ε-c : P ε
      ε-c = ≈⇒∼ θ (·-ε x₀)

      ⁻¹-c : ∀ {g} → P g → P (g ⁻¹)
      ⁻¹-c {g} q =
        ∼sym θ (∼trans θ (≈⇒∼ θ (≈sym (·-⁻¹ x₀ g))) (∼-· θ (g ⁻¹) q))

    -- The two forms have the same elements.
    classStabilizer-≐ : set classStabilizer ≐ set classStabilizerᵈ
    classStabilizer-≐ = to , from
      where
      to : ∀ {g} → g ∈ set classStabilizer → g ∈ set classStabilizerᵈ
      to {g} (_ , x₀∈) =
        ∼trans θ (∼-· θ g (x₀∈ {x₀} (∼refl θ))) (≈⇒∼ θ (⁻¹-· x₀ g))

      from : ∀ {g} → g ∈ set classStabilizerᵈ → g ∈ set classStabilizer
      from {g} q =
        (λ {z} e → ∼trans θ  (∼sym θ q)
                             (∼trans θ (∼-· θ g e) (≈⇒∼ θ (⁻¹-· z g)))) ,
        (λ {z} e → ∼trans θ  (≈⇒∼ θ (≈sym (·-⁻¹ x₀ g)))
                             (∼-· θ (g ⁻¹) (∼trans θ q e)))

    -- It lies between G_{x₀} and G.
    stabilizer⊆classStabilizer : set (stabilizer x₀) ⊆ set classStabilizerᵈ
    stabilizer⊆classStabilizer e = ≈⇒∼ θ e
```

Conversely, for a subgroup `H` that holds `G_{x₀}`, the orbit `x₀H` of `x₀`
under `H` (the action of `H` by restriction, `Groups.Permutations.Orbits`) is a
block (Cameron, proof of Theorem 1.7(c)): when `g` lies in `H`, `(x₀H) g = x₀H`;
when it does not, the two meet nowhere, since a common point `x₀ h₁ g = x₀ h₂`
puts `h₁ g h₂⁻¹` in `G_{x₀}`, so in `H`, and with it `g`.  Its congruence, for a
transitive `G`, is the system of imprimitivity of Aschbacher (5.18)(2),
`{(x₀H) g : g ∈ G}`, and the stabilizer of its class of `x₀` is `H`.

```agda
  module _  (x₀ : Carrier) (H : DecSubgroup 𝒢 ℓ₀)
            (Gx₀⊆H : set (stabilizer x₀) ⊆ set H) where
    open IsSubgroup (isSubgroup H)  using  ( ∙-closed ; ε-closed ; ⁻¹-closed )
                                    renaming ( respects to respectsᴴ )
    open OrbitsBy (restrict H A) F _≟_  using () renaming ( orbit to orbitᴴ )

    -- x₀ lies in x₀H.
    x₀∈x₀H : x₀ ∈ setˢ (orbitᴴ x₀)
    x₀∈x₀H = (ε , ε-closed) , ·-ε x₀

    -- x₀ · g lies in x₀H only when g lies in H.
    orbit⇒∈ : ∀ g → x₀ · g ∈ setˢ (orbitᴴ x₀) → g ∈ set H
    orbit⇒∈ g ((h , h∈H) , e) =
      respectsᴴ (//-rightDividesˡ h g)
                (∙-closed (Gx₀⊆H (·≈·⇒∈stabilizer x₀ (≈sym e))) h∈H)

    -- x₀H is a block.
    orbit-isBlock : IsBlock (orbitᴴ x₀)
    orbit-isBlock g with g ∈? H
    ... | yes g∈H = inj₁ (to , from)
      where
      to : ∀ {z} → z · g ⁻¹ ∈ setˢ (orbitᴴ x₀) → z ∈ setˢ (orbitᴴ x₀)
      to {z} ((h , h∈H) , e) =
        (h ∙ g , ∙-closed h∈H g∈H) ,
        ≈trans (·-∙ x₀ h g) (≈trans (·-cong e ≈ᴳrefl) (⁻¹-· z g))

      from : ∀ {z} → z ∈ setˢ (orbitᴴ x₀) → z · g ⁻¹ ∈ setˢ (orbitᴴ x₀)
      from {z} ((h , h∈H) , e) =
        (h ∙ g ⁻¹ , ∙-closed h∈H (⁻¹-closed g∈H)) ,
        ≈trans (·-∙ x₀ h (g ⁻¹)) (·-cong e ≈ᴳrefl)
    ... | no g∉H = inj₂ disjoint
      where
      disjoint : ∀ z → z ∈ setˢ (orbitᴴ x₀ ·ˢ g) → z ∉ setˢ (orbitᴴ x₀)
      disjoint z ((h₁ , h₁∈H) , e₁) ((h₂ , h₂∈H) , e₂) =
        g∉H (respectsᴴ (\\-leftDividesʳ h₁ g) (∙-closed (⁻¹-closed h₁∈H) h₁g∈H))
        where
        x₀h₁g≈z : x₀ · (h₁ ∙ g) ≈ z
        x₀h₁g≈z = ≈trans (·-∙ x₀ h₁ g) (≈trans (·-cong e₁ ≈ᴳrefl) (⁻¹-· z g))

        h₁g∈H : h₁ ∙ g ∈ set H
        h₁g∈H = orbit⇒∈ (h₁ ∙ g) ((h₂ , h₂∈H) , ≈trans e₂ (≈sym x₀h₁g≈z))

    module _ (tr : Transitive) where

      -- The congruence of the block x₀H (Aschbacher (5.18)(2)).
      overgroupCongruence : Congruence (α ⊔ ℓ ⊔ ℓ₀)
      overgroupCongruence = blockCongruence tr (orbitᴴ x₀) orbit-isBlock x₀∈x₀H

      -- Its class of x₀ is x₀H ...
      class≐orbit : setˢ (class overgroupCongruence x₀) ≐ setˢ (orbitᴴ x₀)
      class≐orbit = class≐block tr (orbitᴴ x₀) orbit-isBlock x₀∈x₀H

      -- ... and the stabilizer of that class is H.
      classStabilizer-overgroup :
        set (classStabilizerᵈ overgroupCongruence x₀) ≐ set H
      classStabilizer-overgroup =
        (λ {g} q
           → orbit⇒∈ g (class≐orbit .proj₁ (∼sym overgroupCongruence q))) ,
        (λ {g} g∈H → ∼sym overgroupCongruence
                       (class≐orbit .proj₂ ((g , g∈H) , ≈refl)))
```

The other round trip: the congruence of the stabilizer of the class of `x₀`
under `θ` is `θ`.  For `H` the decided stabilizer, `x₀H` is the class of `x₀`,
since transitivity carries `x₀` to each point; so `x` and `y` lie in one
translate of it exactly when some `g` carries both into the class of `x₀`, which
is `x ∼ y`.  So congruences and the subgroups between `G_{x₀}` and `G`
correspond one to one (Aschbacher (5.18)).

```agda
  module _ (tr : Transitive) (θ : Congruence ℓ′) (x₀ : Carrier) where
    private
      -- H, the decided stabilizer of the class of x₀.
      H : DecSubgroup 𝒢 ℓ′
      H = classStabilizerᵈ θ x₀

      -- The congruence of x₀H.
      θ′ : Congruence (α ⊔ ℓ ⊔ ℓ′)
      θ′ = overgroupCongruence x₀ H (stabilizer⊆classStabilizer θ x₀) tr

      open OrbitsBy (restrict H A) F _≟_  using () renaming ( orbit to orbitᴴ )

      -- The class of x₀ lies in x₀H ...
      ∼⇒orbit : ∀ {z} → _∼_ θ z x₀ → z ∈ setˢ (orbitᴴ x₀)
      ∼⇒orbit {z} z∼x₀ with tr x₀ z
      ... | h , e = (h , ∼trans θ (≈⇒∼ θ e) z∼x₀) , e

      -- ... and x₀H in the class of x₀.
      orbit⇒∼ : ∀ {z} → z ∈ setˢ (orbitᴴ x₀) → _∼_ θ z x₀
      orbit⇒∼ ((h , h∈H) , e) = ∼trans θ (≈⇒∼ θ (≈sym e)) h∈H

    -- The congruence of the stabilizer of the class of x₀ is θ.
    overgroup-classStabilizer : ∀ x y → _∼_ θ x y ⇔ _∼_ θ′ x y
    overgroup-classStabilizer x y = mk⇔ to from
      where
      to : _∼_ θ x y → _∼_ θ′ x y
      to x∼y with tr x x₀
      ... | g , e =
        g , ∼⇒orbit (≈⇒∼ θ e)
          , ∼⇒orbit (∼trans θ (∼-· θ g (∼sym θ x∼y)) (≈⇒∼ θ e))

      from : _∼_ θ′ x y → _∼_ θ x y
      from (g , xg , yg) =
        ∼-cancel θ g (∼trans θ (orbit⇒∼ xg) (∼sym θ (orbit⇒∼ yg)))
```

#### Cameron's Theorem 1.7

**(c), Aschbacher (5.19)**: a transitive `G` is primitive exactly when the
stabilizer `G_{x₀}` of a point is a maximal subgroup.  If `G` is primitive and
`L` lies between `G_{x₀}` and `G`, the congruence of the block `x₀L` is trivial:
equality puts `L` inside `G_{x₀}`, and the universal relation puts every `g` in
`L`.  `G_{x₀}` is proper when `X` has a point `y` other than `x₀`, since an
element carries `x₀` to `y`; on one point every congruence is trivial, while
`G_{x₀} = G` is not proper, so the hypothesis is needed.  Conversely, if
`G_{x₀}` is maximal, the stabilizer of the class of `x₀` under a congruence `θ`
is `G_{x₀}`, which makes `θ` equality, or `G`, which makes it universal.

```agda
  module _ (x₀ : Carrier) where

    -- A primitive G has G_{x₀} maximal, when X has a second point ...
    primitive⇒maximal : Primitive ℓ′ → (∃[ y ] ¬ y ≈ x₀)
      → Maximal ℓ′ (stabilizer x₀)
    primitive⇒maximal prim (y , y≉x₀) = proper , between
      where
      tr : Transitive
      tr = proj₁ prim

      proper : ∃[ g ] g ∉ set (stabilizer x₀)
      proper with tr x₀ y
      ... | g , x₀g≈y = g , λ x₀g≈x₀ → y≉x₀ (≈trans (≈sym x₀g≈y) x₀g≈x₀)

      between : OnlyEnds ℓ′ (stabilizer x₀) (whole 0ℓ)
      between L Gx₀⊆L _
        with proj₂ (primitive-relevel prim) (overgroupCongruence x₀ L Gx₀⊆L tr)
      ... | inj₁ eq =
        inj₁ ((λ {g} g∈L → ≈sym (eq x₀ (x₀ · g) (x₀∼x₀g g∈L))) , Gx₀⊆L)
        where
        x₀∼x₀g : ∀ {g} → g ∈ set L
          → _∼_ (overgroupCongruence x₀ L Gx₀⊆L tr) x₀ (x₀ · g)
        x₀∼x₀g {g} g∈L =
          class≐orbit x₀ L Gx₀⊆L tr .proj₂ ((g , g∈L) , ≈refl)
      ... | inj₂ un = inj₂ ((λ _ → lift tt) , λ {g} _ → g∈L g)
        where
        g∈L : ∀ g → g ∈ set L
        g∈L g = orbit⇒∈ x₀ L Gx₀⊆L g
                  (class≐orbit x₀ L Gx₀⊆L tr .proj₁ (un x₀ (x₀ · g)))

    -- ... and a transitive G with G_{x₀} maximal is primitive.
    maximal⇒primitive : Transitive → Maximal ℓ′ (stabilizer x₀) → Primitive ℓ′
    maximal⇒primitive tr (_ , only) = tr , λ θ → triv θ
      (only  (classStabilizerᵈ θ x₀) (stabilizer⊆classStabilizer θ x₀)
             (λ _ → lift tt))
      where
      triv : (θ : Congruence ℓ′)
        →  (set (classStabilizerᵈ θ x₀) ≐ set (stabilizer x₀))
           ⊎ (set (classStabilizerᵈ θ x₀) ≐ set (whole 0ℓ))
        → Trivial θ
      triv θ (inj₁ (H⊆Gx₀ , _)) = inj₁ λ x y x∼y → eq x y x∼y
        where
        eq : ∀ x y → _∼_ θ x y → x ≈ y
        eq x y x∼y with tr x₀ x | tr x₀ y
        ... | g , x₀g≈x | h , x₀h≈y =
          ≈trans (≈sym x₀g≈x) (≈trans x₀g≈x₀h x₀h≈y)
          where
          x₀g∼x₀h : _∼_ θ (x₀ · g) (x₀ · h)
          x₀g∼x₀h =
            ∼trans θ (≈⇒∼ θ x₀g≈x) (∼trans θ x∼y (≈⇒∼ θ (≈sym x₀h≈y)))

          gh⁻¹∈H : _∼_ θ (x₀ · (g ∙ h ⁻¹)) x₀
          gh⁻¹∈H =
            ∼trans θ  (≈⇒∼ θ (·-∙ x₀ g (h ⁻¹)))
                      (∼trans θ (∼-· θ (h ⁻¹) x₀g∼x₀h) (≈⇒∼ θ (·-⁻¹ x₀ h)))

          x₀g≈x₀h : x₀ · g ≈ x₀ · h
          x₀g≈x₀h =
            ≈trans  (≈sym (⁻¹-· (x₀ · g) h))
                    (·-cong  (≈trans  (≈sym (·-∙ x₀ g (h ⁻¹)))
                                      (H⊆Gx₀ {g ∙ h ⁻¹} gh⁻¹∈H))
                             ≈ᴳrefl)
      triv θ (inj₂ (_ , G⊆H)) = inj₂ λ x y → un x y
        where
        un : ∀ x y → _∼_ θ x y
        un x y with tr x₀ x | tr x₀ y
        ... | g , x₀g≈x | h , x₀h≈y =
          ∼trans θ  (≈⇒∼ θ (≈sym x₀g≈x))
                    (∼trans θ  (G⊆H {g} (lift tt))
                               (∼trans θ  (∼sym θ (G⊆H {h} (lift tt)))
                                          (≈⇒∼ θ x₀h≈y)))

    -- Cameron's Theorem 1.7(c), Aschbacher (5.19): a transitive G on at least
    -- two points is primitive exactly when G_{x₀} is maximal.
    primitive⇔maximal : (∃[ y ] ¬ y ≈ x₀) → Transitive
      → Primitive ℓ′ ⇔ Maximal ℓ′ (stabilizer x₀)
    primitive⇔maximal two tr =
      mk⇔ (λ prim → primitive⇒maximal prim two) (maximal⇒primitive tr)
```

**(a)**: a 2-transitive group is primitive.  It is transitive
(`Groups.Permutations.Pairs`), and a congruence `θ` that is not equality relates
two distinct points `x` and `y`, found by a search; for any other distinct `u`
and `v`, the `g` that carries `(x, y)` to `(u, v)` gives `u ∼ v`, so `θ` is
universal.

```agda
  -- Cameron's Theorem 1.7(a): a 2-transitive group is primitive.
  2-transitive⇒primitive : 2-Transitive → Primitive ℓ′
  2-transitive⇒primitive t = 2-transitive⇒transitive t , triv
    where
    triv : (θ : Congruence ℓ′) → Trivial θ
    triv θ with trivial⊎nonTrivial θ
    ... | inj₁ tv = tv
    ... | inj₂ ((x , y , x∼y , x≉y) , _) = inj₂ un
      where
      un : ∀ u v → _∼_ θ u v
      un u v with u ≟ v
      ... | yes u≈v = ≈⇒∼ θ u≈v
      ... | no u≉v  with t (pair x y x≉y) (pair u v u≉v)
      ...   | g , (xg≈u , yg≈v) =
        ∼trans θ (≈⇒∼ θ (≈sym xg≈u)) (∼trans θ (∼-· θ g x∼y) (≈⇒∼ θ yg≈v))
```

**(b)**: the orbits of a normal subgroup `N` are the classes of a congruence,
since `N`'s orbits are permuted by `G`: `x n = y` gives `(x g)(g⁻¹ n g) = y g`,
and `g⁻¹ n g = n ^ g⁻¹` lies in `N`.  In a primitive group this congruence is
trivial: equality, when `N` fixes every point, or universal, when `N` is
transitive.

```agda
  module _ (N : DecSubgroup 𝒢 ℓ₀) (N⊴G : IsNormal (set N)) where
    open OrbitsBy (restrict N A) F _≟_
      using () renaming  ( SameOrbit to SameOrbitᴺ
                         ; orbit-equivalence to orbit-equivalenceᴺ
                         ; sameOrbit? to sameOrbitᴺ?
                         ; ≈⇒sameOrbit to ≈⇒sameOrbitᴺ
                         ; Transitive to Transitiveᴺ )

    -- The orbits of N, a congruence of G.
    normalOrbits : Congruence (α ⊔ ℓ ⊔ ℓ₀)
    normalOrbits = record
      { _∼_            = SameOrbitᴺ
      ; isEquivalence  = proj₂ orbit-equivalenceᴺ
      ; _∼?_           = sameOrbitᴺ?
      ; ≈⇒∼            = ≈⇒sameOrbitᴺ
      ; ∼-·            = λ {x} {y} g ((n , n∈N) , xn≈y)
                         → (g ⁻¹ ∙ n ∙ g ⁻¹ ⁻¹ , N⊴G (g ⁻¹) n∈N) ,
                           ≈trans  (·-∙ (x · g) (g ⁻¹ ∙ n) (g ⁻¹ ⁻¹))
                                   (·-cong  (≈trans (·-cancel x g n) xn≈y)
                                            (⁻¹-involutive g))
      }

    -- Cameron's Theorem 1.7(b): a normal subgroup of a primitive group fixes
    -- every point or is transitive.
    normal⇒fixes⊎transitive : Primitive ℓ′
      → (∀ x n → n ∈ set N → x · n ≈ x) ⊎ Transitiveᴺ
    normal⇒fixes⊎transitive prim
      with proj₂ (primitive-relevel prim) normalOrbits
    ... | inj₁ eq  = inj₁ λ x n n∈N → ≈sym (eq x (x · n) ((n , n∈N) , ≈refl))
    ... | inj₂ un  = inj₂ un
```

#### Transitive subgroups

Aschbacher (5.20): for `G` transitive on `X`, a point `x₀` and a subgroup `H`,
`H` is transitive exactly when `G = G_{x₀} H`, that is, when every `g` lies in
the set `G_{x₀} H` of products (`Groups.Subgroups.Basic`'s `_∙ᵈ_`).  Aschbacher
leaves the proof as an exercise.  If `H` is transitive, some `h` in `H` carries
`x₀` to `x₀ g`, so `g h⁻¹` fixes `x₀` and `g = (g h⁻¹) h`.  Conversely, if
`g = s h` with `s` in `G_{x₀}`, then `x₀ g = x₀ h`; so every point is `x₀ h` for
some `h` in `H`, and `h₁⁻¹ h₂` carries `x₀ h₁` to `x₀ h₂`.

```agda
  module _ (tr : Transitive) (x₀ : Carrier) (H : DecSubgroup 𝒢 ℓ₀) where
    open IsSubgroup (isSubgroup H)       using  ( ∙-closed ; ⁻¹-closed )
    open OrbitsBy (restrict H A) F _≟_   using () renaming
                                                ( Transitive to Transitiveᴴ )

    -- Aschbacher (5.20): H is transitive exactly when G = G_{x₀} H.
    transitive⇔G≐GₓH : Transitiveᴴ ⇔ (∀ g → g ∈ setˢ (stabilizer x₀ ∙ᵈ H))
    transitive⇔G≐GₓH = mk⇔ to from
      where
      to : Transitiveᴴ → ∀ g → g ∈ setˢ (stabilizer x₀ ∙ᵈ H)
      to trᴴ g with trᴴ x₀ (x₀ · g)
      ... | (h , h∈H) , e =
        g ∙ h ⁻¹ , h , ·≈·⇒∈stabilizer x₀ (≈sym e) , h∈H ,
        ≈ᴳsym (//-rightDividesˡ h g)

      -- Every point is x₀ h for some h in H.
      in-orbit : (∀ g → g ∈ setˢ (stabilizer x₀ ∙ᵈ H))
        → ∀ y → ∃[ h ] (h ∈ set H × x₀ · h ≈ y)
      in-orbit all y with tr x₀ y
      ... | g , x₀g≈y with all g
      ...   | s , h , s∈ , h∈H , g≈sh =
        h , h∈H , ≈trans (≈sym (fixed-· x₀ h s∈))
                         (≈trans (·-cong ≈refl (≈ᴳsym g≈sh)) x₀g≈y)

      from : (∀ g → g ∈ setˢ (stabilizer x₀ ∙ᵈ H)) → Transitiveᴴ
      from all y z with in-orbit all y | in-orbit all z
      ... | h₁ , h₁∈H , e₁ | h₂ , h₂∈H , e₂ =
        (h₁ ⁻¹ ∙ h₂ , ∙-closed (⁻¹-closed h₁∈H) h₂∈H) ,
        ≈trans (·-cong (≈sym e₁) ≈ᴳrefl) (≈trans (·-cancel x₀ h₁ h₂) e₂)
```
