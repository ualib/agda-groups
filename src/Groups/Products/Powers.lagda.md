---
layout: default
file: "src/Groups/Products/Powers.lagda.md"
title: "Groups.Products.Powers module"
date: "2026-12-23"
author: "the agda-groups development team"
---

### Products of families and powers of finite groups

This is the `Groups.Products.Powers` module of the agda-groups library.

The **direct product** of a family `G₀`, ..., `Gₖ₋₁` of groups is the set of the
families `x`, with `x i` in `Gᵢ`, under the product `(x y) i = x i y i`
(Aschbacher, § 1; Gorenstein, § 1.2; Isaacs, p. 342; Kurzweil and Stellmacher,
§ 1.6; Rotman, p. 308, for a family indexed by any set).  The **power** `Gᵏ` is
the product of `k` copies of `G`, the families `x : Fin k → G`, and `Gᴵ` the
families on a set `I`; an elementary abelian p-group of order `pⁿ` is the power
`(ℤ/p)ⁿ` (Aschbacher, § 1, after (1.12); Rotman, p. 42).  The Agda Universal
Algebra Library builds each as a group (`⨅ᵍ`, `GroupPower` and `_^ᵍ_`, in
`Classical.Structures.Group.Power`), the families under the pointwise equality.
This module makes each a finite group of this library, with an enumeration of
the families from `Groups.Finite.Sum`, as follows:

+  **The product of a family**, `⨅ᴳ`, enumerated by `⨅ᶠ`, of order
   `|G₀| ⋯ |Gₖ₋₁|` by the recursion that builds it.  The Agda Universal Algebra
   Library's `⨅ᵍ` takes its factors at one pair of levels, and so does `⨅ᴳ`.
+  **The power** `Gᵏ`, `_^ᴳ_`, the Agda Universal Algebra Library's `_^ᵍ_`
   enumerated by `_^ᶠ_`, of order `|G|ᵏ` by `size-^ᶠ`.  `_^ᶠ_` is `⨅ᶠ` at the
   constant family, so the power is the product of the constant family as a
   finite group, by definition (`^ᴳ≡⨅ᴳ`).
+  **The power over a finite set** `I`, `_^ᴳ[_]`: for a type `I` with a finite
   structure under propositional equality, of size `n`, the families on `I`
   correspond to those on `Fin n` through `I`'s enumeration.  The group is the
   Agda Universal Algebra Library's power `GroupPower.⨅ᵍ-Group I`, and its
   enumeration is `Gⁿ`'s carried along that bijection, of order `|G|ⁿ`.  The
   equality of `I` must be `≡`, for the reason `Groups.Finite.Sum` gives: over a
   setoid with a coarser equality, the families include those that do not
   respect it, and their number is not `|G|ⁿ`.

The index map of each is computed from those of the factors (ADR 0001, § 1), so
a power of a small group can be computed in.  The Agda Universal Algebra
Library's `power-FiniteAlgebra` (`Setoid.Algebras.Products.Finite`) also makes
the algebra of `Gᵏ` finite, by agda-stdlib's `finToFun`, but does not show its
enumeration one-to-one, which a finite group of this library needs.

The coordinates of a product of a family are the following, and the
power's are the product's at the constant family:

+  **The projections** `x ↦ x i`, homomorphisms (the Agda Universal Algebra
   Library's `⨅-proj`, and its `proj-hom` for the powers `Gᵏ` and `Gᴵ`; Rotman,
   p. 144).
+  **The inclusions**: the map that takes `g` to the family that is `g` at `i`
   and 1 elsewhere, a monomorphism of `Gᵢ` into the product (Kurzweil and
   Stellmacher, § 1.6, the embedding `εᵢ`).
+  **The factors**: the i-th factor, the families that are 1 away from `i`, is a
   decidable subgroup of order `|Gᵢ|`, isomorphic to `Gᵢ` by the inclusion
   (Isaacs, p. 342; Kurzweil and Stellmacher, § 1.6, the subgroup `Gⱼ*`).
+  **Abelian groups**: a product of a family of groups is abelian if and only if
   each factor is (Rotman, Exercise 2.61, for two factors, and
   `Groups.Products.Direct`'s `abelian⇔`); at the empty family both sides hold.
   So for `k ≥ 1` the power `Gᵏ` is abelian if and only if `G` is, and `G⁰`, of
   order 1, is abelian for every `G`.  The power `Gᴵ` is abelian when `G` is.

The power `Gᴵ` has its projections and the lemma on abelian groups.  Its
inclusions and factors would repeat `Family`'s over `I`, whose equality `E`
decides, and the module does not give them.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Products.Powers where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Empty                   using  ( ⊥-elim )
open import Data.Fin.Base                using  ( Fin ; fromℕ< )
open import Data.Fin.Patterns            using  ( 0F ; 1F )
open import Data.Fin.Properties          using  ( ≡-irrelevant )
                                         renaming ( _≟_ to _≟ᶠ_
                                                  ; all? to all?ᶠ )
open import Data.Nat.Base                using  ( ℕ ; _^_ ; _<_ )
open import Data.Nat.Properties          using  ( *-1-commutativeMonoid )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ )
open import Function.Bundles             using  ( Func ; Inverse ; Equivalence
                                                ; _⇔_ ; mk⇔ )
open import Level                        using  ( Level ; _⊔_ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; _≢_ ; refl )
open import Relation.Nullary.Decidable   using  ( Dec ; yes ; no ; ¬? ; _→?_
                                                ; dec-yes-irr )
open import Relation.Unary               using  ( Pred )

import Algebra.Properties.Group as GroupProperties
import Relation.Binary.PropositionalEquality as ≡

open import Algebra.Properties.CommutativeMonoid.Sum *-1-commutativeMonoid
  using () renaming ( sum to ∏ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group         using  ( ⟨_⟩ᵍᵖ )
open import Classical.Signatures.Group      using  ( ∙-Op ; ε-Op ; ⁻¹-Op )
open import Classical.Structures.Group.Basic
                                            using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Power
                                            using  ( _^ᵍ_ ; ⨅ᵍ
                                                   ; module GroupPower )
open import Classical.Structures.Group.Subgroups
                                            using  ( DecSubgroup
                                                   ; mkIsSubgroup )
open import Classical.Structures.Interpret  using  ( interp-cong )
open import Setoid.Homomorphisms.Basic      using  ( hom ; mon )
open import Setoid.Homomorphisms.Isomorphisms
                                            using  ( _≅_ )
open import Setoid.Homomorphisms.Products   using  ( ⨅-proj )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Finite.Setoid        using  ( FiniteSetoid ; toIrredundant
                                               ; inverse⇒≡ )
open import Groups.Finite.Subset        using  ( subsetoid ; module Counting )
open import Groups.Finite.Sum           using  ( _^ᶠ_ ; size-^ᶠ ; _^ᶠ[_]
                                               ; size-^ᶠ[] ; ⨅ᶠ ; size-⨅ᶠ )
open import Groups.Homomorphisms.Basic  using  ( module Homomorphisms
                                               ; module Isomorphisms )
open import Groups.Subgroups.Basic      using  ( module Subgroups )
open import Groups.Subgroups.Group      using  ( module AsGroup )
open import Groups.Subgroups.Notions    using  ( module Notions )

open FiniteGroup using ( group ; algebra ; setoid ; Carrier ; finite ; order )
open FiniteSetoid using ( size )

private variable α ρ ℓ : Level
```
-->

#### The finite groups

Each is one record: the Agda Universal Algebra Library's group and an
enumeration from `Groups.Finite.Sum`, whose setoid is the group's, the
families under the pointwise equality, by definition.

```agda
-- The direct product of a family Gᵢ, i ∈ Fin k, of finite groups ...
⨅ᴳ : ∀ {k} → (Fin k → FiniteGroup α ρ) → FiniteGroup α ρ
⨅ᴳ 𝔾 = record  { group        = ⨅ᵍ (λ i → group (𝔾 i))
               ; irredundant  = toIrredundant (⨅ᶠ (λ i → finite (𝔾 i))) }

-- ... of order the product of the orders.
∣⨅G∣≡∏∣G∣ : ∀ {k} (𝔾 : Fin k → FiniteGroup α ρ)
  → order (⨅ᴳ 𝔾) ≡ ∏ (λ i → order (𝔾 i))
∣⨅G∣≡∏∣G∣ 𝔾 = size-⨅ᶠ (λ i → finite (𝔾 i))

-- The power Gᵏ: the families x : Fin k → G ...
infixl 8 _^ᴳ_
_^ᴳ_ : FiniteGroup α ρ → ℕ → FiniteGroup α ρ
𝔾 ^ᴳ k = record  { group        = group 𝔾 ^ᵍ k
                 ; irredundant  = toIrredundant (finite 𝔾 ^ᶠ k) }

-- ... of order |G|ᵏ ...
∣Gᵏ∣≡∣G∣ᵏ : (𝔾 : FiniteGroup α ρ) (k : ℕ) → order (𝔾 ^ᴳ k) ≡ order 𝔾 ^ k
∣Gᵏ∣≡∣G∣ᵏ 𝔾 k = size-^ᶠ (finite 𝔾) k

-- ... and, as a finite group, the product of the constant family.
^ᴳ≡⨅ᴳ : (𝔾 : FiniteGroup α ρ) (k : ℕ) → 𝔾 ^ᴳ k ≡ ⨅ᴳ (λ (_ : Fin k) → 𝔾)
^ᴳ≡⨅ᴳ 𝔾 k = refl

-- The power Gᴵ over a finite set I: a type with a finite structure under ≡ ...
infixl 8 _^ᴳ[_]
_^ᴳ[_] : {I : Type ℓ} → FiniteGroup α ρ → FiniteSetoid (≡.setoid I)
  → FiniteGroup (α ⊔ ℓ) (ρ ⊔ ℓ)
_^ᴳ[_] {I = I} 𝔾 E = record
  { group        = GroupPower.⨅ᵍ-Group I (group 𝔾)
  ; irredundant  = toIrredundant (finite 𝔾 ^ᶠ[ E ]) }

-- ... of order |G|^|I|.
∣Gᴵ∣≡∣G∣^∣I∣ : {I : Type ℓ} (𝔾 : FiniteGroup α ρ)
  (E : FiniteSetoid (≡.setoid I)) → order (𝔾 ^ᴳ[ E ]) ≡ order 𝔾 ^ size E
∣Gᴵ∣≡∣G∣^∣I∣ 𝔾 E = size-^ᶠ[] (finite 𝔾) E
```

#### The coordinates of a product of a family

Everything in this part is about a family of finite groups `Gᵢ`, `i ∈ Fin k`,
the parameter of the module `Family`.

<!--
```agda
module Family {k : ℕ} (𝔾 : Fin k → FiniteGroup α ρ) where
  private
    -- The groups Gᵢ ...
    𝒢 : Fin k → Group α ρ
    𝒢 i = group (𝔾 i)

    -- ... and their product.
    𝒫 : Group α ρ
    𝒫 = group (⨅ᴳ 𝔾)

    -- The setoid and the operations of each Gᵢ.
    module S (i : Fin k) = Setoid (setoid (𝔾 i))
    module O (i : Fin k) = Group-Op (𝒢 i)
    module P (i : Fin k) = GroupProperties ⟨ 𝒢 i ⟩ᵍᵖ

  open Group-Op 𝒫  using () renaming ( _∙_ to _⊗_ ; ε to e ; _⁻¹ to inv )
  open Subgroups (⨅ᴳ 𝔾)  using ( subset ; ∣_∣ )
  open AsGroup (⨅ᴳ 𝔾)    using ( asGroup ; asFiniteGroup )
  open Counting (finite (⨅ᴳ 𝔾))
                         using () renaming ( finite to finiteˢ )
```
-->

The product is computed pointwise, up to the equality of each `Gᵢ`: the three
lemmas that the Agda Universal Algebra Library's `GroupPower` proves for a
power, for a family.  They have `GroupPower`'s names, since at the constant
family they are its statements; a module that opens both `GroupPower` and
`Family` with no `using` list meets two definitions of each name.

```agda
  -- The product of the families is pointwise ...
  ⊗-pointwise : ∀ x y i → S._≈_ i ((x ⊗ y) i) (O._∙_ i (x i) (y i))
  ⊗-pointwise x y i =
    interp-cong (algebra (𝔾 i)) ∙-Op λ { 0F → S.refl i ; 1F → S.refl i }

  -- ... its identity is the family of the identities ...
  e-pointwise : ∀ i → S._≈_ i (e i) (O.ε i)
  e-pointwise i = interp-cong (algebra (𝔾 i)) ε-Op λ ()

  -- ... and its inverse is pointwise.
  inv-pointwise : ∀ x i → S._≈_ i (inv x i) (O._⁻¹ i (x i))
  inv-pointwise x i = interp-cong (algebra (𝔾 i)) ⁻¹-Op λ { 0F → S.refl i }
```

The projection onto `Gᵢ` is the Agda Universal Algebra Library's `⨅-proj`.  The
inclusion of `Gᵢ` puts `g` at `i` and 1 elsewhere; it reads a decision of
`j ≡ i` at each index `j`, and its laws are proved for any decision, then read
at agda-stdlib's `j ≟ i`.  At `j = i` the decision is `yes refl`, since any two
proofs of an equation of `Fin k` are equal.

```agda
  -- The i-th projection x ↦ x i.
  π : (i : Fin k) → hom (algebra (⨅ᴳ 𝔾)) (algebra (𝔾 i))
  π = ⨅-proj (λ i → algebra (𝔾 i))

  private
    -- g at j, given a decision of j ≡ i: g if j is i, and 1 if not.
    inject : (i j : Fin k) → Dec (j ≡ i) → Carrier (𝔾 i) → Carrier (𝔾 j)
    inject i j (yes refl)  g = g
    inject i j (no _)      _ = O.ε j

  -- The family that is g at i and 1 elsewhere.
  ιmap : (i : Fin k) → Carrier (𝔾 i) → Carrier (⨅ᴳ 𝔾)
  ιmap i g j = inject i j (j ≟ᶠ i) g

  private
    -- inject respects equality ...
    inject-cong : ∀ i j d {g h}
      → S._≈_ i g h → S._≈_ j (inject i j d g) (inject i j d h)
    inject-cong i j (yes refl)  e = e
    inject-cong i j (no _)      _ = S.refl j

    -- ... and preserves the product, ...
    inject-∙ : ∀ i j d g h
      → S._≈_ j  (inject i j d (O._∙_ i g h))
                 (O._∙_ j (inject i j d g) (inject i j d h))
    inject-∙ i j (yes refl)  g h = S.refl j
    inject-∙ i j (no _)      g h = S.sym j (O.idʳ-law j (O.ε j))

    -- ... it is 1 away from i, ...
    inject-no : ∀ i j → j ≢ i → ∀ d g → S._≈_ j (inject i j d g) (O.ε j)
    inject-no i j j≢i (yes p)  g = ⊥-elim (j≢i p)
    inject-no i j j≢i (no _)   g = S.refl j

    -- ... g at i, ...
    inject-self : ∀ i g → S._≈_ i (ιmap i g i) g
    inject-self i g = at (i ≟ᶠ i) (dec-yes-irr (i ≟ᶠ i) ≡-irrelevant refl)
      where
      at : (d : Dec (i ≡ i)) → d ≡ yes refl → S._≈_ i (inject i i d g) g
      at _ refl = S.refl i

    -- ... and a family that is 1 away from i is the inclusion of its value
    -- at i.
    inject-in : ∀ i j d (x : Carrier (⨅ᴳ 𝔾))
      → (∀ j → j ≢ i → S._≈_ j (x j) (O.ε j))
      → S._≈_ j (inject i j d (x i)) (x j)
    inject-in i j (yes refl)  x _  = S.refl j
    inject-in i j (no j≢i)    x x∈ = S.sym j (x∈ j j≢i)
```

The inclusion preserves the product, coordinate by coordinate, and it is
one-to-one, as its coordinate at `i` shows.

```agda
  private
    -- The inclusion, as a map of setoids, ...
    ιfunc : (i : Fin k) → Func (setoid (𝔾 i)) (setoid (⨅ᴳ 𝔾))
    ιfunc i = record  { to    = ιmap i
                      ; cong  = λ e j → inject-cong i j (j ≟ᶠ i) e }

    -- ... preserves the product ...
    ι-∙ : ∀ i g h j → S._≈_ j (ιmap i (O._∙_ i g h) j) ((ιmap i g ⊗ ιmap i h) j)
    ι-∙ i g h j = S.trans j  (inject-∙ i j (j ≟ᶠ i) g h)
                             (S.sym j (⊗-pointwise (ιmap i g) (ιmap i h) j))

  -- ... and is one-to-one: a monomorphism of Gᵢ into the product.
  ι : (i : Fin k) → mon (algebra (𝔾 i)) (algebra (⨅ᴳ 𝔾))
  ι i = Homomorphisms.groupMon (𝒢 i) 𝒫 (ιfunc i) (ι-∙ i)
    λ {g} {h} e → S.trans i  (S.sym i (inject-self i g))
                             (S.trans i (e i) (inject-self i h))
```

The i-th factor is the set of the families that are 1 away from `i`, a subgroup
since the operations are pointwise, decided at each index `j` other than `i` by
the decided equality of `Gⱼ`.  Its members are the inclusions of their values at
`i`, so `x ↦ x i` is a bijection of the factor with `Gᵢ`, with inverse the
inclusion, and an isomorphism of groups.

```agda
  -- The i-th factor: the families that are 1 away from i.
  factor : Fin k → DecSubgroup 𝒫 ρ
  factor i = (In , mkIsSubgroup 𝒫 resp ∙-c ε-c ⁻¹-c) , dec
    where
    In : Pred (Carrier (⨅ᴳ 𝔾)) ρ
    In x = ∀ j → j ≢ i → S._≈_ j (x j) (O.ε j)

    resp : ∀ {x y} → (∀ j → S._≈_ j (x j) (y j)) → In x → In y
    resp e x∈ j j≢i = S.trans j (S.sym j (e j)) (x∈ j j≢i)

    ∙-c : ∀ {x y} → In x → In y → In (x ⊗ y)
    ∙-c {x} {y} x∈ y∈ j j≢i =
      S.trans j  (⊗-pointwise x y j)
                 (S.trans j  (O.∙-cong j (x∈ j j≢i) (y∈ j j≢i))
                             (O.idʳ-law j (O.ε j)))

    ε-c : In e
    ε-c j _ = e-pointwise j

    ⁻¹-c : ∀ {x} → In x → In (inv x)
    ⁻¹-c {x} x∈ j j≢i =
      S.trans j  (inv-pointwise x j)
                 (S.trans j (O.⁻¹-cong j (x∈ j j≢i)) (P.ε⁻¹≈ε j))

    dec : ∀ x → Dec (In x)
    dec x = all?ᶠ λ j → ¬? (j ≟ᶠ i) →? FiniteGroup._≟_ (𝔾 j) (x j) (O.ε j)

  -- The factor is in bijection with Gᵢ ...
  factor↔G : ∀ i → Inverse (subsetoid (subset (factor i))) (setoid (𝔾 i))
  factor↔G i = record
    { to         = λ x → x .proj₁ i
    ; from       = λ g → ιmap i g , λ j j≢i → inject-no i j j≢i (j ≟ᶠ i) g
    ; to-cong    = λ e → e i
    ; from-cong  = λ e j → inject-cong i j (j ≟ᶠ i) e
    ; inverse    =  (λ {g} e → S.trans i (e i) (inject-self i g)) ,
                    (λ {(x , x∈)} e j →
                      S.trans j  (inject-cong i j (j ≟ᶠ i) e)
                                 (inject-in i j (j ≟ᶠ i) x x∈))
    }

  -- ... so its order is |Gᵢ| ...
  ∣factor∣≡∣G∣ : ∀ i → ∣ factor i ∣ ≡ order (𝔾 i)
  ∣factor∣≡∣G∣ i =
    inverse⇒≡ (finiteˢ (subset (factor i))) (finite (𝔾 i)) (factor↔G i)

  -- ... and it is isomorphic to Gᵢ by the inclusion.
  G≅factor : ∀ i → algebra (𝔾 i) ≅ algebra (asFiniteGroup (factor i))
  G≅factor i = Isomorphisms.groupIso (𝒢 i) (asGroup (factor i))
    (record  { to    = Inverse.from (factor↔G i)
             ; cong  = Inverse.from-cong (factor↔G i) })
    (record { to = λ x → x .proj₁ i ; cong = λ e → e i })
    (ι-∙ i)
    (λ (x , x∈) j → inject-in i j (j ≟ᶠ i) x x∈)
    (inject-self i)
```

A product of abelian groups is abelian, coordinate by coordinate, and each
factor of an abelian product is abelian, since it embeds by its inclusion: `g h`
at `i` is the inclusion of `g` times that of `h`, at `i`.  At the empty family
both sides hold.

```agda
  -- A product of abelian groups is abelian ...
  abelian : (∀ i → Notions.IsAbelian (𝔾 i)) → Notions.IsAbelian (⨅ᴳ 𝔾)
  abelian ab x y i =
    S.trans i  (⊗-pointwise x y i)
               (S.trans i (ab i (x i) (y i)) (S.sym i (⊗-pointwise y x i)))

  -- ... and a product is abelian if and only if each factor is.
  abelian⇔ : Notions.IsAbelian (⨅ᴳ 𝔾) ⇔ (∀ i → Notions.IsAbelian (𝔾 i))
  abelian⇔ = mk⇔
    (λ ab i g h →
      S.trans i (S.sym i (O.∙-cong i (inject-self i g) (inject-self i h)))
     (S.trans i (S.sym i (⊗-pointwise (ιmap i g) (ιmap i h) i))
     (S.trans i (ab (ιmap i g) (ιmap i h) i)
     (S.trans i (⊗-pointwise (ιmap i h) (ιmap i g) i)
                (O.∙-cong i (inject-self i h) (inject-self i g))))))
    abelian
```

#### The coordinates of a power

The power `Gᵏ` is, as a finite group, the product of the constant family at `G`
(`^ᴳ≡⨅ᴳ`), so its inclusions and factors, and the orders of its factors, are the
product's.  Its projections are the Agda Universal Algebra Library's `proj-hom`,
and its pointwise lemmas are that library's `GroupPower`'s, which `Power`
re-exports.  For `k ≥ 1` it is abelian if and only if `G` is, by the product's
lemma at a coordinate; the hypothesis is `0 < k`, since `G⁰` is abelian for
every `G`.

<!--
```agda
module Power (𝔾 : FiniteGroup α ρ) (k : ℕ) where
  private
    -- The power, as the product of the constant family.
    module F = Family (λ (_ : Fin k) → 𝔾)

  open Subgroups (𝔾 ^ᴳ k)  using ( ∣_∣ )
  open AsGroup (𝔾 ^ᴳ k)    using ( asFiniteGroup )
```
-->

```agda
  -- The power's product, identity and inverse are pointwise, by agda-algebras.
  open GroupPower (Fin k) (group 𝔾) public
    using ( ⊗-pointwise ; e-pointwise ; inv-pointwise )

  -- The i-th projection x ↦ x i, agda-algebras' proj-hom ...
  π : Fin k → hom (algebra (𝔾 ^ᴳ k)) (algebra 𝔾)
  π = GroupPower.proj-hom (Fin k) (group 𝔾)

  -- ... and the i-th inclusion: g ↦ the family that is g at i and 1 elsewhere.
  ι : Fin k → mon (algebra 𝔾) (algebra (𝔾 ^ᴳ k))
  ι = F.ι

  -- The i-th factor: the families that are 1 away from i ...
  factor : Fin k → DecSubgroup (group (𝔾 ^ᴳ k)) ρ
  factor = F.factor

  -- ... of order |G| ...
  ∣factor∣≡∣G∣ : ∀ i → ∣ factor i ∣ ≡ order 𝔾
  ∣factor∣≡∣G∣ = F.∣factor∣≡∣G∣

  -- ... and isomorphic to G by the inclusion.
  G≅factor : ∀ i → algebra 𝔾 ≅ algebra (asFiniteGroup (factor i))
  G≅factor = F.G≅factor

  -- A power of an abelian group is abelian, ...
  abelian : Notions.IsAbelian 𝔾 → Notions.IsAbelian (𝔾 ^ᴳ k)
  abelian ab = F.abelian (λ _ → ab)

  -- ... and for k ≥ 1 a power is abelian if and only if G is.
  abelian⇔ : 0 < k → Notions.IsAbelian (𝔾 ^ᴳ k) ⇔ Notions.IsAbelian 𝔾
  abelian⇔ 0<k =
    mk⇔ (λ ab → Equivalence.to F.abelian⇔ ab (fromℕ< 0<k)) abelian
```

#### The coordinates of a power over a finite set

Everything in this part is about a finite group `G` and a finite set `I`, the
parameters of the module `PowerOver`.  The power `Gᴵ` is the Agda Universal
Algebra Library's `GroupPower` at `I`, so its projections are that library's
`proj-hom`, and its pointwise lemmas are that library's too; by them a power of
an abelian group is abelian.

```agda
module PowerOver {I : Type ℓ} (𝔾 : FiniteGroup α ρ)
  (E : FiniteSetoid (≡.setoid I)) where
  private
    -- The setoid of G.
    module S = Setoid (setoid 𝔾)

  -- The power's product, identity and inverse are pointwise, by agda-algebras.
  open GroupPower I (group 𝔾) public
    using ( ⊗-pointwise ; e-pointwise ; inv-pointwise )

  -- The i-th projection x ↦ x i, agda-algebras' proj-hom.
  π : I → hom (algebra (𝔾 ^ᴳ[ E ])) (algebra 𝔾)
  π = GroupPower.proj-hom I (group 𝔾)

  -- A power of an abelian group is abelian.
  abelian : Notions.IsAbelian 𝔾 → Notions.IsAbelian (𝔾 ^ᴳ[ E ])
  abelian ab x y i =
    S.trans  (⊗-pointwise x y i)
             (S.trans (ab (x i) (y i)) (S.sym (⊗-pointwise y x i)))
```
