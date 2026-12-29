---
layout: default
file: "src/Groups/Products/Examples/Direct.lagda.md"
title: "Groups.Products.Examples.Direct module"
date: "2026-12-23"
author: "the agda-groups development team"
---

### Examples of direct products of two finite groups

This is the `Groups.Products.Examples.Direct` module of the agda-groups library.

It evaluates the results of `Groups.Products.Direct` on the direct product
`ℤ/2 × S₃` of two small groups given by their tables, `z2` and `s3` of
`Groups.Examples.Small`, and on `ℤ/2 × ℤ/3`: the order, whether the product is
abelian, decided by evaluation and read off the factors by the lemma, the
coordinates, the factors as subgroups, and the internal direct product.  The
times are those of `--profile=definitions` on the maintainer's laptop (an
i9-12900H, on mains power, one core, two passes, 2026-12-28): every definition
took under 10 ms but those of the following table.

| Definition | What it computes | Time |
| --- | --- | --- |
| `∣factors∣-Z₂×S₃`, `∣factors∣-Z₂×S₃′` | the orders of the two factors, by evaluation and by the lemmas | 60 and 61 ms, and 60 and 65 ms |
| `direct?-Z₂×S₃` | `isDirect?` at the two factors | 81 and 83 ms |
| `direct-Z₂×S₃` | the lemma `direct`, at `ℤ/2 × S₃` | 95 and 98 ms |

`direct-Z₂×S₃` is a comparison, not a computation: it meets a type the
lemma states through its own opening of `Groups.Subgroups.Products`, and
at a group whose operations compute Agda compares the two openings by
evaluating them (ADR 0001, § 10).  The isomorphism `≅ᴳ-Z₂×S₃` is stated
with its type written out, which its opaque codomain `internal` allows
(`Groups.Products.Direct`), and `≅ᴳ-1-s` evaluates it in a block that
unfolds `internal`.  Both name the factors in full,
`DirectProduct.G×1 z2 s3`: through this module's `Z₂S₃`, a copy of
`DirectProduct z2 s3`, they took 386 and 109 ms.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Products.Examples.Direct where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( true )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 3F ; 5F )
open import Data.Nat.Base                using  ( _*_ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ ; _×_ )
open import Function.Bundles             using  ( Func ; Equivalence ; Inverse )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( does ; from-yes ; from-no )
open import Relation.Nullary.Negation    using  ( ¬_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Conjugation
                                               using  ( module Conjugate )
open import Setoid.Homomorphisms.Isomorphisms  using  ( _≅_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Cyclic2     using  ( z2 )
open import Groups.Examples.Small.Cyclic3     using  ( z3 )
open import Groups.Examples.Small.Symmetric3  using  ( s3 )
open import Groups.Finite.Group               using  ( FiniteGroup )
open import Groups.Products.Direct            using  ( _×ᴳ_ ; ∣G×K∣≡∣G∣*∣K∣
                                                     ; module DirectProduct
                                                     ; internal ; direct-≅ᴳ
                                                     ; member )
open import Groups.Subgroups.Basic            using  ( module Subgroups )
open import Groups.Subgroups.Group            using  ( module AsGroup )
open import Groups.Subgroups.Notions          using  ( module Notions )
open import Groups.Subgroups.Products         using  ( module Products )

open FiniteGroup using ( group ; algebra ; setoid ; order )
open Func using () renaming ( to to _⟨$⟩_ )
```
-->

#### The group ℤ/2 × S₃ and its order

`ℤ/2 × S₃` has order 12, by evaluation and by the lemma.

```agda
-- ℤ/2 × S₃.
Z₂×S₃ : FiniteGroup 0ℓ 0ℓ
Z₂×S₃ = z2 ×ᴳ s3

-- Its order is 12, by evaluation and by the lemma.
order-Z₂×S₃ : order Z₂×S₃ ≡ 12 × order Z₂×S₃ ≡ 2 * 6
order-Z₂×S₃ = refl , ∣G×K∣≡∣G∣*∣K∣ z2 s3
```

#### Abelian groups

`ℤ/2 × S₃` is not abelian, decided by evaluation; by the lemma, it is not since
`S₃` is not, and `ℤ/2 × ℤ/3` is abelian since both of its factors are, which
`abelian⇔` gives in its two directions.

```agda
-- ℤ/2 × S₃ is not abelian, by evaluation.
nonabelian-Z₂×S₃ : ¬ Notions.IsAbelian Z₂×S₃
nonabelian-Z₂×S₃ = from-no (Notions.isAbelian? Z₂×S₃)

-- ℤ/2 is abelian, ...
abelian-Z₂ : Notions.IsAbelian z2
abelian-Z₂ = from-yes (Notions.isAbelian? z2)

-- ... so is ℤ/3, ...
abelian-Z₃ : Notions.IsAbelian z3
abelian-Z₃ = from-yes (Notions.isAbelian? z3)

-- ... and S₃ is not.
nonabelian-S₃ : ¬ Notions.IsAbelian s3
nonabelian-S₃ = from-no (Notions.isAbelian? s3)

-- So ℤ/2 × S₃ is not abelian, since S₃ is not, ...
nonabelian-Z₂×S₃′ : ¬ Notions.IsAbelian Z₂×S₃
nonabelian-Z₂×S₃′ ab =
  nonabelian-S₃ (Equivalence.to (DirectProduct.abelian⇔ z2 s3) ab .proj₂)

-- ... and ℤ/2 × ℤ/3 is, since both factors are.
abelian-Z₂×Z₃ : Notions.IsAbelian (z2 ×ᴳ z3)
abelian-Z₂×Z₃ =
  Equivalence.from (DirectProduct.abelian⇔ z2 z3) (abelian-Z₂ , abelian-Z₃)
```

#### The coordinates

Write `r = 1` and `s = 3` for a rotation and a reflection of `S₃`'s table, and
the elements of `ℤ/2` as 0 and 1.  The projections of `(1, s)` are 1 and `s`,
and the inclusions take 1 to `(1, 1)` and `s` to `(0, s)`, the identities being
0 in both.  The factors `ℤ/2 × 1` and `1 × S₃` have orders 2 and 6, computed and
by the lemmas; they are normal and meet trivially, as `direct` says and
`isDirect?` decides; and `(1, s) = (1, 0)(0, s)`.  Conjugation by `(1, r)` takes
`(0, s)` to `(0, r s r⁻¹) = (0, 5)`, coordinate by coordinate.  The isomorphism
of the direct product of the two factors with their internal product takes
`((1, 0), (0, s))` to `(1, s)`.

```agda
private
  -- The direct product ℤ/2 × S₃ and its subgroups.
  module Z₂S₃ = DirectProduct z2 s3
  module Z₂S₃ˢ = Subgroups Z₂×S₃
  module Z₂S₃ᴾ = Products Z₂×S₃

-- The projections of (1 , s) ...
π-Z₂×S₃ : proj₁ Z₂S₃.π₁ ⟨$⟩ (1F , 3F) ≡ 1F × proj₁ Z₂S₃.π₂ ⟨$⟩ (1F , 3F) ≡ 3F
π-Z₂×S₃ = refl , refl

-- ... and the inclusions of 1 and s.
ι-Z₂×S₃ : proj₁ Z₂S₃.ι₁ ⟨$⟩ 1F ≡ (1F , 0F) × proj₁ Z₂S₃.ι₂ ⟨$⟩ 3F ≡ (0F , 3F)
ι-Z₂×S₃ = refl , refl

-- The factors have orders 2 and 6, by evaluation ...
∣factors∣-Z₂×S₃ : Z₂S₃ˢ.∣ Z₂S₃.G×1 ∣ ≡ 2 × Z₂S₃ˢ.∣ Z₂S₃.1×K ∣ ≡ 6
∣factors∣-Z₂×S₃ = refl , refl

-- ... and by the lemmas.
∣factors∣-Z₂×S₃′ : Z₂S₃ˢ.∣ Z₂S₃.G×1 ∣ ≡ order z2 × Z₂S₃ˢ.∣ Z₂S₃.1×K ∣ ≡ order s3
∣factors∣-Z₂×S₃′ = Z₂S₃.∣G×1∣≡∣G∣ , Z₂S₃.∣1×K∣≡∣K∣

-- The bijections of the factors with ℤ/2 and S₃ read off a coordinate.
↔-Z₂×S₃ :  Inverse.to Z₂S₃.G×1↔G ((1F , 0F) , refl) ≡ 1F ×
           Inverse.to Z₂S₃.1×K↔K ((0F , 3F) , refl) ≡ 3F
↔-Z₂×S₃ = refl , refl

-- The isomorphisms with the factors take 1 to (1 , 0) and s to (0 , s).
≅-Z₂×S₃ :  (proj₁ (_≅_.to Z₂S₃.G≅G×1) ⟨$⟩ 1F) .proj₁ ≡ (1F , 0F) ×
           (proj₁ (_≅_.to Z₂S₃.K≅1×K) ⟨$⟩ 3F) .proj₁ ≡ (0F , 3F)
≅-Z₂×S₃ = refl , refl

-- The factors are normal and meet trivially, by the lemma ...
direct-Z₂×S₃ : Z₂S₃ᴾ.IsDirect Z₂S₃.G×1 Z₂S₃.1×K
direct-Z₂×S₃ = Z₂S₃.direct

-- ... and by evaluation.
direct?-Z₂×S₃ : does (Z₂S₃ᴾ.isDirect? Z₂S₃.G×1 Z₂S₃.1×K) ≡ true
direct?-Z₂×S₃ = refl

-- (1 , s) = (1 , 0) (0 , s).
factors-1-s : Z₂S₃.factors (1F , 3F) .proj₁ ≡ (1F , 0F) ×
              Z₂S₃.factors (1F , 3F) .proj₂ .proj₁ ≡ (0F , 3F)
factors-1-s = refl , refl

-- Conjugation by (1 , r) takes (0 , s) to (0 , 5), coordinate by coordinate.
conj-Z₂×S₃ : Setoid._≈_ (setoid Z₂×S₃)
               (Conjugate.conj (group Z₂×S₃) (1F , 1F) (0F , 3F)) (0F , 5F)
conj-Z₂×S₃ = Z₂S₃.conj-pointwise (1F , 1F) (0F , 3F)

-- The direct product of the factors, as finite groups, is isomorphic to
-- their internal direct product ...
≅ᴳ-Z₂×S₃ :
  algebra  (AsGroup.asFiniteGroup (z2 ×ᴳ s3) (DirectProduct.G×1 z2 s3)
           ×ᴳ AsGroup.asFiniteGroup (z2 ×ᴳ s3) (DirectProduct.1×K z2 s3))
  ≅ algebra (internal (z2 ×ᴳ s3) (DirectProduct.G×1 z2 s3)
              (DirectProduct.1×K z2 s3) (DirectProduct.direct z2 s3))
≅ᴳ-Z₂×S₃ = direct-≅ᴳ (z2 ×ᴳ s3) (DirectProduct.G×1 z2 s3)
              (DirectProduct.1×K z2 s3) (DirectProduct.direct z2 s3)

opaque
  unfolding internal

  -- ... by the isomorphism that takes ((1 , 0) , (0 , s)) to (1 , s).
  ≅ᴳ-1-s :
    member (z2 ×ᴳ s3) (DirectProduct.G×1 z2 s3) (DirectProduct.1×K z2 s3)
      (DirectProduct.direct z2 s3)
      (proj₁ (_≅_.to ≅ᴳ-Z₂×S₃) ⟨$⟩ (((1F , 0F) , refl) , ((0F , 3F) , refl)))
    ≡ (1F , 3F)
  ≅ᴳ-1-s = refl
```

