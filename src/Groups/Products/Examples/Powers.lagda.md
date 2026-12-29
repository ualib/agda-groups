---
layout: default
file: "src/Groups/Products/Examples/Powers.lagda.md"
title: "Groups.Products.Examples.Powers module"
date: "2026-12-23"
author: "the agda-groups development team"
---

### Examples of powers and of products of families

This is the `Groups.Products.Examples.Powers` module of the agda-groups library.

It evaluates the results of `Groups.Products.Powers` on small groups given by
their tables, `ℤ/2`, `ℤ/3` and `S₃` of `Groups.Examples.Small`: the powers
`(ℤ/2)²` and `(ℤ/3)²`, the product of the family `ℤ/2`, `ℤ/3`, and the power
`(ℤ/3)^Bool` over the finite set `Bool`.  Each order is computed by evaluation
and given by its lemma.  Whether each of the four is abelian, and elementary
abelian, is decided by evaluation (the product of `ℤ/2` and `ℤ/3` is abelian
and not elementary abelian for 2), and the lemmas read the first off the
factors, and `S₃²` nonabelian since `S₃` is.  The coordinates are evaluated at
`(ℤ/3)²`, at the family and at `(ℤ/3)^Bool`.  The times are those of
`--profile=definitions` on the maintainer's laptop (an i9-12900H, on mains
power, one core, two passes, 2026-12-28): every definition took under 10 ms but
those of the following table, which gives one lookup of the index map of
`(ℤ/3)²` too.

| Definition | What it computes | Time |
| --- | --- | --- |
| `index-5-7` | one lookup of the index map of `(ℤ/3)²` | under 10 ms |
| `table-E₉` | the 81 entries of the multiplication table of `(ℤ/3)²` | 23 ms |
| `abelian-E₉` | `isAbelian?` at `(ℤ/3)²` | 17 ms |
| `elementary-E₉` | `elementaryAbelian?` at `(ℤ/3)²` for 3 | 19 ms |
| `direct?-E₉` | `isDirect?` at the two factors of `(ℤ/3)²` | 19 and 21 ms |
| `∣MN∣-E₉` | the order of the product of those two factors, by evaluation and by the lemma | 33 and 35 ms |
| `table-E₉ᴮ` | the 81 entries of the multiplication table of `(ℤ/3)^Bool`, against those of `(ℤ/3)²` | 41 and 42 ms |
| `abelian-E₉ᴮ` | `isAbelian?` at `(ℤ/3)^Bool` | 18 and 19 ms |
| `elementary-E₉ᴮ` | `elementaryAbelian?` at `(ℤ/3)^Bool` for 3 | 21 and 23 ms |

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Products.Examples.Powers where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( Bool ; true ; false )
open import Data.Empty                   using  ( ⊥-elim )
open import Data.Fin.Base                using  ( Fin ; toℕ )
open import Data.Fin.Patterns            using  ( 0F ; 1F ; 2F ; 5F ; 7F )
open import Data.Fin.Properties          using  ( 2↔Bool )
open import Data.Nat.Base                using  ( _*_ ; _^_ ; s≤s ; z≤n )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; _×_ )
open import Data.Vec.Base                using  ( [] ; _∷_ ; tabulate )
open import Function.Bundles             using  ( Func ; Inverse ; Equivalence )
open import Function.Properties.Inverse  using  ( ↔-sym )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable   using  ( does ; from-yes ; from-no )
open import Relation.Nullary.Negation    using  ( ¬_ )
open import Relation.Unary               using  ( _∈_ )

import Relation.Binary.PropositionalEquality as ≡

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Basic   using  ( module Group-Op )
open import Setoid.Homomorphisms.Isomorphisms  using  ( _≅_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Cyclic2  using  ( z2 )
open import Groups.Examples.Small.Cyclic3  using  ( z3 )
open import Groups.Examples.Small.Symmetric3
                                           using  ( s3 )
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Finite.Setoid           using  ( FiniteSetoid ; fromInverse )
open import Groups.Finite.Subset           using  ( DecSubset ; set
                                                  ; module Counting )
open import Groups.Products.Powers         using  ( ⨅ᴳ ; ∣⨅G∣≡∏∣G∣ ; _^ᴳ_
                                                  ; ∣Gᵏ∣≡∣G∣ᵏ ; ^ᴳ≡⨅ᴳ ; _^ᴳ[_]
                                                  ; ∣Gᴵ∣≡∣G∣^∣I∣ ; module Family
                                                  ; module Power
                                                  ; module PowerOver )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Notions       using  ( module Notions )
open import Groups.Subgroups.Products      using  ( module Products )

open FiniteGroup using ( group ; Carrier ; order ; enum ; idx ; finite )
open Func using () renaming ( to to _⟨$⟩_ )
```
-->

#### The groups and their orders

`(ℤ/2)²` is the Klein four-group and `(ℤ/3)²` the elementary abelian group of
order 9.  The family `ℤ/2`, `ℤ/3` has for its product a group of order 6, and
`Bool` is a finite set under `≡` by agda-stdlib's bijection `2↔Bool` with
`Fin 2`.  Each order is computed by evaluation, and given by its lemma: `|G|ᵏ`,
the product of the orders, and `|G|^|I|`.  `(ℤ/3)²` is the product of the
constant family at `ℤ/3`, as a finite group, by definition.

```agda
-- (ℤ/2)², the Klein four-group, ...
V₄ : FiniteGroup 0ℓ 0ℓ
V₄ = z2 ^ᴳ 2

-- ... and (ℤ/3)², the elementary abelian group of order 9.
E₉ : FiniteGroup 0ℓ 0ℓ
E₉ = z3 ^ᴳ 2

-- The family ℤ/2, ℤ/3 ...
Z₂,Z₃ : Fin 2 → FiniteGroup 0ℓ 0ℓ
Z₂,Z₃ 0F = z2
Z₂,Z₃ 1F = z3

-- ... and its product.
⨅Z₂,Z₃ : FiniteGroup 0ℓ 0ℓ
⨅Z₂,Z₃ = ⨅ᴳ Z₂,Z₃

-- Bool, a finite set: false at 0 and true at 1.
Boolᶠ : FiniteSetoid (≡.setoid Bool)
Boolᶠ = fromInverse (↔-sym 2↔Bool)

-- (ℤ/3)^Bool, the functions from Bool to ℤ/3.
E₉ᴮ : FiniteGroup 0ℓ 0ℓ
E₉ᴮ = z3 ^ᴳ[ Boolᶠ ]

-- The orders 4, 9, 6 and 9, by evaluation ...
orders : order V₄ ≡ 4 × order E₉ ≡ 9 × order ⨅Z₂,Z₃ ≡ 6 × order E₉ᴮ ≡ 9
orders = refl , refl , refl , refl

-- ... and by the lemmas.
orders-lemmas :  order V₄ ≡ 2 ^ 2 × order E₉ ≡ 3 ^ 2 ×
                 order ⨅Z₂,Z₃ ≡ 2 * (3 * 1) × order E₉ᴮ ≡ 3 ^ 2
orders-lemmas =  ∣Gᵏ∣≡∣G∣ᵏ z2 2 , ∣Gᵏ∣≡∣G∣ᵏ z3 2 , ∣⨅G∣≡∏∣G∣ Z₂,Z₃ ,
                 ∣Gᴵ∣≡∣G∣^∣I∣ z3 Boolᶠ

-- (ℤ/3)² is the product of the constant family at ℤ/3.
E₉≡⨅ : E₉ ≡ ⨅ᴳ (λ (_ : Fin 2) → z3)
E₉≡⨅ = ^ᴳ≡⨅ᴳ z3 2
```

#### The index map of (ℤ/3)²

The enumeration of `(ℤ/3)²` lists the families `x` by the position `3 x₀ + x₁`,
so the index map adds two positions digit by digit in base 3: `5 = (1, 2)` and
`7 = (2, 1)` have the product `(0, 0)`, at 0.  One lookup took under 10 ms, and
the 81 entries of the table 23 ms.

```agda
private
  -- The operations of (ℤ/3)².
  module E₉ = Group-Op (group E₉)

-- One lookup of the index map: the product of the 5th and the 7th element is
-- the 0th.
index-5-7 : toℕ (idx E₉ (enum E₉ 5F E₉.∙ enum E₉ 7F)) ≡ 0
index-5-7 = refl

-- The multiplication table of (ℤ/3)², by the index map: digit-wise addition
-- modulo 3.
table-E₉ :
  tabulate (λ i → tabulate (λ j → toℕ (idx E₉ (enum E₉ i E₉.∙ enum E₉ j))))
  ≡  (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ 8 ∷ []) ∷
     (1 ∷ 2 ∷ 0 ∷ 4 ∷ 5 ∷ 3 ∷ 7 ∷ 8 ∷ 6 ∷ []) ∷
     (2 ∷ 0 ∷ 1 ∷ 5 ∷ 3 ∷ 4 ∷ 8 ∷ 6 ∷ 7 ∷ []) ∷
     (3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ 8 ∷ 0 ∷ 1 ∷ 2 ∷ []) ∷
     (4 ∷ 5 ∷ 3 ∷ 7 ∷ 8 ∷ 6 ∷ 1 ∷ 2 ∷ 0 ∷ []) ∷
     (5 ∷ 3 ∷ 4 ∷ 8 ∷ 6 ∷ 7 ∷ 2 ∷ 0 ∷ 1 ∷ []) ∷
     (6 ∷ 7 ∷ 8 ∷ 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []) ∷
     (7 ∷ 8 ∷ 6 ∷ 1 ∷ 2 ∷ 0 ∷ 4 ∷ 5 ∷ 3 ∷ []) ∷
     (8 ∷ 6 ∷ 7 ∷ 2 ∷ 0 ∷ 1 ∷ 5 ∷ 3 ∷ 4 ∷ []) ∷ []
table-E₉ = refl
```

#### Abelian groups

`(ℤ/2)²`, `(ℤ/3)²` and `(ℤ/3)^Bool` are abelian, and elementary abelian for 2, 3
and 3, decided by evaluation.  The product of the family `ℤ/2`, `ℤ/3` is abelian
and not elementary abelian for 2, since its element `(0, 1)` has order 3.  The
lemmas read the same from the factors: a power of the abelian `ℤ/2` is abelian,
and so are `(ℤ/3)^Bool` and the product of the family `ℤ/2`, `ℤ/3`, and so the
two equivalences say of that product and of `(ℤ/3)²`; conversely the factor
`ℤ/3` of that abelian product is abelian, and `S₃²` is not abelian since `S₃`
is not, which nothing evaluates in the 36 elements of `S₃²`.

```agda
private
  -- The notions at (ℤ/2)² and at (ℤ/3)².
  module V₄ = Notions V₄
  module E₉ᴺ = Notions E₉

-- (ℤ/2)² is abelian, ...
abelian-V₄ : Notions.IsAbelian V₄
abelian-V₄ = from-yes V₄.isAbelian?

-- ... and so is (ℤ/3)².
abelian-E₉ : Notions.IsAbelian E₉
abelian-E₉ = from-yes E₉ᴺ.isAbelian?

-- (ℤ/2)² is elementary abelian for 2 ...
elementary-V₄ : V₄.ElementaryAbelian 2 (Subgroups.whole V₄ 0ℓ)
elementary-V₄ = from-yes (V₄.elementaryAbelian? 2 (Subgroups.whole V₄ 0ℓ))

-- ... and (ℤ/3)² for 3.
elementary-E₉ : E₉ᴺ.ElementaryAbelian 3 (Subgroups.whole E₉ 0ℓ)
elementary-E₉ = from-yes (E₉ᴺ.elementaryAbelian? 3 (Subgroups.whole E₉ 0ℓ))

private
  -- ℤ/2 is abelian (as in Groups.Products.Examples.Direct) ...
  abelian-Z₂ : Notions.IsAbelian z2
  abelian-Z₂ = from-yes (Notions.isAbelian? z2)

  -- ... and so is ℤ/3.
  abelian-Z₃ : Notions.IsAbelian z3
  abelian-Z₃ = from-yes (Notions.isAbelian? z3)

-- So (ℤ/2)² is abelian, by the lemma for powers, ...
abelian-V₄′ : Notions.IsAbelian V₄
abelian-V₄′ = Power.abelian z2 2 abelian-Z₂

-- ... and so is the product of the family ℤ/2, ℤ/3.
abelian-⨅Z₂,Z₃ : Notions.IsAbelian ⨅Z₂,Z₃
abelian-⨅Z₂,Z₃ = Family.abelian Z₂,Z₃ λ { 0F → abelian-Z₂ ; 1F → abelian-Z₃ }

private
  -- The notions at the product of the family ℤ/2, ℤ/3, and at (ℤ/3)^Bool.
  module ⨅Z₂,Z₃ᴺ = Notions ⨅Z₂,Z₃
  module E₉ᴮᴺ = Notions E₉ᴮ

-- The product of the family ℤ/2, ℤ/3 is abelian, by evaluation, ...
abelian-⨅Z₂,Z₃′ : Notions.IsAbelian ⨅Z₂,Z₃
abelian-⨅Z₂,Z₃′ = from-yes ⨅Z₂,Z₃ᴺ.isAbelian?

-- ... and not elementary abelian for 2.
nonelementary-⨅Z₂,Z₃ :
  ¬ ⨅Z₂,Z₃ᴺ.ElementaryAbelian 2 (Subgroups.whole ⨅Z₂,Z₃ 0ℓ)
nonelementary-⨅Z₂,Z₃ =
  from-no (⨅Z₂,Z₃ᴺ.elementaryAbelian? 2 (Subgroups.whole ⨅Z₂,Z₃ 0ℓ))

-- (ℤ/3)^Bool is abelian, by evaluation, ...
abelian-E₉ᴮ : Notions.IsAbelian E₉ᴮ
abelian-E₉ᴮ = from-yes E₉ᴮᴺ.isAbelian?

-- ... and by the lemma, ...
abelian-E₉ᴮ′ : Notions.IsAbelian E₉ᴮ
abelian-E₉ᴮ′ = PowerOver.abelian z3 Boolᶠ abelian-Z₃

-- ... and elementary abelian for 3.
elementary-E₉ᴮ : E₉ᴮᴺ.ElementaryAbelian 3 (Subgroups.whole E₉ᴮ 0ℓ)
elementary-E₉ᴮ = from-yes (E₉ᴮᴺ.elementaryAbelian? 3 (Subgroups.whole E₉ᴮ 0ℓ))

-- The product of the family and (ℤ/3)² are abelian since their factors are,
-- by the two equivalences ...
abelian-from : Notions.IsAbelian ⨅Z₂,Z₃ × Notions.IsAbelian E₉
abelian-from =
  Equivalence.from (Family.abelian⇔ Z₂,Z₃)
    (λ { 0F → abelian-Z₂ ; 1F → abelian-Z₃ }) ,
  Equivalence.from (Power.abelian⇔ z3 2 (s≤s z≤n)) abelian-Z₃

-- ... and the factor ℤ/3 of the abelian product is abelian, by the converse.
abelian-Z₃′ : Notions.IsAbelian z3
abelian-Z₃′ = Equivalence.to (Family.abelian⇔ Z₂,Z₃) abelian-⨅Z₂,Z₃′ 1F

private
  -- S₃ is not abelian (as in Groups.Products.Examples.Direct).
  nonabelian-S₃ : ¬ Notions.IsAbelian s3
  nonabelian-S₃ = from-no (Notions.isAbelian? s3)

-- So S₃² is not abelian, by the converse for powers.
nonabelian-S₃² : ¬ Notions.IsAbelian (s3 ^ᴳ 2)
nonabelian-S₃² ab =
  nonabelian-S₃ (Equivalence.to (Power.abelian⇔ s3 2 (s≤s z≤n)) ab)
```

#### The coordinates of (ℤ/3)²

The projections of `5 = (1, 2)` are 1 and 2; the inclusion at 0 takes 2 to
`(2, 0)`.  Each factor has order 3, computed and by the lemma, and the
isomorphism with `ℤ/3` takes 2 to `(2, 0)`.  The two factors are normal and meet
trivially, decided by evaluation, and their product has 9 members, computed and
by the library's `|MN| = |M| |N|`, so it is all of `(ℤ/3)²`: `(ℤ/3)²` is the
internal direct product of its two factors.

```agda
private
  -- The power (ℤ/3)² and its subgroups.
  module Z₃² = Power z3 2
  module E₉ˢ = Subgroups E₉
  module E₉ᴾ = Products E₉

-- The projections of the 5th element, (1 , 2) ...
π-E₉ :  proj₁ (Z₃².π 0F) ⟨$⟩ enum E₉ 5F ≡ 1F ×
        proj₁ (Z₃².π 1F) ⟨$⟩ enum E₉ 5F ≡ 2F
π-E₉ = refl , refl

-- ... and the inclusion of 2 at 0, (2 , 0).
ι-E₉ : (proj₁ (Z₃².ι 0F) ⟨$⟩ 2F) 0F ≡ 2F × (proj₁ (Z₃².ι 0F) ⟨$⟩ 2F) 1F ≡ 0F
ι-E₉ = refl , refl

-- Each factor has order 3, by evaluation ...
∣factor∣-E₉ : E₉ˢ.∣ Z₃².factor 0F ∣ ≡ 3 × E₉ˢ.∣ Z₃².factor 1F ∣ ≡ 3
∣factor∣-E₉ = refl , refl

-- ... and by the lemma.
∣factor∣-E₉′ : E₉ˢ.∣ Z₃².factor 0F ∣ ≡ order z3
∣factor∣-E₉′ = Z₃².∣factor∣≡∣G∣ 0F

-- The isomorphism of ℤ/3 with the factor at 0 takes 2 to (2 , 0).
≅-E₉ :  (proj₁ (_≅_.to (Z₃².G≅factor 0F)) ⟨$⟩ 2F) .proj₁ 0F ≡ 2F ×
        (proj₁ (_≅_.to (Z₃².G≅factor 0F)) ⟨$⟩ 2F) .proj₁ 1F ≡ 0F
≅-E₉ = refl , refl

-- The two factors are normal and meet trivially, by evaluation.
direct?-E₉ : does (E₉ᴾ.isDirect? (Z₃².factor 0F) (Z₃².factor 1F)) ≡ true
direct?-E₉ = refl

private
  -- The product of the two factors, a subset of (ℤ/3)².
  MN : DecSubset (FiniteGroup.setoid E₉) 0ℓ
  MN = E₉ˢ._∙ᵈ_ (Z₃².factor 0F) (Z₃².factor 1F)

-- It has 9 members, by evaluation and by the lemma, ...
∣MN∣-E₉ :  Counting.∣_∣ (finite E₉) MN ≡ 9 ×
           Counting.∣_∣ (finite E₉) MN
           ≡ E₉ˢ.∣ Z₃².factor 0F ∣ * E₉ˢ.∣ Z₃².factor 1F ∣
∣MN∣-E₉ =  refl ,
           E₉ᴾ.∣MN∣≡∣M∣*∣N∣ (Z₃².factor 0F) (Z₃².factor 1F)
             (from-yes (E₉ᴾ.isDirect? (Z₃².factor 0F) (Z₃².factor 1F)))

-- ... so it holds every element of (ℤ/3)².
MN-E₉ : ∀ x → x ∈ set MN
MN-E₉ = Counting.∣P∣≡n⇒∈P (finite E₉) MN (∣MN∣-E₉ .proj₁)
```

#### The coordinates of the product of ℤ/2 and ℤ/3

The product of the family `ℤ/2`, `ℤ/3` is computed pointwise, its projections
read a coordinate, and its inclusion at 1 takes 2 to `(0, 2)`.  Its factors have
orders 2 and 3, computed and by the lemmas, and the bijection of the factor at 1
with `ℤ/3` reads its coordinate at 1.

```agda
private
  -- The product of the family and its subgroups.
  module Fam = Family Z₂,Z₃
  module Famˢ = Subgroups ⨅Z₂,Z₃
  module Famᴼ = Group-Op (group ⨅Z₂,Z₃)

  -- The families (1 , 2) and (1 , 1).
  x₁₂ x₁₁ : Carrier ⨅Z₂,Z₃
  x₁₂ = λ { 0F → 1F ; 1F → 2F }
  x₁₁ = λ { 0F → 1F ; 1F → 1F }

-- The product (1 , 2)(1 , 1) is (0 , 0), pointwise, ...
⊗-⨅Z₂,Z₃ : (x₁₂ Famᴼ.∙ x₁₁) 0F ≡ 0F × (x₁₂ Famᴼ.∙ x₁₁) 1F ≡ 0F
⊗-⨅Z₂,Z₃ = Fam.⊗-pointwise x₁₂ x₁₁ 0F , Fam.⊗-pointwise x₁₂ x₁₁ 1F

-- ... the identity is (0 , 0) ...
e-⨅Z₂,Z₃ : Famᴼ.ε 0F ≡ 0F × Famᴼ.ε 1F ≡ 0F
e-⨅Z₂,Z₃ = Fam.e-pointwise 0F , Fam.e-pointwise 1F

-- ... and the inverse of (1 , 2) is (1 , 1), pointwise.
inv-⨅Z₂,Z₃ : (x₁₂ Famᴼ.⁻¹) 0F ≡ 1F × (x₁₂ Famᴼ.⁻¹) 1F ≡ 1F
inv-⨅Z₂,Z₃ = Fam.inv-pointwise x₁₂ 0F , Fam.inv-pointwise x₁₂ 1F

-- The projections of (1 , 2), and the inclusion of 2 at 1, (0 , 2).
coordinates-⨅Z₂,Z₃ :  proj₁ (Fam.π 1F) ⟨$⟩ x₁₂ ≡ 2F ×
                      Fam.ιmap 1F 2F 0F ≡ 0F ×
                      (proj₁ (Fam.ι 1F) ⟨$⟩ 2F) 1F ≡ 2F
coordinates-⨅Z₂,Z₃ = refl , refl , refl

-- The factors have orders 2 and 3, by evaluation ...
∣factor∣-⨅Z₂,Z₃ : Famˢ.∣ Fam.factor 0F ∣ ≡ 2 × Famˢ.∣ Fam.factor 1F ∣ ≡ 3
∣factor∣-⨅Z₂,Z₃ = refl , refl

-- ... and by the lemma.
∣factor∣-⨅Z₂,Z₃′ :  Famˢ.∣ Fam.factor 0F ∣ ≡ order z2 ×
                    Famˢ.∣ Fam.factor 1F ∣ ≡ order z3
∣factor∣-⨅Z₂,Z₃′ = Fam.∣factor∣≡∣G∣ 0F , Fam.∣factor∣≡∣G∣ 1F

-- The bijection of the factor at 1 with ℤ/3, and the isomorphism, read and
-- write the coordinate at 1.
factor-⨅Z₂,Z₃ :
  Inverse.to (Fam.factor↔G 1F)
    (Fam.ιmap 1F 2F , λ { 0F _ → refl ; 1F ne → ⊥-elim (ne refl) }) ≡ 2F ×
  (proj₁ (_≅_.to (Fam.G≅factor 1F)) ⟨$⟩ 2F) .proj₁ 0F ≡ 0F
factor-⨅Z₂,Z₃ = refl , refl
```

#### The coordinates of (ℤ/3)^Bool

`(ℤ/3)^Bool` is enumerated as `(ℤ/3)²` is, through `Bool`'s enumeration, so its
multiplication table is the same, and its 5th element is the family that is 1 at
`false` and 2 at `true`, as its projections read.

```agda
private
  -- The operations of (ℤ/3)^Bool, and its coordinates.
  module E₉ᴮ = Group-Op (group E₉ᴮ)
  module Z₃ᴮ = PowerOver z3 Boolᶠ

-- The multiplication table of (ℤ/3)^Bool is that of (ℤ/3)².
table-E₉ᴮ :
  tabulate (λ i → tabulate (λ j → toℕ (idx E₉ᴮ (enum E₉ᴮ i E₉ᴮ.∙ enum E₉ᴮ j))))
  ≡ tabulate (λ i → tabulate (λ j → toℕ (idx E₉ (enum E₉ i E₉.∙ enum E₉ j))))
table-E₉ᴮ = refl

-- The projections of the 5th element, 1 at false and 2 at true.
π-E₉ᴮ :  proj₁ (Z₃ᴮ.π false) ⟨$⟩ enum E₉ᴮ 5F ≡ 1F ×
         proj₁ (Z₃ᴮ.π true) ⟨$⟩ enum E₉ᴮ 5F ≡ 2F
π-E₉ᴮ = refl , refl

-- The product is pointwise: the 5th element squared is 2 at false.
⊗-E₉ᴮ : (enum E₉ᴮ 5F E₉ᴮ.∙ enum E₉ᴮ 5F) false ≡ 2F
⊗-E₉ᴮ = Z₃ᴮ.⊗-pointwise (enum E₉ᴮ 5F) (enum E₉ᴮ 5F) false
```
