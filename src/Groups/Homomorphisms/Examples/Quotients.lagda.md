---
layout: default
file: "src/Groups/Homomorphisms/Examples/Quotients.lagda.md"
title: "Groups.Homomorphisms.Examples.Quotients module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### Quotient groups, evaluated

This is the `Groups.Homomorphisms.Examples.Quotients` module of the
agda-groups library.

It evaluates the quotient groups and the correspondence theorem of
`Groups.Homomorphisms.Quotients` on small groups: `S₃` by `A₃`, with the
subgroups of `S₃/A₃` and every theorem of the module applied there, then `ℤ/6`
and `V₄` by subgroups of order 2 and 3.  Each check is by evaluation, `refl`, or
applies a theorem to the groups at hand.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Homomorphisms.Examples.Quotients where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base              using  ( true ; false )
open import Data.Fin.Patterns           using  ( 0F ; 1F ; 2F ; 3F )
open import Data.List.Base              using  ( [] ; _∷_ )
open import Data.Nat.Base               using  ( _*_ )
open import Data.Product.Base           using  ( proj₁ )
open import Data.Unit.Base              using  ( tt )
open import Function.Base               using  ( id )
open import Function.Bundles            using  ( Func ; Equivalence )
open import Level                       using  ( 0ℓ ; lift )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable  using  ( does ; toWitness
                                               ; toWitnessFalse )
open import Relation.Nullary.Negation   using  ( ¬_ )
open import Relation.Unary              using  ( _∈_ ; _⊆_ ; _≐_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Congruences
                                        using  ( module GroupCongruences )
open import Classical.Structures.Group.Conjugation
                                        using  ( module Conjugate )
open import Setoid.Functions.Inverses   using  ( Image_∋_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Examples.Small.Cyclic6
                                        using  ( z6 )
open import Groups.Examples.Small.KleinFour
                                        using  ( v4 )
open import Groups.Examples.Small.Symmetric3
                                        using  ( s3 )
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Homomorphisms.Quotients
                                        using  ( module Quotients )
open import Groups.Subgroups.Basic      using  ( module Subgroups )
open import Groups.Subgroups.Cosets     using  ( module Cosets )
open import Groups.Subgroups.Generated  using  ( module Generated )
open import Groups.Subgroups.Notions    using  ( module Notions )

open Func using () renaming ( to to _⟨$⟩_ )
open Equivalence using () renaming ( to to ⇒ ; from to ⇐ )
```
-->

#### S₃ by A₃

In `S₃`, encoded as `e`, `r`, `r²`, `s`, `rs`, `r²s` on 0 to 5, `A₃ = ⟨r⟩` is
normal, which its generator decides.  The quotient `S₃/A₃` is a group of order
2, the acceptance check of the issue; its order is the number of right cosets of
`A₃`, and its index; and `|S₃| = |S₃/A₃| |A₃| = 2 · 3`.

```agda
module S₃-quotient where
  open Subgroups s3  using  ( set ; ∣_∣ ; _∈?_ ; whole )
  open Generated s3  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Notions s3    using  ( normalGen? )
  open Cosets s3     using  ( index ; indexʳ )
  open Conjugate (FiniteGroup.group s3)  using  ( IsNormal )

  -- A₃ = ⟨r⟩ and ⟨s⟩, by generators.
  𝔸₃ 𝕊 : Generators
  𝔸₃ = mkGenerators (1F ∷ []) _
  𝕊  = mkGenerators (3F ∷ []) _

  -- A₃ is normal, by its generator.
  A₃◁S₃ : IsNormal (set ⟨ 𝔸₃ ⟩)
  A₃◁S₃ = toWitness {a? = normalGen? 𝔸₃} tt

  open Quotients s3 ⟨ 𝔸₃ ⟩ A₃◁S₃
    using  ( normalSubgroup ; congruence ; quotientAlgebra ; π-epi ; π ; π-onto
           ; quotientGroup ; quotient ; ∣G/N∣≡indexʳ ; ∣G/N∣≡index
           ; ∣G∣≡∣G/N∣*∣N∣ ; ker-π ; ker-π≐N ; π[_] ; π⁻¹[_] ; over ; over-≐
           ; N⊆π⁻¹ ; H⊆π⁻¹π ; π⁻¹π≐ ; ππ⁻¹≐ ; π⁻¹-over≐ ; over-π⁻¹≐ ; π-mono
           ; π-⊆⇔ ; π⁻¹-⊆⇔ ; π-normal ; π-normal⇔ ; π⁻¹-normal⇔ ; index-π⁻¹
           ; ∣π⁻¹[M]∣≡∣M∣*∣N∣ ; ∣L∣≡∣π[L]∣*∣N∣ ; index-π )
  open Subgroups quotient  using  ()
                           renaming  ( set to setᴺ ; ∣_∣ to ∣_∣ᴺ
                                     ; trivial to trivialᴺ ; whole to wholeᴺ )
  open Notions quotient    using  () renaming ( normal? to normal?ᴺ )
  open Cosets quotient     using  () renaming ( index to indexᴺ )
  open FiniteGroup quotient  using  () renaming ( _≟_ to _≟ᴺ_ )

  -- The acceptance check: S₃/A₃ is a group of order 2.
  ∣S₃/A₃∣≡2 : FiniteGroup.order quotient ≡ 2
  ∣S₃/A₃∣≡2 = refl

  -- Its order is the number of right cosets of A₃ ...
  ∣S₃/A₃∣≡indexʳ : FiniteGroup.order quotient ≡ indexʳ ⟨ 𝔸₃ ⟩
  ∣S₃/A₃∣≡indexʳ = ∣G/N∣≡indexʳ

  -- ... and the index of A₃, 2 ...
  ∣S₃/A₃∣≡index : FiniteGroup.order quotient ≡ index ⟨ 𝔸₃ ⟩
  ∣S₃/A₃∣≡index = ∣G/N∣≡index

  -- ... so |S₃| = |S₃/A₃| |A₃| = 2 · 3.
  ∣S₃∣≡2*3 : FiniteGroup.order s3 ≡ 2 * 3
  ∣S₃∣≡2*3 = ∣G∣≡∣G/N∣*∣N∣
```

The quotient is agda-algebras' quotient algebra by the congruence of `A₃`, with
the group equations; the congruence relates `r` and `r²`, which lie in one coset
of `A₃`, and not `r` and `s`.  The projection sends `s` to `s`, and `r²` is the
image of something, since `π` is onto.  Its kernel is `A₃`: `π r` is the
identity of `S₃/A₃` and `π s` is not, which the quotient's decided equality
computes.

```agda
  -- G/N's group is quotientGroup, whose algebra is quotientAlgebra.
  algebra≡ : FiniteGroup.algebra quotient ≡ quotientAlgebra
  algebra≡ = refl

  -- ... and its group is quotientGroup.
  group≡ : FiniteGroup.group quotient ≡ quotientGroup
  group≡ = refl

  -- A₃, as agda-algebras' normal subgroup, holds r.
  r∈𝑵 : 1F ∈ GroupCongruences.set (FiniteGroup.group s3) normalSubgroup
  r∈𝑵 = toWitness {a? = 1F ∈? ⟨ 𝔸₃ ⟩} tt

  -- The congruence relates r and r² ...
  r∼r² : proj₁ congruence 1F 2F
  r∼r² = toWitness {a? = 1F ≟ᴺ 2F} tt

  -- ... and not r and s.
  r≁s : ¬ proj₁ congruence 1F 3F
  r≁s = toWitnessFalse {a? = 1F ≟ᴺ 3F} tt

  -- The projection sends s to s, as an epimorphism and as a homomorphism.
  π-s : proj₁ π-epi ⟨$⟩ 3F ∷ proj₁ π ⟨$⟩ 3F ∷ [] ≡ 3F ∷ 3F ∷ []
  π-s = refl

  -- r² is an image.
  r²-image : Image proj₁ π ∋ 2F
  r²-image = π-onto

  -- π r is the identity of S₃/A₃, and π s is not ...
  kernel : does (1F ≟ᴺ 0F) ∷ does (3F ≟ᴺ 0F) ∷ [] ≡ true ∷ false ∷ []
  kernel = refl

  -- ... so r is in the kernel ...
  r∈ker : ker-π 1F
  r∈ker = toWitness {a? = 1F ≟ᴺ 0F} tt

  -- ... and so in A₃, by the theorem that the kernel is A₃.
  r∈A₃ : 1F ∈ set ⟨ 𝔸₃ ⟩
  r∈A₃ = proj₁ ker-π≐N r∈ker
```

#### The correspondence in S₃/A₃

`S₃/A₃` has two subgroups, 1 and `S₃/A₃`; the subgroups of `S₃` that hold `A₃`
are `A₃` and `S₃`, whose images are the two, as `L/N` (`over`) and as `π(L)`.
The image of `⟨s⟩` is `S₃/A₃`, and its preimage is `S₃`.  The preimages of 1 and
of `S₃/A₃` have orders `3 = 1 · 3` and `6 = 2 · 3`, and the indices correspond:
`|S₃/A₃ : 1| = 2 = |S₃ : A₃|`.

```agda
  -- The images of A₃, S₃ and ⟨s⟩, and A₃/A₃ and S₃/A₃: orders 1, 2, 2, 1, 2.
  images : ∣ π[ ⟨ 𝔸₃ ⟩ ] ∣ᴺ ∷ ∣ π[ whole 0ℓ ] ∣ᴺ ∷ ∣ π[ ⟨ 𝕊 ⟩ ] ∣ᴺ
           ∷ ∣ over ⟨ 𝔸₃ ⟩ id ∣ᴺ ∷ ∣ over (whole 0ℓ) (λ _ → lift tt) ∣ᴺ ∷ []
         ≡ 1 ∷ 2 ∷ 2 ∷ 1 ∷ 2 ∷ []
  images = refl

  -- The preimages of 1, S₃/A₃ and π(⟨s⟩): orders 3, 6, 6.
  preimages : ∣ π⁻¹[ trivialᴺ ] ∣ ∷ ∣ π⁻¹[ wholeᴺ 0ℓ ] ∣ ∷ ∣ π⁻¹[ π[ ⟨ 𝕊 ⟩ ] ] ∣
              ∷ []
            ≡ 3 ∷ 6 ∷ 6 ∷ []
  preimages = refl

  -- |S₃/A₃ : 1| = 2 = |S₃ : π⁻¹(1)|, and |S₃/A₃ : A₃/A₃| = 2 = |S₃ : A₃|.
  indices : indexᴺ trivialᴺ ∷ index π⁻¹[ trivialᴺ ] ∷ indexᴺ π[ ⟨ 𝔸₃ ⟩ ]
            ∷ index ⟨ 𝔸₃ ⟩ ∷ []
          ≡ 2 ∷ 2 ∷ 2 ∷ 2 ∷ []
  indices = refl
```

The theorems of the correspondence, each applied in `S₃/A₃`: `π⁻¹(1)` holds
`A₃`, and `⟨s⟩` lies in `π⁻¹(π(⟨s⟩))`; `A₃/A₃` is `π(A₃)`, and the round trips
hold for `A₃` and for 1; `π` preserves the inclusion `A₃ ⊆ S₃` and, since
`⟨s⟩ ⊄ A₃`, `π(⟨s⟩) ⊄ π(A₃)`; `π⁻¹` carries `1 ⊆ S₃/A₃` to `π⁻¹(1) ⊆ S₃`;
`π(A₃)` is normal since `A₃` is, and `A₃` back again; `π⁻¹(1)` is normal since 1
is; and the index and order formulas hold for 1, for `S₃/A₃` and for `S₃`.

```agda
  -- π⁻¹(1) holds A₃ ...
  A₃⊆π⁻¹[1] : set ⟨ 𝔸₃ ⟩ ⊆ set π⁻¹[ trivialᴺ ]
  A₃⊆π⁻¹[1] = N⊆π⁻¹ trivialᴺ

  -- ... and ⟨s⟩ lies in π⁻¹(π(⟨s⟩)).
  ⟨s⟩⊆π⁻¹π : set ⟨ 𝕊 ⟩ ⊆ set π⁻¹[ π[ ⟨ 𝕊 ⟩ ] ]
  ⟨s⟩⊆π⁻¹π = H⊆π⁻¹π ⟨ 𝕊 ⟩

  -- A₃/A₃ is π(A₃).
  over-A₃ : setᴺ (over ⟨ 𝔸₃ ⟩ id) ≐ setᴺ π[ ⟨ 𝔸₃ ⟩ ]
  over-A₃ = over-≐ ⟨ 𝔸₃ ⟩ id

  -- π⁻¹(π(A₃)) = A₃ ...
  π⁻¹π[A₃] : set π⁻¹[ π[ ⟨ 𝔸₃ ⟩ ] ] ≐ set ⟨ 𝔸₃ ⟩
  π⁻¹π[A₃] = π⁻¹π≐ ⟨ 𝔸₃ ⟩ id

  -- ... and π(π⁻¹(1)) = 1 ...
  ππ⁻¹[1] : setᴺ π[ π⁻¹[ trivialᴺ ] ] ≐ setᴺ trivialᴺ
  ππ⁻¹[1] = ππ⁻¹≐ trivialᴺ

  -- ... and through L/N: π⁻¹(A₃/A₃) = A₃ ...
  π⁻¹-over-A₃ : set π⁻¹[ over ⟨ 𝔸₃ ⟩ id ] ≐ set ⟨ 𝔸₃ ⟩
  π⁻¹-over-A₃ = π⁻¹-over≐ ⟨ 𝔸₃ ⟩ id

  -- ... and π⁻¹(1)/A₃ = 1.
  over-π⁻¹[1] : setᴺ (over π⁻¹[ trivialᴺ ] (N⊆π⁻¹ trivialᴺ)) ≐ setᴺ trivialᴺ
  over-π⁻¹[1] = over-π⁻¹≐ trivialᴺ

  -- π(A₃) ⊆ π(S₃).
  π[A₃]⊆π[S₃] : setᴺ π[ ⟨ 𝔸₃ ⟩ ] ⊆ setᴺ π[ whole 0ℓ ]
  π[A₃]⊆π[S₃] {x} = π-mono ⟨ 𝔸₃ ⟩ (whole 0ℓ) (λ _ → lift tt) {x}

  -- s lies in ⟨s⟩ and not in A₃ ...
  s∈⟨s⟩ : 3F ∈ set ⟨ 𝕊 ⟩
  s∈⟨s⟩ = toWitness {a? = 3F ∈? ⟨ 𝕊 ⟩} tt

  -- ... so π(⟨s⟩) ⊄ π(A₃).
  π[⟨s⟩]⊈π[A₃] : ¬ (setᴺ π[ ⟨ 𝕊 ⟩ ] ⊆ setᴺ π[ ⟨ 𝔸₃ ⟩ ])
  π[⟨s⟩]⊈π[A₃] p =
    toWitnessFalse {a? = 3F ∈? ⟨ 𝔸₃ ⟩} tt
      (⇐ (π-⊆⇔ ⟨ 𝕊 ⟩ ⟨ 𝔸₃ ⟩ id) (λ {x} → p {x}) {3F} s∈⟨s⟩)

  -- π⁻¹(1) ⊆ π⁻¹(S₃/A₃).
  π⁻¹[1]⊆π⁻¹[S₃/A₃] : set π⁻¹[ trivialᴺ ] ⊆ set π⁻¹[ wholeᴺ 0ℓ ]
  π⁻¹[1]⊆π⁻¹[S₃/A₃] {x} =
    ⇒ (π⁻¹-⊆⇔ trivialᴺ (wholeᴺ 0ℓ)) (λ _ → lift tt) {x}

  -- π(A₃) is normal ...
  π[A₃]◁ : Conjugate.IsNormal quotientGroup (setᴺ π[ ⟨ 𝔸₃ ⟩ ])
  π[A₃]◁ = π-normal ⟨ 𝔸₃ ⟩ A₃◁S₃

  -- ... and so A₃, back again.
  A₃◁ : IsNormal (set ⟨ 𝔸₃ ⟩)
  A₃◁ = ⇐ (π-normal⇔ ⟨ 𝔸₃ ⟩ id) π[A₃]◁

  -- π⁻¹(1) is normal, since 1 is.
  π⁻¹[1]◁ : IsNormal (set π⁻¹[ trivialᴺ ])
  π⁻¹[1]◁ = ⇒ (π⁻¹-normal⇔ trivialᴺ) (toWitness {a? = normal?ᴺ trivialᴺ} tt)

  -- |S₃/A₃ : 1| = |S₃ : π⁻¹(1)| ...
  index-π⁻¹[1] : indexᴺ trivialᴺ ≡ index π⁻¹[ trivialᴺ ]
  index-π⁻¹[1] = index-π⁻¹ trivialᴺ

  -- ... |π⁻¹(S₃/A₃)| = |S₃/A₃| |A₃| ...
  ∣π⁻¹[S₃/A₃]∣ : ∣ π⁻¹[ wholeᴺ 0ℓ ] ∣ ≡ ∣ wholeᴺ 0ℓ ∣ᴺ * ∣ ⟨ 𝔸₃ ⟩ ∣
  ∣π⁻¹[S₃/A₃]∣ = ∣π⁻¹[M]∣≡∣M∣*∣N∣ (wholeᴺ 0ℓ)

  -- ... |S₃| = |S₃/A₃| |A₃| as L = S₃ ...
  ∣S₃∣ : ∣ whole 0ℓ ∣ ≡ ∣ π[ whole 0ℓ ] ∣ᴺ * ∣ ⟨ 𝔸₃ ⟩ ∣
  ∣S₃∣ = ∣L∣≡∣π[L]∣*∣N∣ (whole 0ℓ) (λ _ → lift tt)

  -- ... and |S₃/A₃ : π(A₃)| = |S₃ : A₃|.
  index-π[A₃] : indexᴺ π[ ⟨ 𝔸₃ ⟩ ] ≡ index ⟨ 𝔸₃ ⟩
  index-π[A₃] = index-π ⟨ 𝔸₃ ⟩ id
```

#### Quotients of ℤ/6 and V₄

In `ℤ/6`, `⟨3⟩` has order 2 and `⟨2⟩` order 3, and both are normal, since `ℤ/6`
is abelian; the quotients have orders 3 and 2.  In `V₄`, encoded as 1, `a`, `b`,
`ab` on 0 to 3, `⟨a⟩` has order 2, and `V₄/⟨a⟩` has order 2.

```agda
module ℤ/6-quotients where
  open Subgroups z6  using  ( set )
  open Generated z6  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Notions z6    using  ( normalGen? )

  -- ⟨3⟩, of order 2, and ⟨2⟩, of order 3, by generators.
  𝕋 𝕎 : Generators
  𝕋 = mkGenerators (3F ∷ []) _
  𝕎 = mkGenerators (2F ∷ []) _

  -- Both are normal, by their generators.
  ⟨3⟩◁ℤ/6 : Conjugate.IsNormal (FiniteGroup.group z6) (set ⟨ 𝕋 ⟩)
  ⟨3⟩◁ℤ/6 = toWitness {a? = normalGen? 𝕋} tt

  -- ... the second too.
  ⟨2⟩◁ℤ/6 : Conjugate.IsNormal (FiniteGroup.group z6) (set ⟨ 𝕎 ⟩)
  ⟨2⟩◁ℤ/6 = toWitness {a? = normalGen? 𝕎} tt

  -- ℤ/6 by ⟨3⟩ has order 3, and by ⟨2⟩ order 2.
  orders : FiniteGroup.order (Quotients.quotient z6 ⟨ 𝕋 ⟩ ⟨3⟩◁ℤ/6)
           ∷ FiniteGroup.order (Quotients.quotient z6 ⟨ 𝕎 ⟩ ⟨2⟩◁ℤ/6) ∷ []
         ≡ 3 ∷ 2 ∷ []
  orders = refl

module V₄-quotient where
  open Subgroups v4  using  ( set )
  open Generated v4  using  ( Generators ; mkGenerators ; ⟨_⟩ )
  open Notions v4    using  ( normalGen? )

  -- ⟨a⟩, of order 2, by its generator.
  𝔸 : Generators
  𝔸 = mkGenerators (1F ∷ []) _

  -- It is normal.
  ⟨a⟩◁V₄ : Conjugate.IsNormal (FiniteGroup.group v4) (set ⟨ 𝔸 ⟩)
  ⟨a⟩◁V₄ = toWitness {a? = normalGen? 𝔸} tt

  -- V₄/⟨a⟩ has order 2.
  order : FiniteGroup.order (Quotients.quotient v4 ⟨ 𝔸 ⟩ ⟨a⟩◁V₄) ≡ 2
  order = refl
```
