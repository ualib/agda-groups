---
layout: default
file: "src/Groups/Sylow/Examples/Cauchy.lagda.md"
title: "Groups.Sylow.Examples.Cauchy module"
date: "2026-12-22"
author: "the agda-groups development team"
---

### Cauchy's theorem, evaluated

This is the `Groups.Sylow.Examples.Cauchy` module of the agda-groups
library.

It evaluates `Groups.Sylow.Cauchy` on the small groups given by their tables:
`S₃` (`Groups.Examples.Small.Symmetric3`, `e`, `r`, `r²`, `s`, `rs`, `r²s` on 0
to 5), `V₄` (`Groups.Examples.Small.KleinFour`, the identity 0 and 1, 2, 3) and
`ℤ/6` (`Groups.Examples.Small.Cyclic6`).  It shows the triples of `S₃` whose
product is 1, with their count and their rotations; the element of order `p`
that Cauchy's theorem returns, for each prime `p` that divides the order of each
group; and the corollaries: `S₃` is not a 2-group, since it has an element of
order 3, and `V₄` is one, since its elements have order 1 or 2.  Each check is a
named definition proved by `refl` (or by a theorem whose instance Agda reduces
to numbers), so that `--profile=definitions` reports its time; an element that a
theorem returns is computed, by the search of the tuples, and a decision that a
theorem needs is supplied by `from-yes` or `from-no`.

Cauchy's theorem returns a pair, an element `g` and a proof that its order is
`p`, and the element is taken from the pair by `proj₁`, by a `let` or by a
function that matches the pair (each about 10 ms or less), and never by a
`with`.  At `S₃` a `with` over a pair of type `∃[ g ] ord g ≡ 3` exhausted a
heap of 4 GB in about half a minute (measured on 2026-12-23), also when the pair
was a variable, so the cost is in that type, which names the order of an element
not yet chosen.  What costs there is the search as `ord` writes it,
agda-stdlib's `search-least⟨_⟩` over the group's decider: the same `with` over
that search with no proof of existence in it exhausted the heap again, and over
a plain recursion that asks the decider only for yes or no (`does`) it took 32
ms.  `Groups.Subgroups.Cyclic` says of its own theorems that Agda would unfold
the search wherever a type names `ord g`, and proves each of them for a variable
in its place.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Sylow.Examples.Cauchy where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base              using  ( true ; false )
open import Data.Fin.Base               using  ( Fin )
open import Data.Fin.Patterns           using  ( 0F ; 1F ; 2F ; 3F ; 4F ; 5F )
open import Data.List.Base              using  ( [] ; _∷_ )
open import Data.Nat.Divisibility       using  ( divides )
open import Data.Nat.Primality          using  ( Prime ; prime? ; prime[2] )
open import Data.Product.Base           using  ( Σ ; Σ-syntax ; _,_ ; proj₁
                                               ; proj₂ )
open import Data.Vec.Functional         using  ( toList ; replicate )
                                        renaming ( [] to ⟨⟩ ; _∷_ to _∷ᵛ_ )
open import Function.Bundles            using  ( Inverse ; Equivalence )
open import Level                       using  ( 0ℓ )
open import Relation.Binary.Bundles     using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; refl )
open import Relation.Nullary.Decidable  using  ( does ; from-yes ; from-no )
open import Relation.Nullary.Negation   using  ( ¬_ )
open import Relation.Unary              using  ( _∈_ )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Subgroups
                                        using  ( DecSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Arithmetic.PrimitiveDivisors
                                         using  ( PrimitivePrimeDivisor ; ppd? )
open import Groups.Examples.Small.Cyclic6
                                         using  ( z6 )
open import Groups.Examples.Small.KleinFour
                                         using  ( v4 )
open import Groups.Examples.Small.Symmetric3
                                         using  ( s3 )
open import Groups.Finite.Group          using  ( FiniteGroup )
open import Groups.Finite.Setoid         using  ( FiniteSetoid )
open import Groups.Finite.Subset         using  ( DecSubset ; module Counting )
open import Groups.Finite.Sum            using  ( _^ᶠ_ )
open import Groups.Permutations.Actions  using  ( Action )
open import Groups.Permutations.Orbits   using  ( module OrbitsBy )
open import Groups.Subgroups.Basic       using  ( module Subgroups )
open import Groups.Subgroups.Cyclic      using  ( module Cyclic )
open import Groups.Subgroups.Notions     using  ( module Notions )
open import Groups.Sylow.Cauchy          using  ( module Rotation
                                                ; module Cauchy
                                                ; module PSubgroups )
open import Groups.Sylow.PGroups         using  ( IsPGroup )
open import Groups.Sylow.PrimePowers     using  ( PowerOf ; powerOf? )

open FiniteSetoid using ( size )

private
  -- 3 is prime.
  prime[3] : Prime 3
  prime[3] = from-yes (prime? 3)
```
-->

#### The triples of S₃ with product 1

`Ω` is the set of the triples `(x₀, x₁, x₂)` of elements of `S₃` with
`x₀ x₁ x₂ = e`.  The pair `(s, rs)` is completed to the member `(r, s, rs)` of
`Ω`, since `s (rs) = r²` and `(r²)⁻¹ = r`, and dropping the first entry gives
the pair back.  `Ω` has `6² = 36` members, by its enumeration by the pairs.  The
count of `Ω` as a subset, by its table, is checked for the pairs with product 1
instead: 6 of the 36 pairs.  (For the triples it builds the table over the 216
triples twice, about 150 ms, since Agda compares the count as this module writes
it with the count as the theorem writes it by evaluating both.)  The rotation by
1 of `(r, s, rs)` is `(s, rs, r)`, and by 2 it is `(rs, r, s)`; each lies in
`Ω`.  The triple `(r, s, rs)` is not fixed by the rotations, and `(r, r, r)` is,
being constant; it lies in `Ω` since `r³ = e`.  Each of the two equivalences is
applied in both directions.

```agda
module S₃-triples where
  open Rotation s3 2
    using  ( tuples ; Ω ; tuples↔Ω ; Ωᶠ ; ∣Ωᶠ∣≡∣G∣^k ; rotation ; rotate∈Ω
           ; rotationΩ ; _≟Ω_ ; fixed⇔constant ; replicate∈Ω⇔ )
  open Rotation s3 1    using  () renaming ( Ω to Ω₂ )
  open FiniteGroup s3   using  ( finite )
  open Notions s3       using  ( _^ⁿ_ )
  open Setoid tuples    using  () renaming ( Carrier to Triple )
  open Action rotation  using  ( _·_ )
  open OrbitsBy rotationΩ Ωᶠ _≟Ω_  using  ( fixedPoints )
  open DecSubset        using  ( set ; decide )

  -- The pair (s, rs), completed to a member of Ω ...
  u : Σ Triple (set Ω)
  u = Inverse.to tuples↔Ω (3F ∷ᵛ 4F ∷ᵛ ⟨⟩)

  -- ... which is (r, s, rs) ...
  u-entries : toList (proj₁ u) ≡ 1F ∷ 3F ∷ 4F ∷ []
  u-entries = refl

  -- ... and whose tail is the pair.
  u-tail : toList (Inverse.from tuples↔Ω u) ≡ 3F ∷ 4F ∷ []
  u-tail = refl

  -- |Ω| = 6² = 36, by its enumeration by the pairs.
  ∣Ωᶠ∣≡36 : size Ωᶠ ≡ 36
  ∣Ωᶠ∣≡36 = ∣Ωᶠ∣≡∣G∣^k

  -- Of the 36 pairs, 6 have product 1: Ω₂ counted as a subset, by its table.
  ∣Ω₂∣≡6 : Counting.∣_∣ (finite ^ᶠ 2) Ω₂ ≡ 6
  ∣Ω₂∣≡6 = Rotation.∣Ω∣≡∣G∣^k s3 1

  -- The rotations of (r, s, rs) by 1 and by 2 ...
  rotated :  toList (proj₁ u · 1F) ∷ toList (proj₁ u · 2F) ∷ []
             ≡ (3F ∷ 4F ∷ 1F ∷ []) ∷ (4F ∷ 1F ∷ 3F ∷ []) ∷ []
  rotated = refl

  -- ... the first of which lies in Ω, by the lemma ...
  rotated∈Ω : proj₁ u · 1F ∈ set Ω
  rotated∈Ω = rotate∈Ω (proj₁ u) 1F (proj₂ u)

  -- ... and the second of which is its image under the action on Ω.
  rotatedΩ : toList (proj₁ (Action._·_ rotationΩ u 2F)) ≡ 4F ∷ 1F ∷ 3F ∷ []
  rotatedΩ = refl

  -- (r, r, r) lies in Ω, since r³ = e ...
  r³ : Σ Triple (set Ω)
  r³ = replicate 3 1F , Equivalence.from (replicate∈Ω⇔ 1F) refl

  -- ... so r³ = e, read back from its membership ...
  r^3≡e : 1F ^ⁿ 3 ≡ 0F
  r^3≡e = Equivalence.to (replicate∈Ω⇔ 1F) (r³ .proj₂)

  -- ... and it is fixed, being constant ...
  r³-fixed : r³ ∈ set fixedPoints
  r³-fixed = Equivalence.from (fixed⇔constant r³) (λ _ → refl)

  -- ... and constant, being fixed: its last entry is its first.
  r³-constant : r³ .proj₁ 2F ≡ r³ .proj₁ 0F
  r³-constant = Equivalence.to (fixed⇔constant r³) r³-fixed 2F

  -- (r, s, rs) is not fixed, and (r, r, r) is, as decided ...
  fixed :  does (decide fixedPoints u) ∷ does (decide fixedPoints r³) ∷ []
           ≡ false ∷ true ∷ []
  fixed = refl

  -- ... and the two are different members of Ω.
  different : does (u ≟Ω r³) ∷ does (r³ ≟Ω r³) ∷ [] ≡ false ∷ true ∷ []
  different = refl
```

#### Elements of prime order in S₃

`|S₃| = 6`, which 2 and 3 divide.  For `p = 2` the search walks the 6 members of
`Ω`, the pairs `(x⁻¹, x)`, and finds the first constant one after `(e, e)`,
which is `(s, s)`: so Cauchy's theorem returns `s`, of order 2.  For `p = 3` it
searches the 36 triples of `Ω` and returns `r`, of order 3; the corollary
returns a subgroup of order 3, written here under its type, whose members are
`e`, `r` and `r²`, so it is `⟨r⟩`.  `S₃` is not a 2-group, since the order of
`r` is 3, not a power of 2; and 3 is a primitive prime divisor of `2² − 1` that
divides 6, so it is the order of an element, again `r`.

```agda
module S₃-elements where
  open Subgroups s3  using  ( ∣_∣ ; _∈?_ )
  open Cyclic s3     using  ( ord )
  open Cauchy s3     using  ( cauchy ; cauchy-subgroup ; ord-powerOf
                            ; ppd⇒element )

  -- 2 divides 6: Cauchy's theorem returns s ...
  order-2 : proj₁ (cauchy prime[2] (divides 3 refl)) ≡ 3F
  order-2 = refl

  -- ... which has order 2.
  ord-s : ord 3F ≡ 2
  ord-s = proj₂ (cauchy prime[2] (divides 3 refl))

  -- 3 divides 6: Cauchy's theorem returns r ...
  order-3 : proj₁ (cauchy prime[3] (divides 2 refl)) ≡ 1F
  order-3 = refl

  -- ... which has order 3 ...
  ord-r : ord 1F ≡ 3
  ord-r = proj₂ (cauchy prime[3] (divides 2 refl))

  -- ... and the corollary returns a subgroup of order 3 ...
  subgroup-3 : Σ[ H ∈ DecSubgroup (FiniteGroup.group s3) 0ℓ ] ∣ H ∣ ≡ 3
  subgroup-3 = cauchy-subgroup prime[3] (divides 2 refl)

  -- ... its order read from the pair ...
  subgroup-3-order : ∣ proj₁ subgroup-3 ∣ ≡ 3
  subgroup-3-order = proj₂ subgroup-3

  -- ... whose members are e, r and r², and not s, rs or r²s: it is ⟨r⟩.
  subgroup-3-members :
    does (0F ∈? proj₁ subgroup-3) ∷ does (1F ∈? proj₁ subgroup-3)
    ∷ does (2F ∈? proj₁ subgroup-3) ∷ does (3F ∈? proj₁ subgroup-3)
    ∷ does (4F ∈? proj₁ subgroup-3) ∷ does (5F ∈? proj₁ subgroup-3) ∷ []
    ≡ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ []
  subgroup-3-members = refl

  -- S₃ is not a 2-group: the order of r, 3, is not a power of 2.
  ¬2-group : ¬ IsPGroup 2 s3
  ¬2-group pg = from-no (powerOf? prime[2] 3) (ord-powerOf prime[2] pg 1F)

  -- 3 is a primitive prime divisor of 2² − 1 ...
  ppd-3 : PrimitivePrimeDivisor 2 2 3
  ppd-3 = from-yes (ppd? 2 2 3)

  -- ... and it divides 6, so S₃ has an element of order 3: r.
  order-ppd : proj₁ (ppd⇒element ppd-3 (divides 2 refl)) ≡ 1F
  order-ppd = refl
```

#### V₄, a 2-group by the orders of its elements

`|V₄| = 4`, which 2 divides, and Cauchy's theorem returns 1, the first element
of order 2.  The elements of `V₄` have orders 1, 2, 2 and 2, each a power of 2,
so `V₄` is a 2-group, by the corollary, and its order is `2²`.  `V₄` is
elementary abelian for the prime 2 (it is abelian and `x² = 1` for every `x`),
so it is a 2-subgroup of itself, of order `2²`; and the squares alone give the
same, by the lemma that does not ask for an abelian subgroup.

```agda
module V₄-elements where
  open Subgroups v4  using  ( whole )
  open Cyclic v4     using  ( ord )
  open Notions v4    using  ( _^ⁿ_ ; ElementaryAbelian ; elementaryAbelian? )
  open Cauchy v4     using  ( cauchy ; pGroup⇔ord-powerOf )
  open PSubgroups v4  using  ( exponent⇒pSubgroup
                             ; elementaryAbelian⇒pSubgroup )

  -- 2 divides 4: Cauchy's theorem returns 1.
  order-2 : proj₁ (cauchy prime[2] (divides 2 refl)) ≡ 1F
  order-2 = refl

  -- The order of each element of V₄ is a power of 2 ...
  orders : (g : Fin 4) → PowerOf 2 (ord g)
  orders 0F  = 0 , refl
  orders 1F  = 1 , refl
  orders 2F  = 1 , refl
  orders 3F  = 1 , refl

  -- ... so V₄ is a 2-group ...
  V₄-2-group : IsPGroup 2 v4
  V₄-2-group = Equivalence.from (pGroup⇔ord-powerOf prime[2]) orders

  -- ... of order 2² ...
  exponent : proj₁ V₄-2-group ≡ 2
  exponent = refl

  -- ... in which the order of 1 is 2¹, read back from the corollary.
  ord-1 : proj₁ (Equivalence.to (pGroup⇔ord-powerOf prime[2]) V₄-2-group 1F)
          ≡ 1
  ord-1 = refl

  -- V₄ is elementary abelian for the prime 2 ...
  V₄-elementary : ElementaryAbelian 2 (whole 0ℓ)
  V₄-elementary = from-yes (elementaryAbelian? 2 (whole 0ℓ))

  -- ... so it is a 2-subgroup of itself, of order 2².
  2-subgroup :
    proj₁ (elementaryAbelian⇒pSubgroup (whole 0ℓ) V₄-elementary) ≡ 2
  2-subgroup = refl

  -- x² = 1 for every x of V₄ ...
  squares : (x : Fin 4) → x ^ⁿ 2 ≡ 0F
  squares 0F  = refl
  squares 1F  = refl
  squares 2F  = refl
  squares 3F  = refl

  -- ... which alone makes V₄ a 2-subgroup of itself, of order 2².
  2-subgroup-by-squares :
    proj₁ (exponent⇒pSubgroup (whole 0ℓ) prime[2] (λ {x} _ → squares x)) ≡ 2
  2-subgroup-by-squares = refl
```

#### Elements of prime order in ℤ/6

`|ℤ/6| = 6`.  For `p = 2` Cauchy's theorem returns 3, the element of order 2,
and for `p = 3` it returns 2, the first of the two elements of order 3.

```agda
module ℤ/6-elements where
  open Cauchy z6  using  ( cauchy )

  -- 2 divides 6: Cauchy's theorem returns 3.
  order-2 : proj₁ (cauchy prime[2] (divides 3 refl)) ≡ 3F
  order-2 = refl

  -- 3 divides 6: Cauchy's theorem returns 2.
  order-3 : proj₁ (cauchy prime[3] (divides 2 refl)) ≡ 2F
  order-3 = refl
```
