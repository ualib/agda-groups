---
layout: default
file: "src/Groups/Sylow/Cauchy.lagda.md"
title: "Groups.Sylow.Cauchy module"
date: "2026-12-22"
author: "the agda-groups development team"
---

### Cauchy's theorem

This is the `Groups.Sylow.Cauchy` module of the agda-groups library.

**Cauchy's theorem** (Kurzweil and Stellmacher 3.2.1; Isaacs 1.9; Rotman 4.2;
Aschbacher, Exercise 2.3).  If a prime `p` divides the order of a finite group
`G`, then `G` has an element of order `p`.

The proof is J. H. McKay's, as Kurzweil and Stellmacher give it for 3.2.1 (p. 63),
as Rotman gives it after his proof of 4.2 by the class equation (p. 74), and as
Isaacs sets it in Problem 1A.8 (he proves 1.9 from Sylow's theorem).  It needs
neither quotients nor the class equation, and it runs as follows:

+  **The set `Ω`** of the p-tuples `(x₀, ..., xₚ₋₁)` of elements of `G` with
   `x₀ ⋯ xₚ₋₁ = 1`.  The entries `x₁, ..., xₚ₋₁` can be chosen freely, and
   they determine `x₀`, so `|Ω| = |G|ᵖ⁻¹`, which `p` divides, since `p` divides
   `|G|` and `p − 1 ≥ 1`.  (The books let the first `p − 1` entries determine
   the last; `Groups.Finite.Sum` builds a tuple from its first entry and the
   rest, so here the last `p − 1` determine the first.)
+  **The cyclic group `ℤ/p` acts on `Ω` by rotation**: `j` sends `(x₀, ..., xₚ₋₁)`
   to `(xⱼ, ..., xₚ₋₁, x₀, ..., xⱼ₋₁)`, whose product is a conjugate of
   `x₀ ⋯ xₚ₋₁` and so is 1.
+  **The fixed points are the constant tuples** `(x, ..., x)` with `xᵖ = 1`, and
   `(1, ..., 1)` is one of them.  `ℤ/p` is a p-group, so the number of fixed
   points is congruent to `|Ω|` modulo `p` (`Groups.Sylow.PGroups`), and `p`
   divides it; so there is a fixed point other than `(1, ..., 1)`, a tuple
   `(x, ..., x)` with `xᵖ = 1` and `x ≠ 1`, and `x` has order `p`
   (`Groups.Subgroups.Cyclic`'s `ord≡prime`).

The module states the set and its action for the n-tuples of every `n ≥ 1`, as
Isaacs' Problem 1A.8(a) does, and takes `n` prime only in the theorem.  `Ω` is a
decidable subset of the n-tuples, acted on as an invariant subset; as a finite
setoid it is enumerated by the `(n − 1)`-tuples, along the bijection that counts
it, so that the search for a fixed point at a concrete group walks `|G|ⁿ⁻¹`
tuples, and never the table of `Ω` over all `|G|ⁿ`.

Its corollaries are the following:

+  **a subgroup of order `p`**, the one the element generates (the second clause of
   Kurzweil and Stellmacher 3.2.1);
+  **the two definitions of a p-group agree** (Rotman, Corollary 4.3; Kurzweil and
   Stellmacher, § 1.1, p. 9, and Isaacs, § 1B, p. 8, without a number): a finite
   group has a power of `p` as its order exactly when the order of each of its
   elements is a power of `p`.  One direction is Lagrange's theorem; in the other,
   a prime `q ≠ p` that divided `|G|` would be the order of an element;
+  **an elementary abelian subgroup is a p-subgroup**: the library's
   `ElementaryAbelian p H` (`Groups.Subgroups.Notions`) asks that `H` be abelian
   with `xᵖ = 1` for every `x` in `H`, and Aschbacher's definition (§ 1) that `H`
   be an abelian p-group of exponent `p`; the order of each element of `H` divides
   `p`, so it is 1 or `p`, and `H` is a p-group.  That holds of every subgroup
   with `xᵖ = 1` for every `x`, abelian or not;
+  **an element of order `r`**, for a primitive prime divisor `r` of `aⁿ − 1`
   (`Groups.Arithmetic.PrimitiveDivisors`) that divides `|G|`: Cauchy's theorem at
   the prime `r`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Sylow.Cauchy where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base                using  ( Fin ; zero ; suc ; toℕ
                                                ; inject₁ ; fromℕ )
open import Data.Fin.Properties          using  ( toℕ-injective ; toℕ<n
                                                ; toℕ-inject₁ ; toℕ-fromℕ
                                                ; nonZeroIndex )
open import Data.Nat.Base                using  ( ℕ ; zero ; suc ; _+_ ; _^_
                                                ; _%_ ; _<_ ; s<s ; nonZero
                                                ; >-nonZero⁻¹ ; nonTrivial⇒≢1 )
open import Data.Nat.Divisibility        using  ( _∣_ ; ∣m⇒∣m*n )
open import Data.Nat.DivMod              using  ( m<n⇒m%n≡m ; n%n≡0 )
open import Data.Nat.Primality           using  ( Prime ; ¬prime[0] ; ¬prime[1]
                                                ; prime⇒irreducible
                                                ; prime⇒nonTrivial )
open import Data.Nat.Properties          using  ( +-comm ; *-identityʳ )
open import Data.Product.Base            using  ( Σ ; _,_ ; proj₁ ; proj₂
                                                ; Σ-syntax ; ∃-syntax ; _×_ )
open import Data.Sum.Base                using  ( inj₁ ; inj₂ )
open import Data.Vec.Functional          using  ( Vector ; head ; tail ; _∷_
                                                ; replicate )
open import Function.Base                using  ( _∘_ )
open import Function.Bundles             using  ( Inverse ; _⇔_ ; mk⇔
                                                ; Equivalence )
open import Level                        using  ( Level )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.Definitions  using  ( Decidable )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl ; sym ; trans
                                                ; cong ; subst )
open import Relation.Nullary.Decidable   using  ( decidable-stable )
open import Relation.Nullary.Negation    using  ( ¬_ ; contradiction )
open import Relation.Unary               using  ( _∈_ )

import Algebra.Bundles                as Std
import Algebra.Properties.Group       as GroupProperties
import Algebra.Properties.Monoid.Sum  as Sum
import Data.Vec.Functional.Relation.Binary.Pointwise.Properties as PW
import Relation.Binary.Construct.On   as On

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group               using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic      using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Arithmetic.Basic      using  ( ∃prime≢∣ )
open import Groups.Arithmetic.PrimitiveDivisors
                                         using  ( PrimitivePrimeDivisor )
open import Groups.Finite.Group          using  ( FiniteGroup )
open import Groups.Finite.Setoid         using  ( FiniteSetoid ; transport
                                                ; size-unique )
open import Groups.Finite.Subset         using  ( DecSubset ; subsetoid
                                                ; module Counting )
open import Groups.Finite.Sum            using  ( _^ᶠ_ ; size-^ᶠ )
open import Groups.Permutations.Actions  using  ( Action ; onInvariant )
open import Groups.Permutations.Orbits   using  ( module OrbitsBy )
open import Groups.Subgroups.Basic       using  ( module Subgroups )
open import Groups.Subgroups.Cyclic      using  ( module Cyclic )
open import Groups.Subgroups.Group       using  ( module AsGroup )
open import Groups.Subgroups.Notions     using  ( module Notions )
open import Groups.Sylow.PGroups         using  ( IsPGroup ; IsPSubgroup
                                                ; module PGroupAction )
open import Groups.Sylow.PrimePowers     using  ( PowerOf ; powerOf? ; ∣-powerOf
                                                ; powerOf∧≢1⇒p∣ )
open import Groups.Tables.Cyclic         using  ( ℤ/_ ; _+ₘ_ ; 0ₘ ; 1ₘ ; toℕ-mod
                                                ; %-+ʳ ; +ₘ-assoc ; +ₘ-comm
                                                ; +ₘ-identityˡ ; +ₘ-identityʳ
                                                ; 1^ⁿ-toℕ )

private variable α ρ ℓ : Level

open FiniteSetoid using ( size )
```
-->

#### Adding 1 in ℤ/n

The rotation by one step moves the entry at `i + 1` to the place `i`, and the
entry at 0 to the last place.  In `ℤ/n`, for `n = k + 1`, these are two facts
about adding 1 (`Groups.Tables.Cyclic`'s `_+ₘ_`): `i + 1` is the successor of
`i` for an `i < k`, and `k + 1` is 0.  Both follow from the value of `a + 1`,
which is the remainder of `suc (toℕ a)`.

```agda
private
  module _ {k : ℕ} where

    -- The value of a + 1 in ℤ/n, n = k + 1, is the remainder of suc (toℕ a).
    toℕ-+1 : (a : Fin (suc k)) → toℕ (a +ₘ 1ₘ) ≡ suc (toℕ a) % suc k
    toℕ-+1 a =
      trans  (toℕ-mod (toℕ a + toℕ (1ₘ {suc k})))
             (trans  (cong (λ z → (toℕ a + z) % suc k) (toℕ-mod 1))
                     (trans  (%-+ʳ (toℕ a) 1)
                             (cong (_% suc k) (+-comm (toℕ a) 1))))

    -- For i < k, i + 1 is the successor of i ...
    inject₁-+1 : (i : Fin k) → inject₁ i +ₘ 1ₘ ≡ suc i
    inject₁-+1 i =
      toℕ-injective
        (trans  (toℕ-+1 (inject₁ i))
                (trans  (cong (λ z → suc z % suc k) (toℕ-inject₁ i))
                        (m<n⇒m%n≡m (s<s (toℕ<n i)))))

    -- ... and k + 1 is 0.
    fromℕ-+1 : fromℕ k +ₘ 1ₘ ≡ zero
    fromℕ-+1 =
      toℕ-injective
        (trans  (toℕ-+1 (fromℕ k))
                (trans  (cong (λ z → suc z % suc k) (toℕ-fromℕ k))
                        (n%n≡0 (suc k))))
```

#### The tuples whose product is 1

Everything in this part is about one finite group `𝔾` and one number `k`, the
parameters of the module `Rotation`: the tuples have `n = k + 1` entries, so that
`n ≥ 1`, and a tuple is its first entry and a k-tuple.  An n-tuple is a function
from `Fin n` (agda-stdlib's `Data.Vec.Functional`), two tuples are equal when
their entries are, and the product of a tuple is agda-stdlib's `sum` in the
group's monoid, written `∏` here: the product of `(x₀, x₁, ..., xₖ)` is `x₀` times
the product of `(x₁, ..., xₖ)`, by definition.

<!--
```agda
module Rotation (𝔾 : FiniteGroup α ρ) (k : ℕ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾           using  ( Carrier ; setoid ; finite ; order ; _≟_ )
  open Setoid setoid           using  ( _≈_ ; reflexive )
                               renaming  ( refl to ≈refl
                                         ; sym to ≈sym
                                         ; trans to ≈trans )
  open Group-Op 𝒢              using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; ⁻¹-cong
                                      ; invˡ-law ; invʳ-law )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using  ( inverseˡ-unique )
  open Notions 𝔾               using  ( _^ⁿ_ )
  open Notions (ℤ/ suc k)      using  () renaming ( _^ⁿ_ to _^ᶻ_ )
  open Sum (Std.Group.monoid ⟨ 𝒢 ⟩ᵍᵖ)
                               using  ( sum-cong-≋ ; sum-replicate ; sum-init-last )
                               renaming ( sum to ∏ )
  open DecSubset               using  ( set )
```
-->

```agda
  -- The n-tuples of elements of G, for n = k + 1, under entrywise equality.
  tuples : Setoid α ρ
  tuples = PW.setoid setoid (suc k)

  open Setoid tuples  using  () renaming ( Carrier to Tuple ; _≈_ to _≋_ )

  -- Ω: the n-tuples (x₀, ..., xₖ) with x₀ ⋯ xₖ = 1, a decidable subset.
  Ω : DecSubset tuples ρ
  Ω = record
    { set       = λ w → ∏ w ≈ ε
    ; respects  = λ w≋w′ e → ≈trans (≈sym (sum-cong-≋ w≋w′)) e
    ; decide    = λ w → ∏ w ≟ ε
    }
```

A k-tuple `v` is *completed* to a member of `Ω` by putting the inverse of its
product in front: the product of `((∏ v)⁻¹, v₀, ..., vₖ₋₁)` is `(∏ v)⁻¹ (∏ v) = 1`.
Dropping the first entry undoes it, and a member `w` of `Ω` is the completion of
its tail, since `w₀` times the product of the tail is 1.  So `Ω` corresponds to
the k-tuples (`tuples↔Ω`), which is how the books count it.

```agda
  private
    -- The k-tuple v with the inverse of its product in front.
    complete : Vector Carrier k → Tuple
    complete v = (∏ v) ⁻¹ ∷ v

    -- The completion of v lies in Ω.
    complete∈Ω : (v : Vector Carrier k) → complete v ∈ set Ω
    complete∈Ω v = invˡ-law (∏ v)

    -- Completion respects entrywise equality.
    complete-cong : {v v′ : Vector Carrier k} → (∀ i → v i ≈ v′ i)
      → complete v ≋ complete v′
    complete-cong e zero     = ⁻¹-cong (sum-cong-≋ e)
    complete-cong e (suc i)  = e i

    -- A member of Ω is the completion of its tail.
    complete-tail : (w : Tuple) → w ∈ set Ω → {v : Vector Carrier k}
      → (∀ i → v i ≈ tail w i) → complete v ≋ w
    complete-tail w w∈Ω e zero     =
      ≈trans  (⁻¹-cong (sum-cong-≋ e))
              (≈sym (inverseˡ-unique (head w) (∏ (tail w)) w∈Ω))
    complete-tail w w∈Ω e (suc i)  = e i

  -- v ↦ ((∏ v)⁻¹, v₀, ..., vₖ₋₁) and the tail are inverse: Ω corresponds to
  -- the k-tuples.
  tuples↔Ω : Inverse (PW.setoid setoid k) (subsetoid Ω)
  tuples↔Ω = record
    { to         = λ v → complete v , complete∈Ω v
    ; from       = tail ∘ proj₁
    ; to-cong    = complete-cong
    ; from-cong  = λ e i → e (suc i)
    ; inverse    =  (λ {u} → complete-tail (u .proj₁) (u .proj₂)) ,
                    (λ e i → e (suc i))
    }
```

So `Ω` is a finite setoid, enumerated by the k-tuples (`Groups.Finite.Sum`'s
`_^ᶠ_`) along that correspondence, and `|Ω| = |G|ᵏ`.  The size of a finite
setoid does not depend on its enumeration, so `Ω` counted as a decidable subset
of the n-tuples, by its table over all `|G|ⁿ` of them (`Groups.Finite.Subset`'s
`∣_∣`), has `|G|ᵏ` elements too.  The first form is the one to compute with: its
i-th element is the completion of the i-th k-tuple, and no table is built.

```agda
  -- Ω as a finite setoid, enumerated by the k-tuples.
  Ωᶠ : FiniteSetoid (subsetoid Ω)
  Ωᶠ = transport tuples↔Ω (finite ^ᶠ k)

  -- |Ω| = |G|ᵏ, for the enumeration by the k-tuples ...
  ∣Ωᶠ∣≡∣G∣^k : size Ωᶠ ≡ order ^ k
  ∣Ωᶠ∣≡∣G∣^k = size-^ᶠ finite k

  -- ... and for Ω counted as a subset of the n-tuples.
  ∣Ω∣≡∣G∣^k : Counting.∣_∣ (finite ^ᶠ suc k) Ω ≡ order ^ k
  ∣Ω∣≡∣G∣^k =
    trans  (size-unique (Counting.finite (finite ^ᶠ suc k) Ω) Ωᶠ) ∣Ωᶠ∣≡∣G∣^k
```

#### The rotations

`ℤ/n` acts on the n-tuples by rotation: `j` sends `w` to the tuple whose i-th
entry is `w`'s entry at `i + j`, the sum taken in `ℤ/n`.  It is a right action,
since `(i + l) + j = i + (j + l)`.

```agda
  private
    -- i + (j + l) = (i + l) + j in ℤ/n.
    shift : (i j l : Fin (suc k)) → i +ₘ (j +ₘ l) ≡ (i +ₘ l) +ₘ j
    shift i j l = trans (cong (i +ₘ_) (+ₘ-comm j l)) (sym (+ₘ-assoc i l j))

  -- ℤ/n acting on the n-tuples by rotation: j sends (x₀, ..., xₖ) to
  -- (xⱼ, ..., xₖ, x₀, ..., xⱼ₋₁).
  rotation : Action (ℤ/ suc k) tuples
  rotation = record
    { _·_     = λ w j i → w (i +ₘ j)
    ; ·-cong  = λ { w≋w′ refl i → w≋w′ _ }
    ; ·-ε     = λ w i → reflexive (cong w (+ₘ-identityʳ i))
    ; ·-∙     = λ w j l i → reflexive (cong w (shift i j l))
    }

  open Action rotation using ( _·_ ; ·-ε ; ·-∙ )
```

A rotation of a tuple with product 1 has product 1.  For the rotation by one
step, the rotated tuple is `(x₁, ..., xₖ, x₀)`, whose product is `(x₁ ⋯ xₖ) x₀`
(agda-stdlib's `sum-init-last`), and `x₀ (x₁ ⋯ xₖ) = 1` gives
`(x₁ ⋯ xₖ) x₀ = 1`, in any group.  Every `j` in `ℤ/n` is a sum of copies of 1
(`Groups.Tables.Cyclic`'s `1^ⁿ-toℕ`), so the rotation by `j` is the rotation by
one step, repeated, and it keeps the product 1 as well.  This route asks for the
product of one rotated tuple only; splitting the product of
`(xⱼ, ..., xₖ, x₀, ..., xⱼ₋₁)` at an arbitrary `j` would need the arithmetic of
both halves.

```agda
  private
    -- x y = 1 gives y x = 1.
    swap : ∀ x y → x ∙ y ≈ ε → y ∙ x ≈ ε
    swap x y e =
      ≈trans (∙-cong ≈refl (inverseˡ-unique x y e)) (invʳ-law y)

    -- The rotation by one step keeps the product 1 ...
    step∈Ω : (w : Tuple) → w ∈ set Ω → w · 1ₘ ∈ set Ω
    step∈Ω w w∈Ω =
      ≈trans  (sum-init-last (w · 1ₘ))
              (≈trans  (∙-cong  (sum-cong-≋ λ i → reflexive
                                                   (cong w (inject₁-+1 i)))
                                (reflexive (cong w fromℕ-+1)))
                       (swap (head w) (∏ (tail w)) w∈Ω))

    -- ... and so does the rotation by a sum of m copies of 1.
    steps∈Ω : (m : ℕ) (w : Tuple) → w ∈ set Ω → w · (1ₘ ^ᶻ m) ∈ set Ω
    steps∈Ω zero     w w∈Ω = ≈trans (sum-cong-≋ (·-ε w)) w∈Ω
    steps∈Ω (suc m)  w w∈Ω =
      ≈trans  (sum-cong-≋ (·-∙ w 1ₘ (1ₘ ^ᶻ m)))
              (steps∈Ω m (w · 1ₘ) (step∈Ω w w∈Ω))

  -- A rotation of a tuple with product 1 has product 1.
  rotate∈Ω : ∀ w j → w ∈ set Ω → w · j ∈ set Ω
  rotate∈Ω w j w∈Ω =
    subst (λ l → w · l ∈ set Ω) (1^ⁿ-toℕ j) (steps∈Ω (toℕ j) w w∈Ω)

  -- ℤ/n acting on Ω by rotation.
  rotationΩ : Action (ℤ/ suc k) (subsetoid Ω)
  rotationΩ = onInvariant rotation Ω (λ {w} → rotate∈Ω w)
```

#### The fixed points

The equality of `Ω` is the tuples', decided entry by entry with the group's
decider, which costs `n` comparisons in `G`; the decider that `Ω`'s enumeration
gives would compare the positions of two tuples among all `|G|ᵏ`.  A subsetoid's
equality is its setoid's, taken along the first projection, so the decider is
agda-stdlib's for a relation taken along a function
(`Relation.Binary.Construct.On`'s `decidable`).  The orbits and the fixed points
below are `Groups.Permutations.Orbits`' for that decider.

A member of `Ω` is fixed by every rotation exactly when it is constant: if
`w · j = w` for every `j`, then the entry of `w` at `i = 0 + i` is its entry at
0; and a rotation of a constant tuple is the same tuple.  And the constant tuple
`(x, ..., x)` lies in `Ω` exactly when `xⁿ = 1`, since its product is `xⁿ`
(agda-stdlib's `sum-replicate`).

```agda
  -- The equality of Ω, decided entry by entry.
  _≟Ω_ : Decidable (Setoid._≈_ (subsetoid Ω))
  _≟Ω_ = On.decidable proj₁ _≋_ (PW.decidable _≟_)

  open OrbitsBy rotationΩ Ωᶠ _≟Ω_ using ( fixedPoints )

  -- The fixed points of the rotations are the constant tuples ...
  fixed⇔constant : (u : Σ Tuple (set Ω))
    → u ∈ set fixedPoints ⇔ (∀ i → u .proj₁ i ≈ head (u .proj₁))
  fixed⇔constant (w , _) = mk⇔ to from
    where
    to : (∀ j → w · j ≋ w) → ∀ i → w i ≈ head w
    to fix i = ≈trans (reflexive (cong w (sym (+ₘ-identityˡ i)))) (fix i 0ₘ)

    from : (∀ i → w i ≈ head w) → ∀ j → w · j ≋ w
    from const j i = ≈trans (const (i +ₘ j)) (≈sym (const i))

  -- ... and the constant tuple (x, ..., x) lies in Ω exactly when xⁿ = 1.
  replicate∈Ω⇔ : (x : Carrier) → replicate (suc k) x ∈ set Ω ⇔ x ^ⁿ suc k ≈ ε
  replicate∈Ω⇔ x = mk⇔  (≈trans (≈sym (sum-replicate (suc k))))
                        (≈trans (sum-replicate (suc k)))
```

#### Cauchy's theorem

A number `p` is its own first power, which this part uses for the order of `ℤ/p`
and the last part for a divisor of `p`.

```agda
private
  -- p is the power p¹ of p.
  powerOf¹ : (p : ℕ) → PowerOf p p
  powerOf¹ p = 1 , sym (*-identityʳ p)
```

Everything in this part is about one finite group `𝔾`, the parameter of the
module `Cauchy`.

<!--
```agda
module Cauchy (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using  ( Carrier ; setoid ; order ; idx )
  open Setoid setoid  using  ( _≈_ )
                      renaming ( refl to ≈refl ; trans to ≈trans )
  open Group-Op 𝒢     using  ( ε )
  open Subgroups 𝔾    using  ( ∣_∣ )
  open Cyclic 𝔾       using  ( ord ; cyclic ; ord≡prime ; ord∣∣G∣
                             ; ∣cyclic∣≡ord )
  open Notions 𝔾      using  ( _^ⁿ_ )
```
-->

Let `p = k + 2` be a prime that divides `|G|`, and take the tuples of `p`
entries, `Rotation 𝔾 (suc k)`.  `ℤ/p` has order `p = p¹`, so it is a p-group,
and `p` divides `|Ω| = |G| |G|ᵏ`.  The tuple `(1, ..., 1)` lies in `Ω` and is
fixed, so the count of fixed points (`Groups.Sylow.PGroups`' `p∣size⇒fixed≉`)
finds a fixed member of `Ω` other than `(1, ..., 1)`, by a search of `Ω`'s
enumeration.  It is constant, `(g, ..., g)`, and lies in `Ω`, so `gᵖ = 1`; and
`g ≠ 1`, since the tuple is not `(1, ..., 1)`.  So `g` has order `p`.

```agda
  private
    module McKay {k : ℕ} (pr : Prime (suc (suc k))) (p∣ : suc (suc k) ∣ order)
      where
      open Rotation 𝔾 (suc k)
        using  ( tuples ; Ω ; Ωᶠ ; ∣Ωᶠ∣≡∣G∣^k ; rotationΩ ; _≟Ω_
               ; fixed⇔constant ; replicate∈Ω⇔ )
      open Setoid tuples  using  () renaming ( Carrier to Tuple ; _≈_ to _≋_ )
      open Sum (Std.Group.monoid ⟨ 𝒢 ⟩ᵍᵖ)  using  ( sum-replicate-zero )
      open OrbitsBy rotationΩ Ωᶠ _≟Ω_  using  ( fixedPoints )
      open DecSubset      using  ( set ; respects )

      -- The prime.
      p : ℕ
      p = suc (suc k)

      -- ℤ/p is a p-group, of order p¹.
      ℤ/p-pGroup : IsPGroup p (ℤ/ p)
      ℤ/p-pGroup = powerOf¹ p

      open PGroupAction pr ℤ/p-pGroup rotationΩ Ωᶠ _≟Ω_ using ( p∣size⇒fixed≉ )

      -- p divides |Ω| = |G| |G|ᵏ.
      p∣∣Ω∣ : p ∣ size Ωᶠ
      p∣∣Ω∣ = subst (p ∣_) (sym ∣Ωᶠ∣≡∣G∣^k) (∣m⇒∣m*n (order ^ k) p∣)

      -- (1, ..., 1), a member of Ω ...
      one : Σ Tuple (set Ω)
      one = replicate p ε , sum-replicate-zero p

      -- ... fixed by every rotation.
      one-fixed : one ∈ set fixedPoints
      one-fixed j i = ≈refl

      -- A fixed member of Ω other than (1, ..., 1), found by a search.
      found : ∃[ u ] (u ∈ set fixedPoints × ¬ (u .proj₁ ≋ one .proj₁))
      found = p∣size⇒fixed≉ p∣∣Ω∣ {one} one-fixed

      -- Its first entry ...
      g : Carrier
      g = head (found .proj₁ .proj₁)

      -- ... is each of its entries ...
      constant : (i : Fin (suc (suc k))) → found .proj₁ .proj₁ i ≈ g
      constant =
        Equivalence.to (fixed⇔constant (found .proj₁)) (found .proj₂ .proj₁)

      -- ... so gᵖ = 1, since the tuple lies in Ω ...
      g^p≈ε : g ^ⁿ p ≈ ε
      g^p≈ε = Equivalence.to  (replicate∈Ω⇔ g)
                              (respects Ω constant (found .proj₁ .proj₂))

      -- ... and g ≠ 1, since the tuple is not (1, ..., 1).
      g≉ε : ¬ g ≈ ε
      g≉ε g≈ε = found .proj₂ .proj₂ λ i → ≈trans (constant i) g≈ε

      -- So g has order p.
      ord-g : ord g ≡ p
      ord-g = ord≡prime g pr g^p≈ε g≉ε

  -- Cauchy's theorem (Kurzweil and Stellmacher 3.2.1; Isaacs 1.9; Rotman 4.2;
  -- Aschbacher, Exercise 2.3): if a prime p divides |G|, then G has an element
  -- of order p.
  cauchy : ∀ {p} → Prime p → p ∣ order → ∃[ g ] ord g ≡ p
  cauchy {zero}         pr _   = contradiction pr ¬prime[0]
  cauchy {suc zero}     pr _   = contradiction pr ¬prime[1]
  cauchy {suc (suc k)}  pr p∣  = McKay.g pr p∣ , McKay.ord-g pr p∣
```

The element is taken from the pair by `proj₁`, by a `let` or by a function that
matches the pair, and not by a `with`.  A `with` over the pair exhausted a heap
of 4 GB at `S₃`, in about half a minute; for an arbitrary finite group it took
about 2 s with the prime a variable, and exhausted the heap at the prime 3
(`cauchy prime[3] 3∣`).  Each of the other three took about 10 ms or less in
every case (measured on 2026-12-23; the examples module says more of `S₃`).

The element generates a subgroup of order `p`, since the order of an element is
the order of the cyclic subgroup it generates (`Groups.Subgroups.Cyclic`'s
`∣cyclic∣≡ord`).  The corollary is stated as Kurzweil and Stellmacher state it,
with the subgroup as its witness, so that its type names the order of a subgroup
not yet chosen.  Stated with the element as its witness, as
`∃[ g ] ∣ cyclic g ∣ ≡ p`, its type named the order of `⟨g⟩` for an element `g`
not yet chosen, and that type written as a signature at `S₃` exhausted a heap of
4 GB, where this one costs nothing (measured on 2026-12-23).  The type no longer
names the generator: `H` is `⟨g⟩` for the element `g` that `cauchy` returns, and
`cauchy` with `∣cyclic∣≡ord` gives the statement about `g` in one line.  As with
`cauchy`, the pair is not to be taken apart by a `with`, which took about half a
minute at `S₃`.

```agda
  -- In particular G has a subgroup of order p (Kurzweil and Stellmacher
  -- 3.2.1): the one that the element of order p generates.
  cauchy-subgroup : ∀ {p} → Prime p → p ∣ order
    → Σ[ H ∈ DecSubgroup 𝒢 ρ ] ∣ H ∣ ≡ p
  cauchy-subgroup pr p∣ =
    let g , e = cauchy pr p∣ in cyclic g , trans (∣cyclic∣≡ord g) e
```

#### The two definitions of a p-group

In a p-group the order of every element is a power of `p`, since it divides the
order of the group (Lagrange's theorem, `Groups.Subgroups.Cyclic`'s `ord∣∣G∣`).
Conversely, let the order of every element of `G` be a power of `p`.  Whether
`|G|` is a power of `p` is decided (`Groups.Sylow.PrimePowers`' `powerOf?`); if
it is not, then some prime `q ≠ p` divides `|G|` (`Groups.Arithmetic.Basic`'s
`∃prime≢∣`), and Cauchy's theorem gives an element of order `q`, a prime that is
a power of `p` and so is `p`.  Rotman's p-groups are the groups in which every
element has a power of `p` as its order, finite or not; so the finite ones among
them are the groups of order a power of `p` (Rotman, Corollary 4.3).

```agda
  private
    -- A prime q that is a power of a prime p is p.
    prime-powerOf : ∀ {p q} → Prime p → Prime q → PowerOf p q → q ≡ p
    prime-powerOf pr pr-q pow
      with prime⇒irreducible pr-q
             (powerOf∧≢1⇒p∣ pr pow (nonTrivial⇒≢1 ⦃ prime⇒nonTrivial pr-q ⦄))
    ... | inj₁ p≡1  =
      contradiction p≡1 (nonTrivial⇒≢1 ⦃ prime⇒nonTrivial pr ⦄)
    ... | inj₂ p≡q  = sym p≡q

    -- |G| ≥ 1.
    0<order : 0 < order
    0<order = >-nonZero⁻¹ order ⦃ nonZeroIndex (idx ε) ⦄

  -- In a p-group the order of every element is a power of p ...
  ord-powerOf : ∀ {p} → Prime p → IsPGroup p 𝔾 → ∀ g → PowerOf p (ord g)
  ord-powerOf pr pg g = ∣-powerOf pr pg (ord∣∣G∣ g)

  -- ... and a finite group is a p-group exactly when that holds (Rotman,
  -- Corollary 4.3).
  pGroup⇔ord-powerOf : ∀ {p} → Prime p
    → IsPGroup p 𝔾 ⇔ (∀ g → PowerOf p (ord g))
  pGroup⇔ord-powerOf {p} pr = mk⇔ (ord-powerOf pr) from
    where
    from : (∀ g → PowerOf p (ord g)) → IsPGroup p 𝔾
    from h = decidable-stable (powerOf? pr order) λ ¬pg →
      let  q , pr-q , q≢p , q∣  = ∃prime≢∣ pr 0<order ¬pg
           g , ord≡q            = cauchy pr-q q∣
      in   q≢p (prime-powerOf pr pr-q (subst (PowerOf p) ord≡q (h g)))
```

#### An element of order a primitive prime divisor

A primitive prime divisor `r` of `aⁿ − 1`
(`Groups.Arithmetic.PrimitiveDivisors`) is a prime, so a finite group whose
order `r` divides has an element of order `r`.

```agda
  -- A finite group whose order a primitive prime divisor r of aⁿ − 1 divides
  -- has an element of order r.
  ppd⇒element : ∀ {a n r} → PrimitivePrimeDivisor a n r → r ∣ order
    → ∃[ g ] ord g ≡ r
  ppd⇒element (pr , _) = cauchy pr
```

#### Elementary abelian subgroups

Everything in this part is about one finite group `𝔾`, the parameter of the
module `PSubgroups`, which applies the module `Cauchy` to a subgroup taken as a
group, and so comes after it.

<!--
```agda
module PSubgroups (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using  ( setoid )
  open Setoid setoid  using  ( _≈_ )
                      renaming ( refl to ≈refl ; trans to ≈trans )
  open Group-Op 𝒢     using  ( ε ; ∙-cong )
  open Subgroups 𝔾    using  ( set )
  open Notions 𝔾      using  ( _^ⁿ_ ; ElementaryAbelian )
  open AsGroup 𝔾      using  ( asFiniteGroup )
```
-->

Let `p` be a prime and `H` a subgroup with `xᵖ = 1` for every `x` in `H`.  Take
`H` as a group (`Groups.Subgroups.Group`'s `asFiniteGroup`): a power in it is
the power in `G`, so the p-th power of each of its elements is 1, the order of
each divides `p` (`Groups.Subgroups.Cyclic`'s `^≈ε⇔ord∣`), and that order is 1
or `p`, a power of `p`.  So `H` is a p-group, by the corollary above, which is
to say that `H` is a p-subgroup of `G`.  `H` need not be abelian.

`Groups.Subgroups.Notions`' `ElementaryAbelian p H` says that `p` is prime, `H`
is abelian, and `xᵖ = 1` for every `x` in `H`, so an elementary abelian subgroup
is a p-subgroup, and that is all the second lemma below states.  The exponent of
such an `H` then divides `p`, so the elementary abelian subgroups in the
library's sense are the abelian p-groups of exponent `p`, which are Aschbacher's
(§ 1), together with the trivial subgroup, whose exponent is 1.

```agda
  module _ {p : ℕ} (H : DecSubgroup 𝒢 ℓ) where
    private
      -- H as a group.
      ℍ : FiniteGroup _ _
      ℍ = asFiniteGroup H

      open Notions ℍ  using  () renaming ( _^ⁿ_ to _^ᴴ_ )
      open Cyclic ℍ   using  () renaming ( ord to ordᴴ ; ^≈ε⇔ord∣ to ^≈ε⇔ordᴴ∣ )

      -- A power in H is the power in G.
      power : (x : FiniteGroup.Carrier ℍ) (n : ℕ)
        → (x ^ᴴ n) .proj₁ ≈ x .proj₁ ^ⁿ n
      power x zero     = ≈refl
      power x (suc n)  = ∙-cong ≈refl (power x n)

    -- A subgroup with xᵖ = 1 for every x, for a prime p, is a p-subgroup.
    exponent⇒pSubgroup : Prime p → (∀ {x} → x ∈ set H → x ^ⁿ p ≈ ε)
      → IsPSubgroup p 𝔾 H
    exponent⇒pSubgroup pr ex =
      Equivalence.from (Cauchy.pGroup⇔ord-powerOf ℍ pr) ordᴴ-powerOf
      where
      -- The order of each element of H divides p = p¹, so it is a power of
      -- p.
      ordᴴ-powerOf : ∀ x → PowerOf p (ordᴴ x)
      ordᴴ-powerOf x =
        ∣-powerOf  pr (powerOf¹ p)
                   (Equivalence.to  (^≈ε⇔ordᴴ∣ x p)
                                    (≈trans (power x p) (ex (x .proj₂))))

    -- An elementary abelian subgroup for the prime p is a p-subgroup.
    elementaryAbelian⇒pSubgroup : ElementaryAbelian p H → IsPSubgroup p 𝔾 H
    elementaryAbelian⇒pSubgroup E = exponent⇒pSubgroup prime exponent
      where open ElementaryAbelian E  using  ( prime ; exponent )
```
