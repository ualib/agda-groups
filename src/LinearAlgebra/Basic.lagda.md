---
layout: default
file: "src/LinearAlgebra/Basic.lagda.md"
title: "LinearAlgebra.Basic module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Vectors over a finite field

This is the `LinearAlgebra.Basic` module of the agda-groups library.

A **vector** of length `n` over a field `F` is a list of `n` elements of `F`,
agda-stdlib's `Vec F n`, compared by propositional equality: data, so that Agda
evaluates a vector once and shares it, where a vector given as a function
`Fin n → F` would be evaluated again at every use (the design note
`docs/notes/matrix-groups.md`, § 3).  Vectors are added and multiplied by
scalars entry by entry, and these operations satisfy the laws of a vector space,
each proved by induction on the vectors.  The **standard basis** vector `eᵢ` has
1 at `i` and 0 elsewhere.

The **combination** of `k` vectors `v₀, …, v_{k−1}` with coefficients
`c₀, …, c_{k−1}` is the sum `∑ cᵢ vᵢ`; it is linear in the coefficients, and the
combination with coefficients `eᵢ` is `vᵢ`.  Combinations are what spans,
independence and the product of matrices are made of (`LinearAlgebra.Span`,
`LinearAlgebra.Matrices`).

The vectors of length `n` over a finite setoid of size `m` with propositional
equality form a finite setoid of size `mⁿ`, numbered in base `m`: the number of
`a₀ a₁ …` is `idx(a₀) + idx(a₁) m + ⋯`, computed by agda-stdlib's built-in
division and remainder.  So `Fⁿ` is a finite setoid of size `qⁿ`, and the
k-tuples of vectors are one of size `(qⁿ)ᵏ`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module LinearAlgebra.Basic where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base               using  ( if_then_else_ )
open import Data.Fin.Base                using  ( Fin ; zero ; suc ; toℕ
                                                ; fromℕ< )
open import Data.Fin.Properties          using  ( toℕ-fromℕ< ; toℕ<n
                                                ; toℕ-injective )
                                         renaming ( _≟_ to _≟ᶠ_ )
open import Data.Nat.Base                using  ( ℕ ; zero ; suc ; _^_ ; _/_
                                                ; _%_ ; _<_ ; NonZero
                                                ; >-nonZero ; s≤s ; z≤n )
open import Data.Nat.Divisibility        using  ( divides-refl )
open import Data.Nat.DivMod              using  ( m%n<n ; [m+kn]%n≡m%n
                                                ; m<n⇒m%n≡m ; m≡m%n+[m/n]*n
                                                ; +-distrib-/-∣ʳ ; m<n⇒m/n≡0
                                                ; m*n/n≡m ; m/n*n≤m )
open import Data.Nat.Properties          using  ( +-monoˡ-< ; *-monoˡ-≤ ; *-comm
                                                ; m^n≢0 ; <-≤-trans
                                                ; ≤-<-trans
                                                ; ≤-reflexive ; *-cancelʳ-< )
open import Data.Product.Base            using  ( _,_ )
open import Data.Vec.Base                using  ( Vec ; [] ; _∷_ ; lookup ; map
                                                ; replicate ; zipWith
                                                ; tabulate )
open import Data.Vec.Properties          using  ( ≡-dec ; zipWith-assoc
                                                ; zipWith-comm
                                                ; zipWith-identityˡ
                                                ; zipWith-inverseˡ
                                                ; map-replicate )
open import Function.Bundles             using  ( Inverse )
open import Relation.Binary.Definitions  using  ( Decidable )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl ; sym ; trans
                                                ; cong ; cong₂
                                                ; module ≡-Reasoning )
                                         renaming ( setoid to ≡-setoid )
open import Relation.Nullary.Decidable   using  ( does )

import Data.Nat.Base as Nat

-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic          using  ( FinField )
open import Groups.Finite.Setoid  using  ( FiniteSetoid ; Finᶠ ; fromInverse )

open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; step-≡-⟨ ; step-≡-∣ ; _∎ )
open FiniteSetoid using ( size ; enum ; idx ; enum-idx ; idx-enum )
```
-->

#### Numbering the vectors over a finite setoid

The number of a vector is read in base `m = |S|`, its first entry the lowest
digit, and the vector at a number is read off its digits by division and
remainder.  The two are inverse: a number below `mⁿ` is the number of the vector
its digits make, and the digits of a vector's number are its entries' indices.
This needs `m ≥ 1`, agda-stdlib's `NonZero`.

```agda
module _ {A : Type} (F : FiniteSetoid (≡-setoid A))
         .{{_ : NonZero (size F)}} where
  open Nat using ( _+_ ; _*_ )

  private
    m : ℕ
    m = size F

  -- The number of a vector, in base m.
  number : ∀ {n} → Vec A n → ℕ
  number []       = 0
  number (a ∷ v)  = toℕ (idx F a) + number v * m

  -- The vector of length n at a number.
  vectorAt : ∀ n → ℕ → Vec A n
  vectorAt zero     k = []
  vectorAt (suc n)  k = enum F (fromℕ< (m%n<n k m)) ∷ vectorAt n (k / m)

  private
    -- A digit below m with a number below k: i + w m < k m.
    digit< : ∀ {i w k} → i < m → w < k → i + w * m < k * m
    digit< {i} {w} {k} i<m w<k =
      <-≤-trans (+-monoˡ-< (w * m) i<m) (*-monoˡ-≤ m w<k)

    -- A number below j m has a quotient by m below j.
    /-< : ∀ k j → k < j * m → k / m < j
    /-< k j k< = *-cancelʳ-< m (k / m) j (≤-<-trans (m/n*n≤m k m) k<)

  -- The number of a vector of length n is below mⁿ.
  number< : ∀ {n} (v : Vec A n) → number v < m ^ n
  number< []       = s≤s z≤n
  number< {suc n} (a ∷ v) =
    <-≤-trans  (digit< (toℕ<n (idx F a)) (number< v))
               (≤-reflexive (*-comm (m ^ n) m))

  -- The digits of a vector's number are its entries.
  vectorAt-number : ∀ {n} (v : Vec A n) → vectorAt n (number v) ≡ v
  vectorAt-number []       = refl
  vectorAt-number {suc n} (a ∷ v) = cong₂ _∷_ head tail
    where
    i = toℕ (idx F a)
    w = number v

    rem : (i + w * m) % m ≡ i
    rem = trans ([m+kn]%n≡m%n i w m) (m<n⇒m%n≡m (toℕ<n (idx F a)))

    quot : (i + w * m) / m ≡ w
    quot = begin
      (i + w * m) / m        ≡⟨ +-distrib-/-∣ʳ i (divides-refl w) ⟩
      i / m + w * m / m
        ≡⟨ cong₂ _+_ (m<n⇒m/n≡0 (toℕ<n (idx F a))) (m*n/n≡m w m) ⟩
      w                      ∎

    head : enum F (fromℕ< (m%n<n (i + w * m) m)) ≡ a
    head = trans  (cong (enum F) (toℕ-injective
                    (trans (toℕ-fromℕ< (m%n<n (i + w * m) m)) rem)))
                  (enum-idx F a)

    tail : vectorAt n ((i + w * m) / m) ≡ v
    tail = trans (cong (vectorAt n) quot) (vectorAt-number v)

  -- The number of the vector at k is k, for k below mⁿ.
  number-vectorAt : ∀ n k → k < m ^ n → number (vectorAt n k) ≡ k
  number-vectorAt zero     zero    _    = refl
  number-vectorAt zero     (suc k) (s≤s ())
  number-vectorAt (suc n)  k       k<   = begin
    toℕ (idx F (enum F d)) + number (vectorAt n (k / m)) * m
      ≡⟨ cong₂ (λ x y → x + y * m) (cong toℕ (idx-enum F d))
               (number-vectorAt n (k / m) quot<) ⟩
    toℕ d + (k / m) * m   ≡⟨ cong (_+ (k / m) * m) (toℕ-fromℕ< (m%n<n k m)) ⟩
    k % m + (k / m) * m   ≡⟨ m≡m%n+[m/n]*n k m ⟨
    k                     ∎
    where
    d = fromℕ< (m%n<n k m)

    quot< : k / m < m ^ n
    quot< = /-< k (m ^ n) (<-≤-trans k< (≤-reflexive (*-comm m (m ^ n))))

  -- The numbering, a bijection of the vectors of length n with Fin mⁿ.
  numbering : ∀ n → Inverse (≡-setoid (Vec A n)) (≡-setoid (Fin (m ^ n)))
  numbering n = record
    { to         = λ v → fromℕ< (number< v)
    ; from       = λ k → vectorAt n (toℕ k)
    ; to-cong    = cong (λ v → fromℕ< (number< v))
    ; from-cong  = cong (λ k → vectorAt n (toℕ k))
    ; inverse    =
        (λ { {k} refl → toℕ-injective
               (trans  (toℕ-fromℕ< (number< (vectorAt n (toℕ k))))
                       (number-vectorAt n (toℕ k) (toℕ<n k))) })
      , (λ { {v} refl → trans  (cong (vectorAt n) (toℕ-fromℕ< (number< v)))
                                (vectorAt-number v) })
    }

  -- The vectors of length n as a finite setoid of size mⁿ.
  vecᶠ : ∀ n → FiniteSetoid (≡-setoid (Vec A n))
  vecᶠ n = fromInverse (numbering n)

  -- Its size is mⁿ, by definition.
  ∣vecᶠ∣ : ∀ n → size (vecᶠ n) ≡ m ^ n
  ∣vecᶠ∣ n = refl
```

#### Vectors over a field

Everything below is over one field `𝔽` of `q` elements, the parameter of the
module `Vectors`.

```agda
module Vectors (𝔽 : FinField) where
  open FinField 𝔽
    using ( q ; _+_ ; _*_ ; -_ ; 0# ; 1# ; _≟_ ; +-assoc ; +-comm
          ; +-identityˡ ; +-inverseˡ ; *-assoc ; *-identityˡ ; distribˡ
          ; distribʳ ; zeroʳ ; zeroˡ ; -‿involutive ; -‿* )

  -- The field's elements.
  F : Type
  F = Fin q

  -- The vectors of length n over F.
  Vector : ℕ → Type
  Vector n = Vec F n

  infixl 6 _+ᵛ_
  infix  8 -ᵛ_
  infixr 7 _·ᵛ_

  -- The zero vector ...
  0ᵛ : ∀ {n} → Vector n
  0ᵛ = replicate _ 0#

  -- ... the sum of two vectors ...
  _+ᵛ_ : ∀ {n} → Vector n → Vector n → Vector n
  _+ᵛ_ = zipWith _+_

  -- ... the negative of a vector ...
  -ᵛ_ : ∀ {n} → Vector n → Vector n
  -ᵛ_ = map -_

  -- ... and a vector's multiple by a scalar.
  _·ᵛ_ : ∀ {n} → F → Vector n → Vector n
  c ·ᵛ v = map (c *_) v

  -- The standard basis vector eᵢ.
  e : ∀ {n} → Fin n → Vector n
  e i = tabulate (λ j → if does (i ≟ᶠ j) then 1# else 0#)

  infix 4 _≟ᵛ_

  -- Equality of vectors is decided.
  _≟ᵛ_ : ∀ {n} → Decidable {A = Vector n} _≡_
  _≟ᵛ_ = ≡-dec _≟_
```

The laws of a vector space, each by induction on the vectors.

```agda
  -- Addition is associative ...
  +ᵛ-assoc : ∀ {n} (u v w : Vector n) → (u +ᵛ v) +ᵛ w ≡ u +ᵛ (v +ᵛ w)
  +ᵛ-assoc = zipWith-assoc +-assoc

  -- ... commutative ...
  +ᵛ-comm : ∀ {n} (u v : Vector n) → u +ᵛ v ≡ v +ᵛ u
  +ᵛ-comm = zipWith-comm +-comm

  -- ... with identity 0ᵛ ...
  +ᵛ-identityˡ : ∀ {n} (v : Vector n) → 0ᵛ +ᵛ v ≡ v
  +ᵛ-identityˡ = zipWith-identityˡ +-identityˡ

  -- Zero is an identity on the right too.
  +ᵛ-identityʳ : ∀ {n} (v : Vector n) → v +ᵛ 0ᵛ ≡ v
  +ᵛ-identityʳ v = trans (+ᵛ-comm v 0ᵛ) (+ᵛ-identityˡ v)

  -- ... and inverses.
  +ᵛ-inverseˡ : ∀ {n} (v : Vector n) → -ᵛ v +ᵛ v ≡ 0ᵛ
  +ᵛ-inverseˡ = zipWith-inverseˡ +-inverseˡ

  -- Negatives are inverses on the right too.
  +ᵛ-inverseʳ : ∀ {n} (v : Vector n) → v +ᵛ -ᵛ v ≡ 0ᵛ
  +ᵛ-inverseʳ v = trans (+ᵛ-comm v (-ᵛ v)) (+ᵛ-inverseˡ v)

  -- A multiple distributes over a sum of vectors ...
  ·ᵛ-distribˡ : ∀ {n} c (u v : Vector n) → c ·ᵛ (u +ᵛ v) ≡ c ·ᵛ u +ᵛ c ·ᵛ v
  ·ᵛ-distribˡ c []        []        = refl
  ·ᵛ-distribˡ c (a ∷ u)  (b ∷ v)  =
    cong₂ _∷_ (distribˡ c a b) (·ᵛ-distribˡ c u v)

  -- ... and over a sum of scalars ...
  ·ᵛ-distribʳ : ∀ {n} c d (v : Vector n) → (c + d) ·ᵛ v ≡ c ·ᵛ v +ᵛ d ·ᵛ v
  ·ᵛ-distribʳ c d []       = refl
  ·ᵛ-distribʳ c d (a ∷ v)  = cong₂ _∷_ (distribʳ a c d) (·ᵛ-distribʳ c d v)

  -- ... multiples compose ...
  ·ᵛ-assoc : ∀ {n} c d (v : Vector n) → (c * d) ·ᵛ v ≡ c ·ᵛ d ·ᵛ v
  ·ᵛ-assoc c d []       = refl
  ·ᵛ-assoc c d (a ∷ v)  = cong₂ _∷_ (*-assoc c d a) (·ᵛ-assoc c d v)

  -- ... 1 is an identity ...
  ·ᵛ-identity : ∀ {n} (v : Vector n) → 1# ·ᵛ v ≡ v
  ·ᵛ-identity []       = refl
  ·ᵛ-identity (a ∷ v)  = cong₂ _∷_ (*-identityˡ a) (·ᵛ-identity v)

  -- ... and multiples by 0, or of 0ᵛ, are 0ᵛ.
  ·ᵛ-zeroˡ : ∀ {n} (v : Vector n) → 0# ·ᵛ v ≡ 0ᵛ
  ·ᵛ-zeroˡ []       = refl
  ·ᵛ-zeroˡ (a ∷ v)  = cong₂ _∷_ (zeroˡ a) (·ᵛ-zeroˡ v)

  -- A multiple of 0ᵛ is 0ᵛ.
  ·ᵛ-zeroʳ : ∀ {n} c → c ·ᵛ 0ᵛ {n} ≡ 0ᵛ
  ·ᵛ-zeroʳ {n} c =
    trans (map-replicate (c *_) 0# n) (cong (replicate n) (zeroʳ c))
```

Negation is multiplication by `−1`, it is an involution, and two vectors are
equal when their difference is `0ᵛ`, as for the field's elements.

```agda
  -- The negative of a vector is its multiple by −1 ...
  -ᵛ-· : ∀ {n} (v : Vector n) → -ᵛ v ≡ (- 1#) ·ᵛ v
  -ᵛ-· []       = refl
  -ᵛ-· (a ∷ v)  = cong₂ _∷_ (-‿* a) (-ᵛ-· v)

  -- ... and negation is an involution.
  -ᵛ-involutive : ∀ {n} (v : Vector n) → -ᵛ (-ᵛ v) ≡ v
  -ᵛ-involutive []       = refl
  -ᵛ-involutive (a ∷ v)  = cong₂ _∷_ (-‿involutive a) (-ᵛ-involutive v)

  -- If u + w = 0ᵛ, then u = − w ...
  +ᵛ≡0ᵛ⇒≡-ᵛ : ∀ {n} (u w : Vector n) → u +ᵛ w ≡ 0ᵛ → u ≡ -ᵛ w
  +ᵛ≡0ᵛ⇒≡-ᵛ u w e = begin
    u                     ≡⟨ +ᵛ-identityʳ u ⟨
    u +ᵛ 0ᵛ               ≡⟨ cong (u +ᵛ_) (+ᵛ-inverseʳ w) ⟨
    u +ᵛ (w +ᵛ -ᵛ w)      ≡⟨ +ᵛ-assoc u w (-ᵛ w) ⟨
    (u +ᵛ w) +ᵛ -ᵛ w      ≡⟨ cong (_+ᵛ -ᵛ w) e ⟩
    0ᵛ +ᵛ -ᵛ w            ≡⟨ +ᵛ-identityˡ (-ᵛ w) ⟩
    -ᵛ w                  ∎

  -- ... so u = w when u − w = 0ᵛ.
  difference≡0ᵛ⇒≡ : ∀ {n} (u w : Vector n) → u +ᵛ -ᵛ w ≡ 0ᵛ → u ≡ w
  difference≡0ᵛ⇒≡ u w e = trans (+ᵛ≡0ᵛ⇒≡-ᵛ u (-ᵛ w) e) (-ᵛ-involutive w)
```

#### Combinations

```agda
  -- The combination ∑ cᵢ vᵢ of k vectors with k coefficients.
  combination : ∀ {k n} → Vector k → Vec (Vector n) k → Vector n
  combination []        []        = 0ᵛ
  combination (c ∷ cs)  (v ∷ vs)  = c ·ᵛ v +ᵛ combination cs vs

  private
    -- A rearrangement of four vectors.
    interchange : ∀ {n} (u v w x : Vector n)
      → (u +ᵛ v) +ᵛ (w +ᵛ x) ≡ (u +ᵛ w) +ᵛ (v +ᵛ x)
    interchange u v w x = begin
      (u +ᵛ v) +ᵛ (w +ᵛ x)  ≡⟨ +ᵛ-assoc u v (w +ᵛ x) ⟩
      u +ᵛ (v +ᵛ (w +ᵛ x))  ≡⟨ cong (u +ᵛ_) (+ᵛ-assoc v w x) ⟨
      u +ᵛ ((v +ᵛ w) +ᵛ x)  ≡⟨ cong (λ y → u +ᵛ (y +ᵛ x)) (+ᵛ-comm v w) ⟩
      u +ᵛ ((w +ᵛ v) +ᵛ x)  ≡⟨ cong (u +ᵛ_) (+ᵛ-assoc w v x) ⟩
      u +ᵛ (w +ᵛ (v +ᵛ x))  ≡⟨ +ᵛ-assoc u w (v +ᵛ x) ⟨
      (u +ᵛ w) +ᵛ (v +ᵛ x)  ∎

  -- A combination is additive in its coefficients ...
  combination-+ : ∀ {k n} (c d : Vector k) (vs : Vec (Vector n) k)
    → combination (c +ᵛ d) vs ≡ combination c vs +ᵛ combination d vs
  combination-+ []        []        []        = sym (+ᵛ-identityˡ 0ᵛ)
  combination-+ (a ∷ c)  (b ∷ d)  (v ∷ vs)  = begin
    (a + b) ·ᵛ v +ᵛ combination (c +ᵛ d) vs
      ≡⟨ cong₂ _+ᵛ_ (·ᵛ-distribʳ a b v) (combination-+ c d vs) ⟩
    (a ·ᵛ v +ᵛ b ·ᵛ v) +ᵛ (combination c vs +ᵛ combination d vs)
      ≡⟨ interchange (a ·ᵛ v) (b ·ᵛ v) (combination c vs) (combination d vs) ⟩
    (a ·ᵛ v +ᵛ combination c vs) +ᵛ (b ·ᵛ v +ᵛ combination d vs)  ∎

  -- ... and homogeneous ...
  combination-· : ∀ {k n} a (c : Vector k) (vs : Vec (Vector n) k)
    → combination (a ·ᵛ c) vs ≡ a ·ᵛ combination c vs
  combination-· a []        []        = sym (·ᵛ-zeroʳ a)
  combination-· a (b ∷ c)  (v ∷ vs)  = begin
    (a * b) ·ᵛ v +ᵛ combination (a ·ᵛ c) vs
      ≡⟨ cong₂ _+ᵛ_ (·ᵛ-assoc a b v) (combination-· a c vs) ⟩
    a ·ᵛ b ·ᵛ v +ᵛ a ·ᵛ combination c vs
      ≡⟨ ·ᵛ-distribˡ a (b ·ᵛ v) (combination c vs) ⟨
    a ·ᵛ (b ·ᵛ v +ᵛ combination c vs)  ∎

  -- ... it commutes with negation ...
  combination--ᵛ : ∀ {k n} (c : Vector k) (vs : Vec (Vector n) k)
    → combination (-ᵛ c) vs ≡ -ᵛ combination c vs
  combination--ᵛ c vs = begin
    combination (-ᵛ c) vs         ≡⟨ cong (λ d → combination d vs) (-ᵛ-· c) ⟩
    combination ((- 1#) ·ᵛ c) vs  ≡⟨ combination-· (- 1#) c vs ⟩
    (- 1#) ·ᵛ combination c vs    ≡⟨ -ᵛ-· (combination c vs) ⟨
    -ᵛ combination c vs           ∎

  -- ... and the zero combination is 0ᵛ.
  combination-0ᵛ : ∀ {k n} (vs : Vec (Vector n) k) → combination 0ᵛ vs ≡ 0ᵛ
  combination-0ᵛ []        = refl
  combination-0ᵛ (v ∷ vs)  =
    trans  (cong₂ _+ᵛ_ (·ᵛ-zeroˡ v) (combination-0ᵛ vs))
           (+ᵛ-identityˡ 0ᵛ)
```

The combination with coefficients `eᵢ` is `vᵢ`: the other coefficients are 0.

```agda
  -- A constant tabulation is a replication.
  tabulate-const : ∀ {n} (x : F) → tabulate {n = n} (λ _ → x) ≡ replicate n x
  tabulate-const {zero}   x = refl
  tabulate-const {suc n}  x = cong (x ∷_) (tabulate-const x)

  -- The combination with coefficients eᵢ is the i-th vector.
  combination-e : ∀ {k n} (i : Fin k) (vs : Vec (Vector n) k)
    → combination (e i) vs ≡ lookup vs i
  combination-e zero     (v ∷ vs)  = begin
    1# ·ᵛ v +ᵛ combination
        (tabulate (λ j → if does (zero ≟ᶠ suc j) then 1# else 0#))
        vs
      ≡⟨ cong₂ _+ᵛ_ (·ᵛ-identity v)
                    (trans  (cong (λ c → combination c vs) (tabulate-const 0#))
                            (combination-0ᵛ vs)) ⟩
    v +ᵛ 0ᵛ  ≡⟨ +ᵛ-identityʳ v ⟩
    v        ∎
  combination-e (suc i)  (v ∷ vs)  = begin
    0# ·ᵛ v +ᵛ combination
        (tabulate (λ j → if does (suc i ≟ᶠ suc j) then 1# else 0#))
        vs
      ≡⟨ cong₂ _+ᵛ_ (·ᵛ-zeroˡ v) (combination-e i vs) ⟩
    0ᵛ +ᵛ lookup vs i  ≡⟨ +ᵛ-identityˡ (lookup vs i) ⟩
    lookup vs i        ∎
```

#### The vectors as a finite setoid

```agda
  private instance
    -- The field has an element, so q ≥ 1.
    q≢0 : NonZero q
    q≢0 = >-nonZero (<-≤-trans (s≤s z≤n) (toℕ<n 0#))

  -- Fⁿ as a finite setoid of size qⁿ.
  vectors : ∀ n → FiniteSetoid (≡-setoid (Vector n))
  vectors = vecᶠ (Finᶠ q)

  -- It has qⁿ elements.
  ∣vectors∣ : ∀ n → size (vectors n) ≡ q ^ n
  ∣vectors∣ n = refl

  -- qⁿ ≥ 1.
  qⁿ≢0 : ∀ n → NonZero (q ^ n)
  qⁿ≢0 n = m^n≢0 q n

  -- The k-tuples of vectors of Fⁿ, a finite setoid of size (qⁿ)ᵏ.
  tuples : ∀ n k → FiniteSetoid (≡-setoid (Vec (Vector n) k))
  tuples n = vecᶠ (vectors n) {{qⁿ≢0 n}}

  -- It has (qⁿ)ᵏ elements.
  ∣tuples∣ : ∀ n k → size (tuples n k) ≡ (q ^ n) ^ k
  ∣tuples∣ n k = refl
```
