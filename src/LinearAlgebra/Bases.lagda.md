---
layout: default
file: "src/LinearAlgebra/Bases.lagda.md"
title: "LinearAlgebra.Bases module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Ordered bases, and their number

This is the `LinearAlgebra.Bases` module of the agda-groups library.

A **k-frame** of Fⁿ is a list of k linearly independent vectors, and an
**ordered basis** is an n-frame.  The frames are counted as Rotman counts
the ordered bases in the proof of his Theorem 8.5: "there are q^m − 1
choices for v₁ (the zero vector is not a candidate), … there are q^m −
q^i vectors not in ⟨v₁, …, v_i⟩".  Here the count is made into an
enumeration: a (k + 1)-frame is a k-frame b together with one of the qⁿ −
qᵏ vectors outside the span of b (`LinearAlgebra.Span`'s
`independent-∷` and `independent-∷⁻`), so the (k + 1)-frames are
numbered by pairs, the number of b and the position of the vector among
those outside its span, read in agda-stdlib's `combine` and `remQuot`, as
`Groups.Permutations.Symmetric` numbers the permutations.  Their number is
then (qⁿ − 1)(qⁿ − q) ⋯ (qⁿ − q^(k−1)) by construction (`∣frames∣`, by
`refl`), and this enumeration is the one GL_n(F) is given
(`Groups.Linear.Basic`).

The textbook's count, the number of independent k-tuples among all the
(qⁿ)ᵏ k-tuples of vectors, is the same number, since a finite setoid has
one size (`#independent`, by `Groups.Finite.Setoid`'s `size-unique`).

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module LinearAlgebra.Bases where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base                using  ( Fin ; zero ; suc ; toℕ ; cast
                                                ; combine ; remQuot ; inject₁
                                                ; fromℕ )
open import Data.Fin.Properties          using  ( toℕ-cast ; toℕ-injective
                                                ; remQuot-combine
                                                ; combine-remQuot
                                                ; toℕ-inject₁ ; toℕ-fromℕ )
open import Data.Nat.Base                using  ( ℕ ; zero ; suc ; _*_ ; _^_
                                                ; _∸_ )
open import Data.Nat.Properties          using  ( *-assoc
                                                ; *-comm )
open import Data.Product.Base            using  ( Σ ; _,_ ; proj₁ ; proj₂
                                                ; _×_ )
open import Data.Vec.Base                using  ( Vec ; [] ; _∷_ )
open import Function.Base                using  ( _∘_ )
open import Function.Bundles             using  ( Inverse )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl ; sym ; trans
                                                ; cong ; cong₂
                                                ; module ≡-Reasoning )
                                         renaming ( setoid to ≡-setoid )

import Data.Product.Base
import Data.Vec.Properties
open import Relation.Unary               using  ( _∉_ )
import Relation.Binary.Construct.On as On

-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic          using  ( FinField )
open import Groups.Finite.Setoid  using  ( FiniteSetoid ; fromInverse
                                         ; size-unique )
open import Groups.Finite.Subset  using  ( DecSubset ; ∁ ; subsetoid
                                         ; module Counting )
open import LinearAlgebra.Basic   using  ( module Vectors )
open import LinearAlgebra.Span    using  ( module Span )

open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; step-≡-⟨ ; step-≡-∣ ; _∎ )
open FiniteSetoid using ( size ; enum ; idx ; enum-idx ; idx-enum ; idx-cong )
```
-->

#### Products of numbers

```agda
-- The product of f over Fin k.
∏ : (k : ℕ) → (Fin k → ℕ) → ℕ
∏ zero     f = 1
∏ (suc k)  f = f zero * ∏ k (f ∘ suc)

-- Equal factors give equal products.
∏-cong : ∀ k {f g : Fin k → ℕ} → (∀ i → f i ≡ g i) → ∏ k f ≡ ∏ k g
∏-cong zero     e = refl
∏-cong (suc k)  e = cong₂ _*_ (e zero) (∏-cong k (e ∘ suc))

-- The last factor may be taken last.
∏-last : ∀ k (f : Fin (suc k) → ℕ)
  → ∏ (suc k) f ≡ ∏ k (f ∘ inject₁) * f (fromℕ k)
∏-last zero     f = *-comm (f zero) 1
∏-last (suc k)  f = begin
  f zero * ∏ (suc k) (f ∘ suc)
    ≡⟨ cong (f zero *_) (∏-last k (f ∘ suc)) ⟩
  f zero * (∏ k (f ∘ suc ∘ inject₁) * f (suc (fromℕ k)))
    ≡⟨ *-assoc (f zero) _ _ ⟨
  f zero * ∏ k (f ∘ suc ∘ inject₁) * f (suc (fromℕ k))  ∎
```

#### Frames

Everything below is over one field 𝔽, the parameter of the module
`Bases`.

```agda
module Bases (𝔽 : FinField) where
  open FinField 𝔽 using ( q )
  open Vectors 𝔽 using ( Vector ; e ; vectors ; tuples )
  open Span 𝔽
    using ( InSpan ; span ; Independent ; independent? ; ∣∁span∣
          ; independent-∷ ; independent-∷⁻ )

  -- A k-frame of Fⁿ: k independent vectors ...
  Frame : ℕ → ℕ → Type
  Frame n k = Σ (Vec (Vector n) k) Independent

  -- ... compared as lists.
  frameSetoid : ℕ → ℕ → Setoid 0ℓ 0ℓ
  frameSetoid n k =
    On.setoid (≡-setoid (Vec (Vector n) k)) (λ (b : Frame n k) → proj₁ b)

  -- The number of k-frames, (qⁿ − 1) ⋯ (qⁿ − q^(k−1)), step by step.
  #frames : ℕ → ℕ → ℕ
  #frames n zero     = 1
  #frames n (suc k)  = #frames n k * (q ^ n ∸ q ^ k)

  -- It is the product of the qⁿ − qⁱ.
  #frames≡∏ : (n k : ℕ) → #frames n k ≡ ∏ k (λ i → q ^ n ∸ q ^ toℕ i)
  #frames≡∏ n zero     = refl
  #frames≡∏ n (suc k)  = sym (begin
    ∏ (suc k) f                     ≡⟨ ∏-last k f ⟩
    ∏ k (f ∘ inject₁) * f (fromℕ k)
      ≡⟨ cong₂ _*_ (∏-cong k (λ i → cong (λ j → q ^ n ∸ q ^ j) (toℕ-inject₁ i)))
                   (cong (λ j → q ^ n ∸ q ^ j) (toℕ-fromℕ k)) ⟩
    ∏ k (λ i → q ^ n ∸ q ^ toℕ i) * (q ^ n ∸ q ^ k)
      ≡⟨ cong (_* (q ^ n ∸ q ^ k)) (#frames≡∏ n k) ⟨
    #frames n k * (q ^ n ∸ q ^ k)   ∎)
    where
    f : Fin (suc k) → ℕ
    f i = q ^ n ∸ q ^ toℕ i
```

#### The enumeration of the frames

The 0-frame is the empty list.  A (k + 1)-frame v ∷ vs is numbered by the
pair of the number of the k-frame vs and the position of v among the
vectors outside the span of vs, which number qⁿ − qᵏ (`∣∁span∣`); `cast`
reads a position across that equation without evaluating its proof.

```agda
  module _ (n : ℕ) where
    open Counting (vectors n) using ( ∣_∣ ) renaming ( finite to finiteˢ )

    -- The vectors outside the span of vs, a finite setoid.
    outside : ∀ {k} (vs : Vec (Vector n) k)
      → FiniteSetoid (subsetoid (∁ (span vs)))
    outside vs = finiteˢ (∁ (span vs))

    private
      -- A vector outside the span of ws has the position its equal at
      -- ws′ has ...
      position : ∀ {k} {ws ws′ : Vec (Vector n) k} → ws ≡ ws′
        → (w : Vector n) (w∉ : w ∉ InSpan ws) (j : Fin (size (outside ws′)))
        → w ≡ proj₁ (enum (outside ws′) j)
        → toℕ (idx (outside ws) (w , w∉)) ≡ toℕ j
      position {ws = ws} refl w w∉ j e =
        cong  toℕ
              (trans  (idx-cong (outside ws) {w , w∉} {enum (outside ws) j} e)
                      (idx-enum (outside ws) j))

      -- ... and the vector at a position is the one whose position it is.
      vectorAt : ∀ {k} {ws ws′ : Vec (Vector n) k} → ws′ ≡ ws
        → (u : Σ (Vector n) (λ w → w ∉ InSpan ws))
          (j : Fin (size (outside ws′)))
        → toℕ j ≡ toℕ (idx (outside ws) u)
        → proj₁ (enum (outside ws′) j) ≡ proj₁ u
      vectorAt {ws = ws} refl u j e =
        trans  (cong (λ i → proj₁ (enum (outside ws) i)) (toℕ-injective e))
               (enum-idx (outside ws) u)

    -- The k-frames of Fⁿ as a finite setoid, enumerated by pairs.
    frames : ∀ k → FiniteSetoid (frameSetoid n k)
    frames zero     = record
      { size      = 1
      ; enum      = λ _ → [] , λ { [] _ → refl }
      ; enum-sur  = λ { ([] , _) → zero , refl }
      ; enum-inj  = λ { {zero} {zero} _ → refl } }
    frames (suc k)  = fromInverse numbering
      where
      𝐹 = frames k
      r = q ^ n ∸ q ^ k

      -- The number of a (k + 1)-frame: a pair of positions.
      to : Frame n (suc k) → Fin (size 𝐹 * r)
      to (v ∷ vs , ind) =
        combine  (idx 𝐹 (vs , proj₁ (independent-∷⁻ vs v ind)))
                 (cast (∣∁span∣ vs (proj₁ (independent-∷⁻ vs v ind)))
                       (idx (outside vs) (v , proj₂ (independent-∷⁻ vs v ind))))

      -- The (k + 1)-frame at a pair of positions.
      fromPair : Fin (size 𝐹) × Fin r → Frame n (suc k)
      fromPair (i , j) =
        proj₁ u ∷ proj₁ b ,
        independent-∷ (proj₁ b) (proj₁ u) (proj₂ b) (proj₂ u)
        where
        b = enum 𝐹 i
        u = enum  (outside (proj₁ b))
                  (cast (sym (∣∁span∣ (proj₁ b) (proj₂ b))) j)

      -- The two are inverse.
      numbering : Inverse (frameSetoid n (suc k)) (≡-setoid (Fin (size 𝐹 * r)))
      numbering = record
        { to         = to
        ; from       = fromPair ∘ remQuot {size 𝐹} r
        ; to-cong    = λ { {v ∷ vs , ind} {.v ∷ .vs , ind′} refl →
                         cong₂ combine
                           (idx-cong 𝐹  {vs , proj₁ (independent-∷⁻ vs v ind)}
                                        {vs , proj₁ (independent-∷⁻ vs v ind′)}
                                        refl)
                           (cong (cast _)
                             (idx-cong (outside vs)
                                       {v , proj₂ (independent-∷⁻ vs v ind)}
                                       {v , proj₂ (independent-∷⁻ vs v ind′)}
                                       refl)) }
        ; from-cong  = λ { refl → refl }
        ; inverse    = (λ {x} {y} e → onFrame x y e) ,
                       λ {x} {y} e → onNumber x y e
        }
        where
        open Data.Product.Base using ( _×_ )

        onFrame : (x : Fin (size 𝐹 * r)) (y : Frame n (suc k))
          → proj₁ y ≡ proj₁ (fromPair (remQuot {size 𝐹} r x)) → to y ≡ x
        onFrame x (w ∷ ws , ind) e = begin
          to (w ∷ ws , ind)
            ≡⟨ cong₂ combine
                 (trans (idx-cong 𝐹 {ws , proj₁ (independent-∷⁻ ws w ind)}
                                    {enum 𝐹 i} ws≡) (idx-enum 𝐹 i))
                 (toℕ-injective (begin
                   toℕ (cast _ (idx (outside ws) (w , w∉)))  ≡⟨ toℕ-cast _ _ ⟩
                   toℕ (idx (outside ws) (w , w∉))
                     ≡⟨ position ws≡ w w∉ (cast _ j) w≡ ⟩
                   toℕ (cast _ j)                           ≡⟨ toℕ-cast _ j ⟩
                   toℕ j                                    ∎)) ⟩
          combine i j
            ≡⟨ combine-remQuot {size 𝐹} r x ⟩
          x  ∎
          where
          i = proj₁ (remQuot {size 𝐹} r x)
          j = proj₂ (remQuot {size 𝐹} r x)
          w∉ = proj₂ (independent-∷⁻ ws w ind)
          w≡ = Data.Vec.Properties.∷-injectiveˡ e
          ws≡ = Data.Vec.Properties.∷-injectiveʳ e

        onNumber : (x : Frame n (suc k)) (y : Fin (size 𝐹 * r))
          → y ≡ to x → proj₁ (fromPair (remQuot {size 𝐹} r y)) ≡ proj₁ x
        onNumber (v ∷ vs , ind) _ refl = begin
          proj₁ (fromPair (remQuot {size 𝐹} r (combine i j)))
            ≡⟨ cong (λ p → proj₁ (fromPair p)) (remQuot-combine i j) ⟩
          proj₁ (fromPair (i , j))
            ≡⟨ cong₂ _∷_
                 (vectorAt vs≡ (v , v∉) _ (trans (toℕ-cast _ j) (toℕ-cast _ _)))
                 vs≡ ⟩
          v ∷ vs  ∎
          where
          ind₁ = proj₁ (independent-∷⁻ vs v ind)
          v∉ = proj₂ (independent-∷⁻ vs v ind)
          i = idx 𝐹 (vs , ind₁)
          j = cast (∣∁span∣ vs ind₁) (idx (outside vs) (v , v∉))
          vs≡ : proj₁ (enum 𝐹 i) ≡ vs
          vs≡ = enum-idx 𝐹 (vs , ind₁)

    -- The number of k-frames is the count.
    ∣frames∣ : ∀ k → size (frames k) ≡ #frames n k
    ∣frames∣ zero     = refl
    ∣frames∣ (suc k)  = cong (_* (q ^ n ∸ q ^ k)) (∣frames∣ k)
```

#### The textbook's count

The independent k-tuples among all the k-tuples of vectors of Fⁿ form a
decidable subset, whose subsetoid is the setoid of k-frames; so their
number is the size of `frames`.

```agda
    -- The independent k-tuples, a decidable subset of all k-tuples.
    independentᵈ : ∀ k → DecSubset (≡-setoid (Vec (Vector n) k)) 0ℓ
    independentᵈ k = record  { set = Independent ; respects = λ { refl h → h }
                             ; decide = independent? }

    -- There are (qⁿ − 1)(qⁿ − q) ⋯ (qⁿ − q^(k−1)) of them (Rotman, the
    -- proof of Theorem 8.5).
    #independent : ∀ k
      → Counting.∣_∣ (tuples n k) (independentᵈ k)
        ≡ ∏ k (λ i → q ^ n ∸ q ^ toℕ i)
    #independent k = begin
      Counting.∣_∣ (tuples n k) (independentᵈ k)
        ≡⟨ size-unique  (Counting.finite (tuples n k) (independentᵈ k))
                        (frames k) ⟩
      size (frames k)   ≡⟨ ∣frames∣ k ⟩
      #frames n k       ≡⟨ #frames≡∏ n k ⟩
      ∏ k (λ i → q ^ n ∸ q ^ toℕ i)  ∎
```
