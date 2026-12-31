---
layout: default
file: "src/LinearAlgebra/Span.lagda.md"
title: "LinearAlgebra.Span module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Spans and linear independence

This is the `LinearAlgebra.Span` module of the agda-groups library.

The **span** of vectors `v₀, …, v_{k−1}` of `Fⁿ` is the set of their
combinations, and they are **linearly independent** when the only combination of
them that is 0 is the one with every coefficient 0.  Over a finite field both
are decided by a search of the `qᵏ` coefficient vectors, so the span is a
decidable subset of `Fⁿ`.

The count that the order of `GL_n(F)` rests on is here, as in the proof of
Rotman's Theorem 8.5: "we may choose `v_{i+1}` to be any vector not in
`⟨v₁, …, v_i⟩`, and so there are `q^m − q^i` candidates for `v_{i+1}`".  For
independent vectors, the map `c ↦ ∑ cᵢ vᵢ` is one to one, so it is a bijection
of `Fᵏ` with the span, which has `qᵏ` elements, and `qⁿ − qᵏ` vectors lie
outside it.  Independence is built one vector at a time: a vector outside the
span of independent vectors extends them to independent vectors, and every
independent list is so extended.  And `n` independent vectors of `Fⁿ` span it,
since their span has `qⁿ` elements.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module LinearAlgebra.Span where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Empty                   using  ( ⊥-elim )
open import Data.Nat.Base                using  ( ℕ ; _^_ ; _∸_ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ ; _×_
                                                ; ∃-syntax )
open import Data.Vec.Base                using  ( Vec ; _∷_ )
open import Function.Bundles             using  ( Inverse )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; _≢_ ; refl ; sym ; trans
                                                ; cong ; cong₂
                                                ; module ≡-Reasoning )
                                         renaming ( setoid to ≡-setoid )
open import Relation.Nullary.Decidable   using  ( Dec ; yes ; no ; _→?_ )
open import Relation.Unary               using  ( Pred ; _∉_ )


-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic          using  ( FinField )
open import Groups.Finite.Setoid  using  ( FiniteSetoid ; inverse⇒≡ )
open import Groups.Finite.Subset  using  ( DecSubset ; ∁ ; subsetoid
                                         ; module Counting )
open import LinearAlgebra.Basic   using  ( module Vectors )

open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; step-≡-⟨ ; step-≡-∣ ; _∎ )
open FiniteSetoid using ( any? ; all? )
```
-->

Everything below is over one field `𝔽`, the parameter of the module `Span`.

```agda
module Span (𝔽 : FinField) where
  open FinField 𝔽
    using ( q ; _*_ ; -_ ; _⁻¹ ; 0# ; 1# ; _≟_ ; 1≢0 ; +-identityˡ
          ; ⁻¹-inverseˡ ; +≡0⇒≡- ; -‿involutive ; -‿* )
  open Vectors 𝔽
    using ( Vector ; 0ᵛ ; _+ᵛ_ ; -ᵛ_ ; _·ᵛ_ ; _≟ᵛ_ ; +ᵛ-identityˡ
          ; +ᵛ-inverseˡ ; +ᵛ-inverseʳ ; ·ᵛ-distribˡ ; ·ᵛ-assoc ; ·ᵛ-identity
          ; ·ᵛ-zeroˡ ; ·ᵛ-zeroʳ ; -ᵛ-· ; +ᵛ≡0ᵛ⇒≡-ᵛ ; difference≡0ᵛ⇒≡
          ; combination ; combination-+ ; combination-· ; combination--ᵛ
          ; vectors )
```

#### The span, and independence

```agda
  -- v lies in the span of vs: some combination of them is v.
  InSpan : ∀ {k n} → Vec (Vector n) k → Pred (Vector n) 0ℓ
  InSpan {k} vs v = ∃[ c ] combination {k} c vs ≡ v

  -- Membership in the span is decided, by a search of Fᵏ.
  inSpan? : ∀ {k n} (vs : Vec (Vector n) k) (v : Vector n) → Dec (InSpan vs v)
  inSpan? {k} vs v = any? (vectors k) (λ { refl e → e })
                          (λ c → combination c vs ≟ᵛ v)

  -- The span as a decidable subset of Fⁿ.
  span : ∀ {k n} → Vec (Vector n) k → DecSubset (≡-setoid (Vector n)) 0ℓ
  span vs = record
    { set       = InSpan vs
    ; respects  = λ { refl x → x }
    ; decide    = inSpan? vs
    }

  -- vs are linearly independent.
  Independent : ∀ {k n} → Vec (Vector n) k → Type
  Independent {k} vs = ∀ c → combination {k} c vs ≡ 0ᵛ → c ≡ 0ᵛ

  -- Independence is decided, by a search of Fᵏ.
  independent? : ∀ {k n} (vs : Vec (Vector n) k) → Dec (Independent vs)
  independent? {k} vs =
    all? (vectors k) (λ { refl h → h })
         (λ c → (combination c vs ≟ᵛ 0ᵛ) →? (c ≟ᵛ 0ᵛ))
```

For independent vectors, two combinations are equal only when their
coefficients are: their difference is the combination of the difference
of the coefficients.

```agda
  -- Combinations of independent vectors are one to one.
  combination-injective : ∀ {k n} (vs : Vec (Vector n) k) → Independent vs
    → ∀ {c d} → combination c vs ≡ combination d vs → c ≡ d
  combination-injective vs ind {c} {d} e =
    difference≡0ᵛ⇒≡ c d (ind (c +ᵛ -ᵛ d) (begin
      combination (c +ᵛ -ᵛ d) vs
        ≡⟨ combination-+ c (-ᵛ d) vs ⟩
      combination c vs +ᵛ combination (-ᵛ d) vs
        ≡⟨ cong (_ +ᵛ_) (combination--ᵛ d vs) ⟩
      combination c vs +ᵛ -ᵛ combination d vs
        ≡⟨ cong (_+ᵛ -ᵛ combination d vs) e ⟩
      combination d vs +ᵛ -ᵛ combination d vs
        ≡⟨ +ᵛ-inverseʳ (combination d vs) ⟩
      0ᵛ  ∎))
```

#### The size of a span

The coefficients of a member of the span of independent vectors are unique, so
`c ↦ ∑ cᵢ vᵢ` is a bijection of `Fᵏ` with the span, and the span has `qᵏ`
elements.

```agda
  module _ {n : ℕ} where
    open Counting (vectors n) using ( ∣_∣ ; ∣∁P∣≡n∸∣P∣ ; ∣P∣≡n⇒∈P )
                              renaming ( finite to finiteˢ )

    -- Fᵏ and the span of k independent vectors are in bijection.
    combination↔span : ∀ {k} (vs : Vec (Vector n) k) → Independent vs
      → Inverse (≡-setoid (Vector k)) (subsetoid (span vs))
    combination↔span vs ind = record
      { to         = λ c → combination c vs , c , refl
      ; from       = λ u → proj₁ (proj₂ u)
      ; to-cong    = λ { refl → refl }
      ; from-cong  = λ {u} {u′} e → combination-injective vs ind
                       (trans  (proj₂ (proj₂ u))
                               (trans e (sym (proj₂ (proj₂ u′)))))
      ; inverse    = (λ {u} {c} e → trans  (cong (λ d → combination d vs) e)
                                           (proj₂ (proj₂ u)))
                     , λ {c} {u} e → combination-injective vs ind
                         (trans (proj₂ (proj₂ u)) e)
      }

    -- The span of k independent vectors has qᵏ elements ...
    ∣span∣ : ∀ {k} (vs : Vec (Vector n) k) → Independent vs
      → ∣ span vs ∣ ≡ q ^ k
    ∣span∣ {k} vs ind =
      sym (inverse⇒≡ (vectors k) (finiteˢ (span vs))
                     (combination↔span vs ind))

    -- ... so qⁿ − qᵏ vectors lie outside it.
    ∣∁span∣ : ∀ {k} (vs : Vec (Vector n) k) → Independent vs
      → ∣ ∁ (span vs) ∣ ≡ q ^ n ∸ q ^ k
    ∣∁span∣ vs ind =
      trans (∣∁P∣≡n∸∣P∣ (span vs)) (cong (q ^ n ∸_) (∣span∣ vs ind))

    -- n independent vectors span Fⁿ.
    spans : (vs : Vec (Vector n) n) → Independent vs → ∀ v → InSpan vs v
    spans vs ind = ∣P∣≡n⇒∈P (span vs) (∣span∣ vs ind)
```

#### Independence one vector at a time

If `c₀ v + ∑ cᵢ vᵢ = 0` with the `vᵢ` independent and `v` outside their span,
then `c₀ = 0`, since otherwise `v = ∑ (−c₀⁻¹ cᵢ) vᵢ`; and then every `cᵢ` is 0.
Conversely, the `vᵢ` of an independent list `v, v₀, …` are independent, with the
coefficient 0 at `v`, and `v` is outside their span, since `v = ∑ cᵢ vᵢ` gives
the combination with coefficients `−1, c₀, …` that is 0.

```agda
    private
      -- If c v + w = 0ᵛ with c ≠ 0, then v = (− c⁻¹) w.
      solve-for : ∀ c (v w : Vector n) → c ≢ 0# → c ·ᵛ v +ᵛ w ≡ 0ᵛ
        → v ≡ (- c ⁻¹) ·ᵛ w
      solve-for c v w c≢0 e = begin
        v                          ≡⟨ ·ᵛ-identity v ⟨
        1# ·ᵛ v                    ≡⟨ cong (_·ᵛ v) (⁻¹-inverseˡ c c≢0) ⟨
        (c ⁻¹ * c) ·ᵛ v            ≡⟨ ·ᵛ-assoc (c ⁻¹) c v ⟩
        c ⁻¹ ·ᵛ c ·ᵛ v
          ≡⟨ +ᵛ≡0ᵛ⇒≡-ᵛ (c ⁻¹ ·ᵛ c ·ᵛ v) (c ⁻¹ ·ᵛ w) (begin
            c ⁻¹ ·ᵛ c ·ᵛ v +ᵛ c ⁻¹ ·ᵛ w  ≡⟨ ·ᵛ-distribˡ (c ⁻¹) (c ·ᵛ v) w ⟨
            c ⁻¹ ·ᵛ (c ·ᵛ v +ᵛ w)        ≡⟨ cong (c ⁻¹ ·ᵛ_) e ⟩
            c ⁻¹ ·ᵛ 0ᵛ                   ≡⟨ ·ᵛ-zeroʳ (c ⁻¹) ⟩
            0ᵛ                           ∎) ⟩
        -ᵛ (c ⁻¹ ·ᵛ w)             ≡⟨ -ᵛ-· (c ⁻¹ ·ᵛ w) ⟩
        (- 1#) ·ᵛ c ⁻¹ ·ᵛ w        ≡⟨ ·ᵛ-assoc (- 1#) (c ⁻¹) w ⟨
        ((- 1#) * c ⁻¹) ·ᵛ w       ≡⟨ cong (_·ᵛ w) (-‿* (c ⁻¹)) ⟨
        (- c ⁻¹) ·ᵛ w              ∎

    -- A vector outside the span of independent vectors extends them ...
    independent-∷ : ∀ {k} (vs : Vec (Vector n) k) (v : Vector n)
      → Independent vs → v ∉ InSpan vs → Independent (v ∷ vs)
    independent-∷ vs v ind v∉ (c ∷ cs) e with c ≟ 0#
    ... | yes refl = cong₂ _∷_ refl (ind cs (begin
          combination cs vs         ≡⟨ +ᵛ-identityˡ (combination cs vs) ⟨
          0ᵛ +ᵛ combination cs vs
            ≡⟨ cong (_+ᵛ combination cs vs) (·ᵛ-zeroˡ v) ⟨
          0# ·ᵛ v +ᵛ combination cs vs  ≡⟨ e ⟩
          0ᵛ                        ∎))
    ... | no c≢0 = ⊥-elim (v∉ ((- c ⁻¹) ·ᵛ cs ,
          trans (combination-· (- c ⁻¹) cs vs)
                (sym (solve-for c v (combination cs vs) c≢0 e))))

    -- ... and every independent list is one so extended.
    independent-∷⁻ : ∀ {k} (vs : Vec (Vector n) k) (v : Vector n)
      → Independent (v ∷ vs) → Independent vs × v ∉ InSpan vs
    independent-∷⁻ vs v ind = tail-independent , outside
      where
      tail-independent : Independent vs
      tail-independent cs e = cong (λ { (_ ∷ d) → d }) (ind (0# ∷ cs) (begin
        0# ·ᵛ v +ᵛ combination cs vs  ≡⟨ cong₂ _+ᵛ_ (·ᵛ-zeroˡ v) e ⟩
        0ᵛ +ᵛ 0ᵛ                       ≡⟨ +ᵛ-identityˡ 0ᵛ ⟩
        0ᵛ                             ∎))

      outside : v ∉ InSpan vs
      outside (cs , e) = 1≢0 (begin
        1#           ≡⟨ -‿involutive 1# ⟨
        - (- 1#)
          ≡⟨ cong -_ (cong (λ { (d ∷ _) → d }) (ind ((- 1#) ∷ cs) (begin
            (- 1#) ·ᵛ v +ᵛ combination cs vs  ≡⟨ cong₂ _+ᵛ_ (-ᵛ-· v) (sym e) ⟨
            -ᵛ v +ᵛ v                         ≡⟨ +ᵛ-inverseˡ v ⟩
            0ᵛ                                ∎))) ⟩
        - 0#         ≡⟨ +≡0⇒≡- 0# 0# (+-identityˡ 0#) ⟨
        0#           ∎)
```
