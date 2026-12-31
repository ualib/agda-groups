---
layout: default
file: "src/Groups/Linear/GL.lagda.md"
title: "Groups.Linear.GL module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### The order of GL_n(F), and its actions

This is the `Groups.Linear.GL` module of the agda-groups library.

It holds the theorems of the general linear group `GL_n(F)` over a field `F` of
`q` elements, as follows:

+  **The order formula** (Rotman, Theorem 8.5:
   "`|GL(m, q)| = (q^m − 1)(q^m − q) ⋯ (q^m − q^{m−1})`"; Wilson, § 3.3.1,
   (3.1); Rose, 2.16; Isaacs, § 7A, p. 204).  Rotman proves it by a bijection of
   `GL(V)` with the ordered bases, and by counting them: "there are `q^m − 1`
   candidates for `v₁` (the zero vector is not a candidate)", and "there are
   `q^m − q^i` candidates for `v_{i+1}`" (pp. 219 to 220).  Here `GL_n(F)` is
   enumerated by its rows, which are an ordered basis (`Groups.Linear.Basic`),
   so its order is the number of ordered bases (`LinearAlgebra.Bases`), whose
   count is the product.
+  **The textbook's count**: the invertible matrices among the `q^(n²)`
   matrices, decided by the determinant, number the same, since a finite setoid
   has one size (`∣invertible∣`).
+  **The regular action on ordered bases**: `GL_n(F)` acts on the ordered bases
   by `b · g = b g`, row by row, and regularly, since an element is determined
   by the image of a basis, which may be any basis (Rose, 2.16: "for any base
   `w₁, …, wₙ` of `V` there is a unique linear map `θ : V → V` such that
   `vᵢθ = wᵢ` for `i = 1, …, n`"; Aschbacher's (13.1)(2) takes "the unique
   element of `GL(V)` with `xᵢh = yᵢ`" as given).
+  **The action on the nonzero vectors**, `v · g = v g`, which is transitive
   (Dixon and Mortimer, § 2.8, p. 56: `GL_d(F)` on `F^d` "has two orbits, namely
   `{0}`, and the set `Ω = F^d \ {0}` of nonzero vectors"; Rotman, Theorem 9.28:
   "`V# = V − {0}` is a transitive `GL(V)`-set").  A nonzero vector `v` is the
   first row of an invertible matrix: with `vᵣ ≠ 0`, put `v` in place of row `r`
   of `I` and exchange rows 0 and `r`, which leaves a matrix of determinant
   `± vᵣ`.  So the stabilizer of the first standard vector `e₀` has order
   `|GL_n(F)| / (qⁿ − 1)`, by the orbit-stabilizer theorem.
+  **The action on the points**, the nonzero vectors up to nonzero scalars (the
   1-dimensional subspaces), of which there are `(qⁿ − 1)/(q − 1)` (Isaacs,
   Lemma 8.29: "of degree `(q^n − 1)/(q − 1)`"), each holding `q − 1` nonzero
   vectors; it is transitive, since the action on vectors is, and the stabilizer
   of a point has order `|GL_n(F)| (q − 1)/(qⁿ − 1)`.  No book states these
   orders of stabilizers for every `n`; they are the orbit-stabilizer theorem's.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Linear.GL where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Empty                  using  ( ⊥ )
open import Data.Fin.Base               using  ( Fin ; zero ; suc ; toℕ )
open import Data.Fin.Properties         using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.Nat.Base               using  ( ℕ ; zero ; suc ; _∸_ ; _^_
                                               ; NonZero )
open import Data.Product.Base           using  ( _,_ ; proj₁ ; proj₂
                                               ; ∃-syntax )
open import Data.Vec.Base               using  ( Vec ; lookup ; tabulate )
open import Data.Vec.Properties         using  ( tabulate-cong ; tabulate∘lookup
                                               ; lookup∘tabulate )
open import Function.Bundles            using  ( Equivalence ; Inverse )
open import Level                       using  ( 0ℓ )
open import Relation.Binary.Bundles     using  ( Setoid )
open import Relation.Binary.Definitions using  ( Decidable )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; _≢_ ; refl ; sym ; trans
                                               ; cong ; cong₂
                                               ; module ≡-Reasoning )
                                        renaming ( setoid to ≡-setoid )
open import Relation.Nullary.Decidable  using  ( Dec ; yes ; no )
open import Relation.Unary              using  ( _∈_ )

import Data.Nat.Base as Nat
import Data.Nat.Properties as Natₚ
import Data.Fin.Properties as Finₚ
import Data.Vec.Properties
import Relation.Binary.Construct.On as On

-- Imports from agda-algebras --------------------------------------------------
open import Overture.Relations                    using  ()
                                                  renaming ( Equivalence
                                                             to EquivalenceRel )

-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic                  using  ( FinField )
open import Groups.Finite.Group           using  ( FiniteGroup )
open import Groups.Finite.Setoid          using  ( FiniteSetoid
                                                 ; inverse⇒≡ )
open import Groups.Finite.Subset          using  ( DecSubset ; ∁ ; subsetoid
                                                 ; module Counting )
open import Groups.Finite.Sum             using  ( ∣P∣≡∑ ; ∑-unique
                                                 ; module Partition )
open import Groups.Linear.Basic           using  ( module GeneralLinear )
open import Groups.Permutations.Actions   using  ( Action )
open import Groups.Permutations.Orbits    using  ( module OrbitsBy
                                                ; transitive⇒order )
open import Groups.Subgroups.Basic        using  ( module Subgroups )
open import Groups.Subgroups.Cosets       using  ( module Cosets )
open import LinearAlgebra.Basic           using  ( module Vectors )
open import LinearAlgebra.Bases           using  ( ∏ ; module Bases )
open import LinearAlgebra.Determinant     using  ( module Determinant )
open import LinearAlgebra.Matrices        using  ( module Matrices )

open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; step-≡-⟨ ; step-≡-∣ ; _∎ )
open FiniteSetoid using ( size ; enum )
open GeneralLinear using ( GL )
```
-->

Everything below is over one field `𝔽`, the parameter of the module `GLTheory`.

```agda
module GLTheory (𝔽 : FinField) where
  open FinField 𝔽        using  ( q ; _*_ ; -_ ; 0# ; 1# ; ⁻¹-inverseˡ
                                ; -‿involutive ; +≡0⇒≡- ; +-identityˡ
                                ; *-assoc ; Unit ; unitSetoid ; units
                                ; ∣units∣ )
                         renaming ( _⁻¹ to _⁻¹ᶠ )
  open Vectors 𝔽         using  ( Vector ; 0ᵛ ; _≟ᵛ_ ; _·ᵛ_ ; vectors ; e
                                ; ·ᵛ-identity ; ·ᵛ-assoc ; ·ᵛ-zeroˡ ; ·ᵛ-zeroʳ
                                ; combination-· )
  open Matrices 𝔽        using  ( Matrix ; matrices ; _·_ ; _*ᵥ_ ; I ; *ᵥ-·
                                ; *ᵥ-I ; e-*ᵥ ; ·-assoc ; ·-identityˡ
                                ; ·-identityʳ ; toMatrix
                                ; entries-toMatrix ; Iᶠ )
  open Bases 𝔽           using  ( Frame ; frameSetoid ; frames ; ∣frames∣
                                ; #frames≡∏ )
  open Determinant 𝔽     using  ( det ; detᶠ ; detᶠ-cong ; invertible
                                ; Invertible ; invertible⇔det≢0 ; _[_]≔_
                                ; swapRows ; ≔-at ; ≔-other ; ≔-≔ ; ≔-self
                                ; isAlternatingMultilinear ; module Forms
                                ; nonzero-entry ; _≟ᴹ_ ; detᶠ-I≔ )
  open GeneralLinear 𝔽   using  ( GLElement ; glElement ; matrix ; inverse
                                ; matrix·inverse ; inverse·matrix
                                ; glSetoid ; _∙_ ; _⁻¹ ; glFinite
                                ; toFrame ; fromFrame )
```

#### The order formula, and the textbook's count

```agda
  -- The order of GL_n(F) (Rotman, Theorem 8.5).
  order-GL : ∀ n
    → FiniteGroup.order (GL 𝔽 n)
      ≡ ∏ n (λ i → FinField.q 𝔽 ^ n ∸ FinField.q 𝔽 ^ toℕ i)
  order-GL n = trans (∣frames∣ n n) (#frames≡∏ n n)

  -- The invertible matrices and GL_n(F) are in bijection ...
  invertible↔GL : ∀ n → Inverse (subsetoid (invertible n)) (glSetoid {n})
  invertible↔GL n = record
    { to         = λ (A , B , AB , BA) → glElement A B AB BA
    ; from       = λ g → matrix g , inverse g , matrix·inverse g ,
                         inverse·matrix g
    ; to-cong    = λ e → e
    ; from-cong  = λ e → e
    ; inverse    = (λ e → e) , (λ e → e)
    }

  -- ... so they number |GL_n(F)|.
  ∣invertible∣ : ∀ n
    → Counting.∣_∣ (Matrices.matrices 𝔽 n) (Determinant.invertible 𝔽 n)
      ≡ FiniteGroup.order (GL 𝔽 n)
  ∣invertible∣ n =
    inverse⇒≡  (Counting.finite (matrices n) (invertible n))
               (glFinite n)
               (invertible↔GL n)
```

#### The regular action on ordered bases

```agda
  module _ {n : ℕ} where
    -- GL_n(F) acts on the ordered bases, row by row.
    onBases : Action (GL 𝔽 n) (frameSetoid n n)
    onBases = record
      { _·_     = λ b g → toFrame (fromFrame b ∙ g)
      ; ·-cong  = cong₂ _·_
      ; ·-ε     = λ b → ·-identityʳ (proj₁ b)
      ; ·-∙     = λ b g h → sym (·-assoc (proj₁ b) (matrix g) (matrix h))
      }

    open OrbitsBy onBases (frames n n) (λ b c → proj₁ b ≟ᴹ proj₁ c)
      using ( Regular ) renaming ( stabilizer to stabilizerᵇ )

    private
      -- B⁻¹ B = I, for the matrix B of an ordered basis.
      B⁻¹B : (b : Frame n n) → inverse (fromFrame b) · proj₁ b ≡ I
      B⁻¹B b = inverse·matrix (fromFrame b)

    -- The action is regular (Rose, 2.16; Aschbacher (13.1)(2)).
    onBases-regular : Regular
    onBases-regular = transitive , free
      where
      transitive : ∀ b c → ∃[ g ] proj₁ b · matrix g ≡ proj₁ c
      transitive b c = fromFrame b ⁻¹ ∙ fromFrame c , (begin
        proj₁ b · (inverse (fromFrame b) · proj₁ c)
          ≡⟨ ·-assoc (proj₁ b) _ (proj₁ c) ⟨
        (proj₁ b · inverse (fromFrame b)) · proj₁ c
          ≡⟨ cong (_· proj₁ c) (matrix·inverse (fromFrame b)) ⟩
        I · proj₁ c
          ≡⟨ ·-identityˡ (proj₁ c) ⟩
        proj₁ c  ∎)

      free : ∀ b {g} → proj₁ b · matrix g ≡ proj₁ b → matrix g ≡ I
      free b {g} bg≡b = begin
        matrix g
          ≡⟨ ·-identityˡ (matrix g) ⟨
        I · matrix g
          ≡⟨ cong (_· matrix g) (B⁻¹B b) ⟨
        (inverse (fromFrame b) · proj₁ b) · matrix g
          ≡⟨ ·-assoc _ (proj₁ b) (matrix g) ⟩
        inverse (fromFrame b) · (proj₁ b · matrix g)
          ≡⟨ cong (inverse (fromFrame b) ·_) bg≡b ⟩
        inverse (fromFrame b) · proj₁ b
          ≡⟨ B⁻¹B b ⟩
        I  ∎
```

#### The action on the nonzero vectors

```agda
  module _ (n : ℕ) where
    -- The subset {0ᵛ} of Fⁿ ...
    zeroᵛ : DecSubset (≡-setoid (Vector n)) 0ℓ
    zeroᵛ = record
      { set       = _≡ 0ᵛ
      ; respects  = λ { refl e → e }
      ; decide    = _≟ᵛ 0ᵛ
      }

    -- ... and its complement, the nonzero vectors.
    nonzeroᵛ : DecSubset (≡-setoid (Vector n)) 0ℓ
    nonzeroᵛ = ∁ zeroᵛ

    -- The nonzero vectors, compared as vectors.
    vectorSetoid : Setoid 0ℓ 0ℓ
    vectorSetoid = subsetoid nonzeroᵛ

    -- They are a finite setoid ...
    nonzeroFinite : FiniteSetoid vectorSetoid
    nonzeroFinite = Counting.finite (vectors n) nonzeroᵛ

    -- ... of qⁿ − 1 vectors.
    ∣nonzero∣ : size nonzeroFinite ≡ q ^ n ∸ 1
    ∣nonzero∣ =
      trans  (∣∁P∣≡n∸∣P∣ zeroᵛ)
             (cong  (q ^ n ∸_)
                    (trans  (∣P∣≡∑ (vectors n) zeroᵛ)
                            (∑-unique  (vectors n) 0ᵛ
                                       (λ i → enum (vectors n) i ≟ᵛ 0ᵛ))))
      where open Counting (vectors n) using ( ∣∁P∣≡n∸∣P∣ )

    -- Equality of nonzero vectors is decided.
    _≟ⁿᶻ_ : Decidable (Setoid._≈_ vectorSetoid)
    u ≟ⁿᶻ v = proj₁ u ≟ᵛ proj₁ v

    -- A nonzero vector times an element of GL_n(F) is nonzero.
    *ᵥ-≢0 : (v : Vector n) (g : GLElement n) → v ∈ DecSubset.set nonzeroᵛ
      → v *ᵥ matrix g ∈ DecSubset.set nonzeroᵛ
    *ᵥ-≢0 v g v≢0 vg≡0 = v≢0 (begin
      v                                ≡⟨ *ᵥ-I v ⟨
      v *ᵥ I                           ≡⟨ cong (v *ᵥ_) (matrix·inverse g) ⟨
      v *ᵥ (matrix g · inverse g)      ≡⟨ *ᵥ-· v (matrix g) (inverse g) ⟨
      (v *ᵥ matrix g) *ᵥ inverse g     ≡⟨ cong (_*ᵥ inverse g) vg≡0 ⟩
      0ᵛ *ᵥ inverse g                  ≡⟨ Vectors.combination-0ᵛ 𝔽 (inverse g) ⟩
      0ᵛ                               ∎)

    -- GL_n(F) acts on the nonzero vectors, v · g = v g.
    onVectors : Action (GL 𝔽 n) vectorSetoid
    onVectors = record
      { _·_     = λ (v , v≢0) g → v *ᵥ matrix g , *ᵥ-≢0 v g v≢0
      ; ·-cong  = cong₂ _*ᵥ_
      ; ·-ε     = λ (v , _) → *ᵥ-I v
      ; ·-∙     = λ (v , _) g h → sym (*ᵥ-· v (matrix g) (matrix h))
      }

```

A nonzero vector `v` is the first row of an element of `GL_n(F)`: with `vᵣ ≠ 0`,
the matrix `I` with `v` put in at row `r` has determinant `vᵣ`, and exchanging
its rows 0 and `r` leaves determinant `± vᵣ` and `v` as row 0.

```agda
  private
    -- − x ≠ 0 when x ≠ 0.
    neg-≢0 : ∀ x → x ≢ 0# → - x ≢ 0#
    neg-≢0 x x≢0 e =
      x≢0 (trans  (sym (-‿involutive x))
                  (trans (cong -_ e) (sym (+≡0⇒≡- 0# 0# (+-identityˡ 0#)))))

  -- The element of GL_n(F) whose first row is the nonzero vector v.
  firstRow : ∀ {n} (v : Vector (suc n)) → v ∈ DecSubset.set (nonzeroᵛ (suc n))
    → ∃[ g ] (e zero *ᵥ matrix g ≡ v)
  firstRow {n} v v≢0 with nonzero-entry v v≢0
  ... | r , vr≢0 = g , row0
    where
    X : Fin (suc n) → Fin (suc n) → Fin q
    X = Iᶠ [ r ]≔ lookup v

    Mᶠ : Fin (suc n) → Fin (suc n) → Fin q
    Mᶠ = swapRows zero r X

    M : Matrix (suc n)
    M = toMatrix Mᶠ

    -- Row 0 of Mᶠ is v.
    Mᶠ-row0 : ∀ k → Mᶠ zero k ≡ lookup v k
    Mᶠ-row0 k with r ≟ᶠ zero
    ... | yes refl  =
      trans  (≔-at (X [ zero ]≔ X zero) zero (X zero) k)
             (≔-at Iᶠ zero (lookup v) k)
    ... | no r≢0    =
      trans  (≔-other (X [ zero ]≔ X r) (X zero) (λ e → r≢0 (sym e)) k)
             (trans (≔-at X zero (X r) k) (≔-at Iᶠ r (lookup v) k))

    -- Its determinant is ± vᵣ, so not 0.
    detM : det M ≡ detᶠ Mᶠ
    detM = detᶠ-cong (entries-toMatrix Mᶠ)

    det≢0 : det M ≢ 0#
    det≢0 e = case (r ≟ᶠ zero)
      where
      case : Dec (r ≡ zero) → ⊥
      case (yes refl) = vr≢0 (begin
        lookup v zero  ≡⟨ detᶠ-I≔ zero (lookup v) ⟨
        detᶠ X
          ≡⟨ detᶠ-cong (λ i j → trans (≔-≔ X zero (X zero) (X zero) i j)
                                      (≔-self X zero i j)) ⟨
        detᶠ Mᶠ        ≡⟨ detM ⟨
        det M          ≡⟨ e ⟩
        0#             ∎)
      case (no r≢0) = neg-≢0 (lookup v r) vr≢0 (begin
        - lookup v r   ≡⟨ cong -_ (detᶠ-I≔ r (lookup v)) ⟨
        - detᶠ X
          ≡⟨ Forms.swap detᶠ isAlternatingMultilinear X zero r
                        (λ e → r≢0 (sym e)) ⟨
        detᶠ Mᶠ        ≡⟨ detM ⟨
        det M          ≡⟨ e ⟩
        0#             ∎)

    inv : Invertible M
    inv = Equivalence.from (invertible⇔det≢0 M) det≢0

    g : GLElement (suc n)
    g = glElement M (proj₁ inv) (proj₁ (proj₂ inv)) (proj₂ (proj₂ inv))

    row0 : e zero *ᵥ matrix g ≡ v
    row0 = begin
      e zero *ᵥ M                    ≡⟨ e-*ᵥ zero M ⟩
      lookup M zero
        ≡⟨ lookup∘tabulate (λ i → tabulate (Mᶠ i)) zero ⟩
      tabulate (Mᶠ zero)             ≡⟨ tabulate-cong Mᶠ-row0 ⟩
      tabulate (lookup v)            ≡⟨ tabulate∘lookup v ⟩
      v                              ∎
```

So `GL_n(F)`, `n ≥ 1`, carries every nonzero vector to every other: `u = e₀ g_u`
and `v = e₀ g_v` give `u (g_u⁻¹ g_v) = v`.  The orders of the stabilizers are
the orbit-stabilizer theorem's, through `Groups.Permutations.Orbits`'
`transitive⇒order`.

These theorems, and those of `Groups.Linear.SL`, are stated over `n` with an
instance of `NonZero n`, as agda-stdlib states such lemmas, and their types name
`GL_n(F)`, the nonzero vectors, their action and their points by the names that
declare them, `GL 𝔽 n` (the module `GeneralLinear` opened without its parameter,
so that `GL` is the original, not a copy) and `GLTheory`'s and this module's
names.  So a statement of one at a concrete field and size, with
`GeneralLinear.GL 𝔽 2` or `GL 𝔽 2`, has the theorem's type, and costs nothing;
spelled through a copy, as `module L = GeneralLinear 𝔽` and `L.GL 2` make, Agda
compares the two by counting (ADR 0003, § 6; agda-algebras issue 654).

```agda
module GLActions (𝔽 : FinField) where
  open Vectors 𝔽         using  ( Vector ; e )
  open Matrices 𝔽        using  ( _*ᵥ_ ; _·_ ; I ; *ᵥ-· ; *ᵥ-I )
  open GeneralLinear 𝔽   using  ( matrix ; inverse ; _∙_ ; ε ; _⁻¹ )
  open GLTheory 𝔽        using  ( firstRow ; ∣nonzero∣ ; *ᵥ-≢0 )
  open GLTheory          using  ( vectorSetoid ; nonzeroFinite ; _≟ⁿᶻ_
                                ; onVectors )

  -- The first standard vector, nonzero.
  e₀ : ∀ n .⦃ _ : NonZero n ⦄ → Setoid.Carrier (vectorSetoid 𝔽 n)
  e₀ (suc n) =
    e zero , λ e₀≡0 → FinField.1≢0 𝔽 (cong (λ v → lookup v zero) e₀≡0)

  -- GL_n(F) is transitive on the nonzero vectors (Dixon and Mortimer,
  -- § 2.8; Rotman, Theorem 9.28).
  onVectors-transitive : ∀ n .⦃ _ : NonZero n ⦄
    → OrbitsBy.Transitive (onVectors 𝔽 n) (nonzeroFinite 𝔽 n) (_≟ⁿᶻ_ 𝔽 n)
  onVectors-transitive (suc n) (u , u≢0) (v , v≢0) = gu ⁻¹ ∙ gv , (begin
    u *ᵥ (inverse gu · matrix gv)      ≡⟨ *ᵥ-· u (inverse gu) (matrix gv) ⟨
    (u *ᵥ inverse gu) *ᵥ matrix gv
      ≡⟨ cong (_*ᵥ matrix gv)
              (Action.·-move (onVectors 𝔽 (suc n))
                             {x = e₀ (suc n)} {y = u , u≢0} gu
                             (proj₂ (firstRow u u≢0))) ⟨
    e zero *ᵥ matrix gv                ≡⟨ proj₂ (firstRow v v≢0) ⟩
    v                                  ∎)
    where
    gu = proj₁ (firstRow u u≢0)
    gv = proj₁ (firstRow v v≢0)

  -- So |GL_n(F)| = (qⁿ − 1) |G_{e₀}|.
  order≡∣orbit∣*∣stabilizer∣ : ∀ n .⦃ _ : NonZero n ⦄
    → FiniteGroup.order (GL 𝔽 n)
      ≡ (FinField.q 𝔽 ^ n ∸ 1) Nat.* Subgroups.∣_∣ (GL 𝔽 n)
          (OrbitsBy.stabilizer (onVectors 𝔽 n) (nonzeroFinite 𝔽 n)
                               (_≟ⁿᶻ_ 𝔽 n) (e₀ n))
  order≡∣orbit∣*∣stabilizer∣ n =
    trans (transitive⇒order (onVectors 𝔽 n) (nonzeroFinite 𝔽 n) (_≟ⁿᶻ_ 𝔽 n)
                            (onVectors-transitive n) (e₀ n))
          (cong (Nat._* ∣S∣) (∣nonzero∣ n))
    where
    ∣S∣ = Subgroups.∣_∣ (GL 𝔽 n)
            (OrbitsBy.stabilizer (onVectors 𝔽 n) (nonzeroFinite 𝔽 n)
                                 (_≟ⁿᶻ_ 𝔽 n) (e₀ n))
```

#### The action on the points

Two nonzero vectors span the same point when one is a multiple of the other; the
multiplier is then nonzero, so the relation is an equivalence, decided by a
search of `F`.  Its classes are the points, and each holds the `q − 1` nonzero
multiples of one vector, so there are `(qⁿ − 1)/(q − 1)` points.  The action on
vectors respects it, and so acts on the points, transitively.

```agda
  module _ (n : ℕ) where
    open FinField 𝔽 using ( q ; _*_ ; 0# ; 1# ; ⁻¹-inverseˡ ; ⁻¹-inverseʳ
                          ; *-identityʳ ; *-assoc ; Unit ; unitSetoid
                          ; units ; ∣units∣ )
                    renaming ( _⁻¹ to _⁻¹ᶠ )
    open Vectors 𝔽 using ( 0ᵛ ; _≟ᵛ_ ; _·ᵛ_ ; ·ᵛ-identity ; ·ᵛ-assoc ; ·ᵛ-zeroˡ
                         ; ·ᵛ-zeroʳ ; combination-· )
    open Determinant 𝔽 using ( nonzero-entry )

    private
      -- The nonzero vectors of Fⁿ.
      V : Type
      V = Setoid.Carrier (vectorSetoid 𝔽 n)

      -- The multiplier of a nonzero multiple is nonzero ...
      scalar≢0 : ∀ {u v : Vector n} c → v ≢ 0ᵛ → v ≡ c ·ᵛ u → c ≢ 0#
      scalar≢0 {u} c v≢0 e c≡0 =
        v≢0 (trans e (trans (cong (_·ᵛ u) c≡0) (·ᵛ-zeroˡ u)))

      -- ... and a nonzero multiple of a nonzero vector is nonzero.
      multiple≢0 : ∀ {u : Vector n} c → c ≢ 0# → u ≢ 0ᵛ → c ·ᵛ u ≢ 0ᵛ
      multiple≢0 {u} c c≢0 u≢0 cu≡0 = u≢0 (begin
        u                      ≡⟨ ·ᵛ-identity u ⟨
        1# ·ᵛ u                ≡⟨ cong (_·ᵛ u) (⁻¹-inverseˡ c c≢0) ⟨
        (c ⁻¹ᶠ * c) ·ᵛ u       ≡⟨ ·ᵛ-assoc (c ⁻¹ᶠ) c u ⟩
        c ⁻¹ᶠ ·ᵛ (c ·ᵛ u)      ≡⟨ cong (c ⁻¹ᶠ ·ᵛ_) cu≡0 ⟩
        c ⁻¹ᶠ ·ᵛ 0ᵛ            ≡⟨ ·ᵛ-zeroʳ (c ⁻¹ᶠ) ⟩
        0ᵛ                     ∎)

      -- Multiples of a nonzero vector determine their multipliers.
      ·ᵛ-cancel : ∀ {u : Vector n} {c d} → u ≢ 0ᵛ → c ·ᵛ u ≡ d ·ᵛ u → c ≡ d
      ·ᵛ-cancel {u} {c} {d} u≢0 e with nonzero-entry u u≢0
      ... | r , ur≢0 = begin
        c                          ≡⟨ *-identityʳ c ⟨
        c * 1#
          ≡⟨ cong (c *_) (⁻¹-inverseʳ (lookup u r) ur≢0) ⟨
        c * (lookup u r * lookup u r ⁻¹ᶠ)  ≡⟨ *-assoc c _ _ ⟨
        (c * lookup u r) * lookup u r ⁻¹ᶠ  ≡⟨ cong (_* lookup u r ⁻¹ᶠ) entry ⟩
        (d * lookup u r) * lookup u r ⁻¹ᶠ  ≡⟨ *-assoc d _ _ ⟩
        d * (lookup u r * lookup u r ⁻¹ᶠ)
          ≡⟨ cong (d *_) (⁻¹-inverseʳ (lookup u r) ur≢0) ⟩
        d * 1#                     ≡⟨ *-identityʳ d ⟩
        d                          ∎
        where
        entry : c * lookup u r ≡ d * lookup u r
        entry = trans  (sym (Data.Vec.Properties.lookup-map r (c *_) u))
                       (trans (cong (λ w → lookup w r) e)
                              (Data.Vec.Properties.lookup-map r (d *_) u))

    -- u and v span the same point.
    SamePoint : V → V → Type
    SamePoint (u , _) (v , _) = ∃[ c ] (v ≡ c ·ᵛ u)

    -- It is an equivalence ...
    samePoint-equivalence : EquivalenceRel V {0ℓ}
    samePoint-equivalence = SamePoint , record
      { refl   = λ {u} → 1# , sym (·ᵛ-identity (proj₁ u))
      ; sym    = λ { {u , _} {v , v≢0} (c , e) → c ⁻¹ᶠ , (begin
          u                     ≡⟨ ·ᵛ-identity u ⟨
          1# ·ᵛ u
            ≡⟨ cong (_·ᵛ u) (⁻¹-inverseˡ c (scalar≢0 c v≢0 e)) ⟨
          (c ⁻¹ᶠ * c) ·ᵛ u      ≡⟨ ·ᵛ-assoc (c ⁻¹ᶠ) c u ⟩
          c ⁻¹ᶠ ·ᵛ (c ·ᵛ u)     ≡⟨ cong (c ⁻¹ᶠ ·ᵛ_) e ⟨
          c ⁻¹ᶠ ·ᵛ v            ∎) }
      ; trans  = λ { {u , _} (c , e) (d , e′) →
          d * c , trans e′ (trans (cong (d ·ᵛ_) e) (sym (·ᵛ-assoc d c u))) }
      }

    -- ... decided by a search of F ...
    samePoint? : Decidable SamePoint
    samePoint? (u , _) (v , _) = Finₚ.any? (λ c → v ≟ᵛ c ·ᵛ u)

    -- ... and coarser than equality.
    ≈⇒samePoint : ∀ u v → Setoid._≈_ (vectorSetoid 𝔽 n) u v → SamePoint u v
    ≈⇒samePoint (u , _) _ e = 1# , trans (sym e) (sym (·ᵛ-identity u))

    private
      module P = Partition (nonzeroFinite 𝔽 n) samePoint-equivalence samePoint?
                           (λ {u} {v} → ≈⇒samePoint u v)

    -- The points: the nonzero vectors up to nonzero scalars.
    pointSetoid : Setoid 0ℓ 0ℓ
    pointSetoid = P.classSetoid

    points : FiniteSetoid pointSetoid
    points = P.classes

    private
      -- The nonzero multiples of u and the units of F are in bijection.
      multiples : (u : V) → Inverse unitSetoid (subsetoid (P.class u))
      multiples (u , u≢0) = record
        { to         = λ (c , c≢0) → (c ·ᵛ u , multiple≢0 c c≢0 u≢0) , c , refl
        ; from       = λ ((v , v≢0) , c , e) → c , scalar≢0 c v≢0 e
        ; to-cong    = cong (_·ᵛ u)
        ; from-cong  = λ { {(_ , c , e)} {(_ , c′ , e′)} v≡v′ →
                           ·ᵛ-cancel u≢0 (trans (sym e) (trans v≡v′ e′)) }
        ; inverse    = (λ { {(_ , c , e)} {d} d≡c →
                           trans (cong (_·ᵛ u) d≡c) (sym e) })
                       , λ { {c} {(_ , d , e)} v≡cu →
                           ·ᵛ-cancel u≢0 (trans (sym e) v≡cu) }
        }

      -- Each point holds q − 1 nonzero vectors.
      class-size : ∀ u → Counting.∣_∣ (nonzeroFinite 𝔽 n) (P.class u) ≡ q ∸ 1
      class-size u =
        trans  (sym (inverse⇒≡ (FiniteGroup.finite units)
                               (Counting.finite (nonzeroFinite 𝔽 n) (P.class u))
                               (multiples u)))
               ∣units∣

    -- There are (qⁿ − 1)/(q − 1) points (Isaacs, Lemma 8.29).
    #points : size points Nat.* (FinField.q 𝔽 ∸ 1) ≡ FinField.q 𝔽 ^ n ∸ 1
    #points = trans (sym (P.size≡#classes*k points class-size)) (∣nonzero∣ n)

    -- GL_n(F) acts on the points.
    onPoints : Action (GL 𝔽 n) pointSetoid
    onPoints = record
      { _·_     = λ (v , v≢0) g → v *ᵥ matrix g , *ᵥ-≢0 n v g v≢0
      ; ·-cong  = λ { {u , _} {v , _} {g} {h} (c , e) g≡h → c , (begin
          v *ᵥ matrix h            ≡⟨ cong₂ _*ᵥ_ e (sym g≡h) ⟩
          (c ·ᵛ u) *ᵥ matrix g     ≡⟨ combination-· c u (matrix g) ⟩
          c ·ᵛ (u *ᵥ matrix g)     ∎) }
      ; ·-ε     = λ (v , v≢0) →
          ≈⇒samePoint (v *ᵥ I , *ᵥ-≢0 n v ε v≢0) (v , v≢0) (*ᵥ-I v)
      ; ·-∙     = λ (v , v≢0) g h →
          ≈⇒samePoint  (v *ᵥ matrix (g ∙ h) , *ᵥ-≢0 n v (g ∙ h) v≢0)
                       ((v *ᵥ matrix g) *ᵥ matrix h ,
                        *ᵥ-≢0 n _ h (*ᵥ-≢0 n v g v≢0))
                       (sym (*ᵥ-· v (matrix g) (matrix h)))
      }

  -- GL_n(F) is transitive on the points ...
  onPoints-transitive : ∀ n .⦃ _ : NonZero n ⦄
    → OrbitsBy.Transitive (onPoints n) (points n) (samePoint? n)
  onPoints-transitive n@(suc _) u v = g , ≈⇒samePoint n
    (proj₁ u *ᵥ matrix g , *ᵥ-≢0 n (proj₁ u) g (proj₂ u)) v
    (proj₂ (onVectors-transitive n u v))
    where g = proj₁ (onVectors-transitive n u v)

  -- ... so |GL_n(F)| = |points| |G_x| for every point x.
  order≡#points*∣stabilizer∣ : ∀ n .⦃ _ : NonZero n ⦄ x
    → FiniteGroup.order (GL 𝔽 n)
      ≡ size (points n) Nat.* Subgroups.∣_∣ (GL 𝔽 n)
          (OrbitsBy.stabilizer (onPoints n) (points n) (samePoint? n) x)
  order≡#points*∣stabilizer∣ n =
    transitive⇒order (onPoints n) (points n) (samePoint? n)
                     (onPoints-transitive n)
```
