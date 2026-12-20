---
layout: default
file: "src/Groups/Linear/SL.lagda.md"
title: "Groups.Linear.SL module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### The special linear groups, and the center of GL_n(F)

This is the `Groups.Linear.SL` module of the agda-groups library.

It holds the following:

+  **The determinant as a homomorphism** of GL_n(F) onto the
   multiplicative group F^× (Isaacs, § 7A, p. 204: "the determinant map
   … is a homomorphism from GL(n, F) onto the multiplicative group F^×";
   Rose, 2.17).  The determinant of an invertible matrix is not 0
   (`LinearAlgebra.Determinant`'s `invertible⇔det≢0`), it is
   multiplicative (`det-·`), and it is onto, since the matrix I with its
   first entry replaced by u has determinant u.
+  **SL_n(F)**, its kernel, the elements of determinant 1 (Rotman, p.
   220; Rose, 3.28: "SLₙ(F) = Ker det"), a normal subgroup of index q − 1
   (Isaacs, p. 204; Rotman, Lemma 8.6: |SL(m, q)| = |GL(m, q)|/(q − 1)).
   Two elements lie in one coset of SL_n(F) exactly when they have the
   same determinant, so the cosets are in bijection with F^×.  Taken as a
   finite group of its own (`Groups.Subgroups.Group`), it is `SLGroup n`.
+  **The center** of GL_n(F), the nonzero scalar matrices (Aschbacher,
   (13.4)(2): "Z(GL(V)) is the group of scalar maps"; Rotman, Theorem
   8.9(i): "The center of GL(V) consists of all the nonzero scalar
   transformations"; Wilson, p. 44), of order q − 1.  A scalar matrix
   commutes with every matrix.  Conversely, a central z commutes with
   each transvection T = I + E_ij (i ≠ j), which has determinant 1 and so
   lies in GL_n(F); comparing the entries of z T = T z gives z_ki = 0 for
   k ≠ i and z_ii = z_jj, so z is scalar.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Linear.SL where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Bool.Base              using  ( if_then_else_ )
open import Data.Fin.Base               using  ( Fin ; zero ; suc )
open import Data.Fin.Properties         using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.Nat.Base               using  ( ℕ ; zero ; suc ; _∸_ )
open import Data.Product.Base           using  ( _,_ ; proj₁ ; proj₂
                                               ; ∃-syntax )
open import Data.Vec.Base               using  ( Vec ; [] ; _∷_ ; lookup
                                               ; map )
open import Data.Vec.Properties         using  ( map-∘ ; map-cong ; map-id
                                               ; lookup-map
                                               ; lookup∘tabulate )
open import Function.Bundles            using  ( Equivalence ; Func )
open import Level                       using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; _≢_ ; refl ; sym ; trans
                                               ; cong ; cong₂
                                               ; module ≡-Reasoning )
open import Relation.Nullary.Decidable  using  ( yes ; no )
open import Relation.Unary              using  ( _≐_ ; _∈_ )

import Data.Fin.Properties as Finₚ
import Algebra.Bundles
import Relation.Nullary.Decidable
import Data.Nat.Base as Nat
import Data.Nat.Properties as Natₚ

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup
                                                         ; mkIsSubgroup )
open import Setoid.Homomorphisms.Basic            using  ( hom )

-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic                 using  ( FinField )
open import Groups.Finite.Group          using  ( FiniteGroup )
open import Groups.Finite.Setoid         using  ( inverse⇒≡ )
open import Groups.Finite.Subset         using  ( subsetoid ; module Counting )
open import Groups.Homomorphisms.Basic   using  ( module Homomorphisms )
open import Groups.Linear.Basic          using  ( module GeneralLinear )
open import Groups.Linear.GL             using  ( module GLTheory )
open import Groups.Subgroups.Basic       using  ( module Subgroups )
open import Groups.Subgroups.Cosets      using  ( module Cosets )
open import Groups.Subgroups.Group       using  ( module AsGroup )
open import Groups.Subgroups.Normalizers using  ( module Normalizers )
open import Groups.Subgroups.Notions     using  ( module Notions )
open import LinearAlgebra.Basic          using  ( module Vectors )
open import LinearAlgebra.Determinant    using  ( module Determinant )
open import LinearAlgebra.Matrices       using  ( module Matrices )

open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; step-≡-⟨ ; step-≡-∣ ; _∎ )
```
-->

#### Two generic counts

Lagrange's theorem in the form this module uses, over an arbitrary finite
group, so that its type is stated with the names of the modules that prove
it.

```agda
-- |G| = |H| |G : H|.
order≡∣H∣*index :
  ∀ {α ρ ℓ} (𝔾 : FiniteGroup α ρ) (H : DecSubgroup (FiniteGroup.group 𝔾) ℓ)
  → FiniteGroup.order 𝔾 ≡ Subgroups.∣_∣ 𝔾 H Nat.* Cosets.index 𝔾 H
order≡∣H∣*index 𝔾 H = trans  (Cosets.lagrange 𝔾 H)
                             (Natₚ.*-comm (Cosets.index 𝔾 H) _)
```

Everything below is over one field 𝔽, the parameter of the module
`SLTheory`.

```agda
module SLTheory (𝔽 : FinField) where
  open FinField 𝔽        using  ( q ; _*_ ; 0# ; 1# ; *-identityʳ ; *-identityˡ
                                ; *-comm ; *-assoc ; ⁻¹-inverseˡ ; ⁻¹-inverseʳ
                                ; 0≢1 ; 1≢0 ; zeroˡ ; zeroʳ ; Unit ; unitSetoid
                                ; unitGroup ; units ; ∣units∣ ; cancel-≢0 ; _+_
                                ; +-identityʳ ; +-identityˡ ; ⁻¹-≢0 ; *-≢0 )
                         renaming ( _⁻¹ to _⁻¹ᶠ ; _≟_ to _≟ᶠᵉ_ )
  open Vectors 𝔽         using  ( Vector ; 0ᵛ ; e ; _·ᵛ_ ; ·ᵛ-assoc
                                ; ·ᵛ-identity ; ·ᵛ-zeroˡ ; ·ᵛ-zeroʳ
                                ; combination ; combination-· ; ·ᵛ-distribˡ
                                ; _+ᵛ_ )
  open Matrices 𝔽        using  ( Matrix ; _·_ ; I ; scalar ; _*ᵥ_ ; ·-identityˡ
                                ; ·-identityʳ ; ·-assoc ; *ᵥ-· ; *ᵥ-I ; e-*ᵥ
                                ; toMatrix ; entries ; entries-toMatrix
                                ; entries-· ; Iᶠ ; _·ᶠ_ ; Matrixᶠ ; sum
                                ; sum-syntax ; sum-cong-≗ )
  open Determinant 𝔽     using  ( det ; detᶠ ; detᶠ-cong ; det-· ; det-I
                                ; invertible⇔det≢0 ; Invertible ; _[_]≔_
                                ; detᶠ-I≔ ; _≟ᴹ_ ; ∑-δʳ ; ∑-δˡ ; ∑-linear )
  open GeneralLinear 𝔽 public
  open GLTheory 𝔽        using  ( *ᵥ-≢0 )
```

#### The determinant, a homomorphism onto F^×

```agda
  module _ {n : ℕ} where
    -- The determinant of an element of GL_n(F) is not 0 ...
    det≢0 : (g : GLElement n) → det (matrix g) ≢ 0#
    det≢0 g = Equivalence.to (invertible⇔det≢0 (matrix g))
                             (inverse g , matrix·inverse g , inverse·matrix g)

    -- ... and det g det g⁻¹ = 1.
    det-inverse : (g : GLElement n) → det (matrix g) * det (inverse g) ≡ 1#
    det-inverse g = begin
      det (matrix g) * det (inverse g)   ≡⟨ det-· (matrix g) (inverse g) ⟨
      det (matrix g · inverse g)         ≡⟨ cong det (matrix·inverse g) ⟩
      det {n} I                          ≡⟨ det-I {n} ⟩
      1#                                 ∎

    -- The determinant, as a map into F^×.
    detᵘ : GLElement n → Unit
    detᵘ g = det (matrix g) , det≢0 g

    -- g⁻¹ h has determinant 1 exactly when g and h have the same determinant.
    sameDet : ∀ g h → det (inverse g · matrix h) ≡ 1#
      → det (matrix g) ≡ det (matrix h)
    sameDet g h e = sym (begin
      det (matrix h)                                     ≡⟨ *-identityˡ _ ⟨
      1# * det (matrix h)
        ≡⟨ cong (_* det (matrix h)) (det-inverse g) ⟨
      (det (matrix g) * det (inverse g)) * det (matrix h) ≡⟨ *-assoc _ _ _ ⟩
      det (matrix g) * (det (inverse g) * det (matrix h))
        ≡⟨ cong (det (matrix g) *_) (det-· (inverse g) (matrix h)) ⟨
      det (matrix g) * det (inverse g · matrix h)
        ≡⟨ cong (det (matrix g) *_) e ⟩
      det (matrix g) * 1#                                ≡⟨ *-identityʳ _ ⟩
      det (matrix g)                                     ∎)

    -- Conversely, the same determinant gives g⁻¹ h determinant 1.
    sameDet⁻¹ : ∀ g h → det (matrix g) ≡ det (matrix h)
      → det (inverse g · matrix h) ≡ 1#
    sameDet⁻¹ g h e = begin
      det (inverse g · matrix h)           ≡⟨ det-· (inverse g) (matrix h) ⟩
      det (inverse g) * det (matrix h)     ≡⟨ cong (det (inverse g) *_) e ⟨
      det (inverse g) * det (matrix g)     ≡⟨ *-comm _ _ ⟩
      det (matrix g) * det (inverse g)     ≡⟨ det-inverse g ⟩
      1#                                   ∎

  module _ (n : ℕ) where
    -- The determinant, as a map of setoids ...
    detFunc : Func (glSetoid {n}) unitSetoid
    detFunc = record { to = detᵘ ; cong = cong det }

    -- ... which preserves the product ...
    det-∙ : (g h : GLElement n)
      → det (matrix (g ∙ h)) ≡ det (matrix g) * det (matrix h)
    det-∙ g h = det-· (matrix g) (matrix h)

    -- ... so it is a homomorphism of GL_n(F) into F^× (Isaacs, p. 204).
    detᴴ : hom (FiniteGroup.algebra (GL n)) (FiniteGroup.algebra units)
    detᴴ = Homomorphisms.groupHom (glGroup n) unitGroup detFunc det-∙
```

The matrix I with its first entry replaced by u ≠ 0 has determinant u, so
the determinant is onto F^×.

```agda
  module _ {n : ℕ} where
    private
      -- I with its first row multiplied by u.
      Dᶠ : Vectors.F 𝔽 → Matrixᶠ (suc n)
      Dᶠ u = Iᶠ [ zero ]≔ (λ k → u * Iᶠ zero k)

      -- Its determinant is u.
      detD : ∀ u → det (toMatrix (Dᶠ u)) ≡ u
      detD u = trans (detᶠ-cong (entries-toMatrix (Dᶠ u)))
                     (trans  (detᶠ-I≔ {suc n} zero (λ k → u * Iᶠ zero k))
                             (*-identityʳ u))

    -- The element of GL_n(F) of determinant u.
    diag : Unit → GLElement (suc n)
    diag (u , u≢0) = glElement  M (proj₁ inv)
                                (proj₁ (proj₂ inv))
                                (proj₂ (proj₂ inv))
      where
      M = toMatrix (Dᶠ u)
      inv : Invertible M
      inv = Equivalence.from  (invertible⇔det≢0 M)
                              (λ e → u≢0 (trans (sym (detD u)) e))

    -- Its determinant is u ...
    det-diag : ∀ u → det (matrix (diag u)) ≡ proj₁ u
    det-diag (u , _) = detD u

  -- ... so the determinant is onto F^× (Isaacs, p. 204; Rose, 2.17).
  det-onto : (n : ℕ) (u : Unit) → ∃[ g ] (det (matrix {suc n} g) ≡ proj₁ u)
  det-onto n u = diag {n} u , det-diag {n} u
```

#### SL_n(F)

```agda
  -- SL_n(F), the kernel of the determinant.
  SL : (n : ℕ) → DecSubgroup (glGroup n) 0ℓ
  SL n = (P , mkIsSubgroup (glGroup n) {B = P} (λ {g} {h} → resp {g} {h})
                                              (λ {g} {h} → ∙-c {g} {h}) ε-c
                                              (λ {g} → ⁻¹-c {g}))
         , λ g → det (matrix g) ≟ᶠᵉ 1#
    where
    P : GLElement n → Type
    P g = det (matrix g) ≡ 1#

    resp : ∀ {g h} → matrix g ≡ matrix h → P g → P h
    resp e p = trans (cong det (sym e)) p

    ∙-c : ∀ {g h} → P g → P h → P (g ∙ h)
    ∙-c {g} {h} p p′ = trans (det-· (matrix g) (matrix h))
                             (trans (cong₂ _*_ p p′) (*-identityʳ 1#))

    ε-c : P ε
    ε-c = det-I {n}

    ⁻¹-c : ∀ {g} → P g → P (g ⁻¹)
    ⁻¹-c {g} p = trans (sym (*-identityˡ _))
                       (trans  (cong (_* det (inverse g)) (sym p))
                               (det-inverse g))

  -- It is normal ...
  SL-normal : (n : ℕ) → Notions.IsNormal (GL n) (Subgroups.set (GL n) (SL n))
  SL-normal n g {x} x∈SL = begin
    det ((matrix g · matrix x) · inverse g)
      ≡⟨ det-· (matrix g · matrix x) (inverse g) ⟩
    det (matrix g · matrix x) * det (inverse g)
      ≡⟨ cong (_* det (inverse g)) (det-· (matrix g) (matrix x)) ⟩
    (det (matrix g) * det (matrix x)) * det (inverse g)
      ≡⟨ cong (λ d → (det (matrix g) * d) * det (inverse g)) x∈SL ⟩
    (det (matrix g) * 1#) * det (inverse g)
      ≡⟨ cong (_* det (inverse g)) (*-identityʳ _) ⟩
    det (matrix g) * det (inverse g)                 ≡⟨ det-inverse g ⟩
    1#                                               ∎

  -- ... of index q − 1: its cosets are the fibres of the determinant
  -- (Isaacs, p. 204; Rotman, Lemma 8.6).
  index-SL : (n : ℕ) → Cosets.index (GL (suc n)) (SL (suc n)) ≡ q ∸ 1
  index-SL n =
    trans
      (inverse⇒≡
        (Cosets.cosets (GL (suc n)) (SL (suc n)))
        (FiniteGroup.finite units)
        (record
          { to         = detᵘ
          ; from       = diag {n}
          ; to-cong    = λ {g} {h} g∼h → sameDet g h g∼h
          ; from-cong  = λ {u} {v} u≡v →
              sameDet⁻¹ (diag {n} u) (diag {n} v)
                (trans (det-diag {n} u) (trans u≡v (sym (det-diag {n} v))))
          ; inverse    =
              (λ {u} {g} g∼u →
                trans (sameDet g (diag {n} u) g∼u) (det-diag {n} u)) ,
              (λ {g} {u} u≡g →
                sameDet⁻¹ (diag {n} u) g (trans (det-diag {n} u) u≡g))
          }))
      ∣units∣

  -- So |GL_n(F)| = |SL_n(F)| (q − 1) (Rotman, Lemma 8.6).
  order-SL : (n : ℕ) → FiniteGroup.order (GL (suc n))
    ≡ Subgroups.∣_∣ (GL (suc n)) (SL (suc n)) Nat.* (q ∸ 1)
  order-SL n = trans  (order≡∣H∣*index (GL (suc n)) (SL (suc n)))
                      (cong  (Subgroups.∣_∣ (GL (suc n)) (SL (suc n)) Nat.*_)
                             (index-SL n))

  -- SL_n(F) as a finite group of its own ...
  SLGroup : (n : ℕ) → FiniteGroup 0ℓ 0ℓ
  SLGroup n = AsGroup.asFiniteGroup (GL n) (SL n)

  -- ... whose order is the size of the subgroup.
  ∣SLGroup∣ : (n : ℕ)
    → FiniteGroup.order (SLGroup n) ≡ Subgroups.∣_∣ (GL n) (SL n)
  ∣SLGroup∣ n = AsGroup.∣asFiniteGroup∣≡∣H∣ (GL n) (SL n)
```

#### The scalar matrices

c I times B, and B times c I, are both B with every row multiplied by c,
so scalar matrices commute with every matrix.

```agda
  private
    -- a (c v) = c (a v).
    ·ᵛ-swap : ∀ {n} a c (v : Vector n) → a ·ᵛ (c ·ᵛ v) ≡ c ·ᵛ (a ·ᵛ v)
    ·ᵛ-swap a c v = trans (sym (·ᵛ-assoc a c v))
                          (trans (cong (_·ᵛ v) (*-comm a c)) (·ᵛ-assoc c a v))

    -- A combination of rows each multiplied by c is c times the combination.
    combination-scaled : ∀ {k n} (v : Vector k) c (rows : Vec (Vector n) k)
      → combination v (map (c ·ᵛ_) rows) ≡ c ·ᵛ combination v rows
    combination-scaled []        c []          = sym (·ᵛ-zeroʳ c)
    combination-scaled (a ∷ v)  c (r ∷ rows)  = begin
      a ·ᵛ (c ·ᵛ r) +ᵛ combination v (map (c ·ᵛ_) rows)
        ≡⟨ cong₂ _+ᵛ_ (·ᵛ-swap a c r) (combination-scaled v c rows) ⟩
      c ·ᵛ (a ·ᵛ r) +ᵛ c ·ᵛ combination v rows
        ≡⟨ ·ᵛ-distribˡ c (a ·ᵛ r) (combination v rows) ⟨
      c ·ᵛ (a ·ᵛ r +ᵛ combination v rows)  ∎

  module _ {n : ℕ} where
    -- (c I) B multiplies the rows of B by c ...
    scalar-·ˡ : ∀ c (B : Matrix n) → scalar c · B ≡ map (c ·ᵛ_) B
    scalar-·ˡ c B = begin
      map (_*ᵥ B) (map (c ·ᵛ_) I)     ≡⟨ map-∘ (_*ᵥ B) (c ·ᵛ_) I ⟨
      map (λ r → (c ·ᵛ r) *ᵥ B) I
        ≡⟨ map-cong (λ r → combination-· c r B) I ⟩
      map (λ r → c ·ᵛ (r *ᵥ B)) I     ≡⟨ map-∘ (c ·ᵛ_) (_*ᵥ B) I ⟩
      map (c ·ᵛ_) (I · B)             ≡⟨ cong (map (c ·ᵛ_)) (·-identityˡ B) ⟩
      map (c ·ᵛ_) B                   ∎

    -- ... and so does B (c I) ...
    scalar-·ʳ : ∀ c (B : Matrix n) → B · scalar c ≡ map (c ·ᵛ_) B
    scalar-·ʳ c B = map-cong  (λ v → trans  (combination-scaled v c I)
                                            (cong (c ·ᵛ_) (*ᵥ-I v)))
                              B

    -- ... so a scalar matrix commutes with every matrix.
    scalar-comm : ∀ c (B : Matrix n) → scalar c · B ≡ B · scalar c
    scalar-comm c B = trans (scalar-·ˡ c B) (sym (scalar-·ʳ c B))

    -- (c I)(d I) = (c d) I ...
    scalar-scalar : ∀ c d → scalar {n} c · scalar d ≡ scalar (c * d)
    scalar-scalar c d = trans (scalar-·ˡ c (scalar d))
      (trans  (sym (map-∘ (c ·ᵛ_) (d ·ᵛ_) I))
              (map-cong (λ r → sym (·ᵛ-assoc c d r)) I))

    -- ... and 1 I = I.
    scalar-1 : scalar {n} 1# ≡ I
    scalar-1 = trans (map-cong ·ᵛ-identity I) (map-id I)
```

The scalar matrices of GL_n(F), c I with c ≠ 0, form a subgroup: the
scalar of an element is nonzero when n ≥ 1, since its first row is c e₀,
and the inverse of c I is c⁻¹ I.

```agda
  private
    -- The scalar of an element of GL_n(F), n ≥ 1, is nonzero.
    scalar≢0 : ∀ {n} (g : GLElement (suc n)) c → matrix g ≡ scalar c → c ≢ 0#
    scalar≢0 {n} g c e c≡0 = *ᵥ-≢0 (suc n) (Vectors.e 𝔽 zero) g e₀≢0 (begin
      Vectors.e 𝔽 zero *ᵥ matrix g    ≡⟨ e-*ᵥ zero (matrix g) ⟩
      lookup (matrix g) zero          ≡⟨ cong (λ M → lookup M zero) e ⟩
      c ·ᵛ Vectors.e 𝔽 zero           ≡⟨ cong (_·ᵛ Vectors.e 𝔽 zero) c≡0 ⟩
      0# ·ᵛ Vectors.e 𝔽 zero          ≡⟨ ·ᵛ-zeroˡ _ ⟩
      0ᵛ                              ∎)
      where
      -- e₀ is not 0ᵛ.
      e₀≢0 : Vectors.e 𝔽 zero ≢ 0ᵛ
      e₀≢0 e₀≡0 = 1≢0 (cong (λ v → lookup v zero) e₀≡0)

    -- The inverse of an element c I is c⁻¹ I.
    inverse-scalar : ∀ {n} (g : GLElement n) c → matrix g ≡ scalar c
      → inverse g ≡ scalar (c ⁻¹ᶠ)
    inverse-scalar {zero}  g c e with inverse g
    ... | [] = refl
    inverse-scalar {suc n} g c e = begin
      inverse g                                ≡⟨ ·-identityʳ (inverse g) ⟨
      inverse g · I
        ≡⟨ cong (inverse g ·_)
                (trans  (sym scalar-1)
                        (cong scalar (sym (⁻¹-inverseʳ c (scalar≢0 g c e))))) ⟩
      inverse g · scalar (c * c ⁻¹ᶠ)
        ≡⟨ cong (inverse g ·_) (scalar-scalar c (c ⁻¹ᶠ)) ⟨
      inverse g · (scalar c · scalar (c ⁻¹ᶠ))
        ≡⟨ cong (λ M → inverse g · (M · scalar (c ⁻¹ᶠ))) e ⟨
      inverse g · (matrix g · scalar (c ⁻¹ᶠ))
        ≡⟨ ·-assoc (inverse g) (matrix g) _ ⟨
      (inverse g · matrix g) · scalar (c ⁻¹ᶠ)
        ≡⟨ cong (_· scalar (c ⁻¹ᶠ)) (inverse·matrix g) ⟩
      I · scalar (c ⁻¹ᶠ)                       ≡⟨ ·-identityˡ _ ⟩
      scalar (c ⁻¹ᶠ)                           ∎

  -- The scalar matrices, a subgroup of GL_n(F).
  scalars : (n : ℕ) → DecSubgroup (glGroup n) 0ℓ
  scalars n = (P , mkIsSubgroup (glGroup n) {B = P} (λ {g} {h} → resp {g} {h})
                                              (λ {g} {h} → ∙-c {g} {h}) ε-c
                                              (λ {g} → ⁻¹-c {g}))
            , λ g → Finₚ.any? (λ c → matrix g ≟ᴹ scalar c)
    where
    P : GLElement n → Type
    P g = ∃[ c ] (matrix g ≡ scalar c)

    resp : ∀ {g h} → matrix g ≡ matrix h → P g → P h
    resp e (c , p) = c , trans (sym e) p

    ∙-c : ∀ {g h} → P g → P h → P (g ∙ h)
    ∙-c (c , p) (d , p′) = c * d , trans (cong₂ _·_ p p′) (scalar-scalar c d)

    ε-c : P ε
    ε-c = 1# , sym scalar-1

    ⁻¹-c : ∀ {g} → P g → P (g ⁻¹)
    ⁻¹-c {g} (c , p) = c ⁻¹ᶠ , inverse-scalar g c p
```

#### The center

A central element z commutes with each transvection T = I + E_ij, i ≠ j,
the matrix I with row i replaced by eᵢ + eⱼ, which has determinant 1.
Entry by entry, (z T)_kl = z_kl + z_ki δ_jl and (T z)_kl = z_kl + δ_ki
z_jl, so z_ki δ_jl = δ_ki z_jl for all k and l: at k ≠ i and l = j it
says z_ki = 0, and at k = i and l = j it says z_ii = z_jj.

```agda
  private
    -- The diagonal of I is 1 and the rest is 0.
    I-diag : ∀ {n} (i : Fin n) → Iᶠ i i ≡ 1#
    I-diag i = cong  (λ b → if b then 1# else 0#)
                     (Relation.Nullary.Decidable.dec-true (i ≟ᶠ i) refl)

    -- Off the diagonal, I is 0.
    I-off : ∀ {n} {i j : Fin n} → i ≢ j → Iᶠ i j ≡ 0#
    I-off {i = i} {j} i≢j =
      cong  (λ b → if b then 1# else 0#)
            (Relation.Nullary.Decidable.dec-false (i ≟ᶠ j) i≢j)

    -- If a + x = a + y, then x = y.
    +-cancelˡ : ∀ a x y → a + x ≡ a + y → x ≡ y
    +-cancelˡ a x y e = begin
      x                    ≡⟨ +-identityˡ x ⟨
      0# + x               ≡⟨ cong (_+ x) (FinField.+-inverseˡ 𝔽 a) ⟨
      (FinField.-_ 𝔽 a + a) + x  ≡⟨ FinField.+-assoc 𝔽 _ a x ⟩
      FinField.-_ 𝔽 a + (a + x)  ≡⟨ cong (FinField.-_ 𝔽 a +_) e ⟩
      FinField.-_ 𝔽 a + (a + y)  ≡⟨ FinField.+-assoc 𝔽 _ a y ⟨
      (FinField.-_ 𝔽 a + a) + y  ≡⟨ cong (_+ y) (FinField.+-inverseˡ 𝔽 a) ⟩
      0# + y               ≡⟨ +-identityˡ y ⟩
      y                    ∎

    -- Matrices with the same entries are equal.
    entries-injective : ∀ {n} {A B : Matrix n}
      → (∀ k l → entries A k l ≡ entries B k l)
      → A ≡ B
    entries-injective {A = A} {B} e =
      trans (sym (Matrices.toMatrix-entries 𝔽 A))
            (trans (Matrices.toMatrix-cong 𝔽 e) (Matrices.toMatrix-entries 𝔽 B))

    -- The entries of c I.
    entries-scalar : ∀ {n} c (k l : Fin n) → entries (scalar c) k l ≡ c * Iᶠ k l
    entries-scalar c k l = begin
      lookup (lookup (map (c ·ᵛ_) I) k) l
        ≡⟨ cong (λ r → lookup r l) (lookup-map k (c ·ᵛ_) I) ⟩
      lookup (c ·ᵛ lookup I k) l
        ≡⟨ lookup-map l (c *_) (lookup I k) ⟩
      c * lookup (lookup I k) l
        ≡⟨ cong (λ r → c * lookup r l) (lookup∘tabulate e k) ⟩
      c * lookup (e k) l
        ≡⟨ cong (c *_) (lookup∘tabulate (Iᶠ k) l) ⟩
      c * Iᶠ k l                            ∎

  module _ {n : ℕ} where
    private
      -- The transvection I + E_ij, as a function.
      Tᶠ : Fin n → Fin n → Matrixᶠ n
      Tᶠ i j = Iᶠ [ i ]≔ (λ l → Iᶠ i l + Iᶠ j l)

      -- Its entries are δ_ml + δ_mi δ_jl.
      Tᶠ-entries : ∀ i j m l → Tᶠ i j m l ≡ Iᶠ m l + Iᶠ m i * Iᶠ j l
      Tᶠ-entries i j m l with m ≟ᶠ i
      ... | yes refl  = cong (Iᶠ m l +_) (sym (*-identityˡ (Iᶠ j l)))
      ... | no m≢i    = sym (trans  (cong (Iᶠ m l +_) (zeroˡ (Iᶠ j l)))
                                    (+-identityʳ _))

    -- The transvection, an element of GL_n(F) for i ≠ j.
    transvection : (i j : Fin n) → i ≢ j → GLElement n
    transvection i j i≢j = glElement  M (proj₁ inv)
                                      (proj₁ (proj₂ inv))
                                      (proj₂ (proj₂ inv))
      where
      M = toMatrix (Tᶠ i j)
      inv : Invertible M
      inv = Equivalence.from (invertible⇔det≢0 M) (λ e → 1≢0 (begin
        1#                            ≡⟨ +-identityʳ 1# ⟨
        1# + 0#
          ≡⟨ cong₂ _+_ (I-diag i) (I-off (λ j≡i → i≢j (sym j≡i))) ⟨
        Iᶠ i i + Iᶠ j i               ≡⟨ detᶠ-I≔ i (λ l → Iᶠ i l + Iᶠ j l) ⟨
        detᶠ (Tᶠ i j)                 ≡⟨ detᶠ-cong (entries-toMatrix (Tᶠ i j)) ⟨
        det M                         ≡⟨ e ⟩
        0#                            ∎))

    -- A matrix that commutes with the transvection i j satisfies
    -- z_ki δ_jl = δ_ki z_jl.
    commutes-T : ∀ (Z : Matrix n) i j (i≢j : i ≢ j)
      → Z · matrix (transvection i j i≢j) ≡ matrix (transvection i j i≢j) · Z
      → ∀ k l → entries Z k i * Iᶠ j l ≡ Iᶠ k i * entries Z j l
    commutes-T Z i j i≢j c k l = +-cancelˡ (entries Z k l) _ _ (begin
      z k l + z k i * Iᶠ j l
        ≡⟨ cong₂ _+_ (∑-δʳ (z k) l) (cong (_* Iᶠ j l) (∑-δʳ (z k) i)) ⟨
      ∑[ m < n ] (z k m * Iᶠ m l) + ∑[ m < n ] (z k m * Iᶠ m i) * Iᶠ j l
        ≡⟨ cong (∑[ m < n ] (z k m * Iᶠ m l) +_)
                (*-distribʳ-sum (Iᶠ j l) (λ m → z k m * Iᶠ m i)) ⟩
      ∑[ m < n ] (z k m * Iᶠ m l) + ∑[ m < n ] ((z k m * Iᶠ m i) * Iᶠ j l)
        ≡⟨ ∑-distrib-+  (λ m → z k m * Iᶠ m l)
                        (λ m → (z k m * Iᶠ m i) * Iᶠ j l) ⟨
      ∑[ m < n ] (z k m * Iᶠ m l + (z k m * Iᶠ m i) * Iᶠ j l)
        ≡⟨ sum-cong-≗ (λ m →
             trans (cong (z k m * Iᶠ m l +_) (*-assoc _ _ _))
                   (sym (trans (cong (z k m *_)
                                     (trans (entries-toMatrix (Tᶠ i j) m l)
                                            (Tᶠ-entries i j m l)))
                               (FinField.distribˡ 𝔽 _ _ _)))) ⟩
      ∑[ m < n ] (z k m * t m l)
        ≡⟨ entries-· Z T k l ⟨
      entries (Z · T) k l
        ≡⟨ cong (λ M → entries M k l) c ⟩
      entries (T · Z) k l
        ≡⟨ entries-· T Z k l ⟩
      ∑[ m < n ] (t k m * z m l)
        ≡⟨ sum-cong-≗ (λ m →
             trans (cong (_* z m l) (trans (entries-toMatrix (Tᶠ i j) k m)
                                           (Tᶠ-entries i j k m)))
                   (FinField.distribʳ 𝔽 _ _ _)) ⟩
      ∑[ m < n ] (Iᶠ k m * z m l + (Iᶠ k i * Iᶠ j m) * z m l)
        ≡⟨ ∑-distrib-+  (λ m → Iᶠ k m * z m l)
                        (λ m → (Iᶠ k i * Iᶠ j m) * z m l) ⟩
      ∑[ m < n ] (Iᶠ k m * z m l) + ∑[ m < n ] ((Iᶠ k i * Iᶠ j m) * z m l)
        ≡⟨ cong (∑[ m < n ] (Iᶠ k m * z m l) +_)
                (trans
                  (sum-cong-≗ {n} (λ m → *-assoc (Iᶠ k i) (Iᶠ j m) (z m l)))
                  (sym (*-distribˡ-sum {n} (Iᶠ k i) (λ m → Iᶠ j m * z m l)))) ⟩
      ∑[ m < n ] (Iᶠ k m * z m l) + Iᶠ k i * ∑[ m < n ] (Iᶠ j m * z m l)
        ≡⟨ cong₂  (λ x y → x + Iᶠ k i * y)
                  (∑-δˡ k (λ m → z m l))
                  (∑-δˡ j (λ m → z m l)) ⟩
      z k l + Iᶠ k i * z j l  ∎)
      where
      T = matrix (transvection i j i≢j)
      z = entries Z
      t = entries T
      open import Algebra.Properties.Semiring.Sum
        (Algebra.Bundles.CommutativeRing.semiring (FinField.commutativeRingˢ 𝔽))
        using ( ∑-distrib-+ ; *-distribʳ-sum ; *-distribˡ-sum )
```

So a central element of GL_n(F), n ≥ 1, is the scalar matrix of its
first entry: off the diagonal, z_kl = 0 from the transvection l k at the
entry (k, k); on it, z_kk = z_00 from the transvection k 0 at (k, 0).

```agda
  private
    -- c I has c as its first entry.
    scalar-injective : ∀ {n} {c d} → scalar {suc n} c ≡ scalar d → c ≡ d
    scalar-injective {n} {c} {d} e = begin
      c                         ≡⟨ *-identityʳ c ⟨
      c * 1#                    ≡⟨ cong (c *_) (I-diag {suc n} zero) ⟨
      c * Iᶠ {suc n} zero zero          ≡⟨ entries-scalar {suc n} c zero zero ⟨
      entries (scalar {suc n} c) zero zero
        ≡⟨ cong (λ M → entries M zero zero) e ⟩
      entries (scalar {suc n} d) zero zero
        ≡⟨ entries-scalar {suc n} d zero zero ⟩
      d * Iᶠ {suc n} zero zero          ≡⟨ cong (d *_) (I-diag {suc n} zero) ⟩
      d * 1#                    ≡⟨ *-identityʳ d ⟩
      d                         ∎

    -- A central element is scalar.
    central⇒scalar : ∀ {n} (z : GLElement (suc n))
      → (∀ g → matrix z · matrix g ≡ matrix g · matrix z)
      → matrix z ≡ scalar (entries (matrix z) zero zero)
    central⇒scalar {n} z c =
      entries-injective (λ k l → trans  (entry k l)
                                        (sym (entries-scalar c₀ k l)))
      where
      Z = matrix z
      c₀ = entries Z zero zero

      rel : ∀ i j (i≢j : i ≢ j) k l
        → entries Z k i * Iᶠ j l ≡ Iᶠ k i * entries Z j l
      rel i j i≢j = commutes-T Z i j i≢j (c (transvection i j i≢j))

      entry : ∀ k l → entries Z k l ≡ c₀ * Iᶠ k l
      entry k l with k ≟ᶠ l
      entry k l | no k≢l = begin
        entries Z k l                     ≡⟨ *-identityʳ _ ⟨
        entries Z k l * 1#
          ≡⟨ cong (entries Z k l *_) (I-diag k) ⟨
        entries Z k l * Iᶠ k k            ≡⟨ rel l k (λ e → k≢l (sym e)) k k ⟩
        Iᶠ k l * entries Z k k
          ≡⟨ cong (_* entries Z k k) (I-off k≢l) ⟩
        0# * entries Z k k                ≡⟨ zeroˡ _ ⟩
        0#                                ≡⟨ zeroʳ c₀ ⟨
        c₀ * 0#                           ∎
      entry k l | yes refl with k ≟ᶠ zero
      entry k k | yes refl | yes refl = sym (*-identityʳ c₀)
      entry k k | yes refl | no k≢0 = begin
        entries Z k k                     ≡⟨ *-identityʳ _ ⟨
        entries Z k k * 1#
          ≡⟨ cong (entries Z k k *_) (I-diag {suc n} zero) ⟨
        entries Z k k * Iᶠ {suc n} zero zero  ≡⟨ rel k zero k≢0 k zero ⟩
        Iᶠ k k * c₀                       ≡⟨ cong (_* c₀) (I-diag k) ⟩
        1# * c₀                           ≡⟨ *-identityˡ c₀ ⟩
        c₀                                ≡⟨ *-identityʳ c₀ ⟨
        c₀ * 1#                           ∎

    -- Every 0 × 0 matrix is scalar.
    scalar₀ : ∀ c (A : Matrix 0) → A ≡ scalar {0} c
    scalar₀ c [] = refl

  -- The center of GL_n(F) is its scalar matrices (Aschbacher (13.4)(2);
  -- Rotman, Theorem 8.9(i)) ...
  center≐scalars : (n : ℕ)
    → Subgroups.set (GL n) (Normalizers.center (GL n))
      ≐ Subgroups.set (GL n) (scalars n)
  center≐scalars n = (λ {z} → to n {z}) , (λ {z} → from {z})
    where
    to : ∀ n {z} → z ∈ Subgroups.set (GL n) (Normalizers.center (GL n))
      → z ∈ Subgroups.set (GL n) (scalars n)
    to zero     {z} _    = 0# , scalar₀ 0# (matrix z)
    to (suc n)  {z} z∈Z  =
      entries (matrix z) zero zero ,
      central⇒scalar  z
                      (Equivalence.to (Normalizers.∈center⇔ (GL (suc n)) z) z∈Z)

    from : ∀ {z} → z ∈ Subgroups.set (GL n) (scalars n)
      → z ∈ Subgroups.set (GL n) (Normalizers.center (GL n))
    from {z} (c , p) =
      Equivalence.from (Normalizers.∈center⇔ (GL n) z) (λ x → begin
        matrix z · matrix x     ≡⟨ cong (_· matrix x) p ⟩
        scalar c · matrix x     ≡⟨ scalar-comm c (matrix x) ⟩
        matrix x · scalar c     ≡⟨ cong (matrix x ·_) p ⟨
        matrix x · matrix z     ∎)

  -- ... of order q − 1.
  ∣scalars∣ : (n : ℕ) → Subgroups.∣_∣ (GL (suc n)) (scalars (suc n)) ≡ q ∸ 1
  ∣scalars∣ n =
    trans
      (sym (inverse⇒≡
             (FiniteGroup.finite units)
             (Counting.finite (FiniteGroup.finite (GL (suc n)))
                              (Subgroups.subset (GL (suc n)) (scalars (suc n))))
             units↔scalars))
      ∣units∣
    where
    -- The element c I of GL_n(F), for c ≠ 0.
    scalarElement : (c : Vectors.F 𝔽) → c ≢ 0# → GLElement (suc n)
    scalarElement c c≢0 = glElement (scalar c) (scalar (c ⁻¹ᶠ))
      (trans  (scalar-scalar c (c ⁻¹ᶠ))
              (trans (cong scalar (⁻¹-inverseʳ c c≢0)) scalar-1))
      (trans  (scalar-scalar (c ⁻¹ᶠ) c)
              (trans (cong scalar (⁻¹-inverseˡ c c≢0)) scalar-1))

    units↔scalars : Function.Bundles.Inverse unitSetoid
      (subsetoid (Subgroups.subset (GL (suc n)) (scalars (suc n))))
    units↔scalars = record
      { to         = λ (c , c≢0) → scalarElement c c≢0 , c , refl
      ; from       = λ (g , c , e) → c , scalar≢0 g c e
      ; to-cong    = cong scalar
      ; from-cong  = λ { {(_ , c , e)} {(_ , c′ , e′)} g≡g′ →
                       scalar-injective (trans (sym e) (trans g≡g′ e′)) }
      ; inverse    =
          (λ { {(_ , c , e)} {d} d≡c → trans (cong scalar d≡c) (sym e) }) ,
          λ { {d} {(_ , c , e)} g≡d → scalar-injective (trans (sym e) g≡d) }
      }
```

So the center of GL_n(F), n ≥ 1, has q − 1 elements.

```agda
  -- |Z(GL_n(F))| = q − 1.
  ∣center∣ : (n : ℕ)
    → Subgroups.∣_∣ (GL (suc n)) (Normalizers.center (GL (suc n))) ≡ q ∸ 1
  ∣center∣ n = trans  (Subgroups.H≐K⇒∣H∣≡∣K∣ (GL (suc n))
                                             (Normalizers.center (GL (suc n)))
                                             (scalars (suc n))
                                             (center≐scalars (suc n)))
                      (∣scalars∣ n)
```
