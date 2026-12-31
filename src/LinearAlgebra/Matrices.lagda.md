---
layout: default
file: "src/LinearAlgebra/Matrices.lagda.md"
title: "LinearAlgebra.Matrices module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Matrices over a finite field

This is the `LinearAlgebra.Matrices` module of the agda-groups library.

An `n × n` **matrix** over a field `F` is given in two forms (William,
2026-12-19), as follows:

+  **as data**, a list of `n` rows, each a vector of `LinearAlgebra.Basic`:
   `Matrix n = Vec (Vector n) n`, compared by propositional equality.  This is
   the form the groups of matrices compute with: Agda evaluates a product of
   matrices once and shares it, where products of functions are evaluated again
   at every entry, so that one entry of a product of eight `3 × 3` matrices took
   29 s as functions and 82 ms as data (the design note
   `docs/notes/matrix-groups.md`, § 3);
+  **as a function**, the textbook's `(a_ij)`: `Matrixᶠ n = Fin n → Fin n → F`,
   compared entry by entry, with the textbook's product
   `(A B)_ij = ∑ₖ a_ik b_kj` and identity.  This is the form the determinant is
   defined and reasoned about in (`LinearAlgebra.Determinant`).

The **bridge** between them is `toMatrix`, which tabulates a function,
and `entries`, which reads a matrix's entries; the two are inverse
(`bridge`, an `Inverse` of the setoids); they carry the product of
either form to the other's (`toMatrix-·`, `entries-·`), and the identity
from functions to data (`toMatrix-I`).

On data, the rows are vectors: `v A` is the combination of the rows of `A` with
the coefficients `v`, the i-th row of `A B` is the i-th row of `A` times `B`,
and `eᵢ A` is the i-th row of `A`.  The product is associative with identity
`I`, and `(v A) B = v (A B)`.  The `n × n` matrices are a finite setoid of size
`q^(n²)`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module LinearAlgebra.Matrices where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Algebra.Bundles              using  () renaming
                                         ( CommutativeRing to CommutativeRingˢ )
open import Data.Bool.Base               using  ( if_then_else_ )
open import Data.Fin.Base                using  ( Fin ; zero ; suc )
open import Data.Fin.Properties          using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.Nat.Base                using  ( ℕ ; zero ; suc ; _^_ )
open import Data.Vec.Base                using  ( Vec ; [] ; _∷_ ; lookup ; map
                                                ; tabulate )
open import Data.Vec.Properties          using  ( lookup∘tabulate
                                                ; tabulate∘lookup
                                                ; tabulate-cong ; tabulate-∘
                                                ; lookup-map ; lookup-zipWith
                                                ; lookup-replicate ; map-∘
                                                ; map-cong ; map-id )
open import Data.Product.Base            using  ( _,_ )
open import Function.Base                using  ( _∘_ )
open import Function.Bundles             using  ( Inverse )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; _≢_ ; refl ; sym
                                                ; trans ; cong ; cong₂
                                                ; module ≡-Reasoning )
                                         renaming ( setoid to ≡-setoid )
open import Relation.Nullary.Decidable   using  ( does ; dec-true
                                                ; dec-false )

import Data.Nat.Base as Nat
import Data.Nat.Properties as Natₚ
import Data.Vec.Functional.Relation.Binary.Pointwise.Properties as PW

-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic          using  ( FinField )
open import Groups.Finite.Setoid  using  ( FiniteSetoid )
open import LinearAlgebra.Basic   using  ( module Vectors )

open ≡-Reasoning using ( begin_ ; step-≡-⟩ ; step-≡-⟨ ; step-≡-∣ ; _∎ )
open FiniteSetoid using ( size )
```
-->

Everything below is over one field `𝔽`, the parameter of the module `Matrices`.

```agda
module Matrices (𝔽 : FinField) where
  open FinField 𝔽
    using ( q ; _+_ ; _*_ ; 0# ; 1# ; +-identityʳ ; *-identityʳ ; zeroʳ
          ; *-comm ; commutativeRingˢ )
  open Vectors 𝔽
    using ( F ; Vector ; 0ᵛ ; _+ᵛ_ ; _·ᵛ_ ; e ; +ᵛ-identityˡ ; ·ᵛ-zeroʳ
          ; ·ᵛ-assoc ; ·ᵛ-distribˡ ; ·ᵛ-identity ; combination
          ; combination-+ ; combination-· ; combination-0ᵛ ; combination-e
          ; tabulate-const ; tuples )

  open import Algebra.Properties.Semiring.Sum
      (CommutativeRingˢ.semiring commutativeRingˢ)
    public using ( sum ; sum-syntax ; sum-cong-≗ )
```

#### Matrices as data

```agda
  -- The n × n matrices over F, as data: n rows.
  Matrix : ℕ → Type
  Matrix n = Vec (Vector n) n

  infixl 7 _*ᵥ_ _·_

  -- A vector times a matrix: the combination of its rows.
  _*ᵥ_ : ∀ {n} → Vector n → Matrix n → Vector n
  v *ᵥ A = combination v A

  -- The product of matrices, row by row.
  _·_ : ∀ {n} → Matrix n → Matrix n → Matrix n
  A · B = map (_*ᵥ B) A

  -- The identity matrix: the standard basis as rows.
  I : ∀ {n} → Matrix n
  I = tabulate e

  -- The scalar matrix c I.
  scalar : ∀ {n} → F → Matrix n
  scalar c = map (c ·ᵛ_) I
```

#### Matrices as functions

```agda
  -- Vectors and matrices as functions, the textbook's (a_ij).
  Vectorᶠ Matrixᶠ : ℕ → Type
  Vectorᶠ n = Fin n → F
  Matrixᶠ n = Fin n → Fin n → F

  infixl 7 _·ᶠ_

  -- The textbook's product, (A B)_ij = ∑ₖ a_ik b_kj ...
  _·ᶠ_ : ∀ {n} → Matrixᶠ n → Matrixᶠ n → Matrixᶠ n
  (A ·ᶠ B) i j = ∑[ k < _ ] (A i k * B k j)

  -- ... and identity.
  Iᶠ : ∀ {n} → Matrixᶠ n
  Iᶠ i j = if does (i ≟ᶠ j) then 1# else 0#

  -- Matrices as functions are equal entry by entry.
  matrixᶠ-setoid : ℕ → Setoid 0ℓ 0ℓ
  matrixᶠ-setoid n = PW.setoid (PW.setoid (≡-setoid F) n) n
```

#### The bridge

```agda
  -- A function's matrix ...
  toMatrix : ∀ {n} → Matrixᶠ n → Matrix n
  toMatrix A = tabulate (λ i → tabulate (A i))

  -- ... and a matrix's entries.
  entries : ∀ {n} → Matrix n → Matrixᶠ n
  entries A i j = lookup (lookup A i) j

  -- The entries of a function's matrix are the function's values ...
  entries-toMatrix : ∀ {n} (A : Matrixᶠ n) i j
    → entries (toMatrix A) i j ≡ A i j
  entries-toMatrix A i j =
    trans (cong (λ r → lookup r j) (lookup∘tabulate _ i)) (lookup∘tabulate _ j)

  -- ... and the matrix of a matrix's entries is the matrix.
  toMatrix-entries : ∀ {n} (A : Matrix n) → toMatrix (entries A) ≡ A
  toMatrix-entries A =
    trans  (tabulate-cong (λ i → tabulate∘lookup (lookup A i)))
           (tabulate∘lookup A)

  -- Functions equal entry by entry have the same matrix.
  toMatrix-cong : ∀ {n} {A B : Matrixᶠ n} → (∀ i j → A i j ≡ B i j)
    → toMatrix A ≡ toMatrix B
  toMatrix-cong e = tabulate-cong (λ i → tabulate-cong (e i))

  -- The bridge: the two forms are in bijection.
  bridge : ∀ {n} → Inverse (matrixᶠ-setoid n) (≡-setoid (Matrix n))
  bridge = record
    { to         = toMatrix
    ; from       = entries
    ; to-cong    = toMatrix-cong
    ; from-cong  = λ { refl i j → refl }
    ; inverse    = (λ {A} {B} e → trans (toMatrix-cong e) (toMatrix-entries A))
                   , λ { {A} refl → entries-toMatrix A }
    }
```

An entry of `v A` is `∑ᵢ vᵢ a_ij`, so the bridge carries the product: an entry
of `A B` is `∑ₖ a_ik b_kj`.

```agda
  -- An entry of a combination ...
  lookup-combination :
    ∀ {k n} (c : Vector k) (vs : Vec (Vector n) k) (j : Fin n)
    → lookup (combination c vs) j
      ≡ ∑[ i < k ] (lookup c i * lookup (lookup vs i) j)
  lookup-combination []        []        j = lookup-replicate j 0#
  lookup-combination (a ∷ c)  (v ∷ vs)  j = begin
    lookup (a ·ᵛ v +ᵛ combination c vs) j
      ≡⟨ lookup-zipWith _+_ j (a ·ᵛ v) (combination c vs) ⟩
    lookup (a ·ᵛ v) j + lookup (combination c vs) j
      ≡⟨ cong₂ _+_ (lookup-map j (a *_) v) (lookup-combination c vs j) ⟩
    a * lookup v j + ∑[ i < _ ] (lookup c i * lookup (lookup vs i) j)  ∎

  -- ... so an entry of a product is the textbook's ...
  entries-· : ∀ {n} (A B : Matrix n) i j
    → entries (A · B) i j ≡ (entries A ·ᶠ entries B) i j
  entries-· A B i j = begin
    lookup (lookup (map (_*ᵥ B) A) i) j
      ≡⟨ cong (λ r → lookup r j) (lookup-map i (_*ᵥ B) A) ⟩
    lookup (lookup A i *ᵥ B) j
      ≡⟨ lookup-combination (lookup A i) B j ⟩
    (entries A ·ᶠ entries B) i j  ∎

  -- ... and the bridge carries the product ...
  toMatrix-· : ∀ {n} (A B : Matrixᶠ n)
    → toMatrix (A ·ᶠ B) ≡ toMatrix A · toMatrix B
  toMatrix-· A B = begin
    toMatrix (A ·ᶠ B)
      ≡⟨ toMatrix-cong (λ i j → sum-cong-≗ (λ k →
           sym (cong₂ _*_ (entries-toMatrix A i k) (entries-toMatrix B k j)))) ⟩
    toMatrix (entries (toMatrix A) ·ᶠ entries (toMatrix B))
      ≡⟨ toMatrix-cong (λ i j → sym (entries-· (toMatrix A) (toMatrix B) i j)) ⟩
    toMatrix (entries (toMatrix A · toMatrix B))
      ≡⟨ toMatrix-entries _ ⟩
    toMatrix A · toMatrix B  ∎

  -- ... and the identity.
  toMatrix-I : ∀ {n} → toMatrix {n} Iᶠ ≡ I
  toMatrix-I = refl
```

#### The laws of the product

`(v A) B = v (A B)`, by induction on `v` and the rows of `A`, since a
combination is linear in its coefficients; associativity follows row by row.

```agda
  -- A vector times a product.
  *ᵥ-· : ∀ {n} (v : Vector n) (A B : Matrix n) → (v *ᵥ A) *ᵥ B ≡ v *ᵥ (A · B)
  *ᵥ-· v A B = go v A
    where
    go : ∀ {k} (c : Vector k) (rows : Vec (Vector _) k)
      → combination (combination c rows) B ≡ combination c (map (_*ᵥ B) rows)
    go []        []          = combination-0ᵛ B
    go (a ∷ c)  (r ∷ rows)  = begin
      combination (a ·ᵛ r +ᵛ combination c rows) B
        ≡⟨ combination-+ (a ·ᵛ r) (combination c rows) B ⟩
      combination (a ·ᵛ r) B +ᵛ combination (combination c rows) B
        ≡⟨ cong₂ _+ᵛ_ (combination-· a r B) (go c rows) ⟩
      a ·ᵛ (r *ᵥ B) +ᵛ combination c (map (_*ᵥ B) rows)  ∎

  -- The product is associative.
  ·-assoc : ∀ {n} (A B C : Matrix n) → (A · B) · C ≡ A · (B · C)
  ·-assoc A B C =
    trans (sym (map-∘ (_*ᵥ C) (_*ᵥ B) A)) (map-cong (λ r → *ᵥ-· r B C) A)

  -- A basis vector times a matrix is a row.
  e-*ᵥ : ∀ {n} (i : Fin n) (A : Matrix n) → e i *ᵥ A ≡ lookup A i
  e-*ᵥ = combination-e

  -- I is an identity on the left ...
  ·-identityˡ : ∀ {n} (A : Matrix n) → I · A ≡ A
  ·-identityˡ A = begin
    map (_*ᵥ A) (tabulate e)  ≡⟨ tabulate-∘ (_*ᵥ A) e ⟨
    tabulate (λ i → e i *ᵥ A) ≡⟨ tabulate-cong (λ i → e-*ᵥ i A) ⟩
    tabulate (lookup A)       ≡⟨ tabulate∘lookup A ⟩
    A                         ∎
```

On the right, `v I = v`: `I`'s rows after the first are 0 followed by the rows
of the smaller identity, and a combination of such rows begins with 0.

```agda
  private
    -- A combination of rows that begin with 0 begins with 0.
    combination-0∷ : ∀ {k n} (c : Vector k) (vs : Vec (Vector n) k)
      → combination c (map (0# ∷_) vs) ≡ 0# ∷ combination c vs
    combination-0∷ []        []        = refl
    combination-0∷ (a ∷ c)  (v ∷ vs)  = begin
      (a * 0# ∷ a ·ᵛ v) +ᵛ combination c (map (0# ∷_) vs)
        ≡⟨ cong ((a * 0# ∷ a ·ᵛ v) +ᵛ_) (combination-0∷ c vs) ⟩
      (a * 0# + 0#) ∷ (a ·ᵛ v +ᵛ combination c vs)
        ≡⟨ cong (_∷ (a ·ᵛ v +ᵛ combination c vs))
                (trans (+-identityʳ (a * 0#)) (zeroʳ a)) ⟩
      0# ∷ (a ·ᵛ v +ᵛ combination c vs)  ∎

  -- A vector times I is the vector ...
  *ᵥ-I : ∀ {n} (v : Vector n) → v *ᵥ I ≡ v
  *ᵥ-I []       = refl
  *ᵥ-I (a ∷ v)  = begin
    a ·ᵛ e zero +ᵛ combination v (tabulate (e ∘ suc))
      ≡⟨ cong  (λ rows → a ·ᵛ e zero +ᵛ combination v rows)
               (tabulate-∘ (0# ∷_) e) ⟩
    a ·ᵛ e zero +ᵛ combination v (map (0# ∷_) I)
      ≡⟨ cong (a ·ᵛ e zero +ᵛ_) (combination-0∷ v I) ⟩
    (a * 1# + 0#) ∷ (a ·ᵛ tabulate (λ j → 0#) +ᵛ v *ᵥ I)
      ≡⟨ cong₂ _∷_ (trans (+-identityʳ (a * 1#)) (*-identityʳ a))
                   (cong₂ _+ᵛ_ (trans  (cong (a ·ᵛ_) (tabulate-const 0#))
                                       (·ᵛ-zeroʳ a))
                               (*ᵥ-I v)) ⟩
    a ∷ (0ᵛ +ᵛ v)  ≡⟨ cong (a ∷_) (+ᵛ-identityˡ v) ⟩
    a ∷ v          ∎

  -- ... so I is an identity on the right.
  ·-identityʳ : ∀ {n} (A : Matrix n) → A · I ≡ A
  ·-identityʳ A = trans (map-cong *ᵥ-I A) (map-id A)
```

#### The matrices as a finite setoid

```agda
  -- The n × n matrices: n-tuples of vectors of Fⁿ.
  matrices : ∀ n → FiniteSetoid (≡-setoid (Matrix n))
  matrices n = tuples n n

  -- There are q^(n²) of them.
  ∣matrices∣ : ∀ n → size (matrices n) ≡ q ^ (n Nat.* n)
  ∣matrices∣ n = Natₚ.^-*-assoc q n n
```

#### The scalar matrices

The entries of `I` are 1 on the diagonal and 0 off it, so `c I` has `c` on its
diagonal and determines `c`.  `c I` times `B`, and `B` times `c I`, are both `B`
with every row multiplied by `c`, so scalar matrices commute with every matrix.

```agda
  -- The diagonal of I is 1 ...
  Iᶠ-diag : ∀ {n} (i : Fin n) → Iᶠ i i ≡ 1#
  Iᶠ-diag i = cong (λ b → if b then 1# else 0#) (dec-true (i ≟ᶠ i) refl)

  -- ... and off it, I is 0.
  Iᶠ-off : ∀ {n} {i j : Fin n} → i ≢ j → Iᶠ i j ≡ 0#
  Iᶠ-off {i = i} {j} i≢j =
    cong (λ b → if b then 1# else 0#) (dec-false (i ≟ᶠ j) i≢j)

  -- Matrices with the same entries are equal.
  entries-injective : ∀ {n} {A B : Matrix n}
    → (∀ k l → entries A k l ≡ entries B k l)
    → A ≡ B
  entries-injective {A = A} {B} eq =
    trans (sym (toMatrix-entries A))
          (trans (toMatrix-cong eq) (toMatrix-entries B))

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

  -- c I has c as its first entry, so it determines c.
  scalar-injective : ∀ {n} {c d} → scalar {suc n} c ≡ scalar d → c ≡ d
  scalar-injective {n} {c} {d} eq = begin
    c                         ≡⟨ *-identityʳ c ⟨
    c * 1#                    ≡⟨ cong (c *_) (Iᶠ-diag {suc n} zero) ⟨
    c * Iᶠ {suc n} zero zero  ≡⟨ entries-scalar {suc n} c zero zero ⟨
    entries (scalar {suc n} c) zero zero
      ≡⟨ cong (λ A → entries A zero zero) eq ⟩
    entries (scalar {suc n} d) zero zero
      ≡⟨ entries-scalar {suc n} d zero zero ⟩
    d * Iᶠ {suc n} zero zero  ≡⟨ cong (d *_) (Iᶠ-diag {suc n} zero) ⟩
    d * 1#                    ≡⟨ *-identityʳ d ⟩
    d                         ∎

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
