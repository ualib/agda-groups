---
layout: default
file: "src/Groups/Linear/Examples/Isomorphism.lagda.md"
title: "Groups.Linear.Examples.Isomorphism module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Example: GL₂(2) ≅ S₃

This is the `Groups.Linear.Examples.Isomorphism` module of the agda-groups library.

**`GL₂(2) ≅ S₃`** (Rose, Exercise 44, p. 21: "`GL₂(ℤ₂) ≅ Σ₃`"; Wilson, p. 44),
through the action of `GL₂(2)` on the three nonzero vectors of `F₂²`: `g` is
sent to the permutation of their positions that `g⁻¹` makes, a homomorphism into
`Sym(3)`, and onto it.  The map is given by a table of indices; that each of its
six permutations is the one `g⁻¹` makes is decided (`h-is-the-action`), and so
are the laws of the isomorphism, over the six elements of each group.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Linear.Examples.Isomorphism where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base               using  ( Fin )
open import Data.Fin.Patterns           using  ( 0F ; 1F ; 2F ; 3F ; 4F ; 5F )
open import Data.Fin.Properties         using  ( all? ) renaming ( _≟_ to _≟ᶠ_ )
open import Data.Nat.Primality          using  ( prime? )
open import Data.Vec.Base               using  ( Vec ; [] ; _∷_ ; lookup
                                               ; tabulate )
open import Data.Vec.Properties         using  ( lookup∘tabulate ; ≡-dec )
open import Function.Bundles            using  ( Func )
open import Relation.Binary.PropositionalEquality
                                        using  ( _≡_ ; sym ; trans ; cong )
open import Relation.Nullary.Decidable  using  ( from-yes )

-- Imports from agda-algebras --------------------------------------------------
open import Setoid.Homomorphisms.Isomorphisms  using  ( _≅_ )

-- Imports from agda-groups ----------------------------------------------------
open import Fields.Basic                   using  ( FinField )
open import Fields.PrimeField              using  ( primeField )
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Finite.Setoid           using  ( FiniteSetoid )
open import Groups.Homomorphisms.Basic     using  ( module Homomorphisms
                                                  ; module Isomorphisms )
open import Groups.Linear.Basic            using  ( module GeneralLinear )
open import Groups.Linear.GL               using  ( module GLTheory )
open import Groups.Permutations.Actions    using  ( Action )
open import Groups.Permutations.Symmetric  using  ( Sym ; symGroup ; Perm ; rank
                                                  ; unrank ; _∘ₚ_ ; _∙ₛ_ )
open import LinearAlgebra.Matrices         using  ( module Matrices )
```
-->

The isomorphism sends the k-th element of `GL₂(2)` to the `φ(k)`-th permutation
of `Sym(3)`, the permutation that `g⁻¹` makes of the positions of the three
nonzero vectors of `F₂²` under the action of `Groups.Linear.GL`: `φ` is the
table 2, 3, 0, 5, 1, 4, and `ψ = 2, 4, 0, 1, 5, 3` is its inverse.  The tables
are not trusted: that `φ`'s permutations are those of the action is decided at
each of the six elements and three vectors (`h-is-the-action`), and the laws of
an isomorphism are decided over the elements of the two groups, so a wrong table
would not check.  The product of the group `Sym(3)` is opaque
(`Groups.Permutations.Symmetric`), so the law for products, which reads it, is
proved in a block that unfolds it, and the two maps stay transparent.

```agda
private
  -- ℤ/2.
  𝔽₂ : FinField
  𝔽₂ = primeField 2 (from-yes (prime? 2))

  module L₂ = GeneralLinear 𝔽₂
  open Matrices 𝔽₂ using ( _·_ )

  open FiniteGroup (L₂.GL 2)
    using () renaming  ( idx to idxᴳ ; enum to enumᴳ
                       ; idx-cong to idx-congᴳ ; all? to allᴳ?
                       ; idx-enum to idx-enumᴳ ; idx-inj to idx-injᴳ )
  open FiniteGroup (Sym 3)
    using () renaming  ( idx-cong to rank-cong ; idx-enum to rank-unrank
                       ; enum-idx to unrank-rank )

  -- The table of the isomorphism, and its inverse.
  φ ψ : Vec (Fin 6) 6
  φ = 2F ∷ 3F ∷ 0F ∷ 5F ∷ 1F ∷ 4F ∷ []
  ψ = 2F ∷ 4F ∷ 0F ∷ 1F ∷ 5F ∷ 3F ∷ []

  -- The six elements of GL₂(2), as a vector, at which a reduction stops
  -- at once.
  elements : Vec (FiniteGroup.Carrier (L₂.GL 2)) 6
  elements = tabulate enumᴳ

  -- The two maps.
  hto : FiniteGroup.Carrier (L₂.GL 2) → Perm 3
  hto g = unrank {3} (lookup φ (idxᴳ g))

  -- The map back, through the inverse table.
  kto : Perm 3 → FiniteGroup.Carrier (L₂.GL 2)
  kto σ = lookup elements (lookup ψ (rank σ))

  -- The tables are inverse.
  φ∘ψ : ∀ r → lookup φ (lookup ψ r) ≡ r
  φ∘ψ = from-yes (all? (λ r → lookup φ (lookup ψ r) ≟ᶠ r))

  -- k (h g) has the index of g, decided at the six indices.
  k∘h-table :
    ∀ i → idxᴳ (lookup elements (lookup ψ (rank (unrank {3} (lookup φ i))))) ≡ i
  k∘h-table = from-yes (all? (λ i →
    idxᴳ (lookup elements (lookup ψ (rank (unrank {3} (lookup φ i))))) ≟ᶠ i))

  -- The maps as maps of setoids.
  h : Func (FiniteGroup.setoid (L₂.GL 2)) (FiniteGroup.setoid (Sym 3))
  h = record  { to = hto
              ; cong = λ {x} {y} e →
                  cong (λ i → Perm.images (unrank {3} (lookup φ i)))
                       (idx-congᴳ {x} {y} e) }

  k : Func (FiniteGroup.setoid (Sym 3)) (FiniteGroup.setoid (L₂.GL 2))
  k = record  { to = kto
              ; cong = λ {σ} {τ} e →
                  cong (λ r → L₂.matrix (lookup elements (lookup ψ r)))
                       (rank-cong {σ} {τ} e) }

  -- The product law at x and y.
  Law : FiniteGroup.Carrier (L₂.GL 2) → FiniteGroup.Carrier (L₂.GL 2) → Set
  Law x y = Perm.images (hto (x L₂.∙ y)) ≡ Perm.images (hto x ∘ₚ hto y)

  -- It respects equality in each factor.
  respʸ : ∀ x {y y′} → L₂.matrix y ≡ L₂.matrix y′ → Law x y → Law x y′
  respʸ x {y} {y′} e p =
    trans  (cong (λ i → Perm.images (unrank {3} (lookup φ i)))
                 (idx-congᴳ {x L₂.∙ y′} {x L₂.∙ y}
                            (cong (L₂.matrix x ·_) (sym e))))
           (trans p (cong (λ i → Perm.images (hto x ∘ₚ unrank {3} (lookup φ i)))
                          (idx-congᴳ {y} {y′} e)))

  -- ... and in the first.
  respˣ : ∀ {x x′} → L₂.matrix x ≡ L₂.matrix x′ → (∀ y → Law x y)
    → (∀ y → Law x′ y)
  respˣ {x} {x′} e p y =
    trans  (cong (λ i → Perm.images (unrank {3} (lookup φ i)))
                 (idx-congᴳ {x′ L₂.∙ y} {x L₂.∙ y}
                            (cong (_· L₂.matrix y) (sym e))))
           (trans  (p y)
                   (cong (λ i → Perm.images (unrank {3} (lookup φ i) ∘ₚ hto y))
                         (idx-congᴳ {x} {x′} e)))

  -- h preserves the product, decided over the 36 pairs of elements ...
  h-∙ : ∀ x y → Law x y
  h-∙ = from-yes
      (allᴳ?  (λ {x} {x′} → respˣ {x} {x′})
              (λ x → allᴳ?  (λ {y} {y′} → respʸ x {y} {y′})
                            (λ y → ≡-dec _≟ᶠ_  (Perm.images (hto (x L₂.∙ y)))
                                               (Perm.images (hto x ∘ₚ hto y)))))

  -- ... and k inverts it on both sides.
  h∘k : ∀ σ → Perm.images (hto (kto σ)) ≡ Perm.images σ
  h∘k σ =
    trans  (cong  (λ i → Perm.images (unrank {3} (lookup φ i)))
                  (trans
                      (idx-congᴳ
                          {lookup elements (lookup ψ (rank σ))}
                          {enumᴳ (lookup ψ (rank σ))}
                          (cong  L₂.matrix
                                 (lookup∘tabulate enumᴳ (lookup ψ (rank σ)))))
                      (idx-enumᴳ (lookup ψ (rank σ)))))
           (trans  (cong (λ r → Perm.images (unrank {3} r)) (φ∘ψ (rank σ)))
                   (unrank-rank σ))

  -- k undoes h.
  k∘h : ∀ g → L₂.matrix (kto (hto g)) ≡ L₂.matrix g
  k∘h g = idx-injᴳ {kto (hto g)} {g} (k∘h-table (idxᴳ g))

  -- The position to which g⁻¹ moves the i-th nonzero vector of F₂².
  move : FiniteGroup.Carrier (L₂.GL 2) → Fin 3 → Fin 3
  move g i = FiniteSetoid.idx (GLTheory.nonzeroFinite 𝔽₂ 2)
               (Action._·_ (GLTheory.onVectors 𝔽₂ 2)
                           (FiniteSetoid.enum (GLTheory.nonzeroFinite 𝔽₂ 2) i)
                           (g L₂.⁻¹))

  -- The table is the action: for each of the six elements g, h g is the
  -- permutation of the positions that g⁻¹ makes, decided.
  h-is-the-action : ∀ j i
    → lookup (Perm.images (hto (lookup elements j))) i
      ≡ move (lookup elements j) i
  h-is-the-action = from-yes (all? (λ j → all? (λ i →
    lookup (Perm.images (hto (lookup elements j))) i
      ≟ᶠ move (lookup elements j) i)))

  opaque
    unfolding _∙ₛ_
    -- h preserves products, the product of Sym(3) unfolded.
    h-∙ₛ : Homomorphisms.PreservesProduct (L₂.glGroup 2) (symGroup 3) h
    h-∙ₛ = h-∙

-- GL₂(2) ≅ S₃ (Rose, Exercise 44; Wilson, p. 44).
GL₂[2]≅S₃ : FiniteGroup.algebra (L₂.GL 2) ≅ FiniteGroup.algebra (Sym 3)
GL₂[2]≅S₃ =
  Isomorphisms.groupIso (L₂.glGroup 2) (symGroup 3) h k h-∙ₛ h∘k k∘h
```
