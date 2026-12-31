---
layout: default
file: "src/Groups/Factorization/Basic.lagda.md"
title: "Groups.Factorization.Basic module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Factorizations of a finite group

This is the `Groups.Factorization.Basic` module of the agda-groups library.

A finite group `G` is *factorized* by two subgroups `A` and `B` when `G = AB`,
that is, when every element of `G` is a product `a b` with `a` in `A` and `b` in
`B` (Dixon, *Problems in Group Theory*, Chapter 9, calls `G` *factorizable* when
`A` and `B` are proper).  The statement is the Agda Universal Algebra Library's
`Factors (set A) (set B)`, and it is decided over `G`'s enumeration by the
decider of the set `AB`, `Groups.Subgroups.Basic`'s `A ∙ᵈ B`.  This module gives
the elementary facts about factorizations that need no action, as follows:

+  **The order criterion** (Dixon 9.T.1): `|A| |B| ≤ |G| |A ∩ B|`, with equality
   exactly when `G = AB`.  It follows from the product formula of
   `Groups.Subgroups.Products` (Aschbacher (1.7)(3)), `|AB| |A ∩ B| = |A| |B|`,
   since `AB` is a subset of `G`.
+  **Conjugates of the factors**: if `G = AB`, then `G = A^g B^h` for all `g`
   and `h` in `G` (Dixon 9.7), where `A^g = g⁻¹ A g` is Aschbacher's conjugate;
   and `A^g ∩ B^h` is a conjugate of `A ∩ B`.  Both come from one element `k`
   with `A^g = A^k` and `B^h = B^k`.
+  **No factorization by two conjugates** (Kurzweil and Stellmacher, Exercise
   1.1.5; Dixon 9.8): if `G = A A^g`, then `G = A`; so a proper subgroup is
   never conjugate to a subgroup that it factorizes `G` with.
+  **Overgroups of a factor** (Kurzweil and Stellmacher 1.1.11, the Dedekind
   identity; Aschbacher (1.14)): if `G = AB` and `A ⊆ C`, then `G = CB`, and
   `C = A (B ∩ C)`, by the Agda Universal Algebra Library's `dedekindˡ`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Factorization.Basic where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Nat.Base                using  ( _*_ ; _≤_ ; >-nonZero )
open import Data.Nat.Properties          using  ( *-monoˡ-≤ ; *-cancelʳ-≡
                                                ; ≤-reflexive ; ≤-trans )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ ; _×_
                                                ; ∃-syntax )
open import Function.Base                using  ( id )
open import Function.Bundles             using  ( _⇔_ ; mk⇔ )
open import Level                        using  ( Level )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; sym ; trans ; cong )
open import Relation.Nullary.Decidable   using  ( Dec )
open import Relation.Nullary.Negation    using  ( ¬_ )
open import Relation.Unary               using  ( _∈_ ; _∉_ ; _⊆_ ; _≐_ )
open import Relation.Unary.Properties    using  ( ≐-sym ; ≐-trans )

import Algebra.Properties.Group as GroupProperties
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group  using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Complements
                                     using  ( module Complements )
open import Classical.Structures.Group.Complexes
                                     using  ( module Complex )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )
open import Classical.Structures.Group.Dedekind
                                     using  ( dedekindˡ )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; DecSubgroup )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group         using  ( FiniteGroup )
open import Groups.Finite.Subset        using  ( DecSubset ; module Counting )
open import Groups.Permutations.Actions using  ( module Actions )
open import Groups.Subgroups.Basic      using  ( module Subgroups )
open import Groups.Subgroups.Cosets     using  ( module Cosets )
open import Groups.Subgroups.Normalizers
                                        using  ( module Normalizers )
open import Groups.Subgroups.Products   using  ( module Products )

private variable α ρ : Level
```
-->

Everything below is about one finite group `𝔾`, the parameter of the module
`Factorizations`.

<!--
```agda
module Factorizations (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using ( Carrier ; setoid ; finite ; order ; all? )
  open Setoid setoid  using ( _≈_ ) renaming ( refl to ≈refl ; sym to ≈sym )
  open Group-Op 𝒢     using ( _∙_ ; _⁻¹ ; ∙-cong ; assoc-law )
  open Complements 𝒢  using ( Factors-least )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using  ( \\-leftDividesʳ ; //-rightDividesˡ
                                       ; //-rightDividesʳ )
  open SetoidReasoning setoid   using  ( begin_ ; step-≈-⟩ ; step-≈-⟨ ; _∎ )
  open Complex 𝒢                using  ( ∙ᶜ-mono )
  open Conjugate 𝒢              using  ( conj-syntax ; conj-cong ; conj-∙-hom
                                       ; conj-conj⁻¹ ; conj⁻¹-conj )
  open Subgroups 𝔾              using  ( set ; isSubgroup ; ∣_∣ ; _∩ᵈ_ ; _∙ᵈ_
                                       ; preimage ; normalizer )
  open Actions 𝔾                using  ( SameConjugate ; ≈⇒sameConjugate
                                       ; normalizes⇒sameConjugate )
  open Normalizers 𝔾            using  ( H⊆N[H] )
  open Cosets 𝔾                 using  ( 0<∣H∣ )
  open Products 𝔾               using  ( product-formula ; ∣NK∣≡∣G∣ )
  open Counting finite          using  ( ∣P∣≤n ; ∣P∣≡n⇒∈P )
                                renaming ( ∣_∣ to ∣_∣ˢ )
  open DecSubset                using () renaming ( set to setˢ )

  private variable ℓ ℓ′ ℓ″ : Level
```
-->

#### G = AB

`Factors (set A) (set B)` says that every element is a product of a member of
`A` and a member of `B`; the Agda Universal Algebra Library's `Factors-sym`
reads it in either order, `G = AB` exactly when `G = BA`.  Both are re-exported.
The statement is decided by asking the decider of `AB` about every element of
`G`'s enumeration, as `Groups.Subgroups.Notions`' `isComplement?` does.

```agda
  -- G = AB, and G = AB exactly when G = BA.
  open Complements 𝒢 public using ( Factors ; Factors-sym )

  -- G = AB, decided.
  factors? : (A : DecSubgroup 𝒢 ℓ) (B : DecSubgroup 𝒢 ℓ′)
    → Dec (Factors (set A) (set B))
  factors? A B = all? (DecSubset.respects (A ∙ᵈ B)) (DecSubset.decide (A ∙ᵈ B))
```

#### The order criterion

The product formula of `Groups.Subgroups.Products` (Aschbacher (1.7)(3)) says
`|AB| |A ∩ B| = |A| |B|`.  The set `AB` lies in `G`, so `|AB| ≤ |G|`, which
gives the inequality.  If `G = AB`, then `|AB| = |G|` (`Products`' `∣NK∣≡∣G∣`),
which gives the equality.  Conversely, the equality gives
`|AB| |A ∩ B| = |G| |A ∩ B|`, and `|A ∩ B|` is positive, so `|AB| = |G|`, and a
subset of `G` with `|G|` elements holds every element (`Groups.Finite.Subset`'s
`∣P∣≡n⇒∈P`).

```agda
  module _ (A : DecSubgroup 𝒢 ℓ) (B : DecSubgroup 𝒢 ℓ′) where

    -- Dixon 9.T.1: |A| |B| ≤ |G| |A ∩ B| ...
    ∣A∣*∣B∣≤∣G∣*∣A∩B∣ : ∣ A ∣ * ∣ B ∣ ≤ order * ∣ A ∩ᵈ B ∣
    ∣A∣*∣B∣≤∣G∣*∣A∩B∣ =
      ≤-trans  (≤-reflexive (sym (product-formula A B)))
               (*-monoˡ-≤ ∣ A ∩ᵈ B ∣ (∣P∣≤n (A ∙ᵈ B)))

    -- ... with equality exactly when G = AB.
    factors⇔orders :
      Factors (set A) (set B) ⇔ (∣ A ∣ * ∣ B ∣ ≡ order * ∣ A ∩ᵈ B ∣)
    factors⇔orders = mk⇔ to from
      where
      to : Factors (set A) (set B) → ∣ A ∣ * ∣ B ∣ ≡ order * ∣ A ∩ᵈ B ∣
      to fac = trans  (sym (product-formula A B))
                      (cong (_* ∣ A ∩ᵈ B ∣) (∣NK∣≡∣G∣ A B fac))

      from : ∣ A ∣ * ∣ B ∣ ≡ order * ∣ A ∩ᵈ B ∣ → Factors (set A) (set B)
      from e = ∣P∣≡n⇒∈P (A ∙ᵈ B)
        (*-cancelʳ-≡ ∣ A ∙ᵈ B ∣ˢ order ∣ A ∩ᵈ B ∣
                     ⦃ >-nonZero (0<∣H∣ (A ∩ᵈ B)) ⦄
                     (trans (product-formula A B) e))
```

#### Conjugates of the factors

Write `x ^ g` for `g x g⁻¹`, the Agda Universal Algebra Library's conjugation,
so that Aschbacher's `A^g = g⁻¹ A g`, `preimage g A`, is the set of the `x` with
`x ^ g` in `A`.  `Groups.Permutations.Actions`' `SameConjugate A g h` says
`A^g = A^h`; its `≈⇒sameConjugate` gives it for `g ≈ h`, and its
`normalizes⇒sameConjugate` for `g h⁻¹` in `N_G(A)`.  Two facts follow, as
private lemmas of the proofs: `A^(a g) = A^g` for `a` in `A`, since
`(a g) g⁻¹ = a` lies in `A`, which lies in `N_G(A)`
(`Groups.Subgroups.Normalizers`' `H⊆N[H]`); and `A^g` lies in `A` for `g` in
`A`, since conjugation by `g⁻¹` maps `A` into `A`.

```agda
  private
    module _ (A : DecSubgroup 𝒢 ℓ) where
      private
        module A = IsSubgroup (isSubgroup A)
        module N = IsSubgroup (isSubgroup (normalizer A))

      -- For a in A, A^(a g) = A^g.
      preimage-absorb : ∀ {a} g → a ∈ set A → SameConjugate A (a ∙ g) g
      preimage-absorb {a} g a∈A = normalizes⇒sameConjugate A (a ∙ g) g
        (N.respects (≈sym (//-rightDividesʳ g a)) (H⊆N[H] A a∈A))

      -- For g in A, A^g lies in A.
      preimage⊆ : ∀ {g} → g ∈ set A → set (preimage g A) ⊆ set A
      preimage⊆ {g} g∈A {x} m =
        A.respects (conj⁻¹-conj g x) (proj₂ (H⊆N[H] A g∈A m))
```

If `G = AB`, then `g h⁻¹ = a b` for some `a` in `A` and `b` in `B`, and
`k = a⁻¹ g` is `b h`; so `A^g = A^k` and `B^h = B^k`.  Conjugation by `k`
carries the factorization `G = AB` to `G = A^k B^k`, since `x ^ k = a′ b′` gives
`x = a′ ^ k⁻¹ b′ ^ k⁻¹`; so `G = A^g B^h` (Dixon 9.7).  And
`A^g ∩ B^h = A^k ∩ B^k`, which is `(A ∩ B)^k` by definition.  Both proofs take
`k` apart with a `let`: a `with` on `common-conjugate g h` cost 0.6 to 1.1 s in
each of them, where the `let` costs under 20 ms (measured 2026-12-20).

```agda
  module _  (A : DecSubgroup 𝒢 ℓ) (B : DecSubgroup 𝒢 ℓ′)
            (fac : Factors (set A) (set B)) where

    -- If G = AB, one element k gives A^g = A^k and B^h = B^k.
    common-conjugate : (g h : Carrier)
      → ∃[ k ] (SameConjugate A g k × SameConjugate B h k)
    common-conjugate g h with fac (g ∙ h ⁻¹)
    ... | a , b , a∈A , b∈B , gh⁻¹≈ab =
      a ⁻¹ ∙ g ,
      ≐-sym (preimage-absorb A g (IsSubgroup.⁻¹-closed (isSubgroup A) a∈A)) ,
      ≐-sym (≐-trans (≈⇒sameConjugate B k≈bh) (preimage-absorb B h b∈B))
      where
      -- a⁻¹ g = b h.
      k≈bh : a ⁻¹ ∙ g ≈ b ∙ h
      k≈bh = begin
        a ⁻¹ ∙ g                  ≈⟨ ∙-cong ≈refl (//-rightDividesˡ h g) ⟨
        a ⁻¹ ∙ (g ∙ h ⁻¹ ∙ h)     ≈⟨ ∙-cong ≈refl (∙-cong gh⁻¹≈ab ≈refl) ⟩
        a ⁻¹ ∙ (a ∙ b ∙ h)        ≈⟨ ∙-cong ≈refl (assoc-law a b h) ⟩
        a ⁻¹ ∙ (a ∙ (b ∙ h))      ≈⟨ \\-leftDividesʳ a (b ∙ h) ⟩
        b ∙ h                     ∎

    -- Dixon 9.7: if G = AB, then G = A^g B^h.
    factors-conjugates : (g h : Carrier)
      → Factors (set (preimage g A)) (set (preimage h B))
    factors-conjugates g h x =
      let (k , Aᵍ≐Aᵏ , Bʰ≐Bᵏ) = common-conjugate g h in
      ∙ᶜ-mono (proj₂ Aᵍ≐Aᵏ) (proj₂ Bʰ≐Bᵏ) (factors-preimage k x)
      where
      module A = IsSubgroup (isSubgroup A)
      module B = IsSubgroup (isSubgroup B)
      -- G = A^k B^k.
      factors-preimage : ∀ k → Factors (set (preimage k A)) (set (preimage k B))
      factors-preimage k x with fac (x ^ k)
      ... | a , b , a∈A , b∈B , xᵏ≈ab =
        a ^ (k ⁻¹) , b ^ (k ⁻¹) ,
        A.respects (≈sym (conj-conj⁻¹ k a)) a∈A ,
        B.respects (≈sym (conj-conj⁻¹ k b)) b∈B ,
        (begin
          x                         ≈⟨ conj⁻¹-conj k x ⟨
          x ^ k ^ (k ⁻¹)            ≈⟨ conj-cong′ xᵏ≈ab ⟩
          (a ∙ b) ^ (k ⁻¹)          ≈⟨ conj-∙-hom (k ⁻¹) a b ⟩
          a ^ (k ⁻¹) ∙ b ^ (k ⁻¹)   ∎)
        where
        conj-cong′ : ∀ {y z} → y ≈ z → y ^ (k ⁻¹) ≈ z ^ (k ⁻¹)
        conj-cong′ = conj-cong (k ⁻¹)

    -- If G = AB, then A^g ∩ B^h is a conjugate of A ∩ B.
    meet-conjugate : (g h : Carrier)
      → ∃[ k ] (  set (preimage g A ∩ᵈ preimage h B)
               ≐  set (preimage k (A ∩ᵈ B)) )
    meet-conjugate g h =
      let (k , Aᵍ≐Aᵏ , Bʰ≐Bᵏ) = common-conjugate g h in
      k ,
      (λ (p , q) → proj₁ Aᵍ≐Aᵏ p , proj₁ Bʰ≐Bᵏ q) ,
      (λ (p , q) → proj₂ Aᵍ≐Aᵏ p , proj₂ Bʰ≐Bᵏ q)
```

#### No factorization by two conjugates

If `G = A A^g`, then `g = a y` with `a` in `A` and `y ^ g` in `A`; then
`y = a⁻¹ g`, and `y ^ g = g a⁻¹ g g⁻¹ = g a⁻¹`, so `g a⁻¹` and `g` lie in `A`.
So `A^g` lies in `A`, and `G = A A^g` lies in `A`, the product of `A` with
itself (the Agda Universal Algebra Library's `Factors-least`).  If `A` is proper
and `G = AB`, then `B` is not a conjugate of `A`, since `G` would be `A A^g`.

```agda
  module _ (A : DecSubgroup 𝒢 ℓ) where
    private
      module A = IsSubgroup (isSubgroup A)

    -- Kurzweil and Stellmacher, Exercise 1.1.5: if G = A A^g, then G = A.
    factors-conjugate⇒whole : (g : Carrier)
      → Factors (set A) (set (preimage g A)) → ∀ x → x ∈ set A
    factors-conjugate⇒whole g fac with fac g
    ... | a , y , a∈A , yᵍ∈A , g≈ay =
      Factors-least (isSubgroup A) id Aᵍ⊆A fac
      where
      -- g a⁻¹ = y ^ g ...
      ga⁻¹≈yᵍ : g ∙ a ⁻¹ ≈ y ^ g
      ga⁻¹≈yᵍ = begin
        g ∙ a ⁻¹                  ≈⟨ //-rightDividesʳ g (g ∙ a ⁻¹) ⟨
        g ∙ a ⁻¹ ∙ g ∙ g ⁻¹       ≈⟨ ∙-cong (assoc-law g (a ⁻¹) g) ≈refl ⟩
        g ∙ (a ⁻¹ ∙ g) ∙ g ⁻¹
          ≈⟨ ∙-cong (∙-cong ≈refl (∙-cong ≈refl g≈ay)) ≈refl ⟩
        g ∙ (a ⁻¹ ∙ (a ∙ y)) ∙ g ⁻¹
          ≈⟨ ∙-cong (∙-cong ≈refl (\\-leftDividesʳ a y)) ≈refl ⟩
        g ∙ y ∙ g ⁻¹              ∎

      -- ... so g lies in A ...
      g∈A : g ∈ set A
      g∈A = A.respects (//-rightDividesˡ a g)
                       (A.∙-closed (A.respects (≈sym ga⁻¹≈yᵍ) yᵍ∈A) a∈A)

      -- ... and A^g lies in A.
      Aᵍ⊆A : set (preimage g A) ⊆ set A
      Aᵍ⊆A = preimage⊆ A g∈A

    -- Dixon 9.8: if G = AB with A proper, then B is not a conjugate of A.
    factors⇒¬conjugate : (B : DecSubgroup 𝒢 ℓ′) → Factors (set A) (set B)
      → ∃[ x ] x ∉ set A → ∀ g → ¬ (set B ≐ set (preimage g A))
    factors⇒¬conjugate B fac (x , x∉A) g B≐Aᵍ =
      x∉A (factors-conjugate⇒whole g
             (λ y → ∙ᶜ-mono id (proj₁ B≐Aᵍ) (fac y)) x)
```

#### Overgroups of a factor

If `G = AB` and `A ⊆ C`, then every product `a b` is a product `c b`, so
`G = CB`.  The Agda Universal Algebra Library's `dedekindˡ`, for `A ⊆ C` with
`C` a subgroup, says `A (B ∩ C) = AB ∩ C`, Dedekind's law (Aschbacher (1.14));
with `AB = G`, the right side is `C`.

```agda
  module _  (A : DecSubgroup 𝒢 ℓ) (B : DecSubgroup 𝒢 ℓ′)
            (C : DecSubgroup 𝒢 ℓ″) where

    -- If G = AB and A ⊆ C, then G = CB ...
    factors-overgroup : Factors (set A) (set B) → set A ⊆ set C
      → Factors (set C) (set B)
    factors-overgroup fac A⊆C x = ∙ᶜ-mono A⊆C id (fac x)

    -- ... and C = A (B ∩ C) (Kurzweil and Stellmacher 1.1.11, the Dedekind
    -- identity).
    dedekind-identity : Factors (set A) (set B) → set A ⊆ set C
      → set C ≐ setˢ (A ∙ᵈ (B ∩ᵈ C))
    dedekind-identity fac A⊆C =
      (λ {x} x∈C → proj₂ (dedekindˡ 𝒢 (isSubgroup C) A⊆C) (fac x , x∈C)) ,
      (λ m → proj₂ (proj₁ (dedekindˡ 𝒢 (isSubgroup C) A⊆C) m))
```
