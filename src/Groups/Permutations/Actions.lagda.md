---
layout: default
file: "src/Groups/Permutations/Actions.lagda.md"
title: "Groups.Permutations.Actions module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### Actions of a finite group

This is the `Groups.Permutations.Actions` module of the agda-groups library.

An **action** of a finite group `G` on a setoid `X` assigns to each `x` in `X`
and `g` in `G` an element `x · g` of `X`, so that `x · 1 = x` and
`x · (g h) = (x · g) · h`.  This is a *right* action, as Aschbacher writes one
(*Finite Group Theory*, § 5, a permutation representation, with `xg` the image
of `x` under `g`, so that `x(gh) = (xg)h`), and as the Agda Universal Algebra
Library's `RightAction` is.  The convention decides the rest of the theory, as
follows:

+  **the coset action** is Aschbacher's (5.4): `G` acts on the right cosets
   `H x` of a subgroup `H` by right multiplication, `H x · g = H (x g)`, on the
   right coset space of `Groups.Subgroups.Cosets`;
+  **conjugation** is (5.5): `x · g = g⁻¹ x g`, which is `x ^ (g⁻¹)` in the Agda
   Universal Algebra Library's notation, where `x ^ g` is `g x g⁻¹`;
+  **the conjugate of a subgroup** `H` by `g` is Aschbacher's `H^g = g⁻¹ H g`,
   the set of the `x` with `g x g⁻¹` in `H`, which is `Groups.Subgroups.Basic`'s
   `preimage g H`, and `(H^g)^k = H^(g k)`.

The setoid is acted on up to its own equality: `x ≈ y` and `g ≈ h` give
`x · g ≈ y · h`.  So `G` acts on a coset space, or on the conjugates of a
subgroup, which are `G`'s elements under a coarser equality, without a choice of
representatives.  Each element acts invertibly, by the action's laws alone.  The
theory of orbits and stabilizers is `Groups.Permutations.Orbits`.

The module gives the record and its laws; equivalence of actions
(Aschbacher, § 5: a bijection that commutes with the actions); the
passage from the Agda Universal Algebra Library's `RightAction`, an
action on a bare type under `≡`, and back to one on `Fin n` for an
action on a finite setoid; the action of a subgroup, by restriction; and
the actions that later modules use, as follows:

+  the natural action of `Sym(n)` on `Fin n`, `i · σ = σ⁻¹(i)`, since
   `Groups.Permutations.Symmetric`'s product applies its right factor first;
+  the action on the decidable subsets of `X` that an action on `X` induces
   (Aschbacher (5.3)), `Y · g = {y g : y ∈ Y}`;
+  `G` acting on itself by right multiplication and by conjugation (5.5);
+  `G` acting on the right cosets of `H` by right multiplication (5.4), and on
   the left cosets, agda-algebras' `CosetAction`, by `g H · k = k⁻¹ g H`, the
   two equivalent through `x ↦ x⁻¹`;
+  `G` acting on the conjugates of `H`: the setoid of `G`'s elements with `g`
   and `h` the same when `H^g ≐ H^h`, which holds exactly when `g h⁻¹`
   normalizes `H`, so that it is the right coset space of `N_G(H)`, and `G` acts
   on it by right multiplication, `H^g · k = H^(g k)`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Permutations.Actions where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Base                using  ( Fin )
open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ ; _×_
                                                ; ∃-syntax )
open import Data.Vec.Base                using  ( lookup )
open import Data.Vec.Properties          using  ( lookup∘tabulate )
open import Function.Base                using  ( id ; _∘_ )
open import Function.Bundles             using  ( Inverse ; _⇔_ ; mk⇔ )
open import Level                        using  ( Level ; _⊔_ )
                                         renaming ( suc to lsuc )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.Definitions  using  ( Decidable )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; trans ; cong ; cong₂ )
open import Relation.Nullary.Decidable   using  ( map′ )
open import Relation.Unary               using  ( Pred ; _∈_ ; _≐_ )
open import Relation.Unary.Relation.Binary.Equality
                                         using  ( ≐-setoid ; ≐-isEquivalence )

import Algebra.Properties.Group as GroupProperties
import Relation.Binary.Construct.On as On
import Relation.Binary.PropositionalEquality as ≡
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group  using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Congruences
                                     using  ( module GroupCongruences )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )
open import Classical.Structures.Group.Cosets
                                     using  ( module Coset )
open import Classical.Structures.Group.GSet
                                     using  ( module CosetAction )
open import Classical.Structures.Group.IndexAction
                                     using  ( RightAction )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; DecSubgroup )
open import Overture.Relations       using  ( Equivalence )
open import Setoid.Relations.Quotients
                                     using  ( _/_ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group             using  ( FiniteGroup )
open import Groups.Finite.Setoid            using  ( FiniteSetoid )
open import Groups.Finite.Subset            using  ( DecSubset ; subsetoid )
open import Groups.Finite.Sum               using  ( module Partition )
open import Groups.Permutations.Symmetric   using  ( Perm ; Sym ; preimages
                                                   ; _∙ₛ_ ; εₛ )
                                            renaming ( ⁻¹-cong to ⁻¹ₚ-cong )
open import Groups.Subgroups.Basic          using  ( module Subgroups )
open import Groups.Subgroups.Cosets         using  ( module Cosets )
open import Groups.Subgroups.Group          using  ( module AsGroup )

private variable α ρ ξ ℓ ξ′ ℓ′ ι p : Level

open FiniteSetoid using ( size ; enum ; idx ; enum-idx ; idx-cong ; idx-enum )
```
-->

#### The record

`Action 𝔾 X` is the structure of an action of the finite group `𝔾` on the setoid
`X`: the map `_·_`, which respects both equalities, the identity law and the law
of a right action.

```agda
record Action (𝔾 : FiniteGroup α ρ) (X : Setoid ξ ℓ) : Type (α ⊔ ρ ⊔ ξ ⊔ ℓ)
  where
  open FiniteGroup 𝔾  using () renaming ( Carrier to G )
  open Setoid (FiniteGroup.setoid 𝔾)
                      using () renaming ( _≈_ to _≈ᴳ_ ; refl to ≈ᴳrefl )
  open Group-Op (FiniteGroup.group 𝔾)
                      using ( _∙_ ; ε ; _⁻¹ ; invˡ-law ; invʳ-law )
  open Setoid X       using ( Carrier ; _≈_ )
                      renaming ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans )

  infixl 6 _·_
  field
    _·_     : Carrier → G → Carrier
    ·-cong  : ∀ {x y g h} → x ≈ y → g ≈ᴳ h → x · g ≈ y · h
    ·-ε     : ∀ x → x · ε ≈ x
    ·-∙     : ∀ x g h → x · (g ∙ h) ≈ (x · g) · h
```

Each element acts invertibly: acting by `g` and then by `g⁻¹`, or by `g⁻¹` and
then by `g`, is the identity, by the law of a right action, the inverse laws of
the group and the identity law.  So each element acts one to one, and
`x · g ≈ y` exactly when `x ≈ y · g⁻¹`.

```agda
  -- Acting by g, then by g⁻¹, is the identity ...
  ·-⁻¹ : ∀ x g → (x · g) · g ⁻¹ ≈ x
  ·-⁻¹ x g =
    ≈trans (≈sym (·-∙ x g (g ⁻¹))) (≈trans (·-cong ≈refl (invʳ-law g)) (·-ε x))

  -- ... and so is acting by g⁻¹, then by g.
  ⁻¹-· : ∀ x g → (x · g ⁻¹) · g ≈ x
  ⁻¹-· x g =
    ≈trans (≈sym (·-∙ x (g ⁻¹) g)) (≈trans (·-cong ≈refl (invˡ-law g)) (·-ε x))

  -- Each element acts one to one.
  ·-injective : ∀ g {x y} → x · g ≈ y · g → x ≈ y
  ·-injective g {x} {y} e =
    ≈trans (≈sym (·-⁻¹ x g)) (≈trans (·-cong e ≈ᴳrefl) (·-⁻¹ y g))

  -- x · g ≈ y gives x ≈ y · g⁻¹.
  ·-move : ∀ {x y} g → x · g ≈ y → x ≈ y · g ⁻¹
  ·-move {x} g e = ≈trans (≈sym (·-⁻¹ x g)) (·-cong e ≈ᴳrefl)
```

#### Equivalent actions

Two actions of one group are *equivalent* (Aschbacher, § 5) when a bijection
between their setoids commutes with them: it sends `x · g` to (the image of `x`)
`· g`.

```agda
record Equivalent  {𝔾 : FiniteGroup α ρ} {X : Setoid ξ ℓ} {Y : Setoid ξ′ ℓ′}
                   (A : Action 𝔾 X) (B : Action 𝔾 Y)
                   : Type (α ⊔ ξ ⊔ ℓ ⊔ ξ′ ⊔ ℓ′) where
  open Action A  using () renaming ( _·_ to _·₁_ )
  open Action B  using () renaming ( _·_ to _·₂_ )
  open Setoid Y  using () renaming ( _≈_ to _≈₂_ )
  field
    bijection    : Inverse X Y
    equivariant  : ∀ x g →  Inverse.to bijection (x ·₁ g)
                            ≈₂ Inverse.to bijection x ·₂ g
```

#### The Agda Universal Algebra Library's right actions

That library's `RightAction I 𝒢` is an action on a bare type `I` under `≡`,
written `act g i`, with `act (g ∙ h) i ≡ act h (act g i)`: a right action in the
convention of this module, on the setoid of `I` under `≡`.  Conversely, an
action on a finite setoid `X` is read through `X`'s enumeration as a right
action on `Fin |X|`, `g` sending the position of `x` to the position of `x · g`,
and the index map is an equivalence of the two.

```agda
module _ {𝔾 : FiniteGroup α ρ} where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open Setoid (FiniteGroup.setoid 𝔾)  using () renaming ( refl to ≈ᴳrefl )

  -- An agda-algebras right action on I, as an action on I under ≡.
  fromRightAction : {I : Type ι} → RightAction I 𝒢 → Action 𝔾 (≡.setoid I)
  fromRightAction R = record
    { _·_     = λ i g → act g i
    ; ·-cong  = λ {i} {j} {g} {h} i≡j g≈h
                → trans (cong (act g) i≡j) (act-cong g≈h j)
    ; ·-ε     = act-ε
    ; ·-∙     = λ i g h → act-∙ g h i
    }
    where open RightAction R using ( act ; act-cong ; act-ε ; act-∙ )

  module _ {X : Setoid ξ ℓ} (A : Action 𝔾 X) (F : FiniteSetoid X) where
    open Action A  using ( _·_ ; ·-cong ; ·-ε ; ·-∙ )
    open Setoid X  using () renaming ( sym to ≈sym ; trans to ≈trans )

    -- An action on a finite setoid, as an agda-algebras right action on the
    -- positions of its enumeration.
    toRightAction : RightAction (Fin (size F)) 𝒢
    toRightAction = record
      { act       = λ g i → idx F (enum F i · g)
      ; act-cong  = λ g≈h i → idx-cong F (·-cong (Setoid.refl X) g≈h)
      ; act-ε     = λ i → trans (idx-cong F (·-ε (enum F i))) (idx-enum F i)
      ; act-∙     = λ g h i
                    → idx-cong F (≈trans  (·-∙ (enum F i) g h)
                                          (·-cong  (≈sym (enum-idx F _))
                                                   ≈ᴳrefl))
      }

    -- The index map is an equivalence of the action with that right action.
    toRightAction-≃ : Equivalent A (fromRightAction toRightAction)
    toRightAction-≃ = record
      { bijection    = FiniteSetoid.↔Fin F
      ; equivariant  = λ x g → idx-cong F (·-cong (≈sym (enum-idx F x)) ≈ᴳrefl)
      }
```

#### The natural action of Sym(n)

`Sym(n)` acts on `Fin n` by `i · σ = σ⁻¹(i)`, the image of `i` under the inverse
permutation, read off the vector of preimages that each permutation carries.
`Groups.Permutations.Symmetric`'s product `στ` applies `τ` first, so `i ↦ σ(i)`
is a left action, and its inverse is a right one:
`i · (στ) = τ⁻¹(σ⁻¹(i)) = (i · σ) · τ`.  The two have the same orbits and the
same stabilizers.  The identity and the product of the group `Sym(n)` are opaque
(`Groups.Permutations.Symmetric`), so the two laws that read them are proved in
a block that unfolds them, and the action itself stays transparent, so that it
evaluates.

```agda
opaque
  unfolding _∙ₛ_
  -- The natural action's law for the identity of Sym(n) ...
  natural-ε : (n : ℕ) (i : Fin n) → lookup (preimages (εₛ {n})) i ≡ i
  natural-ε n = lookup∘tabulate id

  -- ... and for a product.
  natural-∙ : (n : ℕ) (i : Fin n) (σ τ : Perm n)
    → lookup (preimages (σ ∙ₛ τ)) i
      ≡ lookup (preimages τ) (lookup (preimages σ) i)
  natural-∙ n i σ τ =
    lookup∘tabulate (λ q → lookup (preimages τ) (lookup (preimages σ) q)) i

-- Sym(n) acting on Fin n: i · σ = σ⁻¹(i).
natural : (n : ℕ) → Action (Sym n) (≡.setoid (Fin n))
natural n = record
  { _·_     = λ i σ → lookup (preimages σ) i
  ; ·-cong  = λ {i} {j} {σ} {τ} i≡j σ≈τ → cong₂ lookup (⁻¹ₚ-cong σ τ σ≈τ) i≡j
  ; ·-ε     = natural-ε n
  ; ·-∙     = natural-∙ n
  }
```

#### The induced action on subsets

The decidable subsets of a setoid `X` form a setoid under `≐`.  An action of `G`
on `X` induces one on them (Aschbacher (5.3)): `Y · g` is the set of the `y · g`
for `y` in `Y`.  It is decided as the set of the `z` with `z · g⁻¹` in `Y`, and
`onSubsets-≐` says that the two have the same elements.

```agda
-- The decidable subsets of X, at level p, under ≐.
subsetSetoid : Setoid ξ ℓ → (p : Level) → Setoid (ξ ⊔ ℓ ⊔ lsuc p) (ξ ⊔ p)
subsetSetoid X p = On.setoid {B = DecSubset X p} (≐-setoid (Setoid.Carrier X) p)
                               DecSubset.set

module _ {𝔾 : FiniteGroup α ρ} {X : Setoid ξ ℓ} (A : Action 𝔾 X) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open Setoid (FiniteGroup.setoid 𝔾)
                      using () renaming ( refl to ≈ᴳrefl ; sym to ≈ᴳsym )
  open Group-Op 𝒢     using ( _∙_ ; ε ; _⁻¹ ; ⁻¹-cong )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using ( ε⁻¹≈ε ; ⁻¹-anti-homo-∙ )
  open Action A       using ( _·_ ; ·-cong ; ·-ε ; ·-∙ ; ·-⁻¹ ; ⁻¹-· )
  open Setoid X       using ( Carrier ; _≈_ )
                      renaming ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans )
  open DecSubset      using ( set ; respects ; decide )

  private
    -- The decided translate: the z with z · g⁻¹ in Y.
    translate : DecSubset X p → FiniteGroup.Carrier 𝔾 → DecSubset X p
    translate Y g = record
      { set       = λ z → z · g ⁻¹ ∈ set Y
      ; respects  = λ z≈z′ → respects Y (·-cong z≈z′ ≈ᴳrefl)
      ; decide    = λ z → decide Y (z · g ⁻¹)
      }

    -- z · ε⁻¹ ≈ z.
    ε-step : ∀ z → z · ε ⁻¹ ≈ z
    ε-step z = ≈trans (·-cong ≈refl ε⁻¹≈ε) (·-ε z)

    -- z · (g h)⁻¹ ≈ (z · h⁻¹) · g⁻¹.
    ∙-step : ∀ z g h → z · (g ∙ h) ⁻¹ ≈ (z · h ⁻¹) · g ⁻¹
    ∙-step z g h =
      ≈trans (·-cong ≈refl (⁻¹-anti-homo-∙ g h)) (·-∙ z (h ⁻¹) (g ⁻¹))

  -- The action on the decidable subsets of X (Aschbacher (5.3)).
  onSubsets : Action 𝔾 (subsetSetoid X p)
  onSubsets = record
    { _·_     = translate
    ; ·-cong  = λ {Y} {Z} {g} {h} (Y⊆Z , Z⊆Y) g≈h
                → (λ {z} m → Y⊆Z (respects Y (·-cong ≈refl (⁻¹-cong g≈h)) m))
                , (λ {z} m
                   → Z⊆Y (respects Z (·-cong ≈refl (⁻¹-cong (≈ᴳsym g≈h))) m))
    ; ·-ε     = λ Y → (λ {z} m → respects Y (ε-step z) m)
                    , (λ {z} m → respects Y (≈sym (ε-step z)) m)
    ; ·-∙     = λ Y g h → (λ {z} m → respects Y (∙-step z g h) m)
                        , (λ {z} m → respects Y (≈sym (∙-step z g h)) m)
    }

  -- Y · g is the textbook's Y g, the set of the y · g for y in Y.
  onSubsets-≐ : (Y : DecSubset X p) (g : FiniteGroup.Carrier 𝔾)
    → set (Action._·_ onSubsets Y g) ≐ (λ z → ∃[ y ] (y ∈ set Y × z ≈ y · g))
  onSubsets-≐ Y g =
    (λ {z} m → z · g ⁻¹ , m , ≈sym (⁻¹-· z g)) ,
    (λ {z} (y , y∈Y , z≈yg)
       → respects Y (≈sym (≈trans (·-cong z≈yg ≈ᴳrefl) (·-⁻¹ y g))) y∈Y)
```

#### The action on an invariant subset

A decidable subset `Y` of `X` is *invariant* when `y · g` lies in `Y` for every
`y` in `Y` and every `g`; then `G` acts on `Y`, the setoid of `Y`'s members, as
it acts on `X` (Aschbacher, proof of (5.17): "`G` acting on `Y` and `Z`").  This
is `G` acting by conjugation on a normal subgroup, the action of Isaacs 1.19 and
Kurzweil and Stellmacher 3.1.11.

```agda
  -- The action on an invariant subset Y.
  onInvariant : (Y : DecSubset X p)
    → (∀ {y} g → y ∈ set Y → y · g ∈ set Y) → Action 𝔾 (subsetoid Y)
  onInvariant Y inv = record
    { _·_     = λ (y , m) g → y · g , inv g m
    ; ·-cong  = ·-cong
    ; ·-ε     = ·-ε ∘ proj₁
    ; ·-∙     = ·-∙ ∘ proj₁
    }
```

Everything below is about one finite group `𝔾`, the parameter of the module
`Actions`.

<!--
```agda
module Actions (𝔾 : FiniteGroup α ρ) where
  private
    -- The underlying group of 𝔾.
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

  open FiniteGroup 𝔾  using ( Carrier ; setoid ; finite )
  open Setoid setoid  using ( _≈_ )
                      renaming ( refl to ≈refl ; sym to ≈sym ; trans to ≈trans )
  open Group-Op 𝒢     using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; ⁻¹-cong ; assoc-law
                             ; idˡ-law ; idʳ-law )
  open Conjugate 𝒢    using  ( conj-syntax ; conj-cong ; conj-congᵍ
                             ; conj-action-∙ ; conj-action-ε ; conj-conj⁻¹
                             ; IsNormal )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using  ( ε⁻¹≈ε ; ⁻¹-involutive ; ⁻¹-anti-homo-∙
                                       ; \\-leftDividesˡ ; //-rightDividesˡ
                                       ; //-rightDividesʳ )
  open Subgroups 𝔾    using  ( set ; isSubgroup ; _∈?_ ; subset ; preimage
                             ; Normalizes ; normalizes? ; normalizer )
  open Cosets 𝔾       using  ( rightCosetSetoid ; gH↦Hg⁻¹ )
  open AsGroup 𝔾      using  ( asFiniteGroup )
  open GroupCongruences 𝒢  using  ( module SubgroupRel )
  open ≈-Reasoning setoid  using  ( begin_ ; step-≈-⟩ ; step-≈-⟨ ; _∎ )

  private variable ℓ₀ : Level
```
-->

#### The action of a subgroup

A subgroup `H`, taken as a finite group (`Groups.Subgroups.Group`'s
`asFiniteGroup`), acts on `X` by restriction: a member `h` of `H` acts as `h`
does.  This is the action of a p-subgroup on a set, or of one Sylow subgroup on
the cosets of another.

```agda
  -- The action of a subgroup H, by restriction.
  restrict : {X : Setoid ξ ℓ} (H : DecSubgroup 𝒢 ℓ₀) → Action 𝔾 X
    → Action (asFiniteGroup H) X
  restrict H A = record
    { _·_     = λ x h → x · proj₁ h
    ; ·-cong  = ·-cong
    ; ·-ε     = ·-ε
    ; ·-∙     = λ x g h → ·-∙ x (proj₁ g) (proj₁ h)
    }
    where open Action A using ( _·_ ; ·-cong ; ·-ε ; ·-∙ )
```

#### G acting on itself

`G` acts on itself by right multiplication, `x · g = x g`, the right regular
representation, and by conjugation (Aschbacher (5.5)), `x · g = g⁻¹ x g`, which
is `x ^ (g⁻¹)` in the Agda Universal Algebra Library's notation; its
`conj-action-∙` says that `x ↦ x ^ g` is a left action, so its inverse is a
right one.

```agda
  -- G acting on itself by right multiplication.
  rightRegular : Action 𝔾 setoid
  rightRegular = record
    { _·_     = _∙_
    ; ·-cong  = ∙-cong
    ; ·-ε     = idʳ-law
    ; ·-∙     = λ x g h → ≈sym (assoc-law x g h)
    }

  -- G acting on itself by conjugation: x · g = g⁻¹ x g.
  conjugation : Action 𝔾 setoid
  conjugation = record
    { _·_     = λ x g → x ^ (g ⁻¹)
    ; ·-cong  = λ {x} {y} {g} {h} x≈y g≈h
                → ≈trans (conj-cong (g ⁻¹) x≈y) (conj-congᵍ y (⁻¹-cong g≈h))
    ; ·-ε     = λ x → ≈trans (conj-congᵍ x ε⁻¹≈ε) (conj-action-ε x)
    ; ·-∙     = λ x g h → ≈trans  (conj-congᵍ x (⁻¹-anti-homo-∙ g h))
                                  (conj-action-∙ (h ⁻¹) (g ⁻¹) x)
    }
```

A normal subgroup `N` is invariant under conjugation: `g⁻¹ x g` lies in `N` for
`x` in `N`.  So `G` acts on `N`'s members by conjugation (Isaacs, proof of 1.19;
Kurzweil and Stellmacher, proof of 3.1.11), the action on an invariant subset.

```agda
  -- G acting by conjugation on a normal subgroup N.
  conjugationOn : (N : DecSubgroup 𝒢 ℓ₀) → IsNormal (set N)
    → Action 𝔾 (subsetoid (subset N))
  conjugationOn N N◁G = onInvariant conjugation (subset N) (λ g → N◁G (g ⁻¹))
```

#### G acting on cosets

Right multiplication moves a right coset to a right coset: if `x y⁻¹` is in `H`,
so is `(x g)(y g)⁻¹`, which is `x y⁻¹`.  So `G` acts on the right coset space of
`H` by `H x · g = H (x g)` (Aschbacher (5.4)).  On the left coset space,
agda-algebras' `CosetAction` makes `G` act by left multiplication, a left
action; `g H · k = k⁻¹ g H` is a right one, and `x ↦ x⁻¹`, which carries `g H`
to `H g⁻¹` (`Groups.Subgroups.Cosets`' `gH↦Hg⁻¹`), is an equivalence of the two.

```agda
  private
    -- With g ≈ h, (x g)(y h)⁻¹ ≈ x y⁻¹.
    slide : ∀ x y {g h} → g ≈ h → (x ∙ g) ∙ (y ∙ h) ⁻¹ ≈ x ∙ y ⁻¹
    slide x y {g} {h} g≈h = begin
      (x ∙ g) ∙ (y ∙ h) ⁻¹      ≈⟨ ∙-cong ≈refl (⁻¹-anti-homo-∙ y h) ⟩
      (x ∙ g) ∙ (h ⁻¹ ∙ y ⁻¹)   ≈⟨ assoc-law (x ∙ g) (h ⁻¹) (y ⁻¹) ⟨
      (x ∙ g) ∙ h ⁻¹ ∙ y ⁻¹
        ≈⟨ ∙-cong (∙-cong (∙-cong ≈refl g≈h) ≈refl) ≈refl ⟩
      (x ∙ h) ∙ h ⁻¹ ∙ y ⁻¹     ≈⟨ ∙-cong (//-rightDividesʳ h x) ≈refl ⟩
      x ∙ y ⁻¹                  ∎

  module _ (H : DecSubgroup 𝒢 ℓ₀) where
    open IsSubgroup (isSubgroup H)  using ( respects )
    open SubgroupRel (set H) (isSubgroup H)
                                    using () renaming ( ≈⇒∼ to ≈⇒∼ʳ )
    open Coset 𝒢 (set H) (isSubgroup H)
                                    using ( cosetSetoid ; ∼-congˡ ; ≈⇒∼
                                          ; ∼-equivalence )
    open CosetAction 𝒢 (set H) (isSubgroup H)
                                    using ( act-identity ; act-compatible )

    -- G acting on the right cosets of H: H x · g = H (x g).
    cosetAction : Action 𝔾 (rightCosetSetoid H)
    cosetAction = record
      { _·_     = _∙_
      ; ·-cong  = λ {x} {y} {g} {h} x∼y g≈h
                  → respects (≈sym (slide x y g≈h)) x∼y
      ; ·-ε     = λ x → ≈⇒∼ʳ (idʳ-law x)
      ; ·-∙     = λ x g h → ≈⇒∼ʳ (≈sym (assoc-law x g h))
      }

    -- The equality of the right coset space, decided by H's decider:
    -- x y⁻¹ ∈ H.
    sameRightCoset? : Decidable (Setoid._≈_ (rightCosetSetoid H))
    sameRightCoset? x y = x ∙ y ⁻¹ ∈? H

    -- G acting on the left cosets of H, agda-algebras' coset space:
    -- g H · k = k⁻¹ g H.
    leftCosetAction : Action 𝔾 cosetSetoid
    leftCosetAction = record
      { _·_     = λ x g → g ⁻¹ ∙ x
      ; ·-cong  = λ {x} {y} {g} {h} x∼y g≈h
                  → ∼trans  (∼-congˡ (g ⁻¹) x∼y)
                            (≈⇒∼ (∙-cong (⁻¹-cong g≈h) ≈refl))
      ; ·-ε     = λ x → ∼trans (≈⇒∼ (∙-cong ε⁻¹≈ε ≈refl)) (act-identity x)
      ; ·-∙     = λ x g h
                  → ∼trans  (≈⇒∼ (∙-cong (⁻¹-anti-homo-∙ g h) ≈refl))
                            (act-compatible (h ⁻¹) (g ⁻¹) x)
      }
      where open Setoid cosetSetoid using () renaming ( trans to ∼trans )

    -- x ↦ x⁻¹ is an equivalence of the two coset actions.
    leftCosetAction-≃ : Equivalent leftCosetAction cosetAction
    leftCosetAction-≃ = record
      { bijection    = gH↦Hg⁻¹ H
      ; equivariant  = λ x g
                       → ≈⇒∼ʳ (≈trans  (⁻¹-anti-homo-∙ (g ⁻¹) x)
                                       (∙-cong ≈refl (⁻¹-involutive g)))
      }
```

#### G acting on the conjugates of a subgroup

The conjugate of `H` by `g` is `H^g = g⁻¹ H g`, the set of the `x` with
`x ^ g = g x g⁻¹` in `H` (`preimage g H`), and `(H^g)^k = H^(g k)`, by
agda-algebras' `conj-action-∙`.  The textbook's setoid of the conjugates of `H`
is `G`'s elements, with `g` and `h` the same when `H^g ≐ H^h`; the theorem
`sameConjugate⇔` says that this holds exactly when `g h⁻¹` normalizes `H`, so
that it is decided by the normalizer's decider, and the setoid is the right
coset space of `N_G(H)`, with M3-1's relation.  It is a finite setoid,
enumerated by first members (`Partition`), and `G` acts on it by right
multiplication, `H^g · k = H^(g k)`.

```agda
  module _ (H : DecSubgroup 𝒢 ℓ₀) where
    open IsSubgroup (isSubgroup H)  using ( respects )

    -- The conjugate of H by g k is the conjugate by k of the conjugate by g.
    conjugate-∙ : (g k : Carrier)
      → set (preimage (g ∙ k) H) ≐ set (preimage k (preimage g H))
    conjugate-∙ g k =  (λ {x} m → respects (conj-action-∙ g k x) m)
                    ,  (λ {x} m → respects (≈sym (conj-action-∙ g k x)) m)

    -- g and h give the same conjugate of H: H^g ≐ H^h.
    SameConjugate : Carrier → Carrier → Type (α ⊔ ℓ₀)
    SameConjugate g h = set (preimage g H) ≐ set (preimage h H)
```

The two directions of `sameConjugate⇔`.  If `g h⁻¹` normalizes `H`, then
`g y g⁻¹` and `h y h⁻¹` are conjugate by `g h⁻¹` and its inverse, so `H^g` and
`H^h` have the same elements.  Conversely, if `H^g ≐ H^h` and `x` is in `H`,
then `h⁻¹ x h` is in `H^h`, so in `H^g`, and conjugated by `g` it is
`x ^ (g h⁻¹)`; the same with `g` and `h` exchanged gives `x ^ (g h⁻¹)⁻¹`.

```agda
    private
      -- (g h⁻¹)⁻¹ ≈ h g⁻¹.
      inv-step : ∀ g h → (g ∙ h ⁻¹) ⁻¹ ≈ h ∙ g ⁻¹
      inv-step g h =
        ≈trans (⁻¹-anti-homo-∙ g (h ⁻¹)) (∙-cong (⁻¹-involutive h) ≈refl)

    -- If g h⁻¹ normalizes H, then H^g ≐ H^h ...
    normalizes⇒sameConjugate : ∀ g h
      → Normalizes H (g ∙ h ⁻¹) → SameConjugate g h
    normalizes⇒sameConjugate g h N =
      (λ {y} m → respects (≈sym (≈trans  (conj-congᵍ y (≈sym (e₁ g h)))
                                         (conj-action-∙ ((g ∙ h ⁻¹) ⁻¹) g y)))
                          (N m .proj₂)) ,
      (λ {y} m → respects (≈sym (≈trans  (conj-congᵍ y
                                            (≈sym (//-rightDividesˡ h g)))
                                         (conj-action-∙ (g ∙ h ⁻¹) h y)))
                          (N m .proj₁))
      where
      e₁ : ∀ g h → (g ∙ h ⁻¹) ⁻¹ ∙ g ≈ h
      e₁ g h = ≈trans (∙-cong (inv-step g h) ≈refl) (//-rightDividesˡ g h)

    -- ... and conversely.
    sameConjugate⇒normalizes : ∀ g h
      → SameConjugate g h → Normalizes H (g ∙ h ⁻¹)
    sameConjugate⇒normalizes g h (Hᵍ⊆Hʰ , Hʰ⊆Hᵍ) {x} x∈H =
      respects  (≈sym (conj-action-∙ g (h ⁻¹) x))
                (Hʰ⊆Hᵍ {x ^ (h ⁻¹)} (respects (≈sym (conj-conj⁻¹ h x)) x∈H)) ,
      respects  (≈sym (≈trans  (conj-congᵍ x (inv-step g h))
                               (conj-action-∙ h (g ⁻¹) x)))
                (Hᵍ⊆Hʰ {x ^ (g ⁻¹)} (respects (≈sym (conj-conj⁻¹ g x)) x∈H))

    -- H^g ≐ H^h exactly when g h⁻¹ normalizes H.
    sameConjugate⇔ : ∀ g h → SameConjugate g h ⇔ g ∙ h ⁻¹ ∈ set (normalizer H)
    sameConjugate⇔ g h =
      mk⇔ (sameConjugate⇒normalizes g h) (normalizes⇒sameConjugate g h)
```

The setoid of the conjugates, decided through the normalizer, finite by its
first members, and `G` acting on it.  Equal elements give the same conjugate,
and the action's laws are those of right multiplication on the cosets of
`N_G(H)`, carried across `sameConjugate⇔`.

```agda
    -- SameConjugate as an equivalence relation.
    sameConjugate-equivalence : Equivalence Carrier {α ⊔ ℓ₀}
    sameConjugate-equivalence =
      SameConjugate ,
      On.isEquivalence (λ g → set (preimage g H)) ≐-isEquivalence

    -- It is decided by the normalizer's decider.
    sameConjugate? : Decidable SameConjugate
    sameConjugate? g h = map′  (normalizes⇒sameConjugate g h)
                               (sameConjugate⇒normalizes g h)
                               (normalizes? H (g ∙ h ⁻¹))

    -- Equal elements give the same conjugate.
    ≈⇒sameConjugate : ∀ {g h} → g ≈ h → SameConjugate g h
    ≈⇒sameConjugate {g} {h} g≈h =
      (λ {x} m → respects (conj-congᵍ x g≈h) m) ,
      (λ {x} m → respects (conj-congᵍ x (≈sym g≈h)) m)

    -- The setoid of the conjugates of H.
    conjugateSetoid : Setoid α (α ⊔ ℓ₀)
    conjugateSetoid = Carrier / sameConjugate-equivalence

    private
      module K = Partition finite sameConjugate-equivalence sameConjugate?
                           ≈⇒sameConjugate

    -- The conjugates of H, a finite setoid enumerated by first members.
    conjugates : FiniteSetoid conjugateSetoid
    conjugates = K.classes

    -- G acting on the conjugates of H: H^g · k = H^(g k).
    conjugateAction : Action 𝔾 conjugateSetoid
    conjugateAction = record
      { _·_     = _∙_
      ; ·-cong  = λ {x} {y} {g} {h} s g≈h
                  → normalizes⇒sameConjugate (x ∙ g) (y ∙ h)
                      (N.respects  (≈sym (slide x y g≈h))
                                   (sameConjugate⇒normalizes x y s))
      ; ·-ε     = λ x → ≈⇒sameConjugate (idʳ-law x)
      ; ·-∙     = λ x g h → ≈⇒sameConjugate (≈sym (assoc-law x g h))
      }
      where module N = IsSubgroup (isSubgroup (normalizer H))
```
