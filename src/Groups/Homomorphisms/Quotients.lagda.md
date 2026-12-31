---
layout: default
file: "src/Groups/Homomorphisms/Quotients.lagda.md"
title: "Groups.Homomorphisms.Quotients module"
date: "2026-11-30"
author: "the agda-groups development team"
---

### Quotient groups and the correspondence theorem

This is the `Groups.Homomorphisms.Quotients` module of the agda-groups library.

For a normal subgroup `N` of a group `G`, the right cosets of `N` form a group
`G/N`, with `(N x)(N y) = N x y`, and `x ↦ N x` is a homomorphism `π` from `G`
onto `G/N` whose kernel is `N` (Aschbacher, § 1; Kurzweil and Stellmacher
1.2.4).  The subgroups of `G/N` are then the images of the subgroups of `G` that
hold `N` (Aschbacher (1.6)).  This module gives both for a finite group `G` and
a decidable normal subgroup `N`, as follows:

+  **The quotient group `G/N`** is the Agda Universal Algebra Library's quotient
   algebra of `G` by the congruence of `N` (`x ∼ y` when `x y⁻¹ ∈ N`, that
   library's `congruenceOf`): `G`'s carrier, with `∼` as its equality, so that
   no representative of a coset is chosen (ADR 0001, § 6).  The group equations
   hold in it since it is a homomorphic image of `G` (that library's
   `⊧-H-invar`, through its projection `πepi`).  Its setoid is the right coset
   space of `N`, by definition, so it is a finite group enumerated by the first
   members of the right cosets (`Groups.Subgroups.Cosets`' `rightCosets`), and
   its order is the index `|G : N|`.
+  **The projection** `π`, `x ↦ N x`, the identity on the carrier, is
   agda-algebras' epimorphism onto the quotient algebra; its kernel is `N`.
+  **The image and the preimage**.  The image `π(H)` of a subgroup `H` is the
   set of the cosets `N h`, `h` in `H`, decided by a search of `G`; the preimage
   `π⁻¹(M)` of a subgroup `M` of `G/N` is the set of the `x` with `N x` in `M`,
   decided by `M`'s decider.  For a subgroup `L` that holds `N`, the image `L/N`
   (`over L`) has the elements of `L` and `L`'s decider, and it is `π(L)`.
+  **The correspondence theorem** (Aschbacher (1.6); Gorenstein 1.2.4(ii);
   Isaacs X.21; Rotman 2.28): `π` and `π⁻¹` are inverse bijections between the
   subgroups of `G` that hold `N` and the subgroups of `G/N`, each equality of
   subgroups stated as `≐`; both preserve inclusion and normality in each
   direction; `|G/N : M| = |G : π⁻¹(M)|`; and `|π⁻¹(M)| = |M| |N|`.

The second isomorphism theorem applies this module to a subgroup `H` as a group,
so it lives in a module of its own, `Groups.Homomorphisms.SecondIsomorphism`.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Homomorphisms.Quotients where

-- Imports from agda-stdlib ----------------------------------------------------
open import Data.Fin.Properties          using  ( nonZeroIndex )
open import Data.Nat.Base                using  ( _*_ )
open import Data.Nat.Properties          using  ( *-assoc ; *-cancelˡ-≡ )
open import Data.Product.Base            using  ( _,_ ; proj₁ ; proj₂ ; _×_
                                                ; ∃-syntax )
open import Function.Base                using  ( id )
open import Function.Bundles             using  ( Func ; _⇔_ ; mk⇔ )
open import Level                        using  ( Level ; _⊔_ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; refl ; sym ; trans
                                                ; cong ; module ≡-Reasoning )
open import Relation.Nullary.Decidable   using  ( Dec ; _×?_ )
open import Relation.Unary               using  ( Pred ; _∈_ ; _⊆_ ; _≐_ )

import Algebra.Properties.Group as GroupProperties

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Bundles.Group  using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic
                                     using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Congruences
                                     using  ( module GroupCongruences )
open import Classical.Structures.Group.Conjugation
                                     using  ( module Conjugate )
open import Classical.Structures.Group.Subgroups
                                     using  ( IsSubgroup ; mkIsSubgroup
                                            ; DecSubgroup )
open import Classical.Theories.Group
                                     using  ( Th-Group )
open import Setoid.Algebras.Basic    using  ( Algebra )
open import Setoid.Congruences.Basic
                                     using  ( Con ; _╱_ )
open import Setoid.Functions.Surjective
                                     using  ( IsSurjective )
open import Setoid.Homomorphisms.Basic
                                     using  ( hom ; epi ; IsEpi ; epi→hom ; 𝒾𝒹 )
open import Setoid.Homomorphisms.Kernels
                                     using  ( πepi )
open import Setoid.Varieties.Properties
                                     using  ( ⊧-H-invar )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group     using  ( FiniteGroup )
open import Groups.Finite.Setoid    using  ( FiniteSetoid ; toIrredundant
                                           ; inverse⇒≡ )
open import Groups.Subgroups.Basic  using  ( module Subgroups )
open import Groups.Subgroups.Cosets
                                    using  ( module Cosets )

open Func using () renaming ( to to _⟨$⟩_ )

private variable α ρ ℓ : Level
```
-->

Everything below is about one finite group `𝔾` and one decidable subgroup `N` of
it, with a proof that `N` is normal, the parameters of the module `Quotients`.
For a concrete group, the proof is `toWitness` of `Groups.Subgroups.Notions`'
`normal?`, or of `normalGen?` for a subgroup given by generators.  Apply the
module once for each `N`, with `open` or `module Q = Quotients 𝔾 N N◁G`, and use
its names from there: Agda checks the proof against the parameter at each
application, which on `A₅` took about 430 ms each time (2026-11-30), and after
it the order of `G/N` costs what `indexʳ N` costs.

<!--
```agda
module Quotients
  (𝔾    : FiniteGroup α ρ)
  (N    : DecSubgroup (FiniteGroup.group 𝔾) ℓ)
  (N◁G  : Conjugate.IsNormal (FiniteGroup.group 𝔾) (Subgroups.set 𝔾 N))
  where
  private
    -- The underlying group of 𝔾 ...
    𝒢 : Group α ρ
    𝒢 = FiniteGroup.group 𝔾

    -- ... and its algebra.
    𝑮 : Algebra α ρ
    𝑮 = proj₁ 𝒢

  open FiniteGroup 𝔾  using  ( Carrier ; setoid ; order ; any? )
  open Setoid setoid  using  ( _≈_ ) renaming ( refl to ≈refl ; sym to ≈sym )
  open Group-Op 𝒢     using  ( _∙_ ; ε ; _⁻¹ ; idˡ-law )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using  ( //-rightDividesˡ )
  open Conjugate 𝒢              using  ( IsNormal ; conj-syntax )
  open Subgroups 𝔾              using  ( set ; isSubgroup ; _∈?_ ; ∣_∣
                                       ; H≐K⇒∣H∣≡∣K∣ )
  open Cosets 𝔾                 using  ( cosets ; index ; rightCosets ; indexʳ
                                       ; index≡indexʳ ; lagrange ; lagrangeʳ
                                       ; ≐⇒index≡ )
  open GroupCongruences 𝒢       using  ( NormalSubgroup ; congruenceOf
                                       ; normalOf∘congruenceOf
                                       ; module NormalCon )
  open IsSubgroup (isSubgroup N)  using  ()
                                  renaming  ( respects to N-respects
                                            ; ⁻¹-closed to N-⁻¹-closed )
  open FiniteSetoid               using  ( idx )
  open ≡-Reasoning                using  ( begin_ ; step-≡-⟩ ; step-≡-⟨ ; _∎ )

  private variable ℓ′ ℓ″ : Level
```
-->

#### The quotient group

`N`, with its proofs, is the Agda Universal Algebra Library's `NormalSubgroup`,
and its congruence is that library's `congruenceOf`: `x` and `y` are related
when `x y⁻¹ ∈ N`, so that the classes are the right cosets `N x`.  The module
`NormalCon` gives the congruence's laws, as `_∼_` and its lemmas.

```agda
  -- N, as agda-algebras' normal subgroup.
  normalSubgroup : NormalSubgroup ℓ
  normalSubgroup = set N , isSubgroup N , N◁G

  open NormalCon normalSubgroup  using  ( _∼_ ; ∼-refl ; ∼-sym ; ∼-trans
                                        ; ∼-resp ; ∼-∙ ; ∼-⁻¹ ; ≈⇒∼ )

  -- The congruence of N: x ∼ y when x y⁻¹ ∈ N.
  congruence : Con 𝑮 ℓ
  congruence = congruenceOf normalSubgroup

  -- The quotient algebra: G's carrier, with the congruence as its equality.
  quotientAlgebra : Algebra α ℓ
  quotientAlgebra = 𝑮 ╱ congruence
```

The projection `x ↦ N x` is the identity on the carrier, and agda-algebras'
`πepi` proves it an epimorphism onto the quotient algebra.  (`πepi` sits in a
module parameterized by a homomorphism that it does not use; the identity `𝒾𝒹`
serves.)

```agda
  -- The projection π, x ↦ N x, an epimorphism.
  π-epi : epi 𝑮 quotientAlgebra
  π-epi = πepi (𝒾𝒹 {𝑨 = 𝑮}) congruence

  -- The projection, as a homomorphism ...
  π : hom 𝑮 quotientAlgebra
  π = epi→hom 𝑮 quotientAlgebra π-epi

  -- ... onto the quotient.
  π-onto : IsSurjective (proj₁ π)
  π-onto = IsEpi.isSurjective (proj₂ π-epi)
```

An equation true in an algebra is true in each of its homomorphic images
(agda-algebras' `⊧-H-invar`), so the quotient algebra satisfies the five group
equations of `Th-Group`, and is a group.  Its setoid is `G`'s carrier under
`x y⁻¹ ∈ N`, which is the right coset space of `N` of `Groups.Subgroups.Cosets`
by definition: agda-algebras' `SubgroupRel`, which both use.  So its enumeration
is the first members of the right cosets, `rightCosets N`, as it stands, and its
order is the number of right cosets.  (Agda identifies the two spellings of the
setoid here, where `N` is a variable, at no cost; for a concrete subgroup, a
type that spells the quotient's setoid as `rightCosetSetoid N` exhausted a 2 GB
heap in under 5 s, so no such type is written.)

```agda
  -- The quotient group G/N.
  quotientGroup : Group α ℓ
  quotientGroup = quotientAlgebra , λ i →
    ⊧-H-invar  {p = proj₁ (Th-Group i)} {q = proj₂ (Th-Group i)}
               (proj₂ 𝒢 i) (π , π-onto)

  -- G/N as a finite group, enumerated by the first members of the right cosets.
  quotient : FiniteGroup α ℓ
  quotient = record  { group = quotientGroup
                     ; irredundant = toIrredundant (rightCosets N) }
```

The order of `G/N` is the number of right cosets of `N`, by definition, and so
the index `|G : N|`; by Lagrange's theorem, `|G| = |G/N| |N|`.

```agda
  -- |G/N| is the number of right cosets of N ...
  ∣G/N∣≡indexʳ : FiniteGroup.order quotient ≡ indexʳ N
  ∣G/N∣≡indexʳ = refl

  -- ... which is the index |G : N| ...
  ∣G/N∣≡index : FiniteGroup.order quotient ≡ index N
  ∣G/N∣≡index = sym (index≡indexʳ N)

  -- ... so |G| = |G/N| |N|.
  ∣G∣≡∣G/N∣*∣N∣ : order ≡ FiniteGroup.order quotient * ∣ N ∣
  ∣G∣≡∣G/N∣*∣N∣ = lagrangeʳ N
```

<!--
```agda
  open Setoid (FiniteGroup.setoid quotient)  using  ()
                                             renaming ( _≈_ to _≈ᴺ_ )
  open Group-Op quotientGroup                using  () renaming ( ε to εᴺ )
```
-->

#### The kernel of the projection

The kernel of `π` is the set of the `x` with `π x = 1` in `G/N`, and it is `N`
(Aschbacher, § 1: "Notice `ker(π) = H`"): `π x` is 1 exactly when `x 1⁻¹ ∈ N`.
That is agda-algebras' `normalOf∘congruenceOf`, the round trip from a normal
subgroup to its congruence and back.

```agda
  -- The kernel of π: the x with π x = 1 in G/N.
  ker-π : Pred Carrier ℓ
  ker-π x = proj₁ π ⟨$⟩ x ≈ᴺ εᴺ

  -- It is N.
  ker-π≐N : ker-π ≐ set N
  ker-π≐N = normalOf∘congruenceOf normalSubgroup
```

<!--
```agda
  open Subgroups quotient    using  ()
                             renaming  ( set to setᴺ ; isSubgroup to isSubgroupᴺ
                                       ; _∈?_ to _∈?ᴺ_ ; ∣_∣ to ∣_∣ᴺ )
  open Conjugate quotientGroup  using  () renaming ( IsNormal to IsNormalᴺ )
  open Cosets quotient          using  ()
                                renaming  ( cosets to cosetsᴺ ; index to indexᴺ
                                          ; lagrange to lagrangeᴺ )
```
-->

#### Images and preimages

The image `π(H)` of a subgroup `H` of `G` is the set of the cosets `N h`, `h` in
`H`: `x` lies in it when `x ∼ h` for some `h` in `H`.  It is a subgroup of
`G/N`, since `∼` is a congruence, and a search of `G`'s enumeration decides it.
The preimage `π⁻¹(M)` of a subgroup `M` of `G/N` is the set of the `x` with
`π x` in `M`; it is a subgroup of `G`, since `G/N` has `G`'s operations, and
`M`'s decider decides it.  (`Groups.Subgroups.Basic`'s `preimage g H` is the
conjugate `g⁻¹ H g`, so these take other names.)

```agda
  -- The image π(H) of a subgroup H: the cosets N h, h in H.
  π[_] : DecSubgroup 𝒢 ℓ′ → DecSubgroup quotientGroup (α ⊔ ℓ ⊔ ℓ′)
  π[ H ] = (P , mkIsSubgroup quotientGroup resp ∙-c ε-c ⁻¹-c) , dec
    where
    open IsSubgroup (isSubgroup H)
      using () renaming  ( respects to H-respects ; ∙-closed to H-∙
                         ; ε-closed to H-ε ; ⁻¹-closed to H-⁻¹ )
    P : Pred Carrier _
    P x = ∃[ h ] (h ∈ set H × x ∼ h)
    resp : ∀ {x y} → x ∼ y → P x → P y
    resp x∼y (h , h∈H , x∼h) = h , h∈H , ∼-trans (∼-sym x∼y) x∼h
    ∙-c : ∀ {x y} → P x → P y → P (x ∙ y)
    ∙-c (h , h∈H , x∼h) (k , k∈H , y∼k) = h ∙ k , H-∙ h∈H k∈H , ∼-∙ x∼h y∼k
    ε-c : P ε
    ε-c = ε , H-ε , ∼-refl
    ⁻¹-c : ∀ {x} → P x → P (x ⁻¹)
    ⁻¹-c (h , h∈H , x∼h) = h ⁻¹ , H-⁻¹ h∈H , ∼-⁻¹ x∼h
    dec : ∀ x → Dec (P x)
    dec x = any?  {P = λ h → h ∈ set H × x ∼ h}
                  (λ h≈k (h∈H , x∼h) →  H-respects h≈k h∈H ,
                                        ∼-resp ≈refl h≈k x∼h)
                  (λ h → (h ∈? H) ×? (x ∙ h ⁻¹ ∈? N))

  -- The preimage π⁻¹(M) of a subgroup M of G/N: the x with π x in M.
  π⁻¹[_] : DecSubgroup quotientGroup ℓ′ → DecSubgroup 𝒢 ℓ′
  π⁻¹[ M ] =  ( (λ x → proj₁ π ⟨$⟩ x ∈ setᴺ M) ,
                mkIsSubgroup 𝒢 (λ x≈y → M-respects (≈⇒∼ x≈y)) M-∙ M-ε M-⁻¹ ) ,
              (λ x → proj₁ π ⟨$⟩ x ∈?ᴺ M)
    where
    open IsSubgroup (isSubgroupᴺ M)
      using () renaming  ( respects to M-respects ; ∙-closed to M-∙
                         ; ε-closed to M-ε ; ⁻¹-closed to M-⁻¹ )
```

For a subgroup `L` that holds `N`, the image `L/N` needs no search: `x` lies in
it exactly when `x ∈ L`, a predicate that respects `∼`, since `y = (y x⁻¹) x`
with `y x⁻¹` in `N ⊆ L`.  So `L/N` is a subgroup of `G/N` with `L`'s own
decider, written `over L N⊆L`, and it has the elements of `π(L)`, the textbook's
form (ADR 0001, § 5).

```agda
  -- L/N for a subgroup L that holds N: the x in L, decided by L's decider.
  over : (L : DecSubgroup 𝒢 ℓ′) → set N ⊆ set L → DecSubgroup quotientGroup ℓ′
  over L N⊆L = (set L , mkIsSubgroup quotientGroup resp L-∙ L-ε L-⁻¹) , (_∈? L)
    where
    open IsSubgroup (isSubgroup L)
      using () renaming  ( respects to L-respects ; ∙-closed to L-∙
                         ; ε-closed to L-ε ; ⁻¹-closed to L-⁻¹ )
    resp : ∀ {x y} → x ∼ y → x ∈ set L → y ∈ set L
    resp {x} {y} x∼y x∈L =
      L-respects (//-rightDividesˡ x y) (L-∙ (N⊆L (∼-sym x∼y)) x∈L)

  -- L/N is the image π(L).
  over-≐ : (L : DecSubgroup 𝒢 ℓ′) (N⊆L : set N ⊆ set L)
    → setᴺ (over L N⊆L) ≐ setᴺ π[ L ]
  over-≐ L N⊆L =
    (λ {x} x∈L → x , x∈L , ∼-refl) ,
    (λ (l , l∈L , x∼l) → IsSubgroup.respects (isSubgroupᴺ (over L N⊆L))
                                             (∼-sym x∼l) l∈L)
```

#### The correspondence theorem

Every preimage holds `N`, since each member of `N` is `∼` to 1, and every
subgroup `H` lies in the preimage of its image.  For `L` that holds `N` the
preimage of `π(L)` is `L`, since an `x` with `x ∼ l` for some `l` in `L` is in
`L`; and the image of `π⁻¹(M)` is `M`, since `π` is onto.  So `π` and `π⁻¹` are
inverse bijections between the subgroups of `G` that hold `N` and the subgroups
of `G/N` (Aschbacher (1.6); Gorenstein 1.2.4(ii); Isaacs X.21; Rotman 2.28),
each equality stated as `≐`.  On `L/N`, the round trips hold by definition.

```agda
  -- Every preimage holds N ...
  N⊆π⁻¹ : (M : DecSubgroup quotientGroup ℓ′) → set N ⊆ set π⁻¹[ M ]
  N⊆π⁻¹ M {x} x∈N =
    IsSubgroup.respects  (isSubgroupᴺ M)
                         (N-respects (≈sym (idˡ-law (x ⁻¹))) (N-⁻¹-closed x∈N))
                         (IsSubgroup.ε-closed (isSubgroupᴺ M))

  -- ... and every subgroup lies in the preimage of its image.
  H⊆π⁻¹π : (H : DecSubgroup 𝒢 ℓ′) → set H ⊆ set π⁻¹[ π[ H ] ]
  H⊆π⁻¹π H {h} h∈H = h , h∈H , ∼-refl

  -- π⁻¹(π(L)) = L for L that holds N ...
  π⁻¹π≐ : (L : DecSubgroup 𝒢 ℓ′) → set N ⊆ set L → set π⁻¹[ π[ L ] ] ≐ set L
  π⁻¹π≐ L N⊆L = proj₂ (over-≐ L N⊆L) , H⊆π⁻¹π L

  -- ... and π(π⁻¹(M)) = M.
  ππ⁻¹≐ : (M : DecSubgroup quotientGroup ℓ′) → setᴺ π[ π⁻¹[ M ] ] ≐ setᴺ M
  ππ⁻¹≐ M =
    (λ (y , y∈M , x∼y) → IsSubgroup.respects (isSubgroupᴺ M) (∼-sym x∼y) y∈M) ,
    (λ {x} x∈M → x , x∈M , ∼-refl)

  -- The round trips through L/N hold by definition.
  π⁻¹-over≐ : (L : DecSubgroup 𝒢 ℓ′) (N⊆L : set N ⊆ set L)
    → set π⁻¹[ over L N⊆L ] ≐ set L
  π⁻¹-over≐ L N⊆L = id , id

  -- ... both ways.
  over-π⁻¹≐ : (M : DecSubgroup quotientGroup ℓ′)
    → setᴺ (over π⁻¹[ M ] (N⊆π⁻¹ M)) ≐ setᴺ M
  over-π⁻¹≐ M = id , id
```

Both maps preserve inclusion.  `π⁻¹` reflects it, since `π⁻¹(M)` has the
elements of `M`; `π` reflects it onto a subgroup `K` that holds `N`, since then
`π⁻¹(π(K)) = K` (Rotman 2.28(i)).

```agda
  -- π preserves inclusion ...
  π-mono : (H : DecSubgroup 𝒢 ℓ′) (K : DecSubgroup 𝒢 ℓ″)
    → set H ⊆ set K → setᴺ π[ H ] ⊆ setᴺ π[ K ]
  π-mono H K H⊆K (h , h∈H , x∼h) = h , H⊆K h∈H , x∼h

  -- ... and reflects it, onto a subgroup that holds N.
  π-⊆⇔ : (H : DecSubgroup 𝒢 ℓ′) (K : DecSubgroup 𝒢 ℓ″) → set N ⊆ set K
    → set H ⊆ set K ⇔ setᴺ π[ H ] ⊆ setᴺ π[ K ]
  π-⊆⇔ H K N⊆K = mk⇔  (π-mono H K)
                      (λ πH⊆πK h∈H → proj₁ (π⁻¹π≐ K N⊆K) (πH⊆πK (H⊆π⁻¹π H h∈H)))

  -- π⁻¹ preserves and reflects inclusion.
  π⁻¹-⊆⇔ : (M : DecSubgroup quotientGroup ℓ′)
           (M′ : DecSubgroup quotientGroup ℓ″)
    → setᴺ M ⊆ setᴺ M′ ⇔ set π⁻¹[ M ] ⊆ set π⁻¹[ M′ ]
  π⁻¹-⊆⇔ M M′ = mk⇔ (λ M⊆M′ → M⊆M′) (λ M⊆M′ → M⊆M′)
```

Both maps preserve normality (Aschbacher (1.6): "Normal subgroups correspond to
normal subgroups").  The image of a normal subgroup is normal, since `x ∼ h`
gives `x ^ g ∼ h ^ g`; a subgroup `L` that holds `N` is normal when its image
is, since `L = π⁻¹(π(L))`; and `π⁻¹(M)` is normal in `G` exactly when `M` is
normal in `G/N`, which has `G`'s operations.

```agda
  -- π preserves normality ...
  π-normal : (H : DecSubgroup 𝒢 ℓ′) → IsNormal (set H) → IsNormalᴺ (setᴺ π[ H ])
  π-normal H H◁G g (h , h∈H , x∼h) =
    h ^ g , H◁G g h∈H , ∼-∙ (∼-∙ (∼-refl {g}) x∼h) (∼-refl {g ⁻¹})

  -- ... and reflects it, for a subgroup that holds N.
  π-normal⇔ : (L : DecSubgroup 𝒢 ℓ′) → set N ⊆ set L
    → IsNormal (set L) ⇔ IsNormalᴺ (setᴺ π[ L ])
  π-normal⇔ L N⊆L = mk⇔  (π-normal L)
                         (λ πL◁ g x∈L → proj₁ (π⁻¹π≐ L N⊆L)
                                              (πL◁ g (H⊆π⁻¹π L x∈L)))

  -- π⁻¹ preserves and reflects normality.
  π⁻¹-normal⇔ : (M : DecSubgroup quotientGroup ℓ′)
    → IsNormalᴺ (setᴺ M) ⇔ IsNormal (set π⁻¹[ M ])
  π⁻¹-normal⇔ M = mk⇔ (λ M◁ g → M◁ g) (λ M◁ g → M◁ g)
```

The left cosets of `M` in `G/N` and of `π⁻¹(M)` in `G` are the classes of one
relation on `G`'s carrier, `x⁻¹ y ∈ M`, so the two coset spaces are one, and
`|G/N : M| = |G : π⁻¹(M)|` (Isaacs X.21(b); Rotman 2.28(i)).  Lagrange's theorem
in `G`, in `G/N` and for `N` then gives `|π⁻¹(M)| = |M| |N|`:
`|G : π⁻¹(M)| |π⁻¹(M)| = |G| = |G/N| |N| = |G/N : M| |M| |N|`, and the index
cancels.

```agda
  -- |G/N : M| = |G : π⁻¹(M)|.
  index-π⁻¹ : (M : DecSubgroup quotientGroup ℓ′) → indexᴺ M ≡ index π⁻¹[ M ]
  index-π⁻¹ M = inverse⇒≡ (cosetsᴺ M) (cosets π⁻¹[ M ])
    record  { to = id ; from = id ; to-cong = id ; from-cong = id
            ; inverse = id , id }

  -- |π⁻¹(M)| = |M| |N|.
  ∣π⁻¹[M]∣≡∣M∣*∣N∣ : (M : DecSubgroup quotientGroup ℓ′)
    → ∣ π⁻¹[ M ] ∣ ≡ ∣ M ∣ᴺ * ∣ N ∣
  ∣π⁻¹[M]∣≡∣M∣*∣N∣ M =
    *-cancelˡ-≡ ∣ π⁻¹[ M ] ∣ (∣ M ∣ᴺ * ∣ N ∣) (index π⁻¹[ M ])
      ⦃ nonZeroIndex (idx (cosets π⁻¹[ M ]) ε) ⦄
      (begin
        index π⁻¹[ M ] * ∣ π⁻¹[ M ] ∣    ≡⟨ lagrange π⁻¹[ M ] ⟨
        order                            ≡⟨ lagrangeʳ N ⟩
        indexʳ N * ∣ N ∣                  ≡⟨ cong (_* ∣ N ∣) (lagrangeᴺ M) ⟩
        indexᴺ M * ∣ M ∣ᴺ * ∣ N ∣          ≡⟨ *-assoc (indexᴺ M) ∣ M ∣ᴺ ∣ N ∣ ⟩
        indexᴺ M * (∣ M ∣ᴺ * ∣ N ∣)        ≡⟨ cong (_* m) (index-π⁻¹ M) ⟩
        index π⁻¹[ M ] * (∣ M ∣ᴺ * ∣ N ∣)  ∎)
    where m = ∣ M ∣ᴺ * ∣ N ∣
```

For a subgroup `L` that holds `N`, `L = π⁻¹(π(L))`, so `|L| = |L/N| |N|` and
`|G/N : L/N| = |G : L|`.  Subgroups with the same elements have the same index
(`Groups.Subgroups.Cosets`' `≐⇒index≡`).

```agda
  -- |L| = |L/N| |N| for L that holds N ...
  ∣L∣≡∣π[L]∣*∣N∣ : (L : DecSubgroup 𝒢 ℓ′) → set N ⊆ set L
    → ∣ L ∣ ≡ ∣ π[ L ] ∣ᴺ * ∣ N ∣
  ∣L∣≡∣π[L]∣*∣N∣ L N⊆L =
    trans  (sym (H≐K⇒∣H∣≡∣K∣ π⁻¹[ π[ L ] ] L (π⁻¹π≐ L N⊆L)))
           (∣π⁻¹[M]∣≡∣M∣*∣N∣ π[ L ])

  -- ... and |G/N : L/N| = |G : L|.
  index-π : (L : DecSubgroup 𝒢 ℓ′) → set N ⊆ set L → indexᴺ π[ L ] ≡ index L
  index-π L N⊆L =
    trans (index-π⁻¹ π[ L ]) (≐⇒index≡ π⁻¹[ π[ L ] ] L (π⁻¹π≐ L N⊆L))
```
