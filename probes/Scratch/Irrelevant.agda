{-# OPTIONS --without-K --exact-split --safe #-}

-- The probes of Scratch.Baseline at a symmetric group whose permutations
-- carry their two proofs as irrelevant fields: the same vectors,
-- operations and equality.

module Scratch.Irrelevant where

open import Data.Fin.Base                using  ( Fin )
open import Data.Fin.Properties          using  () renaming ( _≟_ to _≟ᶠ_ )
open import Data.Vec.Base                using  ( Vec )
open import Data.Vec.Properties          using  ( ≡-dec )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( _≡_ ; sym ; trans ; cong ; cong₂ )
                                         renaming ( setoid to ≡-setoid )
open import Relation.Nullary.Decidable.Core  using  ( recompute )
import Relation.Binary.Construct.On as On

open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( proj₁ )
open import Level                        using  ( 0ℓ )
open import Relation.Unary               using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic      using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )

open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Subgroups.Group         using  ( module AsGroup )
open import Classical.Structures.Group.Basic       using  ( setoidEqsToGroup )
open import Classical.Structures.Group.TableGroup  using  ( _⨁_ ; ⨁-assoc )
open import Setoid.Algebras.Finite.Irredundant     using  ( IrredundantEnumeration )
open import Groups.Permutations.Symmetric  using  ( Sym ; Perm ; perm ; images ; preimages
                                                  ; images-preimages ; preimages-images ; ι
                                                  ; ⨁-identityˡ ; ⨁-identityʳ ; ⨁-cancel )

-- A permutation whose two proofs are irrelevant.
record Permⁱ (n : ℕ) : Set where
  constructor permⁱ
  field
    imagesⁱ     : Vec (Fin n) n
    preimagesⁱ  : Vec (Fin n) n
    .inverse₁   : imagesⁱ ⨁ preimagesⁱ ≡ ι
    .inverse₂   : preimagesⁱ ⨁ imagesⁱ ≡ ι

open Permⁱ using ( imagesⁱ ; preimagesⁱ )

module _ {n : ℕ} where
  setoidⁱ : Setoid 0ℓ 0ℓ
  setoidⁱ = On.setoid (≡-setoid (Vec (Fin n) n)) (imagesⁱ {n})

  mulⁱ : Permⁱ n → Permⁱ n → Permⁱ n
  mulⁱ (permⁱ s s′ p q) (permⁱ t t′ p′ q′) =
    permⁱ (s ⨁ t) (t′ ⨁ s′) (trans (⨁-cancel t t′ s s′ p′) p) (trans (⨁-cancel s′ s t′ t q) q′)

  oneⁱ : Permⁱ n
  oneⁱ = permⁱ ι ι (⨁-identityˡ ι) (⨁-identityˡ ι)

  invⁱ : Permⁱ n → Permⁱ n
  invⁱ (permⁱ s s′ p q) = permⁱ s′ s q p

  -- The two proofs again, from the decidable equality of vectors.
  law₁ : (σ : Permⁱ n) → imagesⁱ σ ⨁ preimagesⁱ σ ≡ ι
  law₁ (permⁱ s s′ p q) = recompute (≡-dec _≟ᶠ_ (s ⨁ s′) ι) p

  law₂ : (σ : Permⁱ n) → preimagesⁱ σ ⨁ imagesⁱ σ ≡ ι
  law₂ (permⁱ s s′ p q) = recompute (≡-dec _≟ᶠ_ (s′ ⨁ s) ι) q

  inv-congⁱ : (σ τ : Permⁱ n) → imagesⁱ σ ≡ imagesⁱ τ → preimagesⁱ σ ≡ preimagesⁱ τ
  inv-congⁱ σ τ e =
    trans (sym (⨁-identityʳ s′))
    (trans (cong (s′ ⨁_) (sym (law₁ τ)))
    (trans (sym (⨁-assoc s′ t t′))
    (trans (cong (λ u → (s′ ⨁ u) ⨁ t′) (sym e))
    (trans (cong (_⨁ t′) (law₂ σ))
           (⨁-identityˡ t′)))))
    where
    s′ = preimagesⁱ σ
    t  = imagesⁱ τ
    t′ = preimagesⁱ τ

-- Sym(n) on these permutations ...
symGroupⁱ : (n : ℕ) → Group 0ℓ 0ℓ
symGroupⁱ n = setoidEqsToGroup (setoidⁱ {n}) mulⁱ oneⁱ invⁱ (cong₂ _⨁_)
  (λ {x} {y} → inv-congⁱ x y)
  (λ a b c → ⨁-assoc (imagesⁱ a) (imagesⁱ b) (imagesⁱ c))
  (λ a → ⨁-identityˡ (imagesⁱ a))
  (λ a → ⨁-identityʳ (imagesⁱ a))
  law₂ law₁

-- ... as a finite group, with Sym n's enumeration carried over.
Symⁱ : (n : ℕ) → FiniteGroup 0ℓ 0ℓ
Symⁱ n = record
  { group        = symGroupⁱ n
  ; irredundant  = record  { icard = I.icard ; ienum[_] = λ i → to (I.ienum[ i ])
                           ; ienum-sur = λ x → I.ienum-sur (from x)
                           ; ienum-inj = I.ienum-inj }
  }
  where
  module I = IrredundantEnumeration (FiniteGroup.irredundant (Sym n))

  to : Perm n → Permⁱ n
  to σ = permⁱ (images σ) (preimages σ) (images-preimages σ) (preimages-images σ)

  from : Permⁱ n → Perm n
  from σ = perm (imagesⁱ σ) (preimagesⁱ σ) (law₁ σ) (law₂ σ)

-- In the symmetric group.
module InSym {m : ℕ} (K : Pred 𝕌[ proj₁ (symGroupⁱ m) ] 0ℓ)
             (isK : IsSubgroup (symGroupⁱ m) K) where
  private 𝒢 = symGroupⁱ m
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  -- With their elements implicit, ∼-sym, ∼-trans and ∼-congˡ do not check
  -- here: Agda leaves constraints on the elements unsolved.
  -- sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  -- sym-implicit a b = ∼-sym

-- In a subgroup of it, as a group.
module InSubgroup {m : ℕ} (G : DecSubgroup (symGroupⁱ m) 0ℓ)
                  (K : Pred 𝕌[ proj₁ (FiniteGroup.group (AsGroup.asFiniteGroup (Symⁱ m) G)) ] 0ℓ)
                  (isK : IsSubgroup (FiniteGroup.group (AsGroup.asFiniteGroup (Symⁱ m) G)) K) where
  private 𝒢 = FiniteGroup.group (AsGroup.asFiniteGroup (Symⁱ m) G)
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ c ∈ K
    → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g
