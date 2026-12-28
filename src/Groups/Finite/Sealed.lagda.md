---
layout: default
file: "src/Groups/Finite/Sealed.lagda.md"
title: "Groups.Finite.Sealed module"
date: "2026-12-28"
author: "the agda-groups development team"
---

### The sealed view of a finite group

This is the `Groups.Finite.Sealed` module of the agda-groups library.

The *sealed view* of a group `G` is the Agda Universal Algebra Library's
`Sealedᵍᵖ` of it (`Classical.Sealed.Group`): the group on the setoid of
`G` whose product, identity and inverse are those of `G` behind `opaque`,
so that they do not unfold.  At a concrete group the operations compute,
and Agda compares two spellings of a product by evaluating both: that
costs seconds at a group given by a large table, the whole heap at a
subgroup of one taken as a group, and Agda cannot read a lemma's implicit
elements off a product that unfolds.  In the view it compares the
factors, as it does in an arbitrary group, and finds the elements (ADR
0001, § 10; the tables of `probes/README.md`).  So a module computes in
`G` (an order by `refl`, a decision, an enumeration) and applies lemmas
in the view of `G`.

This module makes the view of a finite group a finite group.  The seal
covers the three operations and nothing else: the view has the carrier
and the equality of `G`, so the enumeration of `G` enumerates it, and its
index map, its decided equality and its order are those of `G` and
compute as they do there.  In particular the view has the order `|G|`, by
definition.

`Groups.Subgroups.Sealed` moves the order of a subgroup and a subgroup
taken as a group across.  A product moves by the Agda Universal Algebra
Library's own lemmas, one factor at a time (`sealed-∙-cong-group`), and a
membership moves as itself, since a subgroup of `G` is a subgroup of the
view with the same predicate (`sealed-decSubgroup`).

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Groups.Finite.Sealed where

-- Imports from agda-stdlib ----------------------------------------------------
open import Level  using  ( Level )
open import Relation.Binary.PropositionalEquality
                   using  ( _≡_ ; refl )

-- Imports from agda-algebras --------------------------------------------------
open import Classical.Sealed.Group  using  ( Sealedᵍᵖ )

-- Imports from agda-groups ----------------------------------------------------
open import Groups.Finite.Group   using  ( FiniteGroup )
open import Groups.Finite.Setoid  using  ( toIrredundant )

private variable α ρ : Level
```
-->

#### The view

`sealed G` is the sealed view of the group of `G`, with the finite setoid
of `G` as its enumeration.  The two groups have one setoid, so the finite
setoid serves both as it stands.

```agda
-- The sealed view of a finite group: the view of its group, enumerated as
-- the group is.
sealed : FiniteGroup α ρ → FiniteGroup α ρ
sealed 𝔾 = record  { group        = Sealedᵍᵖ (FiniteGroup.group 𝔾)
                   ; irredundant  = toIrredundant (FiniteGroup.finite 𝔾) }

-- The view has the order of the group.
sealed-order : (𝔾 : FiniteGroup α ρ)
  → FiniteGroup.order (sealed 𝔾) ≡ FiniteGroup.order 𝔾
sealed-order 𝔾 = refl
```
