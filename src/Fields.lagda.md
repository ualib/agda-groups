---
layout: default
file: "src/Fields.lagda.md"
title: "Fields module"
date: "2026-12-19"
author: "the agda-groups development team"
---

### Finite fields

This is the `Fields` module of the agda-groups library.

It is a barrel module: it declares nothing of its own and re-exports the
modules under `Fields/`, which hold the finite fields that the groups of
matrices are built over (`Groups.Linear`).  The modules are the
following:

+  `Fields.Basic`: a field on `Fin q` under propositional equality, the record
   `FinField`, with the other laws of a commutative ring and of a field, the
   field as agda-stdlib's and the Agda Universal Algebra Library's commutative
   ring, and its multiplicative group `F^×` of order `q − 1`;
+  `Fields.PrimeField`: the field `ℤ/p` for a prime `p`, with the operations
   modulo `p` of `Groups.Tables.Cyclic` and the inverse found by a search, which
   succeeds by Euclid's lemma.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Fields where

open import Fields.Basic       public
open import Fields.PrimeField  public
```
