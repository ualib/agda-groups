<!-- File: docs/notes/primitive-prime-divisors.md -->

# Primitive prime divisors: the books and the other libraries

This note records what issue [#52] (M5-7, primitive prime divisors and
Zsigmondy's theorem) found before its modules were written: what the
books state, with the numbers read from them, and what the other proof
assistants' libraries hold, with the queries, their dates and their
counts.  The README's sentence on what this library adds rests on § 3.

## 1.  The definition and the theorem

For integers a ≥ 2 and n ≥ 1, a *primitive prime divisor* of aⁿ − 1 is a
prime r that divides aⁿ − 1 and divides no aⁱ − 1 with 1 ≤ i < n.  Then a
has order n modulo r, so r divides aʲ − 1 exactly when n divides j, and
r ≡ 1 (mod n).  *Zsigmondy's theorem* says that aⁿ − 1 has a primitive
prime divisor unless (a, n) = (2, 1), or (a, n) = (2, 6), or n = 2 and
a + 1 is a power of 2.

The library's modules are `Groups.Arithmetic.Basic` (the order of a
modulo m), `Groups.Tables.Units` and `Groups.Arithmetic.Fermat` (the
group of units U(ℤ/p) and Fermat's little theorem),
`Groups.Arithmetic.PrimitiveDivisors` (the definition, its decisions and
the two properties) and `Groups.Arithmetic.SmallExponents` (the theorem
for n = 1, 2, 3, 4 and 6).  The theorem for every n is left to a second
pull request on [#52].

## 2.  The books

Each number below was read from the book on 2026-12-18, as follows:

+  **Kleidman and Liebeck**, *The Subgroup Structure of the Finite
   Classical Groups*, London Mathematical Society Lecture Note Series 129,
   Cambridge University Press, 1990, p. 182.  Theorem 5.2.14
   (Zsigmondy): for q ≥ 2 and n ≥ 3 with (q, n) ≠ (2, 6), there is a
   prime s with s ∣ qⁿ − 1 and s ∤ qⁱ − 1 for i < n; the text after it
   names such a prime a primitive prime divisor of qⁿ − 1 and writes it
   qₙ.  Proposition 5.2.15, under the same hypotheses: (i) if
   qₙ ∣ qᵐ − 1 then n ∣ m; (ii) qₙ ≡ 1 (mod n).  The book gives no proof.
   It leads the library's citations (William, 2026-12-19).
+  **Huppert and Blackburn**, *Finite Groups II*, Grundlehren der
   mathematischen Wissenschaften 242, Springer, 1982, Chapter IX, § 8.
   Theorem 8.3 (Zsigmondy), p. 508: for a, n > 1, except n = 2 with
   a = 2ᵇ − 1 and n = 6 with a = 2, there is a prime q that divides
   aⁿ − 1, divides no aⁱ − 1 with 0 < i < n, and does not divide n; "in
   particular, n is the order of a modulo q".  The proof is Artin's: Lemma
   8.1 gives the q-adic valuations of the cyclotomic values Φₙ(a), and
   Lemma 8.2 a lower bound for |Φₙ(a, b)| over the complex numbers, which
   excludes n = 1, 2, 3 and 6; p. 509 treats n = 3 and 6 by
   a² + a + 1 > 3 for a > 1 and a² − a + 1 > 6 for a ≥ 3, and n = 2 by the
   factors a − 1 and a + 1.  Corollary 8.4 gives a prime q > n dividing
   pⁿ − 1 for a prime p, except p = 3 and n = 2.
+  **Cameron**, *Permutation Groups*, 1999, p. 175.  Theorem 6.11: a
   primitive divisor of a^N − 1 exists for all a ≥ 2 and N ≥ 2, except
   for N = 2 with a = 2ᵏ − 1 and for N = 6 with a = 2; the proof is left
   to Lüneburg (1981).
+  **Dixon and Mortimer**, *Permutation Groups*, p. 132.  Exercise 4.7.8
   defines the
   primes of the theorem for a prime p and m ≥ 1, and says that they exist
   "for all p and m except for p = 3 and m = 2".  That list is short:
   2⁶ − 1 = 63 and 7² − 1 = 48 have none either
   (`Groups.Arithmetic.Examples.PrimitiveDivisors` shows both), and
   neither does p² − 1 for any Mersenne prime p, nor 2¹ − 1.  The library
   does not cite the exercise.
+  **Rotman**, *An Introduction to the Theory of Groups*, 4th ed., 1995,
   p. 26.  Corollary 2.12: the order of an element divides |G|.
   Corollary 2.14 (Fermat): aᵖ ≡ a (mod p) for a prime p, proved in
   U(ℤ_p), of order p − 1, by 2.12; `Groups.Arithmetic.Fermat` follows that
   proof.
+  **Aschbacher**, *Finite Group Theory*, 2nd ed.: a search of the book's
   text finds no statement of the theorem.

## 3.  Other libraries

The search ran on 2026-12-18, by the procedure of the note
[`finite-groups.md`] § 9: GitHub code search by language and by
repository, the file trees of the libraries through the GitHub API,
Mizar's article list and abstracts, and the literature indexes.  The
libraries, with the revisions read, are the following:

+  **Mathlib** (leanprover-community/mathlib4, `master` at `490c4fe0`,
   2026-12-19 UTC).  The theorem is not in the library.  Its list of
   formalized theorems, `docs/1000.yaml`, has the entry "Zsigmondy's
   theorem", authors "Mantas Bakšys", date 2022, with the comment "TODO:
   Find the code"; the author's public repositories hold no such
   development.  Mathlib has what a proof would use: cyclotomic
   polynomials over a ring, `orderOf` in `ZMod p` and the theorem that it
   divides p − 1 (`ZMod.orderOf_dvd_card_sub_one`, which code search
   finds in four files), and the primes congruent to 1 modulo n
   (`PrimesCongruentOne.lean`).  No file
   mentions a primitive prime divisor.
+  **Lean libraries beyond Mathlib**, all begun in 2026, as follows:
   +  **TauCetiProject/TauCeti** (`fd227979`, 2026-12-19; the file
      `TauCeti/NumberTheory/PrimitivePrimeDivisors/Zsigmondy.lean` last
      changed at `a003108f`, 2026-11-24), a library on Mathlib.  It
      proves the Bang–Zsigmondy theorem for aⁿ − bⁿ with coprime
      a > b > 0 and n ≥ 2 (`TauCeti.exists_prime_dvd_pow_sub_pow` and the
      characterization `..._iff`), with no `sorry` and no `axiom` in the
      eight files of its directory; the exponents 1 and 2 and the exception
      (2, 1, 6) in `SmallExponents.lean`; the order of a/b in `ZMod p`
      (`Order.lean`); and size estimates of the homogeneous cyclotomic
      values Φₙ(a, b), on Mathlib's cyclotomic polynomials.
   +  **facebookresearch/atlas-lean** (`cd1ced6a`, 2026-12-18; the file
      `library/MathlibExt/NumberTheory/BangZsigmondy.lean` last changed at
      `73c4b2bc`, 2026-12-18).  It proves
      `bangZsigmondy_exists_primitivePrimeDivisor` for 0 < b < a coprime
      and n ≥ 2, outside the exceptional cases, with no `sorry` in that
      file, through Mathlib's cyclotomic polynomials.
      math-proof/lemma holds a copy of its definitions.
   +  **Other hits**: project-numina/LeanTriathlon states the theorem as a
      benchmark with `sorry`; google-deepmind/formal-conjectures defines
      primitive prime divisors without the theorem; two Lean
      developments toward the classification of the finite simple groups
      (AxiomMath/CFSG, Qiuzhen-CFSG/CFSG) use the theorem in many files,
      and one AxiomMath file read has a namespace `Zsigmondy` with no
      `sorry` or axiom; what they prove of it was not read further.
+  **The Archive of Formal Proofs**: none of its 1,048 entries
   (isabelle-prover/mirror-afp-devel, `thys/` at `b64022d8`, 2026-12-16)
   is named for the theorem or for primitive divisors, and code search
   finds `Zsigmondy` in no file of the mirror.
+  **Rocq**: code search finds `Zsigmondy` in no Coq or Rocq file
   (`language:Coq`, `language:"Rocq Prover"`, `extension:v`), and in no
   file of math-comp/math-comp.
+  **Mizar**: none of the 1,522 articles of the current library
   (`mml.lar` and every abstract, from `mizar.uwb.edu.pl/version/current/`)
   mentions Zsigmondy or a primitive divisor.  INT_8 (Basic Properties of
   Primitive Root and Order Function) has the order of a modulo n, and
   UNIROOTS cyclotomic polynomials over the complex numbers.
+  **Agda**: code search finds `Zsigmondy` in no Agda file, literate or
   not, and in no file of agda/agda-stdlib or UniMath/agda-unimath.
   agda-stdlib 2.4.1 has neither Fermat's little theorem nor the order of
   a number modulo a prime (a search of its sources for "Fermat", "Euler"
   and "totient" finds nothing, and its `Data.Nat` modules define no
   order); agda-unimath has no file on cyclotomic polynomials and
   no Fermat's little theorem (its "fermat" hits are the Fermat numbers).
   onestruggler/acir (`0c12e83e`, 2026-09-02) proves Fermat's little
   theorem for a prime modulus, under `--safe`, outside any library.
+  **The literature**: zbMATH Open answers `Zsigmondy formal*` with one
   document, on digit formulae (2004); OpenAlex's searches for Zsigmondy
   with Lean (92 works), "proof assistant" (5), Isabelle (21), Coq (6) and
   formalization (65) return no paper on a formalization of the theorem.

So no library of Agda, Isabelle, Rocq or Mizar has the theorem, Mathlib
does not, and two Lean libraries built on Mathlib prove it for every n,
through cyclotomic polynomials and estimates over the reals or complex
numbers.  This library's modules are the first Agda development of
primitive prime divisors that the search found; they prove the two
properties and the theorem for n = 1, 2, 3, 4 and 6 on agda-stdlib's
natural numbers, with no polynomial and no real number, and Fermat's
little theorem by Lagrange's theorem in a group of units built in the
library.

## 4.  The queries

All on 2026-12-18 (UTC 2026-12-19), by `gh api search/code`, with their
counts of files, as follows:

+  `"Zsigmondy" language:Lean` 45; `"Zsigmondy" language:Isabelle` 0;
   `"Zsigmondy" language:Coq` 0; `"Zsigmondy" language:Agda` 0;
   `"Zsigmondy" extension:md "open import"` 0;
+  `"primitive prime divisor" language:Lean` 34; `... language:Isabelle`
   0; `... language:Coq` 0; `... language:Agda` 0; `"primitive prime
   divisor" extension:md "open import"` 0;
+  `Zsigmondy repo:leanprover-community/mathlib4` 1 (`docs/1000.yaml`);
   `"primitive prime" repo:leanprover-community/mathlib4` 0;
   `"primitive divisor" repo:leanprover-community/mathlib4` 0;
   `orderOf_dvd_card_sub_one repo:leanprover-community/mathlib4` 4;
+  `zsigmondy repo:isabelle-prover/mirror-afp-devel` 0;
   `Zsigmondy repo:math-comp/math-comp` 0;
   `Zsigmondy repo:agda/agda-stdlib` 0;
   `Zsigmondy repo:UniMath/agda-unimath` 0;
+  `Zsigmondy extension:v` 0; `Zsigmondy language:"Rocq Prover"` 0;
   `Zsigmondy extension:thy` 0; `Zsigmondy extension:agda` 0;
   `Zsigmondy extension:lagda` 0; `Zsigmondy extension:miz` 0;
   `Zsigmondy extension:mz` 0; `cyclotomic language:Agda` 318, none a
   library of number theory;
+  `fermat repo:UniMath/agda-unimath` 4; `cyclotomic
   repo:UniMath/agda-unimath` 0; `"little theorem" language:Agda` 7.

[#52]: https://github.com/ualib/agda-groups/issues/52
[`finite-groups.md`]: finite-groups.md
