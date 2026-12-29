<!-- File: docs/adr/README.md -->

# Architecture decision records

The library's design decisions, one record each, numbered from 0001.  A
record states each decision with the evidence that earned it and its
status; the explanation of the design it records goes in a companion note
under `docs/notes/`, which the record links.

The records are as follows:

+  [ADR 0001: finite groups](0001-finite-groups.md), Accepted: the
   representation of a finite group and of its subgroups (M2-1, issue 5),
   with its companion note [`finite-groups.md`](../notes/finite-groups.md);
   its § 10 (2026-12-20, issue 58; extended by issues 59 and 66) records
   what a comparison costs at a concrete group and how a lemma is
   applied there, through a sealed view, with one item open, issue 63.
+  [ADR 0003: groups of matrices](0003-matrix-groups.md), Accepted: how a
   group of matrices over a finite field is a finite group, the general
   linear groups enumerated by ordered bases, and the determinant (M5-8,
   issue 53), with its note [`matrix-groups.md`](../notes/matrix-groups.md);
   its § 2 (2026-12-29, issue 65) records that the group of units U(ℤ/p)
   has the field's product and is isomorphic to the field's multiplicative
   group.
