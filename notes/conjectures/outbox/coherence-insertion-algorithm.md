# Computing the kernel term behind a strict-associativity-and-unit conversion

*A self-contained problem. §1 fixes notation, and §2 lists what is proved; those results are not re-asked. Definitions are those of an earlier published problem statement, at the permanent link below. It is cited as [R4]:*
- *[R4] <https://github.com/AHartNtkn/CaTTExp/blob/fbe145d8de3e8c8aac4bcb1930e85940bad739f2/notes/conjectures/answered/semistrict-surface-conservativity-r4-2026-12-14.md>. Its §1 defines CaTT; the Gray variant CaTT_G; the kernels CaTT_E with directed interchange at every level; the variable form of the coherence side condition; words; the congruence ≈_{A,U} (clauses (i) and (ii)); and conservativity in the inhabitation form. Its §2 and Researcher Response 1 give the known results summarized below.*

**What we are asking for.** A proof assistant built on one of these kernels has no definitional equality. To offer strict associativity and units as a convenience, it lets the user write a term t : A where a type B with A ≈_{A,U} B is expected, and it must then **compute** a kernel term of type B. For CaTT and CaTT_G such a term always exists (§2). But the known proofs are model-theoretic and give no algorithm. For the directed kernels CaTT_E, such a term may not exist (§2), so the procedure must also decide existence. We ask for algorithms, or for proofs that none exist, **in every finite context and every degree**.

## 1. Setting

We use [R4] §1 throughout, in the variable form of the side condition.

A *conversion problem* over a finite context Γ consists of:
- a kernel derivation of Γ ⊢ t : A;
- a kernel type B over Γ;
- a certificate that A ≈_{A,U} B: a finite derivation from instances of clauses (i) and (ii), congruence, symmetry, transitivity and substitution.

A *solution* is a kernel term t′ with Γ ⊢ t′ : B. We do not require t′ ≈_{A,U} t: the elaboration form fails already on a point ([R4] §2, item 1).

## 2. What is known (not re-asked)

1. **Existence over CaTT and CaTT_G.** Every conversion problem over CaTT, or over CaTT_G, has a solution. That is, ≈_{A,U} is inhabitation-conservative in every finite context and degree. The proofs construct spans of raw trivial fibrations and use rigidification ([R4] §2, items 2 and 3). They do not exhibit t′ effectively.
2. **Non-existence over CaTT_E.** Over E = V and V + R (degree 5), and over V + left, V + both (degree 6), some conversion problems have no solution ([R4], Response 1). The obstruction is that an inner square with an invertible input need not be invertible.
3. **Local solutions.** Suppose every clause instance in the certificate, together with the head arguments it sits under, is a substitution instance of a pair of terms over one pasting context. Then a solution is obtained by inserting one coherence per step and whiskering (a routine argument that uses relative coherence on pasting contexts, which holds for all three kinds of kernel). In particular, every conversion problem over a pasting context Γ is solvable by this method.
4. **The one-head question is decidable.** "Is there a single coherence head of type u → u′ over Γ?" is decided by enumerating the finitely many generalizations of (u, u′) over pasting contexts and checking the side condition.

## 3. Questions

**Q1 (main).** For CaTT and for CaTT_G: give an algorithm that, on every conversion problem in every finite context and degree, outputs a solution. Bound its complexity in the size of the problem, or prove that no computable procedure exists. A uniform construction is wanted: for example, an effective version of the span-and-return argument, a normalization procedure for the transported term, or a reduction to finitely many local steps after a computable change of context.

**Q2.** For every admissible E (or for V and V + R), decide solvability of conversion problems over CaTT_E, uniformly in Γ and the degree. Give an explicit criterion if possible, for example in terms of where the certificate's instances sit relative to inner interchange. Alternatively, prove undecidability.

**Q3 (fallback, only if Q1 is out of reach).** Settle Q1 for the conversion problems whose certificate uses only instances of dimension 1, that is, associativity and units of 1-cells and the coherences between 1-cell words, in every finite context and degree.

## 4. What counts as a solution

An algorithm with a correctness proof, or a non-computability or undecidability proof, valid in every finite context and degree. For Q2, a proof for a class of kernels is acceptable if the class is stated. We do not want degree-by-degree results as the main answer.

## 5. Literature (searched 2026-12-14)

- Finster–Reutter–Rice–Vicary (arXiv 2007.08307) and Finster–Rice–Vicary (arXiv 2302.05303) give normalization for Catt_su and Catt_sua. Rice's thesis (arXiv 2502.17068) gives partial "rehydration", that is, the computation of a CaTT term from a strict one, over pasting contexts.
- None of these treats arbitrary contexts or directed interchange.
- No published algorithm for transport along strict associativity and units in arbitrary contexts was found.
