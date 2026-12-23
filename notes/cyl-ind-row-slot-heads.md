# The Theorem R row for (CYL-ind) at motives with (SLOT-coh) heads

*2026-12-23. Owner: "Build comparison cells for closed binders" (CCB). Ledger S102. Argument level, unchecked.*

## 0. Why this row exists

`kernel-soundness.md` §46.3 is the gluing case for ind(A; d; δ′, c).
- Its step 5, "ind under a binder", runs Theorem R in Gl^J at a cube shape J.
- Its syntactic side reads "the vertices are given by the terms ind(…)".

Since `hr-without-a-rule.md` §§2.3–2.6, and its check in `reviews/hr-without-a-rule-check-2026-12-23.md` §7, the syntactic side of a glued J-diagram at J ≠ pt is the span translation t^J. Two things change.
1. The span translation now produces ind terms whose motives contain (SLOT-coh) heads. These are the N-cells of the directed sweep, with motive h ; t⟨c⟩ ⇛ s⟨c⟩ ; h[δ′].
2. The translation of any ind term ind(A; d; δ′, c) whose motive A mentions a head h is an ind over Γ^J at the translated motive A^J. That motive contains HR_h[σ^J].

§46.3 assumed (Core_J) for every former in A, and did not say where (Core_J) comes from at a (SLOT-coh) head in Gl^J. This row says it.

## 1. Statement

**Row (CYL-ind ∘ SLOT).** Let ind(A; d; δ′, c) be well typed over Γ, where A may contain (SLOT-coh) heads, bare or in combined form. Then, for every J in □_Λ:
- **(R-syn)** t^J(ind(A; d; δ′, c)) := ind(A^J; d^J; δ′^J, c^J) is a well-typed (CYL-ind) term over Γ^J;
- **(R-fam)** the glued A^J is a family over the glued E_δ(J), natural on cores (Core_J), with end faces (E) and projections (I);
- **(R-val)** the glued value of the ind term at J is the section of §46.3 steps 4–5, with (S) and (E) strict and (I) up to κ_t.

## 2. Argument

**(R-syn): the translated ind is an instance of the rule.**
- *Telescope.* c^J is `inv` at every vertex and transition (§46.3 step 5, first bullet). So it is an `inv` cylinder of the parameters Π^J of Γ^J, whose entries are the vertex copies, the legs and the squares.
  - The legs e are directed entries of Π^J, and carry no mark.
  - The squares s are `inv` by construction.

  So E_δ^J is a telescope the rule accepts, as in §7 of the review.
- *Motive.* A^J is A with every head h replaced by HR_h[σ^J]. HR_h is built from:
  - bare and combined-form heads;
  - ind with comp, whose motives are cell types;
  - `coh`.

  None of these is a gap mark or a bare object atom. So the side condition of spec §3.9 ("no part of A that depends on δ′ or c is a gap mark") holds for A^J whenever it holds for A. The translation of a mark in A is the same mark at the vertices, plus `inv` at the squares (§32's mark clauses). Motives may mention ind at the variables (spec §3.9), so nested ind inside HR_h is allowed.
- *Base.* d^J : A^J[δ^J, 1] holds because t^J commutes with substitution, strictly, which is clause (S) of the translation. 1^J is the identity cylinder, since HR at an identity square is the identity, up to the unit coherence heads of §2.2.
- *Well-foundedness.* t^J is defined by recursion on terms (review §7, "No circularity at iterates"). HR_h is a fixed generic term, and translating it consumes subterms, so A^J is defined before ind(A^J; …) is formed.

**(R-fam): (Core_J) at a (SLOT-coh) head in Gl^J.**
- By §57.1 item 2, the glued value of a head k[τ] at J has two parts:
  - its syntactic part is k[τ]^J, which is HR_k[τ^J] at J ≠ pt;
  - its displayed part is a lift along E_A → R_A against π_•, relative to the data d : E_A → M^{Gl}_J.
- The data d is a function of the glued values of Π's entries. So over the core of the parameters in J-diagrams, d is a family.
- Lifts against a fibration, relative to a family of data, with contractible spaces of solutions, form a family of contractible spaces over that core. Such a family has a section, and any two sections are joined, by contractibility, all the way up. That section is the head's interpretation, natural on the core. This is §44.3's criterion (b): unique up to contractible choice.
- (E) holds because the lifts are taken relative to the faces in the Reedy fibrant M^{Gl}_•. (I) holds up to κ_t, as for every head (§47.1 item 4).
- On the syntactic side, naturality on cores is (E-act) for HR_k[τ^J]. It is a term, so it acts on `inv` cylinders by (CYL-ind) over Γ^J.

**(R-val).** With A^J a family by (R-fam) and E_δ(J) contractible (§46.3 step 5, second bullet), §46.3 steps 4–5 apply verbatim.

## 3. What it rests on

- **§57.1 item 2, hence (Syn-Pair) clause 1.** The lift along E_A → R_A needs M^{Gl}_• in a model category of pairs. This was the one open step in canonicity (`kernel-soundness.md` §57.1). It is now closed by algebraic gluing: Lemma P_𝒞 is checked (`syn-pair-algebraic-gluing.md` §10.14, PR 2859), so clause 1 holds at argument level, and so does this row. The rectification prompt was retired unsent (`archive/conjectures/retired/contractible-planar-pair-operads.md` (retired 2026-12-23, never sent)).
- **The span translation of the heads at J,** `hr-without-a-rule.md` §§2.3–2.6, with W-1, W-2 and X-1 of the review.
- **§46.3 itself,** checked with R1–R3.

**Not used:**
- (SLOT-coh⊗);
- Claim H in general;
- any comparison rule for evidence.

## 4. Failure cases looked for

- *A gap mark created by the translation.* HR_h introduces no marks other than `inv`, so none arises.
- *A motive whose translation needs (SLOT-coh⊗).* Excluded by the review's §§6–7: every (HR) cell is built from heads, ind and `coh`.
- *A directed leg inside the telescope that would need a lax cylinder.* The legs are unmarked entries. The cylinder c^J moves them along `inv` cells, and never along a leg. Lax cylinders stay excluded.
- *Circularity through ind inside HR_h.* The N-cells' motives contain h, and their translation at the next iterate contains HR_h. This is recursion on the fixed term HR_h, not on h↑ itself, so it is well founded.

## 5. Repairs after the check (2026-12-23)

The check is `reviews/cyl-ind-row-slot-heads-check-2026-12-23.md` (PR 2686, thread "Find unbiased rules for the kernel"). The row holds with these four repairs, which are adopted.

- **Q1. The motive is a telescope.** A J-point of a cell type is a cell at each vertex and a square at each leg. So ind(A^J; …) is the *derived telescope form* of (CYL-ind) (Proposition 0), taken vertices first and then legs. That order is what keeps (E) strict.
- **Q2. The base point.** The translation of d has type A^J[δ^J, (1_δ)^J], and the rule wants the type A^J[δ^J, 1_{δ^J}]. At a leg the two differ by the (HR) cell of the coherence 1_a. The two points of E_{δ^J} are joined by the coherence cells of `hr-without-a-rule.md` §2.2. d̃ is d^J moved along that join. E is contractible, so the choice does not matter.
- **Q3. comp.** comp(A; d)^J needs its own clause:
  - at the vertices it is comp;
  - at a leg it is the second component of comp for the telescope form, composed with the move of Q2.
- **Q4. Clause 2 of (Syn-Pair) at J ≠ pt.** (R-fam) needs the comparison of k[τ]^J = HR_k[τ^J] with the image of p_A in E_D^J. The check derives it from clause 1: write HR_k as the image of a cell of P_{Π⊗J}, whose cells with a given boundary form a set. On the algebraic route (`syn-pair-algebraic-gluing.md`) the same comparison is part of (L2), and it now rests on Lemma P there (§9).

The row carries over to the kernel without marks (`canonicity-without-marks.md` §4.3), where Q2 is not needed.
