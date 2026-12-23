# Reading: `arrows-into-limits-as-shapes.md` (PR 3423)

*2026-12-23, thread "Settle what the surface may identify", at the coordinator's request. This is an independent reading of the note, not of its recommendation. The decision belongs to "Make the kernel uniform in CaTT style".*

## Verdict

**It holds, with two repairs and five precisions.** Both directions are right. The clause at globular cones gives Inv(c_{1,j}) and Inv(c_{j,1}) (§2), and (pairs) gives the clause at every cone, in both adjacent gap positions and at every k (§3). There is **no circle**: §3 does not use the clause, connections, fold, descent, or the derived row "Pairs of shapes" of sheet §8.
- **A-1:** §3.3 (entries of type ≡) argues the wrong way. The repair uses only c_{1,i} for i < j.
- **A-2:** the `grpd_k` row of §4 claims a derived description that is not derived. In fact the shape form gives nothing there, so the criterion "correct value or nothing" is still met.

The source restrictions for A × X and N ×_P X come out as claimed, and give the correct value, which is the apex value of `fibrations-from-cells.md` §1.

## 1. Clause ⇒ (pairs) (§2)

Steps 1–4 are right.
- Step 2 iterates the clause down the globular cone. Each step removes a last entry x^±_i, and the bottom (two operation entries) needs no clause. The data collected are a Q_{1,j}-structure in Z, **up to the cells h_u, h_v** (P-3).
- Step 4 gives d with c ; d ≡ 1 from (lift) at Z = ⟦Q_{1,j}⟧, and d ; c ≡ 1 from (unit) at Z = I ⊗ ⟦Dʲ⟧. For the second, the ends of the two arrows must first be identified, and (unit) then compares the components. Both are argument-level steps of the usual kind.
- The mirror (step 5) is right, and also not needed (P-4).

**P-1.** Step 1 reads an arrow between maps ⊤ → ∀Δ_j as a map I → ∀Δ_j. That is ⊤ ⊗ I ≅ I, which uses (A1). Either name (A1) in "Rules used", or take W to be the empty list, which the clause allows ("W may be a list where the rule for maps allows it"). Then nothing extra is used.

**P-2.** σ must be a structure **literally**, since rec_σ is checked against the types of Q_{k,j}. "Its type is the type of (a, b) in Q_{k,j}, because the coherence rule's value is a ⊗ b in 𝔉" gives agreement in 𝔉 only. So define Q_{k,j} by reading the operation-case type A_T of each generator back into the context: each lower operation-case coherence a′ ⊗ b′ in A_T becomes the variable (a′, b′). Then σ types literally, by induction on dimension. If the context is written by Steiner's formula with other bracketings, σ is a structure only up to ≡, and c_{k,j} must be moved.

## 2. (pairs) ⇒ clause (§3)

### 2.1 Arrows, both gap positions (§3.1, §3.2)

Right.
- Step 1 holds for every cone. With other linear sources in Δ₀, or with ends that are not built from entries, composites, coherences and lifts, the list case of "Structures in multimaps" is not available. The note uses W ⊗ I instead, and (unit) for maps follows from its f = 1 case and the change of structure.
- Step 2 is the clause's own computation. The faces are moved along h_u and h_v, which come from the morphism program, exactly as in the clause.
- Step 3 is right. The boundary ∂(1, j) is identified by c_{1,i} for i < j. ∂I ⊗ ⟦Dʲ⟧ is identified by the unit laws. I ⊗ – and – ⊗ ⟦Dʲ⟧ preserve the pushouts, and this needs neither residuals nor (lift) at arrows: a map I ⊗ (A ⊔_C B) → Z is a multimap (I, A ⊔_C B ▸ Z), and the first case of "Structures in multimaps" (L = I) gives it as a cocone of multimaps, cells included (with R = ⟦Dᵏ⟧).
- Step 4 is right.

**P-3.** The lift of the structure on (W, I) is an arrow between f₀ and f₁. These are its restrictions to the ends, which are only ≡ to f and f′, by (unit) and the restriction cells of (shape). So [κ, m] is that lift moved along those two cells, and mv([κ, m] ; υ_r) ≡ m then takes one more move. The clause has the same moves, so this changes nothing in the comparison. In the same way, the bijection of §2 step 2 holds up to the cells h_d at the entries x^±_i, not literally.

Gaps. The clause allows exactly two placements: κ after W with r after X, and both before. In both, I and ⟦Dʲ⟧ stand together whatever L and R are, and c_{1,j}, resp. c_{j,1}, applies. With a list W = (W₁, …, Wₙ), κ stands after the whole list. Other placements are not claimed, and in them no c applies (§3 below).

### 2.2 Entries of type ≡ (§3.3): repair A-1

The note says that I ⊗ ⟦Jʲ⟧ is a pushout of I ⊗ (disks), and that (c, top) is invertible by (INV-fac). The second half is right, and it gives one direction: from λ to an m of type ≡. The first half is not right as stated. The free cell of type ≡ is not a finite colimit of directed disks. By (DES) its inverse data l and r are again of type ≡, so the presentation never ends. That leaves the other direction, from m of type ≡ to [κ, m], without an argument. The count "c_{1,i} for i ≤ j" is also one too high.

**Repair.** Let r : u ≡ v, with u and v parallel (j−1)-cells. The value at r of a structure on W ⊗ I is a cell of type ≡ between ũ and ṽ, the values of u and v there. Curried, by c_{1,j−1} (and c_{1,i}, i < j−1, for its boundary), it is a cell of type ≡ between two maps ⟦Q_{1,j−1}⟧ → H, relative to the boundary ∂D^{j−1}. Cells of type ≡ between maps out of a first structure are given generator by generator. Given ≡ cells e_q at the generators, moved as in the type of a morphism, the morphism h with h_X = 1_H and h_q := e_q gives rec_σ ; h ≡ rec_τ, by the change of structure ("First and last structures", sheet §11). Conversely, (nat) at the generators reads them off. Here the generators are:
- (0, top) and (1, top), with the given cells f ; υ_r and f′ ; υ_r;
- (c, b) for b in ∂D^{j−1}, where the cell is refl because ũ and ṽ are parallel;
- (c, top), with one free cell. By the type of a morphism at a cell entry, its type is the move of the square, which is ∂(κ, r) of type ≡.

So the value at r is m : ∂(κ, r) of type ≡, in both directions. This uses c_{1,i} only for i < j, as `canonicity-new-kernel-assembled.md` §17.2 says. It does not use (INV-fac).

### 2.3 Every k (§3.4)

Right. Review §1.2 derives (∗) at (k + 1, j) from (∗) at (1, i) for all i and at (k, j). It uses only that I ⊗ – and – ⊗ ⟦Dʲ⟧ preserve pushouts (§2.1 above), ⟦Dᵏ⁺¹⟧ as I ⊗ ⟦Dᵏ⟧ with its ends collapsed (which is (∗) at (1, k)), and the coherence rule for the type of the attached cell. Inv(c_{k,j}) follows from the iso so built: the two agree on generators up to cells of type ≡, by step 4 there, so they are ≡ by (unit) at ⟦Q_{k,j}⟧, and (S-conj) applies. Nothing in this comes from (lift) at arrows.

**P-4.** The same induction, started at (1, i) alone, gives (k, 1) for every k. So **(pairs) at k = 1 alone carries the strength.** The mirror c_{j,1} is derived, and §2 step 5 is a second proof of it, not a separate need. The sheet line can say "the strength is in k = 1".

### 2.4 Every limit (§3.5)

Right, for cones, which are the clause's scope. Operation entries need nothing, and earlier entries are handled by (lift) and (unit) at Δ₀, for maps only. Coinductive objects are outside both forms (`cells-and-fib-soundness.md` §3).

## 3. Circle check

I listed every rule that §3, with the repair of §2.2, uses:
- (shape);
- (lift) and (unit) for maps, in their multimap cases;
- the first case of "Structures in multimaps", for the pushouts;
- associativity and units of ⊗, from μ;
- residuals, for currying;
- the morphism cells h_u, h_v, which come from (nat);
- the change of structure;
- (unit) at the first structures ⟦Q_{1,i}⟧;
- the coherence rule;
- (eqv) and (S-conj);
- (pairs) at (1, i).

None of these is derived from the clause:
- **Connections** come from descent at →. They are not used.
- **Fold** is not used.
- **Disk tensors**, the row "Pairs of shapes (derived)" of sheet §8, are the statement itself. §3 does not cite them, and derives them in §3.4 instead.
- **(INV-fac)** is a consequence of the coherence rule (sheet §11, "Closure. From the rules of §4"), not of the clause. After A-1 it is not used anyway.
- **(prod), descent, (cells), (img)**: none is used.

## 4. The restrictions (§4)

The criterion is that the shape form derives the correct value or nothing. A derivation from sound rules cannot give a false value. So what had to be checked is that each row of §4 states what is actually derived.

| Restriction | What is derived | Verdict |
|---|---|---|
| Source A × X, N ×_P X | Step 1: the value at r is a j-cell between multimaps out of S(W ⊗ I), the cone on the apex W ⊗ I. c does not apply. | **Correct value.** It is the corrected component of `fibrations-from-cells.md` §1, the value at the apex (W, ⟦D¹⟧). If a factor such as A is a groupoid and (prod) rewrites A × (W ⊗ I), a finer description may follow. It is then derived, so it is true. |
| κ and r in non-adjacent gaps | Step 1 again. No c applies. | **Correct value**, the apex value. |
| `grpd_k` datum on the carrier | See A-2. | **Nothing.** The note overclaims. |
| \|X\| | – | Not a linear source on the sheet. Drop the row (P-5). |

**A-2.** The note says that step 1 makes an arrow into U a Δ-structure on (W, I), which "has to carry Inv(ev_k) on the cylinder's carrier component", so that the derived description includes Inv of that component. That is not what the datum is. On a carrier A, `grpd_k` is the inverse data of ev_k **of A itself** (sheet §6, abbreviations): a property of A. On A = W ⊗ I it would say that W ⊗ I is `grpd_k`, which fails for k = 1 unless W is initial. So in general there is no Δ-structure on W ⊗ I. (lift) has nothing to apply to. (unit) does not apply either, because f ; υ is not a structure on W ⊗ I at the datum entry. The shape form therefore says **nothing** about arrows into such a U. That meets the criterion. The correct description comes from the other line of the sheet: a cell of level ≥ k into U is |c| for a cell c of type ≡, and those are given componentwise, by uniqueness. `cells-and-fib-soundness.md` §1.3 has the same conflation. There the "fix" is a sentence added to the rule, not a derivation, and the spec's version made it unnecessary by excluding the datum. **Repair:** replace the row by: "the datum is a property of the carrier, so W ⊗ I carries no structure. Nothing is derived, and the description is the sheet's line for carriers with the datum."

**P-5.** |X| is not a linear source on the sheet (§6, "A linear expression is X, or N ×_P X"). Remove it from the table.

## 5. On the comparison (§5)

This is not a verdict on the recommendation. Three remarks:
- §5.1's answer to the design check's objection is right. ∂(κ, r) is A_T[ρ], so the clause runs the same Gray computation at every use, and (pairs) needs it only at generic substitutions. With P-2, recognising Q_{k,j} amounts to recomputing A_T of each generator.
- By standard 14, (pairs) has the form of (A1) and (prod), a canonical map is invertible, and its content is standard (Steiner 2004; Campion, arXiv:2311.00205). The clause becomes derived, and nothing is lost: §3 together with A-1 gives it at every cone where it was stated.
- After P-4, the rule can be stated as Inv(c_{1,j}) for j ≥ 1, with the other pairs in §11.

## 6. Items

- A-1, A-2, P-1 to P-5: for the author, "Review the conservativity reduction proof".
- No ledger item is opened. The sheet decision stays with "Make the kernel uniform in CaTT style".
