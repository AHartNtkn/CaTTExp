# The kernel without marks: conditions and degenerate instances

*2026-12-23, by "Review the Rocq port", at the coordinator's request, ledger S101. Object: the rules of `kernel-without-marks.md` §1.1–1.2, and the soundness argument of `kernel-soundness.md` §55.3. By hand, argument level. The rest of that note (§§3–8), its Rocq file and the canonicity argument were not checked.*

## 1. Verdict

**I found no collapse in the core rules (coh→), (coh≡), (|·|), (ind) and (inv) as they are written.** Two places outside the core have a gap that needs a new clause (P1, P2). Two more would collapse the kernel if read loosely (P3, P4). The rest is wording that the proof relies on. §3 states the rules with all their conditions, and `rule-conditions-without-marks.toml` pairs each condition with the words that state it.

## 2. Findings

### Gaps

**P1. The marked residual A\ᵐC has no formation rule left.** Today A\ᵐC := ∀().(e : (A, Φ ▸ C)) with e mix(A|Φ), and the mark belongs to the entry of the cone target. With gap marks gone, the entry would need ≡-data for □_e. But □_e = sq(e; ev_A, ev_Φ) lives over [⟦D¹⟧, A] and [⟦D¹⟧, Φ], so the apex occurs inside a cotensor. The BREP condition says that the apex occurs exactly once, as a block of inputs (spec §9.3, E1), and refuses it. The initial-model side has no such problem: in (C1′) A and W are fixed objects, and for a sort S the source [⟦D¹⟧, S] is `acc`.
*Repair:* keep `mix` as a **label** on an entry of a cone target, as the note keeps μ. The label says what a cone is: (BREP-leg) gives ≡-data for □_e, and (BREP-intro) asks for ≡-data for □_c. It is not a judgment about terms. Everything that uses [⟦D¹⟧, E]^♮ needs this, so all of `cocart` does.

**P2. Transport of a fibration structure along ≡ is lost.** (CYL-ind) lets A be a mark judgment, `cocart` included, and an entry b may carry a mark with its own evidence. In (ind), A is a type and B is a type. The fibration structures stay as towers, which are neither. So "p `cocart` and p ≡ p′ give p′ `cocart`" has no rule, and (LIFT) at ≡ in row DESC at k = 1 compares telescopes (E, p, `cocart` data) that (ind) can't move.
*Repair:* let A also be "s carries Q", for Q one of the five fibration marks, and let the entry b carry its fibration marks with its own evidence, as now. This uses that the five marks are properties, as now.

### Readings that collapse

**P3. The labels μ are for variables of positive dimension only.** The note says that labels "say which entries of a cone are ≡". A label on an object variable x would make the leg lim → γ(x) an ≡-cell. With two labelled objects, lim ≡ γ(x) and lim ≡ γ(y), so any two objects are ≡. Spec §6.1 has "positive-dimensional". The new text needs it.

**P4. "Entries of type ≡" in a signature.** The entries are (CELL)s, so u and v are cells S → T. An entry e : S ≡ T between *objects* must not be allowed. μ(X, d : A ≡ X, e : B ≡ X) would give A ≡ B for all A and B. This is G2 of `proof-versus-spec-conditions-2026-12-23.md` §7 again. The note's own way, `inv` on an operation as finite inverse data, is safe. The inverse e : X → A is an (OP) with target A, so it needs a base part ⊤ → A, and the (CELL) for 1_A needs A ≡ ⊤.

### Conditions that the argument uses and the text does not say

- **P5. FULL's premise z is one cylinder.** "z : π ≡ π′ (entry by entry)" does not say that the comparison of a later entry lies over the chosen comparison of the earlier ones. If each entry could be compared over a path of its own, Π := (W : ⋆, e : W ≡ ⊤ ⊔ ⊤, w : ⊤ → W) would pass: compare e over the path that e and e′ give, and w over a path that sends w to w′ (by cases). But Π has two points, so Π is not a property.
- **P6. (FULL-lift) is missing from §1.2.** The three rules there do not say that ι is fully faithful. It has to be named as the row FULL of (LIFT), for → and for ≡, at every k ≥ 1.
- **P7. refl at a cell c : a ≡ b.** refl_t is said to be "the coherence x ≡ x over the disk". The variables of a disk have arrow types, so c is not an instance of it. (ind) at B = (a ≡ b) then has no base. Either refl is a rule at every type (simplest), or (coh≡) is allowed between two coherences κ, κ′ and refl_c is defined by (ind) from refl of refl_a.
- **P8. ⟦t⟧ in (coh≡) when t is itself of type ≡.** ⟦·⟧ is defined on arrow terms. So the type of a coherence should be over ⋆ or an arrow type. A ≡-cell between |κ| and |κ′| gives one between κ and κ′ by 3.3 of the note.
- **P9. (ind) at A = ⋆.** "A a type" allows it. (CYL-ind) has cell types only, so this is new strength, against "nothing in strength". I see no collapse, since the family is over a based path space. But no soundness row has it, and an object ind(⋆; F; b, c) would have to be placed in `lim`, `acc` and "over Γ alone". Exclude it until someone needs it.
- **P10. (ind) needs b and c fresh.** a and B are over Γ and do not mention them. With both ends fixed, (ind) would join every c : a ≡ a to refl, and Bℤ would be ⊤. The rule as displayed is right, and the condition should be in its text.
- **P11. In the type of a coherence, the exception is for |κ| only.** |path(…)|, |ind(…)| and |c| for a variable have no value in 𝔉(Δ).
- **P12. l and r in (inv) are ≡-cells.** With arrows in their place, every adjunction whose cells point the right way would be an equivalence. §55.3 states the rule with one inverse s, and the note with s and s′. The bi-inverse lemma covers both.
- **P13. The shape of a diagram has arrow variables only,** with labels. The cone algorithm has no clause for a variable c : x ≡ y (G5 of the same note). |κ| may occur in a boundary, and then its key is κ.
- **P14. ≡ between multimaps.** The grammar has types over ⋆. Chapter 8 needs t ≡ u for t, u : (X₁, …, Xₙ ▸ Z), and |c| has to name the gap of its shape input. An ≡-cell can be read in any gap, a directed cell can't.
- **P15. (GLB), as before,** has U as a fresh variable (G1 there). Unrestricted (MIX-intro) is now a substitution, X, Y, a, b := the universal ones. (GLB) is not, so it is the rule that remains.
- **P16. The lift at ≡ and at → agree:** |lift θ| ≡ lift |θ|. §55.3 asks for it. It is derivable if R on an ≡-cell is defined by the action of terms, |R c| ≡ R |c|, and lifts at k + 1. The rule should say which R on ≡-cells is meant.
- **P17. No rule concludes ≡ by coinduction,** and no rule presents the walking ≡-cell by an infinite tower. §55.3 uses it. It holds of the list of rules. It is a condition on every rule added later, (FIB-coind) first.

### Tried, no break

| Rule | Instances |
|---|---|
| (coh→) | D⁰ (not formed: no operation case), D¹ (the unary composite), a type with \|κ\| in it, interchange in both directions |
| (coh≡) | D⁰ (refl at an object), t = u, an interchanger (refused: the two values differ) |
| (\|·\|) | A = ⋆, refl, a loop; over a type ≡ it is excluded, so no arrow type sits over ≡ |
| (ind) | c = refl, a loop c : a ≡ a (the motive has a free end, so nothing is said about loops), B = ⋆, B a hom of maps, B an ≡-type (P7) |
| (inv) | t = 1 (path ≡ refl by 3.3), t a loop, s ≠ s′, t between objects (completeness at objects, which the reading has) |
| (LIFT) at ≡ | k = 1 at each row, θ = refl, an empty index, BREP at Θ = ∅ |
| FULL | Π empty (ι is an ≡-cell), Π not mentioning x (Full is L or ∅, and pr is still right, so S93 indeed does not return), Π contradictory, W = ∅ |
| `ps` as Inv(□_t) | B = ⊤ and B = ∅ (always true, which is right), hd(t) = 0 (excluded) |

The free strict Gray model of the note's §6 is a useful guard: ≡ is equality there, all the core rules hold, and the reverse interchanger has no value. So the core cannot make interchange invertible.

## 3. The rules with their conditions

*A proposal. It changes the note's rules only by P1–P17.*

- **Types.** A type t → u is over ⋆ or an arrow type. A type t ≡ u is over any type, and also between multimaps with the same inputs and output.
- **(coh→)** operation case. The context Δ is a pasting context with arrow variables only.
- **(coh≡)** coherence case only: ⟦t⟧ = ⟦u⟧ and all variables on both sides. t and u are over ⋆ or an arrow type.
- **Types of coherences.** No operation symbol, binding former, path, ind or variable of type ≡ occurs in them; the one exception is |κ| for a coherence κ.
- **(refl)** is a rule at every type, and at a disk it is the coherence.
- **(|·|)** applies to c : t ≡ u over ⋆ or an arrow type, or between multimaps, where it names the gap.
- **(ind)** b and c are fresh, and a and B do not mention them. B is any type, and b may carry fibration marks with their own evidence.
- **The motive A** is a cell type or the judgment that a term carries a fibration mark. It is not ⋆.
- **(inv)** l and r are ≡-cells, and s and s′ need not be equal.
- **(LIFT)** at ≡ holds in every row at k ≥ 1, FULL included, and its lift agrees with the lift of the underlying arrow: |lift θ| ≡ lift |θ|.
- **(FULL)** z is one cylinder from π to π′: the comparison of each entry lies over the comparisons of the earlier entries. x is a point, and so is q in pr(q).
- **Signatures.** An entry of type ≡ is a (CELL), between cells S → T, with a base part of type ≡. An equivalence between objects is given by operations and cells, never by an entry S ≡ T.
- **Labels.** A label ≡ in the index of a limit or colimit is on a variable of positive dimension. A label mix is on a multimap entry of a cone target. Index contexts have no variable of type ≡.
- **(GLB)** U, its datum and n are fresh variables.
- **No coinduction.** No rule concludes a cell of type ≡ from a certificate, and no rule presents the walking ≡-cell by an infinite tower.
