# Second reading: the reduction of step (G) to index steps of dimension ≥ 2, and (G) for Desc^μ and marked indices

*2026-12-22, ledger S66(c). By "Review the conservativity reduction proof", at the coordinator's request. By hand, argument level.*

*Read:*
- §4 of `computed-shape-case-split-check-2026-12-22.md` (PR 2293);
- the owner's "second attempt" in `conservativity-reduction.md` §11, step 7 (ind for compatible steps, and the most general unifier for the others);
- for comparison: §9 there (Proposition G1, (K-mark), Tr_n, and the Desc^∅ sketch), follow-up §§3.1, 3.3 and 5.1–5.3 (`conjectures/answered/semistrict-surface-heads-r6-followup-2026-12-22.md`), spec §5.4 (Cone and Cocone), and spec §9.2 (Desc^μ, R_μ, DESC₀).*

> **Checked 2026-12-22** (`desc-cocone-route-check-2026-12-22.md`): right for generic γ. (TR-coh) is an instance of (tr-lift), and (T-choice) is not needed. Gap in §4 step 4, and in §1: G1 is proved for the generic diagram, and its contractibility is false at a general γ.

## Verdict

1. **The reduction is right for Cone and Tr_n, but it adds nothing there.** G1 with (K-mark) already settles both, over every finite unmarked index (§1).
2. **For Desc^μ the reduction has two gaps, so it does not reduce Desc^μ to HSS over pasting R/π** (§2).
   - (D1) Over a pasting R, the Desc^μ shape is not a pure Steiner context. So neither follow-up §3.1 nor HSS applies to it as stated.
   - (D2) The most general unifier R/π need not be pasting. Unifiers that send 1-cells to identities but keep the 2-cells produce loops on identities, where HSS fails (Eckmann–Hilton).
3. **A different route closes both open cases, at argument level, relative to named inputs.**
   - **Marked indices close by forgetting the marks** (§3). P is defined only on variables and coherences (spec §5.4.2), so the loops in (G) never use the evidence of a mark. They live in the unmarked shape, where G1 joins them.
   - **Desc^μ, for every μ, reduces to (G) for the cocone** (§4). Move the generic descent datum to R_μ(F) by (CYL-ind) along DESC₀'s comparison. There each entry is a transport along a cocone cell. The loop then lies over a loop of Cocone(Γ; S)[γ] = O(Cone(OΓ; S))[γ]. That loop is null by G1 dualized, and the two lifts of it are joined by the universal property of cocartesian lifts.
   - The new inputs are (TR-coh), which is step 6's fixed-parameter (FU) for the lift structure of Fib(S), and the choice of Desc^μ's pasting-level actions as transports. Both are stated in §4.
4. **No counterexample was found.** No loop was found whose two comparisons are not joined.

So I recommend that row 7 of §11 read: "Desc^μ and marked indices: reduced to G1 (settled), its O-dual, (TR-coh) and the transport choice (argued, unchecked)". HSS for Desc^μ shapes is then no longer needed.

## 1. The reduction for Cone and Tr_n

**Check §4: replace p_κ by q_κ at compatible steps.** This is right, given four things that should be stated.
1. *P is compositional on the nose:* P(t[σ]) = P(t)[Cone σ]. This holds by spec §5.4.2, because P(coh[γ]) := Π[Cone γ].
2. *p_κ is the push of a choice made over Cone(R; c)* at the scheme R of the redex. Congruence goes through Π's action on the argument that changes. This is the correction "choices are indexed by elementary steps" of `looped-index-gluing-check`.
3. *The 𝔉-images of p_κ and q_κ are both the identity.* This is what follow-up §5.3's closing case needs, together with HSS over Cone(R; c). q_κ is a word conversion, so its image is the identity. For p_κ it holds because the shape's strict image is functorial in the index and κ is a ≈-step.
4. *Two chains of index steps with the same ends* are joined at the index: they are pure decorated comparisons over a pure Γ (follow-up §3.1). Their actions are then joined by (CYL-ind) one level up (§11, step 4).

**Two consequences that the check does not state.**
- *Rerouting.* Point 4 lets an incompatible step be replaced by any other index chain with the same ends. So the residue is smaller than "every step in dimension ≥ 2": it is only the pairs (w, w′) that no compatible chain joins.
- *The ind version agrees with the chosen version.* Under (CYL-ind), p_κ is an ind term. Over Cone(R; c), the ind term and the pasting-level choice are paths with the same ends and the same identity 𝔉-image. By §5.3's closing case they are joined, so it does not matter which one the elaborator uses.

**The owner's second attempt.** The ind argument for compatible steps is right for Cone and Tr_n, with the same four conditions. For unifiers that send the moved cells to unit words, R/π is pasting, and the argument goes through.

But G1 already joins every invertible loop at a cone value over every finite unmarked Γ, looped or not. So for Cone and Tr_n the reduction is a second proof, not a new result. *Limited after PR 2343:* G1 is proved for the generic diagram. At a special γ, invertible loops at cone values need not be contractible: a 3-cell scalar a with γ(w) = a ∗ a gives π₂(ℝP²). So G1 settles the loops that are γ-instances of generic ones. Loops whose word conversion exists only at the special γ need the argument of §4, Step 4′. The (D₀) example of check §4 is covered by G1 directly.

## 2. Why the reduction does not reach Desc^μ

**(D1) Desc shapes over pasting R are not pure.** The final step of the reduction uses one of two things: follow-up §3.1 (contractible pure decorated comparisons) or HSS for Shape(R) (Steiner, with V_∞ → 𝔉 an equivalence).
- Over a pasting R, Desc^μ(R; γ) is not a Gray cylinder of a pure context. Its entries are maps out of the pullbacks B_v ×_{γ(x)} E_x. From dimension 3 on, each boundary datum E_{∂v} uses one boundary cell and **the inverse of another**: E_α and E_β are glued along their common boundary through E_α|∂ ≅ E_{∂α} = E_{∂β} ≅ E_β|∂.
- So the shape values contain (DES) inverses and formers even at μ = ∅. "Shape over a pasting R is … a Gray cylinder (Desc^μ). Both are Steiner" is not true of this context. The HSS inputs that were checked (`hss-pasting-inputs-check`) are for Cone, Tr_n and Q ⊗ D¹, not for this one. That check says so itself.

> **Amended 2026-12-22** (`shape-unifier-reduction-second-reading-2026-12-22.md` §2): the (D₀) example below never collapses. Interchanger heads persist under substitution, since clause (ii) is read at the coherence's own scheme. So test 2 of §5 is answered: no. The conclusion of (D2), that R/π need not be pasting, still holds, by the example in `shape-unifier-reduction-check-2026-12-22.md` §3.

**(D2) R/π need not be pasting.** The claim "R/π is again pasting when π sends the moved cells to unit words" covers only those unifiers.
- Take (D₀) in dimension 2: R = (f : x → y; α : g ⇒ g′, β : g′ ⇒ g″ from y to z). The two values differ in the order of p_α and the interchanger of p_f with β.
- Consider σ : z ↦ y, g, g′, g″ ↦ 1_y, keeping α and β. Then α and β become 2-loops on 1_y. Unit laws then act on the whiskers, as in the braid example (A ≈ α ≈ B over α : 1_f → 1_f).
- **The open question:** whether the two values become ≈ at this σ.
  - If they do, the most general unifier through which σ factors is a non-pasting context. HSS fails there: the strict image has non-discrete cores, through Eckmann–Hilton.
  - If they do not, the unifiers are of the unit-word kind and R/π is pasting.
- I could not decide this by hand. The checker has no ≈, so it cannot decide it either.
- For Cone this does not matter (G1). For Desc^μ through HSS it would.

## 3. Marked indices: forgetting the marks

**Lemma M [argued].** Let Γ be a finite index with a marking. Let Γ° be Γ with the marks removed, and Shape one of Cone, Tr_n or Cocone. Every loop p_κ ; q⁻¹ of (G) over Shape^μ(Γ; c) is a term over Shape(Γ°; c), and is joined to the identity there. So it is joined to the identity over Shape^μ(Γ; c).

*Proof.*
1. *Index words carry no evidence.* P is defined by recursion on variables and coherence terms only (spec §5.4.2), so the boundary terms of an admissible index are built from those. A ≈-step (A, U, D₀, clause (ii)) does not introduce evidence.
   - Evidence occurs only in the terms of γ. A conversion there is kind (i), handled by ind (step 3).
   - "Conversion of evidence at a marked variable" (check §2) does not occur in index words.
2. *The comparisons carry no evidence.* p_κ is the push of a choice over Cone(R; c), with R pasting and unmarked (§1, point 2). Its ind form is joined to it over Cone(R; c) (§1).
   - The word conversion q is a composite of inserted `inv` coherence cells and their inverses. These are coherences, not destructors of marked variables.
3. *Weakening.* Shape^μ(Γ; c) has the types of Shape(Γ°; c) with marks added. So the identity on variables is a substitution from Shape(Γ°; c) to Shape^μ(Γ; c), and it carries derivations and joins along.
4. *G1 applies upstairs.* G1 and (K-mark) apply over Shape(Γ°; c), Γ° finite unmarked, and contract every invertible loop at a cone value. That covers ours. Tr_n uses the support lemma, which holds over Tr_n(Γ°; c). ∎

The obstacle noted in §9, "G1's support lemma fails with marks", concerns the larger space of all invertible loops in the marked shape, which may use κ_v⁻ˡ. (G) needs only the loops that elaboration produces, and these use no marks.

*What would break Lemma M.* A ≈-rule, or an elaboration step, whose output uses the evidence of a marked variable of the shape. With A, U, D₀ and clause (ii) as in spec §3.9 there is none. *Point for the owner to confirm:* that clause (ii) introduces no destructor.

## 4. Desc^μ through R_μ and the cocone

The idea is to take the computation off the descent context, where there is no apex and no HSS, and move it to Fib(S). There every entry is a transport along a cocone cell, and the cocone is a dual cone.

**Setting.** e is the generic point of Desc^μ(Γ; γ), S := colim^μ_Γ[γ], and DESC₀ gives an `inv` cell d_e : R_μ(glue e, gp e) ≅ e. Let λ := p_κ ; q⁻¹ be a loop of (G) at a value E_w(e), as a family over e.

**Step 1: move to R_μ(F) [by (CYL-ind)].**
- λ is a term over the variable e, so "λ is joined to 1" is a type A over e.
- d_e is an `inv` cylinder of the parameter e, componentwise `inv` (spec §9.2, "Cells of Desc^μ"). No gap mark is moved.
- So ind along d_e, from the fixed end R_μ(F) with F := (glue e, gp e), carries a null-homotopy at R_μ(F) to one at e.
- **So it suffices to null λ at e = R_μ(F) for a generic F : Fib(S).**

**Step 2: at R_μ(F) the entries are transports.**
- By the definition of R_μ (spec §9.2): E_v = tr_{ι_v}(F); boundary cells from (tr-nat) and (tr-comp); κ_v from (tr-ps).
- For a composite w, E_w[R_μ F] is a pasting of tr's. A composite c_w of (tr-comp) and (tr-nat) cells, with inverses, compares it with tr_{P^co(w)}(F), the transport along the cocone value at w.
- The inverses of boundary cells inside E_{∂v} (§2, D1) are, at R_μ(F), inverses of these derived cells.

**Step 3: the loop lies over a cocone loop.**
- *The index action.* **Choose** Desc^μ's pasting-level action along an index step κ over R as the transport of the cocone's: at R_μ(F_R) it is c_{w′}⁻¹ ∘ tr(p^co_κ) ∘ c_w, extended to the generic datum by Step 1's ind.
  - This is an admissible choice: the elaborator fixes choices, and this one is uniform over R.
  - It is stable under the substitutions Desc(σ). Restriction along σ : R → Γ commutes with R_μ: the induced map colim_R[γσ] → colim_Γ[γ] pulls F back, and tr commutes with base change, by (tr-nat).
- *The word conversion.* q is a chain of A, U and D₀ steps among pastings of tr's, possibly under ⟨h, –⟩ (check §2(b)). *Corrected after `desc-cocone-route-check-2026-12-22.md` (PR 2343):* q need not lie over a word conversion of the cocone. For example, E_{α ▹ k} = E_k ∘ E_α has no interchanger, while the cocone values can have one. So take q^co to be the invertible cell of the cocone that lies under q, by (TR-coh), not a word conversion.
  - The reason: E_w is "the corresponding composite or pasting of the data at its variables" (spec §9.2), and the cocone value at w is the chosen pasting Π[Cocone γ] of the components.
- So c_w ∘ λ ∘ c_w⁻¹ is joined, by (TR-coh), to tr(λ^co), where λ^co := p^co_κ ; (q^co)⁻¹ is a loop of (G) for Cocone(Γ; S)[γ].

**Step 4: the cocone loop is null.**
- Cocone(Γ; X) := O(Cone(OΓ; X)) syntactically (spec §5.4.3), and O is a symmetry of the kernel's rules.
- If A, U, D₀ and clause (ii) are O-symmetric, so that ≈ is, then G1 with (K-mark) dualizes: invertible loops at cocone values over a finite unmarked index are contractible. D₀'s two whisker sides are exchanged by O, so this is a check that ≈ contains both sides, not a new property.
- λ^co lives over the generic cocone Cocone(Γ°; X)[γ], by Lemma M with Cocone. The marks μ give `inv` marks on the cocone cells (spec chapter 6, the colim rule), and λ^co does not use them.
- So λ^co is joined to 1 there, and then at X := S, legs := ι.

**Step 4′: the gap at special diagrams (after PR 2343; open).** G1 is for the generic diagram, so Step 4 holds as written when λ^co is the γ-instance of a loop over the generic cocone. Substitution then carries the null-homotopy.
- *Uniform case.* If q^co already exists over the generic diagram, then λ^co is such an instance. This covers every q that uses no identification made by γ.
- *Residue.* q^co may use identifications that γ makes. The legs stay variables, and clause (ii) is read at schemes, so interchangers with γ-terms stay. So these are A and U steps on whiskers by γ-terms, and conversions inside γ (kind (i), handled by ind).
- *Why the ℝP² example may not bite.* Its extra loops come from exchanging the two factors of a ∗ a, which is interchange inside a hom. ≈ contains no interchange, and p^co_κ is pushed from the generic diagram. So λ^co plausibly lies in the part of the loop space that the generic case contracts. **This is not proved.**
- *The statement needed:* (G1-γ) for loops p_κ ; q⁻¹ whose word part uses only A and U on γ-whiskers, at every γ. "Verify coherence for homwise Steiner diagrams" is attempting it for cones.

**Step 5: lift the null-homotopy.** tr of a null-homotopy is a null-homotopy, so tr(λ^co) ≃ 1. By Step 3, c_w ∘ λ ∘ c_w⁻¹ ≃ 1, so λ ≃ 1 at R_μ(F), and so at e by Step 1. ∎

**The inputs, with their status.**

| Input | Statement | Status |
|---|---|---|
| (TR-coh) | Any two parallel invertible cells between pastings of transports of F, built from (tr-nat), (tr-comp), (tr-unit), their (DES) inverses, and tr of base comparisons, are joined, provided their base cells over S are joined. The same holds at every level. | **New**, argued. Each such cell compares two cocartesian lifts over joined base cells. CF-1's marked clause makes lifts unique against pseudo squares, so this is **step 6's fixed-parameter (FU) for the lift structure of Fib(S)**, at every level of the CF-hom tower. It is not a ≈-coherence question. |
| (T-choice) | Desc^μ's pasting-level actions are the transported cocone actions (Step 3) | A choice. (G) is then proved for this choice. Another choice would be joined to it if the space of choices over Desc(R) were contractible, which is not known (D1). |
| (T-ind) | (CYL-ind) along DESC₀'s `inv` comparison, at A = "λ ≃ 1" | Holds as stated in spec §3.9 for componentwise `inv` cylinders with no gap mark at moving positions. |
| (O-sym) | ≈ is O-symmetric | To confirm against spec §3.9. |
| G1, (K-mark) | invertible loops at cone values over finite unmarked Γ are contractible | Settled (second reading PR 2018; HSS inputs PR 2035). |
| Lemma M | §3 | Argued here. |

**Compared with the sketch in §9 ("Desc^∅ reduced to Cone").**
- That sketch asks for a *literal* match of the two recursions (its (a)), a second cone in the indexed setting (its (b)), and HSS for fibred homs (its (c)).
- The route here needs none of them. It matches the two only up to (TR-coh), inside Fib(S), where cocartesian lifts make the match unique. It covers every μ, not only μ = ∅.
- It does not need HSS for any Desc^μ shape, so (D1) and (D2) no longer matter for (G).

## 5. Concrete tests proposed

1. **Where (TR-coh) is used with an inverse.** Index: the 3-globe (x, y, f, g, α, β : f ⇒ g, v : α ⇛ β), with γ arbitrary and μ = ∅.
   - E_{∂v} uses one boundary cell and the inverse of the other (§2, D1).
   - Test: at R_μ(F), the two ways of comparing E_{∂v} with tr_{∂ι_v}(F) are joined. One goes through c_α and c_β⁻¹. The other goes through tr of the cocone's comparison at ∂v.
   - This is a finite instance and could be encoded in the Rocq kernel encoding.
2. **The unifier question of (D2).** Whether P(f ∗₀ (α ∗₁ β)) ≈ P((f ∗₀ α) ∗₁ (f ∗₀ β)) at z := y and g, g′, g″ := 1_y.
   - It decides whether the owner's mgu route can ever stand on HSS for Desc^μ.
   - It is not needed for the route of §4.

## 6. What this changes, and owners

| Item | Owner |
|---|---|
| §11, row 7: replace "reduces to HSS for Shape(R/π)" by the §4 route and its inputs. The mgu reduction stays as a second proof for Cone and Tr_n, with (D2) noted | "Settle what the surface may identify" (S66(c)) |
| (TR-coh): add to step 6's list of fixed-parameter (FU), for Fib(S)'s lift structure at every level | "Settle what the surface may identify" (step 6 is theirs) |
| (O-sym) and clause (ii) without destructors (Lemma M): confirm against spec §3.9 | "Settle what the surface may identify" |
| A reading of §§3–4 of this note | to be assigned by the coordinator |
| Test 1 in the Rocq kernel encoding | to be assigned by the coordinator (Rocq work needs the honesty review) |
