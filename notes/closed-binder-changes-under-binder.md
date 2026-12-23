# Comparison cells under the binder: (CYL-ind) over Γ, Δ with LIFT

*Thread "Build comparison cells for closed binders" (CCB), 2026-12-22. Ledger S79 (its 2026-12-22 entry) and S89. The rule is (CYL-ind) as restated in `s-forall-nat-draft.md` §5 (PRs 2195, 2209): any evidence, comparisons ≈_c, and a computation cell comp. LIFT is a former's universal property one level up: from a cell between two bodies over Γ, Δ to a cell between the two binders over Γ (spec ch. 1, the (LIFT) analogues). Level: argued, not independently checked.*

## 0. Summary

A change of a binder can happen in two places. The answer differs between them.

- **Changing the body, with the bound telescope Δ fixed: yes.** (CYL-ind) applied in the context Γ, Δ gives the cylinder between the two bodies. LIFT for the former turns it into the comparison of the two binders. The cells built by hand are instances of these two rules.
  - **For one comparison, that is all.** Being invertible is (LIFT-inv).
  - **For coherence, it is not quite all.** (C3)–(C5), as a system in the change, also need LIFT to be functorial in its cell. That is the former's own higher clauses (§1.3). The uniqueness argument over Γ does not supply it.
- **Changing the bound telescope Δ itself: no.** An example is a declaration type that moves along a cell mentioning earlier bound declarations, as in `r222-full-kernel.md` §3.6. The exact obstruction (§2):
  - Such a change is not a cylinder of terms over any one context, because the context Γ, Δ itself changes.
  - It is not a point of a telescope over Γ either, because the moved subterms depend on bound variables, and there are no universes.
  - Neither rule reaches it. What is missing is a third general rule: re-indexing a binder along a substitution of conjugation type between bound telescopes.

## 1. Changes of the body

### 1.1 The construction

Let B be a binding former with bound telescope Δ, and let b be its body over Γ, Δ. Let b be t[u], where u is a tuple of subterms over Γ, Δ, and let c : u ⇝ u′ be an `inv` cylinder over Γ, Δ, with the comparisons q⃗ at its proof-relevant entries.

1. **The body cylinder.** (CYL-ind) in the context Γ, Δ, applied to the telescope of u, gives t[c] := ind(A; 1; u′, c, q⃗) : b ⇝ b′, with A := (t[u] → t[ū]) at the generic end ū. This is `cylinder-induction.md` Lemma 2, over Γ, Δ instead of Γ. The rule allows it: Γ is arbitrary in §5.2, and Γ, Δ is a context.
   - *Side condition.* The forms of the type that depend on the cylinder's entries must not be C2 forms. So a change that moves a gap-marked entry, or the bare object atom, of Δ is excluded. Entries of Δ that do not move are unrestricted.
2. **The comparison.** LIFT for B at t[c] gives B(b) ⇝ B(b′) over Γ. (LIFT-inv) makes it `inv`, since t[c] is `inv` by the rule's mark clause.
3. **Closed heads.** With canonical closing (R11), B(b) is a closed head k⟨I_p⟩ applied to the ambient subterms. Here p is b's pattern over P ⧺ Δ. A change of u that mentions bound variables changes the pattern, so the two ends are *different heads*. A change of only ambient subterms is a change of parameters, and Lemma 2 at the closed head covers it with no LIFT at all.

   The comparison between the two heads is itself a closed LIFT head. Its index holds the two patterns and the closed form of t[c], whose ind index holds A and d. Its arguments are the ambient subterms of both bodies and of the cylinder. So it is again one instance of each of the two rules.

### 1.2 Bodies of higher dimension

If b is a k-cell with k ≥ 1, and the change moves its boundary, then t[c] is a cylinder, not a cell between parallel bodies.
- *Top cell.* Its top component is a cell between whiskered composites, for example f ; c_y ⇒ c_x ; f′. LIFT applies to that.
- *Faces.* The faces need B to be compatible with composites of bodies: B(f ; c_y) ≅ B(f) ; B(c_y). That is LIFT's (C3) at the level below. For object bodies (BREP's Φ, FULL's and SUB's L), t[c] is a single cell and nothing more is needed.

### 1.3 Coherence

The comparisons B(t[c]) form a system indexed by cylinders over Γ, Δ, not over Γ. So the uniqueness paragraph of `cylinder-induction.md` §3 does not apply over Γ. It would need the change to be a term over a generic cylinder of a telescope over Γ.
- **Over Γ, Δ the bodies are coherent.** Theorem 5 applied there gives (C1)–(C5) for t[–].
- **What else is needed.** The comparisons are coherent if LIFT is functorial in its cell, in every dimension: LIFT(θ ∗ θ′) ≅ LIFT θ ∗ LIFT θ′, LIFT(1) ≅ 1, and the higher coherences.
- **Where it holds.**
  - BREP: this is its universal property. Λ is an equivalence of homs at every level, so by contractibility the coherences are those of β and of the bodies. These are the higher clauses (C1)–(C4) of BREP, `kernel-soundness.md` row 8 (semantically argued; syntax with "Encode BREP at general diagrams").
  - FULL and SUB: ⟨–⟩ is full and faithful at every level, so the same argument applies, with the premise transfer still open (`kernel-soundness.md` §42.4).

So the cells built by hand for body changes are instances of (CYL-ind) and LIFT, and their coherence is the former's own higher clauses. No new rule is needed.

### 1.4 What soundness owes

Under (CYL-ind), step 1 is sound by the rule. But the rule's soundness obligation (Core) for "BREP with an open body" (`s-forall-nat-draft.md` §5.2, one of its two weakest rows) is the semantic content of step 2 along `inv` cells. So this construction does not discharge that row. It is the row. The construction moves the work into one place: (Core) for each former.

## 2. Changes of the bound telescope Δ

Take Δ and Δ′ with the same sorts and declarations, where A_d ≈ A′_d. The difference is a cell at a subterm that mentions earlier bound declarations (`r222-full-kernel.md` §3.6).

**What the two rules give.**
- (CYL-ind) over Γ, Δ_{<d} gives the cylinders of the moved subterms. That is §3.6 step 1's κ_d : A_d → A′_d[e], with e of conjugation type.
- LIFT gives nothing here. It compares two bodies over the *same* bound telescope, and Δ and Δ′ differ.

**The obstruction, exactly.** A comparison ∀Δ.Φ → ∀Δ′.Φ′ relates terms over two different contexts, Γ, Δ and Γ, Δ′. Every rule of the kernel, (CYL-ind) included, works over a fixed context. Turning the change into one over Γ would need the declaration types to depend on a point of a telescope over Γ. The moved subterms depend on bound variables. With no universes and no internal function type out of a bound telescope, they are not such a point. (CYL-ind)'s telescope Π lives over the context of the rule, so it cannot carry them.

**The representability detour does not remove it.** For BREP, a term u over Γ, Δ_{<d} whose type is an element of an object is represented over Γ by Λu, with u ≅ app(Λu) by β. Replacing u by app(Λu) makes the change a parameter change, which Lemma 2 covers. But the replacement is itself a change under the binder, one β cell at each end. Composing changes then needs that β-change to be coherent with itself. That is §3.6's argument again, at a fixed change. The detour also applies only to subterms whose type is an element of an object, not to higher cells.

**What would remove it: a re-indexing rule.**

(REIDX) For s : Δ₂ → Δ₁ of conjugation type, B(Δ₁; b) ⇝ B(Δ₂; b[s]), natural in s.

For BREP it is §3.6's c_{s,R} := Λ_{Δ₂}(R π_s), built from BREP's own intro, leg and cone rules, with invertibility by Lemma G's sections. As a derived construction it already exists. As a *general rule*, one per binder, it would make changes of Δ instances of three rules:
1. (CYL-ind) for the moved subterms;
2. (REIDX) along the resulting e;
3. LIFT for the body's change along it.

Its coherence in s is §3.6's (F1) and (F2), sketched and checked, with the contractibility reason. For FULL and SUB, whose binders have no bound declarations whose types can move, (REIDX) has no content.

**For closed binders.** A change of Δ that mentions bound variables changes the pattern, so the two ends are different heads, as in §1.1 item 3. With (REIDX) as a closed head, the comparison is a closed (REIDX) head followed by a closed LIFT head. Without it, the comparison stays as built by hand, as in §3.6.

## 3. Effect of the restated rule on the review's limits

The review (`reviews/cylinder-induction-derivations-check-2026-12-22.md`) had three limits under F4. The restated rule has no restriction to unconditional cylinders, and it has ≈_c with refl and (≈-coh).
- **Changes along `inv` hypotheses or towers: lifted.** Cylinders may now be `inv` by any evidence, variables included (§5.1).
- **Cyclic proof-relevant schemes (S89(e)): lifted in the statement.** Comparisons are derived from refl by ind, with no recursion on clauses (§5.1). Lemma 6's depth induction is no longer needed. This depends on the owed checks of (≈-coh) and the gluing case.
- **Changes under the binder: not lifted.** The restriction was never the reason (§§1–2).
- **The current kernel without the rule: unchanged.**
- **F1–F3 are unaffected**, since they concern the proofs of Lemmas 3–4. F2's point about `uinv` is moot, since the mark is not taken.

## 4. Open

- LIFT's functoriality in its cell, as a syntactic clause for each former (§1.3). For BREP these are the higher clauses (C1)–(C4). Owner: "Encode BREP at general diagrams" (syntax). For FULL and SUB it waits on premise transfer (the FULL/SUB rows of `kernel-soundness.md` §42.4).
- (REIDX): **settled 2026-12-23, derived for each binder, not a rule** (§5).
- The closed-head forms of the ind, LIFT and (REIDX) heads in the Rocq kernel (R11): this thread, after (CYL-ind) has a Rocq encoding (S89(c)).

## 5. Decision: (REIDX) is derived for each binder, not a rule (2026-12-23)

**Which binders have content.** The kernel has four binding formers, plus SUB.
- **BREP** (spec §9.3) binds a telescope Δ whose declaration types mention earlier bound entries. A change of Δ moves those types, so (REIDX) has content here. It is `r222-full-kernel.md` §3.6's c_{s,R} := Λ_{Δ₂}(R π_s).
  - It is `inv` by Lemma 2.
  - It is coherent in s by (F1), (F2) and the contractibility reason. These are sketched and checked by two readers, also at a general Φ.
- **FULL** (§6.8) binds a point x of an object Y over Γ.
- **(G-abs)** (§6.10) binds one g : ⊤ → G, where G does not mention g.
- **(CYL-ind)** (§3.9) binds E_a = (b : B, c : a ⇝ b) at one entry, and B is a type over Γ. Its telescope form is derived (Proposition 0).
- **SUB** binds nothing whose type mentions another bound entry.

For the last four, every bound declaration has a type over Γ. A change of it is a change of parameters over Γ. So it is (CYL-ind) over Γ, followed by the former's action on `inv` cylinders, (E-act). (REIDX) has no content for them.

**Why derived, not a rule.**
1. *No gap.* The only binder with content, BREP, already derives c_{s,R} from its own intro, leg and cone rules, with marks from (LAM-inv) and Lemma G's sections. A rule would add nothing that is not already derivable.
2. *Aesthetic (standard 5).* CaTT adds no primitive for a derivable construction. Universal properties are witnessed by cells that the universal property produces. A primitive (REIDX) cell would sit beside the derived c_{s,R}. It would then owe an `inv` comparison with it, and the soundness proof would owe a new row, (Core) and Theorem R included. Both are cost with no gain.
3. *Generality (standard 4).* A rule "for every binder" would quantify over binder signatures, which the kernel does not have as a judgment. The kernel's binders are a fixed finite list, so "derived for each binder of the list" is the general statement. For a new binder, the obligation is to derive its (REIDX) and coherence, as for (Core) and (E-act).
4. *Closed binders.* c_{s,R} is built from closed heads:
   - Λ at data closed over P ⧺ Δ₂;
   - the leg π of ∀Δ₁.Φ₁ applied to (ρ, s);
   - R from §3.5's T and the cone heads;
   - s from ind heads of (CYL-ind) over Γ, Δ_{<d} (§3.6 step 1).

   So in the closed presentation, a change of Δ is a composite of closed ind, (REIDX)-as-composite and LIFT heads. No new head kind is needed. §2's "closed (REIDX) head" is that composite, and R11 needs closed forms only for the ind and LIFT heads.

**What stays open.** Nothing new. BREP's (C3)–(C5) for changes of Δ are covered by the contractibility argument of §3.6. (PAR) and sorts over bases use this action (`r222-full-kernel.md` §4.5 table). They already cite §3.6, and the decision changes nothing there.
