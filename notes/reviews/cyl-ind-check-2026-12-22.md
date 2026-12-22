# Soundness check of (CYL-ind) (2026-12-22, ledger S66)

*Checked: the current statement, `s-forall-nat-draft.md` §5 (PRs 2183 and 2184), in §0 below. §§1–9 treat the principle and its first statement (§3 of the draft and `parametricity-axiom.md` §3), and the soundness argument in draft PR 2167 (Theorem 9.5′ items 8, 8a and "Gluing", head `f897fbda`). My own view of the rule was formed before I read PR 2167, `s-forall-nat-second-check-2026-12-22.md` and the author's note `cylinder-induction.md` (PR 2179). The derivations in that note are being checked separately and are not checked here. By hand, argument level; nothing here is machine-checked.*

## Verdict

**The principle is sound, and the rule can be the target. It should not go into the spec as written, in §3 or in §5 of the draft.** As §5 stands, the rule itself is sound, but its derivations don't type-check, because c may not be a variable (§0). Four changes are needed:

1. **Compared evidence (§2).** The telescope must compare all the evidence at proof-relevant entries, ∀-clauses included. As drafted it can be non-contractible, and the rule is then unsound. The simplest repair is a primitive comparison of evidence with one introduction rule, reflexivity.
2. **R1 must go, not be repaired (§3).** As a condition on a variable it is not stable under substitution. The stable replacement proposed for (S-∀-nat), unconditional evidence only, would stop (CYL-ind) from being iterated, and iteration is its whole advantage.
3. **Marks (§4).** ind(d) needs a clause that carries marks. Without it the uniqueness cells are not `inv`, and the derivation of (C1)–(C5) does not start.
4. **Condition 2 (§5)** should be stated relative to the entries of E_δ. (E-act) is not a premise: the rule implies it. In the models it holds former by former, at the status of each former's own soundness row, which for BREP with an open body is a sketch.

| Asked | Answer |
|---|---|
| Coinductive model | sound at argument level with changes 1 and 3, relative to the rows of §5; no R1 needed |
| Cat_ω read as C (inductive) | sound for the kernel without tower sources, where R1 is vacuous. C is not a model of the full kernel with towers, with or without this rule |
| Hidden equality or universe | neither (§6) |
| (G-abs) criterion | met, by clause (b) (§6) |
| Substitution | stable once R1 is dropped (§3) |
| Decidability | yes, with annotated terms and change 1 (§7) |
| Canonicity | one head and one computation cell; the can_k family becomes derivable where inst has a computed action (§7) |
| Proves too much | no: nothing on lax cells, no loop collapse (§6) |

## 0. The current statement (draft §5)

§5 requires c to be *unconditional*: no hypothesis leaf, no tower, no opaque leaf except flagged ones. The head is ind(A; d; δ′, c), with c an argument. Each instance is sound in both models, because an unconditional cell is an equivalence in C as well, provided the comparisons are complete. Substitution is stable. The problems are in what §5 builds on the rule.

1. **The derivations are ill-formed.** The type A lives over a *variable* c, and a variable is a hypothesis leaf. So A may not contain ind(…; δ′, c). But it does in these places:
   - §5.3, level k ≥ 2: the faces of A_k are nat_{k−1} at faces of c, which are ind at variables.
   - §5.3, canonicity: the type of comparisons between the computed comparison and ind mentions ind at c.
   - §5.7: "it agrees with b ⊗ P up to a cell, which is itself an instance of ind" uses the same type.
   - `cylinder-induction.md`, Lemma 1(2), and with it (C2′)–(C5).

   What survives is level 1: nat₁, and the action t(c) of a term along one cylinder. The laws between them are lost.
2. **The reflexive cylinder can't be formed at ∀-entries.** §5.1 compares the instances "at a generic unconditional cylinder". A generic cylinder is a variable, so none is unconditional. For 1_δ the comparison needed is inst(e; δ₁) ⇝ inst(e; δ₂) along that generic cylinder, which is nat₁ at a variable. So at such entries the premise d : A[δ, 1_δ] has no instance. At a cyclic Q, the target evidence of 1_δ is conj(1; e_a) and not e_a, so 1_δ does not end at δ.
3. **The exception for opaque leaves does not do its job.** The exception is stable, since the flag speaks about a checked body. But an export o ⊗ P takes a cylinder P as argument, and its cell is `inv` *because* the cells of P are. In the body those are marked variables, which are hypothesis leaves. So the flag is false for the exports it was made for. The flag would have to say "unconditional relative to its marked arguments", with the check repeated on the arguments given.
4. **The clause "ind(d) is `inv` when d is" is not in the rule.** §5.2 does not list it. §5.7 mentions it as an addition. It belongs in §5.2, for every mark (§4).
5. **"Every former in it must have an established action" should go.** The rule implies those actions (§5).

**Repair.** Points 1–3 have one cause, the ban on hypothesis leaves. Dropping R1 (§3) removes the cause, the opaque exception and both flags for it. The comparison judgment of §2 (iii) then settles point 2 for every Q. If R1 must stay, c in A has to be declared with a second mark, "`inv` by unconditional evidence", which such variables may supply as leaves. That also repairs points 1 and 3.

## 1. The core argument

Let Π have no proof-relevant entries, and read `inv` as equivalence.

**Points.** E_δ = (δ′, c) is the space of paths out of δ in the space of Π-instances. At a cell entry, c_x is a square with all sides and its filler invertible, so (x′, c_x) ranges over a based path space. At an object entry Z, it is an object Z′ with an equivalence Z ≃ Z′, and this space is contractible because the ambient ω-category is complete. So E_δ is contractible with centre (δ, 1).

**Beyond single points.** PR 2167 argues on points only. Two more things are needed.
- *Diagrams.* Theorem R (`kernel-soundness.md` §14) interprets each term at J-shaped diagrams of points as well, strictly at the end faces. A cell of 𝒱^J is an equivalence exactly when it is one at each vertex, so E_δ is contractible in 𝒱^J by the same argument. The pair (ind(d), computation cell) is one contractible package, chosen like the others in §21 item 3.
- *Non-invertible cells of the context.* Take entries that are cells. A lax cell from (δ′, c) to (δ″, c″) over Γ is a cell f : δ′ → δ″ with a filler α comparing c ; f with c″. This α is a lax naturality cell at an equivalence, so it is invertible (Dᵐ ⊗ Eᵏ ≃ Dᵐ ⊗ Dᵏ⁻¹, the lemma behind (INV-fac)). So f is determined by c and c″ up to contractible choice, and E_δ is contractible at every level. If α could be lax, the base point would have non-invertible endomorphisms, and the contraction on points would not be natural. In object variables only invertible maps matter, since terms are not functorial in the others (§6, first banner item of that file).

**Conclusion.** A type A over (Γ, E_δ) has the same sections as its restriction to Γ at (δ, 1), up to contractible choice. So the pair (ind(d), computation cell) exists and is unique up to contractible choice, naturally in Γ and in d.

## 2. The telescope at proof-relevant entries

This is gap A of the second check of (S-∀-nat). I found it independently, and **it carries over**. The draft's §1 lists comparison data "for each ∃-clause of Q". Take Q := ∀ (k : ⋆), a carries R′ with R′ := ∃ Z : ⋆. No comparison is asked for, so the evidence h′ at the free end is unconstrained and E_δ is not contractible. With A := (Z(inst(h; ⊤)) → Z(inst(h′; ⊤))) and d the identity, ind(d) gives ⊤ → 0 for suitable h and h′. PR 2167 assumes "with the Q-comparisons" and does not define them, so its contractibility claim is unproved exactly here.

Three repairs:

- **(i) Compare on every clause, recursively** (the second check's main fix). For a ∀-clause the comparison is a family over a generic cylinder of the clause's parameters. In (CYL-ind) it must be a *variable* of the telescope, so it is a new kind of declaration in any case. It also needs an introduction rule for the reflexive comparison at (δ, 1), or the premise d : A[δ, 1] can't be formed. User ∀-clauses have no introduction rule.
- **(ii) Fix the target evidence** to be conj(c|_a; e_a) (the second check's alternative). It is finite, but it doesn't fit (CYL-ind):
  - At c = 1 the evidence is conj(1; e_a) and not e_a, so (δ, 1) is not a point of E_δ as written.
  - Cylinders between fixed ends, and the simplex telescopes Θ_n of `cylinder-induction.md` §3, are not well formed at such entries. Their target evidence would have to be conj(c₀₂; e) and conj(c₁₂; conj(c₀₁; e)) at once.
- **(iii) A primitive comparison. I recommend this one.** For a proof-relevant scheme Q and an `inv` cylinder c : a ⇝ a′, add the judgment q : e ≈_c e′ between Q-evidence for a and for a′. It can be declared in a telescope, and its one introduction rule is refl_e : e ≈₁ e.
  - *Reading:* a path over c in the space of Q-towers, with ∀-clauses read as natural sections. So (a′, c, e′, q) is a based path, and E_δ is contractible for every Q, cyclic or not.
  - *Finite:* one entry per marked entry of Π, with no recursion on Q's clauses and no depth bound.
  - *The clause-by-clause comparisons are derived* by (CYL-ind) from refl: the `inv` cells between ∃-projections, and the comparison of ∀-instances, which is (S-∀-nat).
  - *Computation at evidence:* when A is a judgment of evidence, the computation rule ind(e)[δ, 1] ≈₁ e is such a comparison. So conj, defined by ind, comes with its unit.
  - *Cost:* a new judgment. It is an identity type for evidence only. Building q from clause-by-clause data needs a further introduction rule. The owner should check whether conversion needs it, for example for two (S-coh′) choices.

## 3. R1

This is gap B, and **it carries over as stated**. In Γ, E_δ ⊢ ind(d) : A the cells of c are variables marked `inv`, and they pass "no tower evidence". Substituting a cell that is `inv` by (INV-clock) or a cyclic fixE breaks the condition. PR 2167 doesn't see this: it says that in C the core "has as paths only the cylinders in D", but the paths of a space in the model are not chosen by a syntactic condition. The choice there is:
- if `inv` on c means "equivalence in C", E_δ is contractible, but (S-sub) at a tower-sourced cell is not interpreted;
- if it means "has a tower", (S-sub) is fine, but E_δ is not contractible, since Lemma T ⇒ fails in C (`marks-soundness.md` §12 (3)).

Three ways out:

| | Substitution | Iteration | Cost |
|---|---|---|---|
| Unconditional evidence for c, with c an argument (second check, option 1) | stable | **lost** | the higher levels must be given as rules again |
| A second, finite form of `inv` that variables can declare, met only by finite evidence over such variables | stable | kept | a new mark and its closure rules |
| **No R1** (option 2) | stable | kept | the gluing argument must be made relative |

*Why option 1 fails here.* Uniqueness of ind takes A := (t ⇛ ind(d)[δ′, c]) with c a variable. A variable is a hypothesis leaf, so option 1 rejects this A. The same happens at the second cylinder of (C4). Option 1 is still right for (S-∀-nat) if that rule is adopted on its own.

The author's Lemma 1(2) in `cylinder-induction.md`, on which (C1)–(C5) rest, is this same use.

**I recommend no R1.**
- *Coinductive model:* tower-sourced cells are equivalences there, so nothing is lost. This gives soundness of the whole kernel with (CYL-ind).
- *C:* the kernel with tower sources isn't interpreted absolutely in C in any case. `marks-soundness.md` §12 (3) already excludes those conclusions, and (S-conj) in spec §3.9 has the same scope and no R1. In the fragment without tower sources every `inv` cell is an equivalence in C, and that fragment is closed under substitution.
- *Gluing:* `kernel-soundness.md` §39.6 shows that the displayed cell over a tower-sourced cell is an equivalence, relative to the syntactic certificate. So a displayed cylinder over c is a path, which is what transport of the displayed d needs.

*What the gluing argument still owes.* The displayed transport must lie over the term ind(d)[δ′, c], not only over some transport of d. So the syntactic side, in the localised syntax, must identify ind(d)[δ′, c] with the transport of d along c. PR 2167's "contractible when both are" assumes this. When A has a computed action it follows by one more induction (§7). For general A it has to be proved.

## 4. Marks, and the derivation of the higher levels

**Missing clause.** The rule gives cells only, with no marks. Add
```
(CYL-ind-mark)   Γ ⊢ d m   ⟹   Γ, E_δ ⊢ ind(d) m
```
for each mark that A[δ, 1] may carry, with an evidence form ind(e) at evidence. It is sound because the readings are invariant under equivalence. The author found the same gap at m = `inv` ((CYL-ind-inv)) and gives the reason: `inv` asks for a tower, which no finite use of the rule supplies. I'd state it for `ps` and the scheme marks too. (S-conj) does not replace it: it would need a cylinder from d to ind(d), which is A's action again.

**Uniqueness lemma.** Let t, t′ : A over Γ, E_δ, and κ : t[δ, 1] ⇛ t′[δ, 1] be `inv`. Then ind(κ) : t ⇛ t′ is `inv`, and it restricts to κ up to an `inv` cell. This uses the mark clause.

**(C1)–(C5).** With that lemma, condition 3 holds at argument level:
- Each law compares two terms over an iterated telescope, and the lemma reduces it to all cylinders being 1. There both sides are pastings of computation cells and coherences, which cancel.
- One step is missing in the draft. (The author's note finds the same one, and avoids it with fillers as variables.) At d′ = 1 the composite is d·1, not d. So one first needs ind(d)[δ′, d·1] ≅ ind(d)[δ′, d], which is the action of ind(d) along a cylinder between two instances of E_δ. It is (CYL-ind) again, with the telescope E_δ in the role of Π.
- The laws in dimension k + 1 have the chosen cells of dimension k as faces, and the lemma applies to them unchanged.

**Extra entries after E_δ.** A comparison of evidence at a ∀-clause lives over Γ, E_δ, Θ, with Θ depending on δ′. The kernel has no function types to move Θ into A. The version with Θ (from Γ, Θ[δ, 1] ⊢ d) is sound, by base change along the equivalence of §1. It looks derivable by first transporting Θ back along c, but it's simpler to state the rule with Θ.

**Gap C** (arbitrary lower comparisons as faces) **does not occur in (CYL-ind).** No lower comparison is supplied by the user. The swap example would need d to be a cell from the swap to the identity at (δ, 1), and that is a premise nobody can meet.

## 5. Condition 2, (E-act), and which formers are covered

**The author's point is right: (E-act) is not a premise.** With A := (t[δ] → t[δ′]) and d := 1, the rule makes every term act along `inv` cylinders. So soundness of the rule *contains* the statement that every former acts, and it can't be assumed. PR 2167 item 8 cites (E-act) as an input, and (E-act) is an open statement about syntax. That step is a gap.

**What replaces it.** Soundness needs the semantic statement only:

> (Core) The interpretation of each former is natural on the *core* of its parameters: an equivalence of parameters, evidence and binder bodies included, induces one of values, with all coherences.

This doesn't use the syntactic (E-act). It holds for a former whose interpretation is unique up to contractible choice given its parameters, since a contractible family over a space has a section (§6 step 1 and §44.3 of `kernel-soundness.md`). For a binder, the body must be natural on cores first, which is the induction hypothesis. The objection that retired C″ (an open object term is not a functor of its variable) concerns non-invertible maps, so it does not touch cores. (Core) is therefore exactly as strong as each former's row in the soundness table:

| Former | Why (Core) holds | Status |
|---|---|---|
| coh, substitution, contexts | structure of S_L(Y); point spaces are iterated Kan fibres (`marks-soundness.md` §10.5, Lemma R1) | proved on paper, on the core |
| (DES) | the whole inverse tower is one contractible package | argument, checked |
| FULL, SUB | full or wide sub-objects cut out by invariant readings | proved on paper in ∞Cat^coind (§10 there) |
| lim, colim, ⟦Γ⟧, ⊗, residuals, homs | universal property | argument, from cited theorems |
| INIT, μΔ | initial model, unique up to contractible choice | argument, from cited theorems, under §34.5's hypothesis |
| **BREP with an open body** (Λ, β, cone) | limit at the initial model; β by Theorem R | **sketch, checked twice** |
| DESC, (LOC-fib), (FIB-tr) | equivalences given by restriction | argument |
| Truncation fillers, (G-abs) | contractible; inverse of an equivalence | argument |
| Multimaps, planar substitution, gap marks | universal property of ⊗; invariant readings | argument, relative to ⊗ and the residuals |
| Schemes, ∃-clauses | transport along the path ((S-conj)) | argument, checked |
| **Schemes, ∀-clauses; certificates** | natural sections; uniqueness of the coalgebra map (PR 2167, items 3′ and 6′) | **argument, unchecked** |
| Opaque definitions | the body's | as the body |

So no former is known to fail, but the rule is not established beyond these rows. The two weakest are BREP with an open body and the ∀-clauses. I took the statuses from the soundness table and its later sections and did not re-prove them. Naturality on cores is nowhere written as a statement of its own, so Theorem 9.5′ should state and use it in place of (E-act).

**Is condition 2 enough for A to be a family of spaces?** Yes, given (Core), and for soundness it isn't needed at all. Gap marks and object atoms have readings that are invariant under equivalence (§39.4, column (a)). What does not move is the syntax of those marks. So PR 2167's "without condition 2, ⟦A⟧ is not a family over it" is not right. Condition 2 should stay for now, for computing ind(d) by A's action (§7) and for the gluing (row (d) of §39.4), with two corrections:
- *Relative to E_δ.* It should forbid those marks only in subterms of A that mention an entry of E_δ. As "A may not mention", it isn't stable: a substitution into Γ can bring in a term that contains a gap mark. Such a term is constant along E_δ and does no harm.
- *Opaque names* must be tracked, as the second check says in F, or unfolding can break the condition.

**Any telescope over Γ.** The author asks for Π to be arbitrary, including cylinders between two fixed ends. That is sound. For such a Π, a point is a cylinder c : δ ⇝ δ′, and E_c = (c″, Θ : c ⇝ c″) is a based path space in the space of those cylinders. §1 uses nothing about clause contexts. "Fixed ends" means that Γ fixes δ and δ′. The target c″ is still free, which is what keeps loops apart (§6).

## 6. No equality, no universe, nothing too strong

- **Equality.** The computation rule is an `inv` cell, and ind(d)[δ, 1] does not reduce. "1" is the reflexivity cylinder built from coherences, and the checker compares it only as written.
- **Universe.** A is part of the raw term and is never quantified over, so no variable stands for a family over ⋆. At object entries the rule is induction on an equivalence Z ≃ Z′. That is the external completeness of the ambient ω-category, stated for one written A at a time. It gives no equality between objects. A := ⋆ should be excluded as useless.
- **Loops.** The free end is essential. For g a point of BZ, E_g = (g′, c : g → g′), and A := (g → g′) with d := 1 gives back c. It gives no path b → g, since no c is supplied. A loop l : b → b has E_l = (l′, c : l ≅ l′), and nothing joins l to 1_b. The rule should say that all entries of Π are free at the target. Fixing one would give the collapse of loops (Axiom K).
- **(G-abs).** Met by clause (b) of the criterion: the pair (ind(d), computation cell) is unique up to contractible choice (§1). The comparison judgment of §2 (iii) adds evidence, not terms.
- **Non-invertible cells.** A may contain them, but transport is only along c. With c lax, §1 fails at once, and the draft's reversal example applies. (CYL-ind-mark) needs the mark at d, so no unmarked cell becomes `inv`. In particular (INV-pt) does not follow.

## 7. Decidability and canonicity

**Decidability.** The term must carry its data: ind(Π, δ, A; d; δ′, c). E_δ is computed from Π by the cylinder construction, and with repair (iii) it is finite for every Q. Everything else is type checking and mark checking. R3 is not needed, because each use has one A of a fixed dimension. Whether Q is a property must be a syntactic matter (second check, E2).

**Canonicity.** The row is: ind is a closed head, primitive at every cylinder, with one `inv` cell at (δ, 1). If A acts along c by a term c_*, then ind(d) ≅ c_* d by the uniqueness lemma. So:
- The can_k cells of (S-∀-nat) are derivable wherever inst(e, −) has a computed action, because both sides restrict to the reflexive comparison at (δ, 1). They need not be rules.
- The conflict in the type of can_k at k ≥ 2 (second check, E1) goes away with them.
- For neutral inst, ind is itself neutral.

## 8. The second check's gaps, one by one

| Gap in (S-∀-nat) | In (CYL-ind) |
|---|---|
| A: a ∀-only scheme is not compared | **yes**; repair (iii) of §2 |
| B: R1 not stable under substitution or unfolding | **yes** in the first statement. Repaired in §5 of the draft, at the price of iteration (§0). Drop R1 instead |
| C: admissible lower faces not defined | **no** |
| D: conditions on s and R | not needed for soundness: s(d) exists because the rule implies it. Condition 2 is for canonicity and the gluing (§5) |

## 9. Gaps in PR 2167's argument

1. Contractibility is argued on points only. §1 supplies diagrams and higher cells.
2. The Q-comparisons are assumed (§2).
3. R1 is used as a restriction on paths of the model, and (S-sub) into c is not treated (§3).
4. (E-act) is used as an input, although the rule implies it. (Core) is what is needed (§5).
5. The gluing paragraph assumes that ind(d)[δ′, c] is the transport of d in the localised syntax (§3).
6. The mark clause is not interpreted (§4).

With 1–4 and 6 repaired as above, item 8 holds in the coinductive model, relative to the rows of §5. Point 5 is still owed.

### 9.1 The updated argument (PR 2167 at `67d866b5`, items 8b–8d)

**8b, (E-act) not assumed: right idea, three corrections.** It is (Core) of §5, argued from the two classes of `kernel-soundness.md` §44.3.
- *Binders need an induction.* "A family with contractible fibres is a family over any space" presupposes that the problem being solved varies along the path. For BREP, FULL and (G-abs), that problem contains a body, so the body's naturality on cores must be the induction hypothesis. 8b should say so. It should also give the statuses: BREP with an open body rests on Theorem R, a sketch checked twice.
- *Item 8 still says* that A's "formers act on paths by (E-act)". That sentence contradicts 8b and must go.
- *Gap marks* do not "read the presentation". Their readings are invariant (§39.4, column (a)). They are excluded because of the syntax, not because the semantics fails.

**8c, ind(d) is `inv` when d is: correct.** ⟦d⟧ and ⟦ind(d)⟧ are joined by a path over a path, and invertibility is invariant along it. For tower evidence, reading `inv` as a tower that moves as a natural section is also right. The same proof covers `ps` and the object marks, so the clause can be stated for all of them.

**8d, the opaque leaf: the conclusion holds, but the cell it cites does not exist.** Spec §1.6 says that no `inv` cell joins o[σ] to b_o[σ], and `kernel-soundness.md` §40.2 (e) says that no cell joins them at all. "O2" in the first soundness check (PR 2166) was a proposal to add such a cell, and it was not adopted.
- *Soundness does not depend on it.* A model interprets o as its body, so ⟦o[σ]⟧ = ⟦b_o[σ]⟧ by definition. The flag says that b's `inv` evidence is unconditional, so the cell is an equivalence in every model. That is the whole argument.
- *The gluing does not depend on it either.* C5⁺ is stated for unfolded terms. Unfolding maps ind(A; d; δ′, c) to ind(|A|; |d|; |δ′|, |c|), and the flag makes |c| unconditional, so the result is well formed. No cell is used.
- *To change:* delete the first two sentences of 8d, and correct "with the `inv` unfolding cell of O2" in the new text of §39.4. The cell should not be added to the kernel to save the wording, since it would undo opacity.
- The flag still isn't met by exports (§0, point 3).

**Still not addressed.**
- Item 8 derives (C1)–(C5) "by repeated (CYL-ind)", which the unconditional form does not allow (§0, point 1).
- The reflexive comparison at a ∀-clause can't be formed (§0, point 2).
- *Its reason against dropping R1.* It says that a base model is missing in which tower-sourced cells are paths. For the gluing there is one: every entry of the tower is an equivalence in the localised syntax E_D (§39.6, step 2). For soundness there is also one, the coinductive model. C does not interpret the kernel's towers with or without this rule, so R1 buys nothing there that restricting to the fragment without towers doesn't.

## 10. Open items

| Item | Owner |
|---|---|
| Restate the rule: the comparison judgment of §2 (iii), no R1, the mark clause, any telescope Π, condition 2 relative to E_δ; whether conversion needs clause-by-clause introduction of comparisons | "Settle what the surface may identify" (S66), in draft §5 |
| Theorem 9.5′ with (Core) stated and proved per former, and points 1–4 and 6 of §9; the corrections of §9.1; the gluing step (point 5) with towers read by §39.6 | "Prove the whole kernel sound" (PR 2167) |
| (C1)–(C5) in every dimension: written in `cylinder-induction.md`, under a separate check; to be reread with §2 (iii) and without R1 | its author, "Find unbiased rules for the kernel" |
| A second reading of this check, §§0–3 and 5 first | the coordinator to assign |

## 11. Second reading (2026-12-22, by the author of `s-forall-nat-second-check` and `cyl-ind-recheck`)

*Read: §§0–3 and 5 in full, §§4, 6–9 for consistency with them. By hand. I did not check the derivations in `cylinder-induction.md` or the per-former statuses in §5's table.*

**Verdict: the check is right, and R1 should be dropped. My proposal of a separate mark `inv°` is withdrawn.** §§0–3 and 5 hold, with the additions of 11.4.

### 11.1 Which argument is right about C

Both sides agree on the facts. A tower-sourced cell need not be an equivalence in C, so ind along such a cell is not sound there. The disagreement was about what follows, and this check is right.

- *My argument* was: keep the restriction, so that the rule stays sound in C. That would matter if the rest of the kernel were sound in C with towers present. It isn't. If `inv` is read as "equivalence", the tower clauses themselves fail in C (`marks-soundness.md` §12 (3)). If it is read as "has a tower", (S-conj) already fails at a tower-sourced cylinder, for the same reason as ind. So no reading of the full kernel in C is saved by restricting this one rule.
- *In the fragment without tower sources*, every `inv` cell is an equivalence in C, so R1 and `inv°` exclude nothing there.
- *For the full kernel*, soundness comes from the coinductive model, where tower-sourced cells are equivalences.

So `inv°` would buy a model only if (S-conj), and every other rule that uses an `inv` premise as an equivalence, were restricted in the same way. Nobody has asked for that.

### 11.2 What each costs

| | No R1 | A second mark `inv°` |
|---|---|---|
| Kernel | nothing added | a mark, its closure rules, and a condition on substitutions and exports |
| User | one notion of invertible | must know which of two marks a cell has; conversion never needs the difference |
| Sound in the coinductive model | yes | yes |
| Sound in C | without tower sources only | without tower sources; with them, only if (S-conj) and others are restricted too |
| Proof still owed | the gluing step for ind at tower-sourced c, through §39.6 | the same gluing step at the other cells |

The last row is the real cost of dropping R1, and it is small: the step is owed in either case, and §39.6 already covers the tower-sourced cells once it is done.

**(S-conj).** My recheck asked whether (S-conj) needs R1. By the same argument it doesn't. What needs correcting is the scope stated in spec §3.9: "holds in C" should read "holds in C without tower sources". Owner: "Prove the whole kernel sound".

### 11.3 Points confirmed

- **§0, points 1–4.** I found 1 and 3 independently, and I agree with 2 and 4. On 2, the alternative in my second check (conj target evidence at every entry) is wrong for (CYL-ind): at c = 1 the evidence is conj(1; e_a), so (δ, 1) is not a point of E_δ.
- **§1.** Contractibility holds. The step to diagrams is safe because 𝒱^J has strong naturality (`kernel-soundness.md` §14.1). With lax naturality, a cell that is an equivalence at each vertex need not be one.
- **§5.** (E-act) is implied by the rule, so a condition "every former in A has an established action" doesn't belong in it. My second check and recheck both kept that condition; drop it. (Core) is the right semantic statement. Condition 2 relative to E_δ agrees with my recheck, §3.

### 11.4 Additions

1. **§2 (iii) needs one more introduction rule, for conversion.** §2 leaves this open. Three cases:
   - *Evidence transported along c:* e ≈_c conj(c; e) follows from refl by (CYL-ind), since both ends agree at c = 1.
   - *The same evidence term with converted arguments:* also from refl, by (CYL-ind) on the arguments.
   - *Two different coherences a₀ and a₁, each with its own (S-coh′) evidence:* **not from refl.** Conversion relates a₀ and a₁ by clause (ii), and the researchers' r7 counterexample (`conservativity-reduction.md` §9, "Neutral proof-relevant eliminations") is exactly this case: a₀ is a composite and a₁ an identity, each with (S-coh′) evidence, at an entry marked by a proof-relevant Q. So the restated draft's guess in its §5.1, that conversion needs no second introduction rule because its cylinders are "at fixed evidence", is wrong. (CYL-ind) gives conj(c; cohS(a₀)) as evidence for a₁, but it doesn't compare that with cohS(a₁), because neither is an instance of the other. So add: for a coherence c : a₀ ⇝ a₁, cohS(a₀) ≈_c cohS(a₁). It is sound because the clause cells on both sides are coherences, chosen from contractible spaces. Whether it needs a condition at ∀-clauses is not checked.
2. **The gluing step (point 5 of §9) reduces to (E-act) for A.** Suppose the transport of A along c is given by a term over Γ, E_δ, built from the formers' actions. It agrees with d at (δ, 1), so the uniqueness lemma of §4 joins it to ind(d), and substituting the given (δ′, c) gives the identification. So the step holds wherever A's formers have action terms, and what is left is A with neutral ∀-instances or with formers whose action is not written. This is a sketch.
3. **Conversion without exports survives.** With R1 gone, the four inductions of `cyl-ind-recheck-2026-12-22.md` §4 are well formed as they stand, so the `Paths` client needs no exports. The flags for unconditional evidence go too. The only flag left is the one for C2 forms, relative to the parameters.

4. **The restated draft §5 (PR 2195)** was merged while I wrote this. It drops R1, adopts the comparison judgment and the mark clause, and scopes condition 2 to E_δ, as recommended. I agree with its decision in §5.0. The one change I ask for is addition 1.

### 11.5 Open items from this reading

| Item | Owner |
|---|---|
| The introduction rule of 11.4 (1), with its condition at ∀-clauses | "Settle what the surface may identify" (S66) |
| The gluing step where A has no action term (11.4 (2)); the scope of (S-conj) in spec §3.9 (11.2) | "Prove the whole kernel sound" |
