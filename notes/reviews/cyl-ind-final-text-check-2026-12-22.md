# Last check of (CYL-ind) before the spec: the final text, §46.3 step 5, §46.4, §39.6's projection line, and PR 2167

*2026-12-22, ledger E30 and S66. By "Review the Rocq port", at the coordinator's request. Subjects: `s-forall-nat-draft.md` §6 (PR 2245); `kernel-soundness.md` §46.3 step 5, §46.4 and the projection line of §39.6 (PR 2239); draft PR 2167 at head 52b4177f; `cyl-ind-attack-2026-12-22.md` §§1–2 (PR 2221). By hand, argument level. The two typing claims of §2 are machine-checked with kcheck (`tools/researcher-checks/cyl-ind-projections-2026-12-22/`, 23 items, 0 failed).*

## Verdict

**The rule is sound at argument level. The text of §6 must not go into the spec as it stands.** One condition contradicts the rule, and two definitions are ill typed. All are repaired by the replacement text in §2, and none changes what the rule proves in the cases that were checked. After the replacements in §§2–4 are applied literally, the gate is open. No further review of the rule is needed, only a comparison of the text.

| Part | Verdict |
|---|---|
| Draft §6.1–6.3, telescope, premises, comp | **Sound**, by §46.3 with the repairs of §3 |
| §6.3 grammar condition | **Wrong as written.** It bans fixE from cylinders, contradicts §6.1, and is not stable under substitution. The condition that §39.6 needs already holds by the certificate grammar (§1) |
| §6.4 projections | **Ill typed** from the second dependent clause on (kcheck). Repair in §2 |
| §6.4 instances | **Ill typed** when the ∀-clause's parameters depend on the carrier (kcheck). Repair in §2 |
| §6.2 comparison | Must say that ≈ exists at every level, and list all exempt marks (§2) |
| §46.3 step 5, ind under a binder | **The case holds** at sketch level. Its third bullet should be replaced, and step 4 should not lean on it (§3) |
| §46.4, BREP with an open body | **The conclusion is plausible, the reason given is not enough.** (Core) is needed at every shape J. With that it holds relative to Theorem R (§4) |
| §46.4, ∀-clauses | **`can` cannot be the reason.** Repair in §4 |
| §39.6, projections at ind evidence | **Holds**, with the base corrected as in §2 |
| Attack §1, the hole | **Real as a gap in the proof**, not as an unsoundness. Comparing at every user scheme closes it (§5) |
| PR 2167 | **Does not yet match §6.** Eight edits, listed in §6 |

## 1. The grammar condition

**What §39.6 needs.** A1 forbids a *corecursive call* inside a term. In `EvidenceCert.agda` that call is the member `inst j σ`, which refers to a certificate that is still being checked. The *finished* evidence `fixE F ok j σ` is something else: complete evidence, read by its own row of §39.6.

**What §6.3 says.** "No corecursive instance (fixE) may occur inside the evidence of an ind cylinder." This names the wrong object.
- *It contradicts §6.1*, by which cylinder cells are `inv` by any evidence and there is no tower restriction. It is R1 again for one of the tower sources.
- *It is not stable under substitution.* With c a variable, ind(A; d; δ′, c, q) satisfies it. Substituting a cylinder that is `inv` by fixE gives a term that does not.
- *It is not needed.* A cell that is `inv` by fixE is an equivalence in the gluing by §39.6, and step 1 of §46.3 uses only that. The evidence of c is a proper subterm of ind(…), so the induction of A4 applies to it.

**The right condition is on certificates and not on ind.** Each member is `plain e` or `inst j σ`, where e and the evidence in σ are *complete* evidence. So `inst` occurs only at the head of a member: not inside an ind, a conj, or anything else.
- *Decidable:* it is the grammar of members. In `EvidenceCert.agda`, `inst` is a constructor of `Mem` and not of `Evd`.
- *Stable:* (fixE F ok j σ)[τ] = fixE F ok j (σ[τ]), and the family F is closed over its own contexts, so substitution never reaches a member.
- *Adding ind keeps it:* ind is a new form of `Evd`. It takes complete evidence and gives complete evidence.

## 2. Corrections to draft §6, with replacement text

**(a) Grammar condition (§6.3).** Replace the bullet by:

> Certificates: a member is `plain e` or `inst j σ`, with e and the evidence in σ complete. ind is a form of complete evidence, so `inst` never occurs under it. Finished certificate evidence fixE may occur anywhere, also in the cells of c.

**(b) Projections (§6.4).** Take R(t) := ∃ s. ∃ r : t ; s → 1, with evidence d at the centre. The second clause type over E_δ is A₂ = (t(δ′) ; ind(A₁; π₁(d); δ′, c, q⃗) → 1). At the centre it mentions ind(A₁; π₁(d); δ, 1, refl⃗), which is only joined to π₁(d) by comp. So π₂(d) does not have type A₂[δ, 1, refl⃗], and ind(A₂; π₂(d); …) is not a term. kcheck rejects it, and accepts π₂(d) after whiskering with comp. Replace by:

> πᵢ(ind(A; d; …)) := ind(Aᵢ; dᵢ; …), where Aᵢ is the i-th clause type with the earlier clause cells replaced by these projections, d₁ := π₁(d), and dᵢ is the lid of πᵢ(d) along the `inv` cylinder made of the comp cells of the earlier clauses (Lemma F, `mark-schemes.md` §9.6). The filler of that lid, composed with comp(Aᵢ; dᵢ), extends the cylinder to clause i. If clause i is marked Q′, its evidence is ind at "clause i carries Q′", with base the evidence of πᵢ(d) moved along the same cylinder by conj.

The line in §39.6 needs the same change: "with base the identity cylinder" is right only for the first clause. For later clauses the base is the identity cylinder of πᵢ(e) moved along comp. The rest of the line stands. In particular the family for a cyclic scheme is still compatible, since each dᵢ is defined from the earlier ones literally.

**(c) Instances (§6.4).** inst(d, δ″) needs parameters at the centre, and δ″ is given at the far end. If the parameter telescope of the ∀-clause depends on the carrier, the two differ, and kcheck rejects the one for the other. Replace by:

> inst(ind(A; d; δ′, c, q⃗), δ″) := ind(A_∀; inst(d, δ₀); (δ′, δ″), (c, ĉ), (q⃗, q̂)). Here δ₀ is δ″ moved back along c, one entry at a time, by the converse half of Lemma F and by conj along the reversed cylinder at marked entries. ĉ : δ₀ ⇝ δ″ is the cylinder over c this gives, and q̂ the comparisons at its user-scheme entries, from refl by (CYL-ind). The telescope is Π extended by the clause's parameters. If they do not depend on Π's entries, δ₀ = δ″ and ĉ = 1.

This is what §9.6 already does for conj.

**(d) Comparison (§6.2).**
- *Levels.* The rule allows A to be a cylinder of comparisons, and §46.3 step 2 uses one (from refl to q). `cylinder-induction.md` §1 has the judgment: for Θ : c ⇒ c′, q over c and q′ over c′, q ≈_Θ q′, with refl, at every level. §6.2 has to say so. An entry of Π that is itself a comparison is compared one level up.
- *Exempt marks.* The list omits `linv_p`, which the attack and `cylinder-induction.md` §1 exempt, and the gap mark `mix`. The former schemes `cocart` and `cart` are not on the list. No argument was given for them, so the text should say that they are compared.

**(e) comp at built-in marks (§6.3).** "If A is a judgment of evidence, it is a comparison ≈_1" has no meaning for Inv, Ps and the other exempt marks, which have no ≈. Add: "at an exempt mark there is no comp, and none is needed".

**(f) Marks of ind (§6.3).** "ind carries every mark of d" is sound. For a mark that A may mention it is also derivable: take ind at "ind(A; d; δ′, c, q⃗) carries m", with base d's evidence moved along comp. For `mix`, which A may not mention, it is not derivable, and it rests on the mark being replete, with the transport of §39.4's table. PR 2167 item 8c has to say this.

**(g) Coherence evidence (§§6.5–6.6).** At coh₁(u) itself the projection is still the recipe's coherence. The table says that every projection at (S-coh′) evidence becomes a projection at ind evidence. That is right only for κ other than the generic identity's instances.

## 3. ind under a binder (§46.3 step 5)

**The first two bullets are right, and they do the work.** At a shape J of □_Λ, the interpretation is in the category of J-diagrams with strong maps, and that is a model of its own (§21 item 3).
- An `inv` cell there is an equivalence, because its components are, and a strong transformation with invertible components is invertible.
- So E_δ at J is a based path space, and it is contractible.
- A is a family over it by (Core) *at J*. Then ind at J is transport, as at a point.

**End faces and degenerate cubes.** The text says "relative to prescribed end faces" without a reason. The reason is a lifting problem. Write M_J for the object of compatible data on the end faces.
- The section is prescribed at the centre of E_δ(J), and its image in M_J A is prescribed by the faces.
- A(J) → E_δ(J) ×_{M_J E_δ} M_J A is a fibration, by the Reedy fibrant presentation of §21, and the centre is a trivial cofibration into E_δ(J). So a section with these values exists, and it is unique up to contractible choice.
- At a degenerate cube, take the section of its root. This gives (E) and (I) of Theorem R.

**The third bullet should be replaced.** It says that the square over a leg is ind again, "with base d's own square", and that "the type is well formed" because the leg sends one cylinder to the other. That is not literally so.
- *Order.* The span of the cylinder c and a cylinder of spans are the same data only after an exchange of the two directions.
- *Base.* The span of (1, refl) is joined to the identity cylinder of the span, not equal to it. So d's own square needs a transport before it is a base.

Neither has to be done in the syntax. Over a leg λ at the apex, compare two sections of the pulled-back family over the contractible E_δ(apex): λ applied to ind at the apex, and ind at the end applied to λ. They agree at the centre by d's square. So they agree, uniquely up to contractible choice. That is the square, and it is `inv` when the data is.

> *Replacement:* On the syntactic side the vertices are given by the terms ind(…), which are natural sections (step 4). Over a leg, the two composites are sections of one family over the contractible E_δ at the apex, and d's square joins them at the centre. So a square exists and is unique up to contractible choice.

**Step 4 and step 5 lean on each other.** Step 4 takes naturality of p ↦ ind(d)[p] from "step 5 at J = a simplex of equivalences", and step 5 applies steps 2–4 at J. Also, a simplex of equivalences is not a shape of □_Λ, whose objects are the powers of the span. Both go away if step 4 cites the syntax: ind(d) at the generic point is a term over Γ, E_δ, so it acts on cylinders between points of E_δ and on their composites, by (CYL-ind) itself (`cylinder-induction.md`, Lemma 2 and Theorem 5). Then the order is: step 4 at a point, then step 5.

**Verdict.** With these three changes the binder case is complete, at the level of Theorem R, i.e. a sketch.

## 4. §46.4

**BREP with an open body.** The text says that Λ_Δ c is the unique solution of a problem that moves along d, and that BREP-β moves by "the same uniqueness one level up". Two things are missing.
- *What moves.* The problem includes BREP-β at every model, not only the cone at the generic model. β at a model x is built from ⟦c⟧ *at the span shape Λ*, on the graph of the recursor (§14). So the induction hypothesis at points does not reach it.
- *Theorem R is not a uniqueness statement.* It gives β. It does not say that β is natural in Γ.

*Repair.* State (Core) at every shape:

> **(Core_J).** For every J in □_Λ, the interpretation of each former in J-diagrams is natural on the core of its parameters in J-diagrams, evidence and binder bodies included, compatibly with end faces (E) and projections (I).

For BREP at J, let d be a path in the core of Γ at J. Pull it back along the projection J × Λ → J.
- By (Core_{J×Λ}) for the body, ⟦c⟧ at J × Λ moves along it.
- By (E), the action at the two ends is the action on the cone and on c at x. By (I), the apex over the constant part does not move.
- So the cone, the recursor and β move together. Higher paths are the same with a higher path in the core. Λ on cells uses the body α in place of c.
- If Δ depends on Γ, the initial models μΔ_x form a family over the core, since INIT is unique up to contractible choice.

This is the same strengthening that step 5 needs, so it should be stated once, before §46.3 step 3, and used in both. BREP then has the status of Theorem R: a sketch, checked twice.

**∀-clauses: neutral against computed.** The text says that a computed instance is natural by its recipe, "with can joining the two". That can't be the argument. `can` is a cell of the kernel, and its interpretation presupposes that the two agree. In the current draft it is not a rule at all: §5.3 derives it by ind.

What soundness needs is the substitution lemma: substituting computed evidence for a variable h, and then taking the interpretation of inst(h, δ), gives the interpretation of the computed instance. *Repair:*

> The interpretation of a piece of evidence at a ∀-clause is a natural section. For a variable it is given. For a computed form it is *defined* as the recipe's values with the naturality data that (Core) gives the recipe. So inst at a neutral form, after substitution, is the recipe's value by definition, and so is its action.

- Certificates have no ∀-clauses (`mark-schemes.md` §9.2), so for them there is nothing to give at the clause itself. Item 6′ of Theorem 9.5′ covers the clauses below.
- For ind and conj the section is the transported one.
- The attack review asks for the same reading (§3 item 6).

The parameter-free clauses and the last bullet (the residue) are right.

## 5. The attack: §§1–2 of `cyl-ind-attack-2026-12-22.md`

**§1, is the hole real?** Yes, in the sense the review gives it.
- The computation is right. If f is invertible in every coinductively complete model, then P(t) := ∃ h. ∃ m : f · h ⇛ f [Inv] is a property there. Its evidence (1, unitor) and (f, i) are both derivable, and ind without a comparison gives an `inv` cell 1 ⇛ f.
- It is not an unsoundness: in the coinductive model f *is* 1. What fails is the argument in the gluing, and so conservativity. The displayed E_δ is not known to be contractible.
- *One step claims slightly too much.* That invertibility in free L-models is not recursively enumerable shows that some invertible cells have no evidence. It does not show that one of them has a derivable i : f · f ⇛ f. For that the review has only the mirrored clock, which it marks as not fully excluded. So the hole is a gap that no argument closes, and an example for it is a candidate. The repair does not depend on this.

**Does the comparison close it?** Yes.
- With q : e ≈_c e′ in the telescope, the displayed point (e′, q) lies in a based path space whatever the scheme is, so E_δ is contractible without knowing that P is a property.
- In the example q would have to join (1, unitor) to (f, i). A closed q comes from refl and ind only, and no such q is given.
- The exempt marks are safe for the reasons stated, which hold on the displayed side.
- *FULL at a property-certified scheme* relies on the same certificate, (G-d). It does not give the example's conclusion by itself: evidence projected from Full's inclusion is neutral, and no rule ties it to the evidence used for the lift. S35 already owns this.

**§2, the sources of tower evidence.** The table is complete for the kernel as it stands. The line on projections has the base of its later clauses wrong (§2(b) above). The grammar condition is right there, where "corecursive instance" means `inst`. It was misread when it was copied into draft §6.3.

## 6. PR 2167 against draft §6

It has no R1 in its main text, it cites §46.3, and items 8, 8b, 6′ are right in outline. These places still state an older rule:

1. *Introduction:* "the comparison of Q-evidence is by recursion on all of Q's clauses". Now: a primitive judgment ≈, with refl. The reference should be to draft §6.
2. *Item 8:* it has both readings, the primitive one and "the recursive comparison makes …". Keep the first.
3. *§39.4 table, user-scheme row:* "In C, cylinders of parameters are restricted to D (R1)" goes. The bullet "Q-comparisons on d (R4) … R3 is their finite bound" goes too.
4. *Item 8a:* "The premise is finite by R3 … still needs its proof" goes. With a primitive ≈ there is no premise to bound.
5. *Item 9 and the list "Computed, each with an `inv` computation cell (R2)":* replace by the definition in §4 above.
6. *Item 8b:* (Core) at every J. "Property-scheme evidence … moves nothing" holds for the exempt marks only. For user schemes the evidence moves as compared data, so the two items called open, (i) and (ii), are not needed for (CYL-ind).
7. *Item 8c:* add user schemes and `mix` (§2(f) above).
8. *"What does not change":* (S-coh′) becomes (S-coh₁). Its evidence is conj along a cylinder with tower-free evidence, so it stays sound in C.

Item 8d is right, and the opaque flag is still used by the side condition.

## 7. Open items

| Item | Owner |
|---|---|
| §2 (a)–(e), (g) in draft §6 | "Settle what the surface may identify" (S66) |
| §3 in §46.3; §4 in §46.4; the base in §39.6; §6 in PR 2167 | "Prove the whole kernel sound" (E30) |
| Theorem R is a sketch, and the binder rows inherit that | "Prove the whole kernel sound" |
| One definition of a property certificate, for FULL | S35's owner |
