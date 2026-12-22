# Check of kernel-soundness §39.6 (`inv` from towers) and of the filler step of Lemma Tr (b)

*Thread "Verify the repaired inner interchange proof", 2026-12-22, at the coordinator's request. Texts: `kernel-soundness.md` §39.6 (PR 1717) and `grpd-datum.md` §4.1, "The existence step for n ≥ 0" (PR 1721 on main). By argument, no machine check.*

## 0. Verdict

- **§39.6: the claim holds, and the tower test is not circular, with four conditions made explicit (A1–A4).** One of them, A3, is a rule clarification in spec §3.9.
- **Lemma Tr (b), n ≥ 0: the statement holds. The sharing of the β cells is literal, also at n = 0.** But the conjugation formula has the right type only at n = 0. For n ≥ 1 it is replaced by a short induction (§3). The relative version of (b) is not covered.

The corrections are applied to both notes and to spec §3.9.

## 1. Is the tower test circular?

No. Three uses of the certificate must be kept apart.

1. **The base.** "Every entry is an equivalence in E_D" does not say that the certificate is sound. E_D is the presentation *defined* by the marks: Part I works for every marked algebra whose marks have marked inverse data, are closed under finite introduction and propagate. Adding the certificate's conclusions to D keeps these properties, by (DES) and (DES-inv). So the entries are equivalences in E_D because they are marked, as for the clock.
2. **The displayed tower.** It must be built without using that the root above c is an equivalence. This is where circularity could enter, and A1 and A4 exclude it.
3. **The conclusion.** The class R reflects a tower with invertible image. That is a property of the map H → E(X, Y), proved before any mark is discussed. Only now is the displayed root an equivalence.

After step 3, heads that depend on the conclusion ((DES) at c) can be interpreted.

**A1. The inverse candidates are the recipe's own cells.** Step 1 allowed t₁ˡ, t₁ʳ to be taken from `dinv`, that is, as the (DES) heads at c. Their displayed values are inverses of the displayed c, which exist only after step 3, so this would be circular. The recipe's clause cells s, s′, l, r are terms over the template's context, and none of them mentions the evidence being defined. In `EvidenceCert` this is built in: a member is complete evidence or an instance `inst j σ`, and a corecursive call cannot occur inside a term. The candidates s, s′ need no evidence. In E_D, c, l and r are equivalences, so s and s′ are too.

**A4. The statement to prove by induction.** Write F for the certificate's family. *For every template j of F with name Inv, and every displayed interpretation E of its context over a syntactic one, the displayed root_j(E) is an equivalence.* The induction is on the evidence term. The recipes' terms, the `plain` members and the substitutions' evidence are proper subterms, so their displayed values are available. For the l and r of template j:
- a `plain` member is evidence for `inv`, so its displayed cell is an equivalence by induction, and one chooses a tower on it (Lemma T ⇐);
- a member `inst j′ σ` has name Inv again, and one continues at (j′, σ(E)).

This gives a map out of the free tower, one cell at a time, with the relative paths of A §1. All its entries are marked in the base, so step 4 applies.

## 2. The two inputs, and two more conditions

**Input (i), closure under the tower's entries: holds by the grammar.** Each marked clause cell of a template has a member. `plain e` gives evidence e for it, and `inst j′ σ` gives `fixE F ok j′ σ`. So each l and r is `inv` by evidence. It is in general another template of the same family, not "the same certificate at a shifted root".

**A2. Membership must be syntactic.** `EvidenceCert`'s `ok` only asks that the clause cell and the member have equal *values* in the model. That is enough for Theorem 9.5 and not here: equality in a coinductively complete model does not put the clause cell in D. `mark-schemes.md` §9.2 and `CertSyntax` ask for syntactic equality, which is the kernel's rule, and with it the entry itself is in D. (A comparison by an `inv` cell would also do.)

**Input (ii), substitution: holds.** (fixE F ok j σ)[τ] = fixE F ok j (σ[τ]), so the entries of a tower live over one context, and unfolding commutes with substitution. Suspended instances are read in an iterated hom, where the same argument applies.

**Projections onto Inv-marked cells of another scheme Q.** Reaching the cell takes finitely many projections. Its member is `plain` or an Inv-named instance, so A4 applies. Generic clause cells of a Q-marked variable are part of the displayed interpretation of the variable: a displayed tower whose Inv entries are equivalences. (S-coh′) needs no tower test, since all its clause cells are coherence-case cohs, `inv` by (COH-inv).

**A3. Projections of a certificate must be the recipe's cells.** Suppose πᵢ(t; fixE …) were a new head, unrelated to the recipe. For Inv that is harmless: two inverses of c are joined by a marked cell. For a proof-relevant Q nothing joins the head to the recipe's cell. The displayed model must then give a cell over the *head*, and the recipe gives one over a different cell of E_D. So the gluing has no value for the head. The reading that works is the one §3.7 already uses for inv(t; s, …), where linv(e) := s. For (S-intro), certificates and (S-coh′), πᵢ(t; e) *is* the recipe's clause cell at the substitution. Heads remain only at neutral evidence, such as a marked variable. This is a definition of the projection on evidence forms, not an equation between terms. In X both readings are sound. It is now stated in spec §3.9.

**The same question for (S-conj), which I proposed.** πᵢ(t′; conj(c; e_c, e)) needs a value too. The cylinder c extends over the boundary of the i-th clause type by the action of terms on cylinders. Take the lid (§3) of πᵢ(t; e) on it. For the next clause one also needs the cell that fills the new cylinder. Its boundary fits only if λ and ρ of the side cells satisfy one triangle, so ρ is first replaced by the usual corrected one. The mark of the clause cell is conj at the extended cylinder. This is argued and not written in all dimensions. Until it is, projections at conj evidence of a **proof-relevant** scheme are not covered by the gluing. For Inv and other property schemes nothing is missing.

## 3. Lemma Tr (b) for n ≥ 0

**β is shared literally.** P(g) := uni⁰[σ] for one horn σ, the cone with entries g ∘ λ′_c. By (J2) its comparison is one head uni^c[σ] for **each generator** c of the diagram ∂Dⁿ⁺², depending only on c and σ. The generators u and v are different, and the types of uni^u[σ] and uni^v[σ] mention the heads at their faces. Those faces are the same generators, so the same terms occur on both sides. No equation between β cells is used.
- *n = 0.* The diagram is ∂D²: objects x, y and arrows u, v : x → y. The shared terms are uni^x[σ] and uni^y[σ]. There are two of them, one at each object. The note's "the one boundary projection P → (n-boundary object)" is not what is used. A β built through the projection to X × X would be another term, only `inv`-related to these.
- *The padding.* The end of uni^u[σ] is F(P(g))_u, which is P(g) ▹ u₀ pasted with rebracketing coherences (spec §6.2). These depend on the faces and on the diagram's value at u. The diagram is constant, so its value at v is the same term. For a diagram with different values at u and v they would differ.
- *Associators* from f ∘ (g ∘ u₀′) to (f ∘ g) ∘ u₀′ depend on the faces in the same way.

**The faces of e's cylinder are shared literally.** The cell at a face c is the Gray cell of c with e, and u₀′ and v₀′ have the same face terms.

**The defect.** Step 1 says that every face c has a component e_c : h ∘ c ⇒ c, and step 2 puts z^e := e_{a′_n}⁻ ; z ; e_{b′_n}. This is right for 0-dimensional c, so for n = 0. For a face c : p → q of dimension 1, e_c is a naturality cell h c ; e_q ⇛ e_p ; c, and it does not have the stated type. So for n ≥ 1 the formula does not type-check. "Lemma WR's recursion" is the right idea and has to be written. Here is a version.

**Lemma (lid).** Let m ≥ 1. Let A⁻, A⁺ and B⁻, B⁺ be parallel pairs of (m−1)-cells in a hom H, joined by a cylinder over ∂Dᵐ all of whose cells are `inv` (bare or by evidence). Then every m-cell F : A⁻ → A⁺ gives an m-cell F′ : B⁻ → B⁺.

*Proof.* Induction on m. Write e_a, e_b for the cylinder's components at the 0-dimensional faces.
- *m = 1.* F′ := e_a⁻ ; F ; e_b.
- *m > 1.*
  1. The rest of the cylinder is a cylinder over ∂Dᵐ⁻¹, one dimension down, in the hom from the source of A to the target of B. It goes from A^± ; e_b to e_a ; B^±. By induction F ; e_b gives G : e_a ; B⁻ → e_a ; B⁺.
  2. Whisker: e_a⁻ ; G : e_a⁻ ; e_a ; B⁻ → e_a⁻ ; e_a ; B⁺.
  3. The cell λ : e_a⁻ ; e_a ⇛ 1, with associators and unitors, gives a cylinder over ∂Dᵐ⁻¹ from e_a⁻ ; e_a ; B^± to B^±. Its cells are `inv` by (INV-fac) and (COH-inv). By induction e_a⁻ ; G gives F′. ∎

The recursion is finite. Evidenced cells are allowed: it uses inverses and λ's only, which are `inv` by dinv and dλ. No triangle is needed, because only a cell is asked for.

*Check at m = 2 (n = 0).* The sides are ν^± : A^± ; e_b ⇛ e_a ; B^±. Then G = ν⁻⁻ ; (F ; e_b) ; ν⁺, and F′ = κ⁻⁻ ; (e_a⁻ ; G) ; κ⁺ with κ^± : e_a⁻ ; e_a ; B^± ⇛ B^±. Every step composes, with source B⁻ and target B⁺.

**The filler.** Take m = n + 2 and F₀ := f ◃ (fill_X ▹ P(g)). Apply the lemma to three cylinders in turn: f ◃ β, the associators, and the cylinder of e on the universal pair (u₀′, v₀′). The result is fill′ : u₀′ → v₀′ with exactly the right boundary. The mates μ_w are not needed.

**Not covered: the relative statement.** (b) ends with "the same in the slice". There, fill′ must be vertical over B. The lemma has to be run on cells over B, with the comparison cells p ▹ e ≅ 1 as part of the cylinder. I expect this to work, but it is not written.

## 4. Open items

| Item | Owner |
|---|---|
| Lid lemma over a base, for the relative ⋆^{≤n} | "Derive groupoid marks from the core" |
| Values of πᵢ at conj evidence for proof-relevant schemes, in all dimensions (§2) | this thread |
| Syntactic membership (A2) and computing projections (A3) in the Agda certificate calculus | "Settle the kernel mark judgment" (S35) |
