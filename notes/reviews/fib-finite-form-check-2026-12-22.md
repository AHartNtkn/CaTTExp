# Independent check: Fib(X) as a finite context (ledger E29, PR 2175)

*2026-12-22. Checked: spec §9.2 "Finite form: the scheme marks `cocart` and `cart`", the kernel sheet and the ch. 1 arity row, `kernel-soundness.md` §45, against spec §3.9 (schemes), §6.8 (FULL), `mark-schemes.md` §9.5 (Theorem 9.5) and the (S-∀-nat) draft (`s-forall-nat-draft.md`). Argument level; nothing here is machine-checked.*

## Verdict

**Passes with repairs.** The repair does what it is for: Fib(X) := (E, p cocart) is a finite context, so Desc^μ(Γ; γ), the (FIB-tr) premise and the (LOC-fib) premise are finite judgments, and DESC₀, DESC_{k+1}, (LOC-fib), (FIB-tr) and DESC^− can all still be stated (§5). The meaning argument is right in outline. But four of the claims go beyond the rules they cite:

1. `cocart` is not a scheme in §3.9's sense as written (it is not suspension-stable, and its clause types use formers on its boundary). §3.9 needs one more scheme class, "former schemes on a generic map" (F1).
2. The two certificates are outside the proven certificate theory (S35), and DJ-cocart_L concludes a fibration with no evidence source at all (F3).
3. The FULL claim contradicts §6.8, which excludes proof-relevant schemes. No rule uses it, so the claim should be dropped (F4).
4. The truncation sentence is false as stated (F5).

None of these reopens S59(f).

## 1. Mutual proof-relevant schemes under the spec's own rules

**F1 (repair needed: §3.9 wording).** §3.9 defines a scheme as "a finite marked context extension over a generic cell of dimension n, suspension-stable". `cocart` is over a generic 1-cell p : E → X, but:
- *It is not suspension-stable.* Its clause types apply formers to the boundary objects: the comma (p ↓ X)^♮, the marked cotensor [⟦D¹⟧, E]^♮ and the product T := E × E. Formers take objects, so the scheme has no meaning on a 2-cell between maps W → E.
- *Precedent.* The other object-level schemes, Grpd_k and Trunc_n, are *defined* through SUB and FULL (S74, S78). They are not general schemes, so they set no precedent.

**Fix.** Add a second scheme class to §3.9: a *former scheme* on a generic map, whose clause types may use the kernel's formers on the boundary objects, and which is not required to be suspension-stable. Theorem 9.5 extends to it:
- The index becomes 𝒩 × Map, with 𝒩 = {cocart, cart}.
- Each clause's position object is the hom of the model between the interpreted former objects. Formers are interpreted functorially in every model the kernel uses, so the clause functor is still polynomial.
- The final coalgebra exists for the same reason as before, and Lambek and reindexing carry over.

The generic check (S-coh′) does not apply to former schemes. At p = 1_X the clause cell ℓ^♮ : [⟦D¹⟧, X]^♮ → [⟦D¹⟧, X]^♮ is a former-level map, not a coherence-case coh. So identities get cocart from base change (1_X is the base change of 1_⊤) together with (S-conj), not from (S-coh′). Say this in the "Evidence" bullet.

**Mutual recursion: allowed.** `mark-schemes.md` §9.5 already takes a family of names, with 𝒩 indexing the polynomial functor, so cocart/cart is a two-name instance. Declaration well-formedness is decidable: each clause type is checked once, with both names in scope as marks.

**F2 (repair needed: what counts as a ∀-clause).** Two of cocart's clauses are marks on constructed terms:
- "p_{x,y} cart" marks a term built from p;
- "(CF-wh) dist-pres" marks the whiskering maps.

These are not ∃-clauses, so in §3.9's grammar they are ∀-clauses, the first with an empty parameter list.
- *(S-intro).* It is stated only for schemes without ∀-clauses. Prop. 8.2's obstruction is about generic-cell intros, and it does not arise with no parameters. So (S-intro) can be extended to parameter-free mark clauses. The repair offers no intro for cocart anyway, so nothing depends on this. State it either way.
- *(CF-wh).* Its spec text says "whiskering by cells of E", which reads as a ∀ over cells of E. Its finite form should be stated at the generic triple: the single whiskering map Hom_E(x, y) ×_E Hom_E(y, z) → Hom_E(x, z) over E × E × E, pulled back as CF-hom is. Then cocart has **no genuine ∀-clause**, which matters for §2.
- *`dist`.* Its ∀-clause (naturality cells at the cells of W) is genuine. It is a property scheme, so (S-∀-nat)'s comparison is automatic. I agree with §45's "Open" note.

**Decidable and substitution-stable: yes.** Checking a cocart evidence term is syntax-directed:
- marked variable (S-mark);
- primitive head, typed by its rule;
- certificate instance, a declared closed object checked once;
- conj, whose cylinder cells are checked `inv` by the mark judgment;
- substituted evidence (S-sub).

Every form is a head and substitutes structurally. A level-k projection is a finite path of projections, so it is finite syntax. Its value at a certificate is computed by unfolding the recipe k times, which terminates. Projections at neutral evidence stay heads. Nothing compares two evidence terms.

## 2. Is the scheme's meaning the old tower in both models?

**Yes, modulo F1 and F6.**
- *Elements.* Tow_cocart(p) is the final coalgebra of the mutual clause functor. Its elements are the infinite trees whose nodes are (ℓ^♮, η, ε^♮, τ_ℓ, `inv` evidence, `dist-pres` evidence) at each level, which is exactly an instance of the old entry tower, level for level and with the same marks.
- *Generic pair.* The old "given at the generic pair, pulled back, not chosen again" matches the scheme, because the hom clause is stated at T = E × E.
- *Theorem 9.5's revision.* It reads ∀-clauses of user schemes as natural sections. **It does not touch cocart** once (CF-wh) is stated at the generic triple (F2). The only ∀-clauses left are parameter-free, where a natural section and a product over instances are the same single instance. `dist` is a property, so its natural and product readings agree.
- *`inv` inside evidence in C.* §45's reading through §38.7 (h) is right. For the certificates, the `inv` clauses at each level are pullbacks of `inv` cells, so they are genuine; only the cart/cocart recursion is cyclic. So R1 of (S-∀-nat) (parameter cylinders `inv` by non-tower evidence) is met by cylinders whose cells come from certificate evidence.

**F6 (argument needed: the k-cells).** The old reading of a k-cell of Fib(X) was componentwise: a component on every entry, including the ℓ^♮-entry typed into the marked cotensor. The new reading is a cc cell, with the lift components derived as mates. The two give the same object only if, over a fixed total-space cell α, the space of old-style components on (ℓ^♮, η, ε^♮, τ_ℓ) is contractible when nonempty, and nonempty exactly when the mate is invertible (that is, when α is cc).
- This is the mate correspondence for adjunctions in an (∞,2)-category: lax morphisms of adjunctions over a fixed right-adjoint square are equivalent to their mates. It holds in Haugseng, "On lax transformations, adjunctions, and monads in (∞,2)-categories", Higher Structures 5 (2021) (citation from memory; the exact statement still needs to be pinned).
- It applies here after the reduction of F4: the data have `inv` cells above dimension 2.
- The spec's "the components on the lift data are derived as mates" needs this sentence and its citation.
- The spec should also say that this definition overrides the generic cell notion for proof-relevant marked entries (the (S-∀-nat) cylinder, whose comparison data at each ∃-clause are free). For cocart those comparison data are the mates, determined up to contractible choice, so the two notions agree.

## 3. Do the two certificates cover every fibration the kernel forms?

**F3 (gap).** Here is every place in spec ch. 9 that concludes a map is a fibration, and its evidence source:

| Where | Fibration | Evidence |
|---|---|---|
| DESC₀ | gp^μ_Γ(e) | primitive head ✓ |
| (LOC-fib) | q_L : Loc_w(G) → C | primitive head ✓ |
| DESC^− | cart output | primitive head ✓ |
| R_μ, (FIB-tr), DESC-pb | ι_x*E, c₀*E, c₁*E | base change ✓ |
| Fib(X) data | hom maps p_{x,y} | (S-proj) ✓ |
| identities 1_X | | base change of 1_⊤, then conj ✓ (F1) |
| G, G₁, encode–decode | glued collages | DESC₀ ✓ |
| T-coprod derivation | i_A : A → A ⊔ B | DESC₀ glues id_A and ∅ → B (base changes of 1_⊤ and ∅ → ⊤), then conj along E ≃ A ✓, given F7 |
| **DJ-cocart_L** (§9.4) | **π_a : a ↓ C → C** | **none** ✗ |
| G0, "every map into a groupoid" | | semantics bullet only, not a rule ✓ |

DJ-cocart_L is used by DJ-sec_L, DJ-uni_L, encode–decode and T-graph/T-loc. π_a is not a base change of anything the certificates or heads produce, and its source is not a groupoid.

**Fix, one of two:**
- (a) a third certificate, for comma projections. The hom maps of π_a at the generic pair are again comma-type maps, so a postfixed family {π_a cocart, its hom maps cart} plausibly exists. It has not been written.
- (b) make DJ-cocart_L's conclusion a primitive evidence head, interpreted by Gepner–Heine's Env(a) (arXiv:2607.18418 §4.5), as DESC₀'s is.

(b) is immediate and matches how DESC₀ was handled. (a) is the more economical kernel. Recommend (b) now, with (a) as follow-up.

**Certificate scope.** S35's certificate theory (EvidenceCert) covers names without ∀-clauses whose templates are pastings of cells. These two certificates need more:
- templates containing former applications (pullbacks of ℓ^♮, cotensors of pullbacks);
- limit-comparison cells: [⟦D¹⟧, f*E]^♮ ≅ f*[⟦D¹⟧, E]^♮, and Hom_{f*E} ≅ a pullback of Hom_E.

So they need an extension of the certificate theory to former schemes. Argued shape:
- *Base change.* {f*(cocart), f*(cart)} is a postfixed pair. The hom map of f*p is a base change of p_{x,y} along Hom_B → Hom_X, up to the comparison cell, closed by conj.
- *Groupoids.* {grpd_1 → grpd_1 maps are cocart, and cart} is postfixed, because [⟦D¹⟧, E] of a grpd_1 object is grpd_1 (limits of groupoids). This needs grpd_1's closure under the comma and the cotensor as a kernel lemma; cite it or add it.

**F7 (gap: (S-conj) for former schemes).** §3.9's (S-conj) defines the transported projection as "a cell built from (DES) heads and coherences" (`mark-schemes.md` §9.6). For cocart, moving ℓ^♮ along a cylinder whose sides include E ≃ A needs [⟦D¹⟧, –]^♮ and the comma to act on that equivalence. That is formers' action on `inv` cells: (OP-inv) and, along non-identity sides, (E-act). So §45's mark transfer (d) and the identity and i_A rows above hold where (E-act) is established, and (S-conj)'s text should say so for former schemes.

## 4. Is the evidence unique up to contractible choice (FULL-mark)?

**F4 (contradiction; drop the claim).** §6.8's Semantics says: "Proof-relevant schemes are not marks (§3.7) and are not covered: FULL-mark would have to choose evidence at every point". FULL's ms ranges over cell marks, object atoms and property schemes. §9.2 declares cocart proof-relevant and then says FULL takes it. Both cannot stand.
- *No rule needs it.* No rule of the spec or kernel sheet forms Full(L; x. p_x cocart); grep over spec/ and notes/*.md finds only the §9.2 sentence. **Fix:** replace the "Not affected" FULL sentence with "FULL does not take `cocart` (§6.8)".
- *Is the claim true, though?* In Cat_ω, yes in outline (sketch):
  - ε^♮'s naturality cells, η, τ_ℓ and all higher clause cells are `inv`. So the level-1 data live in the sub-(∞,2)-category K₂ with pseudo 2-cells and only invertible cells above.
  - In an (∞,2)-category, half-adjoint data for a given right adjoint are unique up to contractible choice (Riehl–Verity, Adv. Math. 286 (2016), §4). This does not need ε invertible, so HAdj's §9.3 proof is not the one to use.
  - The hom-level evidence is chosen independently of ℓ^♮, and dist-pres is a property. So the evidence space is a countable product of contractible spaces, which is contractible.
  - With this pinned, cocart/cart could be reclassified as property schemes, which would put them in FULL's scope. Item O1 below.

## 5. Can DESC₀, (LOC-fib), (FIB-tr) and DESC at both variances still be stated and used?

**Yes.**
- *DESC₀.* Its arity Desc^μ(Γ; γ) is finite, because each Fib(γ(x)) is two entries plus a mark. Its conclusion is gp^μ_Γ(e) cocart by a head, and R_μ(glue, gp) ≅ e uses only projections.
- *DESC_{k+1}.* Its premises are cc k-cells of Fib(S), and θ cocartesian means cc components plus `inv` comparisons. cc is a property scheme, so each is one finite premise. The filler's ℓ^♮-components are mates (F6).
- *(FIB-tr).* Its input is finite. c₀*E and c₁*E are fibrations by base change. (tr-mark) and (tr-cc) read "distinguished" as `dist`, one premise each. (tr-map) is derived from (tr-lift), using E′'s projections.
- *(LOC-fib).* Its input is finite. The output data is a head. "The unit G → L is a map of Fib(C)" is a cc 1-cell, and functoriality is a cc statement too. "Stable under transport" is stated through the projections.
- *Variance.* The cart scheme is the dual of cocart, with hom maps cocart, which matches Gepner–Heine Def. 3.2.3's level-by-level variance. DESC^− concludes cart by a head. The mutual declaration is exactly what makes both variances finite at once.

## 6. Smaller points

- **F5 (false sentence).** "For E and X `trunc n`, only the levels ≤ n + 1 carry content. Above them the hom maps are maps between groupoids". The hom object is Hom_E(x, y) := T ×_{E×E} [⟦D¹⟧, E] with T = E × E, which is [⟦D¹⟧, E] itself: it contains E through the identities, so it is not grpd_1 unless E is. The truncation drops fibrewise over T, not for the total object. **Fix:** either drop the sentence (finiteness of Fib(X) does not depend on it), or state a *fibrewise* groupoid certificate for maps over T between objects whose fibres over T are groupoids. The kernel has no relative grpd mark, so dropping it is simpler.
- **F8 (wording).** "∃ ℓ^♮ : (p ↓ X)^♮ → [⟦D¹⟧, E]^♮ over (p ↓ X)^♮" reads as the strict equation r^♮ℓ^♮ = 1. That is not a kernel judgment (standard 5), and it clashes with the separate unit clause η : 1 ⇒ r^♮ℓ^♮. Delete "over (p ↓ X)^♮".
- **F9 (evidence-form list).** The primitive heads of DESC₀, (LOC-fib) and DESC^− (and DJ-cocart_L's, under F3 (b)) are a new evidence source. §3.9's list of evidence forms, and Theorem 9.5's list of what the generic rules interpret, should name them, with (S-proj) on them defined as the rule's outputs. §45 already gives their soundness row by row.

## Open items from this check

| Item | Owner |
|---|---|
| F1, F2, F8, F9: §3.9 former-scheme class, parameter-free mark clauses, (CF-wh) at the generic triple, wording | "Prove the whole kernel sound" (spec repairs) |
| F3: DJ-cocart_L evidence (head now, comma certificate later); certificate theory for former templates | "Prove the whole kernel sound" |
| F4: drop the FULL sentence. O1: pin cocart's contractibility (K₂ reduction plus Riehl–Verity) and decide reclassification as a property scheme | "Prove the whole kernel sound" |
| F5: truncation sentence | "Prove the whole kernel sound" |
| F6: mate-correspondence citation for the cc reading of k-cells | "Prove the whole kernel sound" |
| F7: (S-conj) for former schemes within (E-act)'s scope | "Prove the whole kernel sound" |
| Rocq encoding of the scheme form | "Settle the kernel mark judgment" |
