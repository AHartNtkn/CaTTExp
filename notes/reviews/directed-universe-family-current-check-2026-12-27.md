# Reading of the current universe proposal (`directed-universe-family-current.md`)

*2026-12-27, ledger S139. Thread "Check kernel derivations and decidability", at the coordinator's request. The scope is the rules of `conjectures/outbox/directed-universe-family-current.md` against `spec/kernel-summary.md` and against the earlier maths reading (`directed-universe-maths-check-2026-12-27.md`: O1, (dua) with descent, Γ_U), and its soundness and decidability claims.*

*Read in full: the proposal, `-places.md` §§0–5, `-contexts.md`. Read in part: `-parameters.md` §§1–2, `-matching.md` §§6–7, `-implementation.md` §§4–5, `-splitting.md` §§5–6, `-spectrum.md` §1, `-gluing.md` §0, `directed-universe-last-review.md` on bounds.*

*Not read here: `-localization.md`, `-carriers.md`, `-composition.md`, `-unified.md`, `-reduction.md`, `-places-proof.md`. The split construction and the relative canonicity proof (`-splitting.md`, `-table.md`) are read by "Verify the repaired inner interchange proof". Canonicity of mere closure is read by "Check canonicity of the closure rule".*

*The overall conclusion is in `directed-universe-answers-reading-2026-12-27.md`. I read its §4.3 only after this text was written, and nothing here depends on it.*

## Verdict

- **No contradiction found.** The universe declaration of §2 does not reintroduce O1. Its size bounds are sound in the full classical model, given inaccessibles. Its checks are decidable as stated, because every bound, identification and formation step is a supplied derivation checked by recursion.
- **"First" is weaker than §6's first, and the proposal should say so (C-1).** The comparison exists only against *rigid* competitors declared in the presentation prefix. It does not exist against structures in an arbitrary context Γ. So W has no induction with a motive that depends on context variables.
- **The rule is a new kind of entry, not a signature of §6 (C-2).** "Inherit first/last formation" binds a derivation. A structure in a context has no slot for such an entry, and that is the reason for C-1.
- **Soundness is argued in the full classical model, not in the reference model (C-4).** The transfer to the kernel's model (inductive, strict substitution, terms at generic points) is not written. The cardinal hypothesis also needs a precise statement (C-5).

None of this refutes the proposal. Items C-1, C-2, C-4 and C-5 are what an adoption decision needs stated.

## 1. The rules against the sheet and O1

**What the declaration is.** W is a carrier over the telescope (A : ⋆): a point of W lies over an object, and the presentation is names K → I with decoding F → K. Its entries are:
- the identification pr₁ ≡ pr₂ over the match, which is the last entry of Im in sheet §8, on the new base;
- the seed W(A₀);
- the two inherited formations;
- the comma step.

So W is the least separated family of names that contains A₀ and is closed under first and last formation and under totals.

**O1 is not reintroduced.** I tried four ways.
1. *A code for a varying object.* No entry concludes W(X) for a variable X without membership evidence. The comma step concludes W(E) from W(B) and the comma memberships. Formation concludes W(result) from memberships at the external slots. This is O1's first way out: smallness is data.
2. *(nat) over a signature with a membership entry.* An old signature Δ = (X : ⋆, w : point of W over X) is refused by the old grammar. "W over X" is not an F of §6, and written as a pullback it contains maps X → F_w, where X is not covariant. So (nat) cannot carry w along a directed h. The proposal says it does not extend (nat) to a named varying object (`-places.md` §1, last line; §4 of the proposal). **C-3:** add the reason in one sentence: the parameter places of a carrier over a telescope are places of identification, so no old signature has an entry valued in such a carrier over one of its own carriers.
3. *Memberships derived along h.* C := (⌜A × A⌝ ≡ ⌜B × B⌝) over Δ = (X : ⋆) needs W(B) in the context of (nat), and τ does not supply it. This is refused.
4. *The separation cell.* It makes a point of W over X unique when it exists, so membership is a proposition. That is exactly the case my reading of O1 (U-1) found to escape (nat). The design is consistent with it.

**Relation to Γ_U and (dua).** The proposal gives a closed instance of Γ_U by one first rule.
- Name maps: m(k, l) is the formation entry applied at the generic names k, l, whose decodings carry their own membership.
- Totals: the comma step, which by `-contexts.md` §2 is equivalent to closure under totals of cocartesian families with admitted base and fibres.

So by Theorem C (`directed-classifier.md`), the classifier B of F → K is a directed universe with (dua), and with descent it has T1 in full (U-6, U-7 of the maths reading). **C-6:** the proposal says there is "no operator for classification". It should say where the directed universe comes from: Theorem C applied to the declared K and F. Otherwise a reader looks for U among the declared data and finds only a groupoid of names.

**`-contexts.md` holds.**
- §1: the fibrewise comma (a_p ↓ b) has to be taken after fixing p.
- §2: the exactness. C ≃ E ×_{B,src} Arr(B) is the free family on a, and its pullback along the identity section is E. All inputs are admitted, given closure under totals.
- §3: the two examples are right. A large discrete set of arrows into a terminal vertex shows the absolute comma is too strong. Many parallel arrows over the walking arrow, with point fibres, show that point fibres are too weak for a map that is not a fibration.

## 2. Is "first" the first of §6?

**C-1. No.** By `-parameters.md` §1 and `-splitting.md` §5, the comparison W ≤ Z is proved for Z a *fresh separated carrier declared in the presentation prefix Θ* (a rigid algebra parameter), "never a sort variable in Γ". On §6's terms, (lift) and (unit) apply to any structure τ in any context. Here they apply only to structures declared before Γ.

The cost is concrete. An induction over W whose motive mentions a variable of Γ is not available. For example, take P(A) depending on an object variable Y of Γ, with closure of P proved in Γ. Concluding "P(A) for every admitted A" in Γ would need a competitor in Γ. Packaging P as a declaration means moving Y into Θ, which is not possible for a variable.

Is the restriction needed for soundness? In the full model it is not. A competitor in a context Γ is pointwise a closed separated family, so it contains the least one pointwise, and the comparison is unique by separation. The restriction is syntactic (C-2).

**C-2. The formation binder is a new judgment form.** "Inherit first formation" has one action for each old formation derivation (`-places.md` §5: "a place binds a derivation"). A structure τ : Δ[B] in the sense of §6 is a substitution, one term per entry. There is no term in Γ that implements an entry ranging over derivations, so no competitor can be written in Γ. That is why competitors are rigid hypotheses with "rules of a hypothesis" for their actions.

So the answer to "can closed under formation be a rule in our style?" is: as a declaration-level schema with rigid competitors, yes. As a §6 signature, no. The proposal says "binding a formation is substantive additional strength", and it should add that it also costs induction with parameters. A competitor in Γ whose formation action is one uniform term, given the memberships at the external slots, would remove C-1. Whether such a uniform action can be stated is the open design question. It belongs to "Design a universe of ω-categories".

**What is proved instead.** "First against outside competitors" in the full model: the least closed family exists below a suitable inaccessible, and every competitor contains it (`-splitting.md` §5, `-spectrum.md` §1). That is a semantic statement. The syntactic content is the relative (lift) above. `-spectrum.md` shows that closed comparisons alone don't determine which cut is chosen. The proposal says so in §4 ("missing cuts"), and that is correct.

## 3. Decidability

Every new check is on supplied syntax:
- *Bounds* (`-places.md` §2). A tree whose leaves are a fixed term, an input field at a checked position, a change along an ordinary identification, an old formation with bounds at its external places, or the comma step. Literal substitution recognises weakened terms, and there is no search. Each node is checked by old typing (S110).
- *Identification* (§3). It cites the earlier projection cell literally, or gives an old proof in the generic boundary context.
- *Cells and last* (§4). One generic check with fresh L and i, over an expansion that is finite. Its applicability test is whether the earlier signature is expressible as old telescopes. That is decidable: it fails exactly when a schematic entry occurs.
- *Formation binder* (§5). The pattern is checked once at declaration. Each application checks one old formation derivation and its memberships, decidable by S110. A term records its derivation, so types stay unique.
- *Comparisons* (`-implementation.md` §5). The compiler never searches for witnesses.

**So checking is decidable, relative to S110,** provided "exchange and unused parameters are resolved by the producer" (§1). **C-7:** that is a statement about the checker's input. The checker refuses anything not in the literal form, so state it as a requirement on input. Then decidability needs no normalisation up to exchange.

## 4. Soundness

**The size argument holds.** Each bound step preserves κ-smallness for an inaccessible κ above the fixed data:
- formation of small inputs is small;
- the comma step gives small E, because E ≃ C ×_{Arr B} B and C is the total of a family over small B with small fibres;
- identification and input fields are immediate.

So the least closed separated family lies inside the κ-small objects, and the initial structure exists in the full model.

**C-4. The model is not the reference model.** Kernel soundness is stated in the inductive model C with strict substitution, with terms read at generic points (`kernel-coverage.md`, ledger E11). The proposal's arguments are in "the full classical interpretation", pointwise. The transfer needs W read as a subpresheaf of the object classifier of the strict-substitution model, stable under substitution. Pointwise definitions make that plausible. It is not written, and it is the step that would put the rule on the same footing as the kernel's.

**C-5. The cardinal hypothesis should be stated as a quantifier.** "Sufficiently many inaccessibles" (`-gluing.md`), with "a strictly smaller inaccessible above the bound and the presentation data" (`directed-universe-last-review.md`).
- If a seed or fixed datum may be an assumed object (sheet §10: assumptions are context variables), its values range over all ambient objects. Then every value needs an inaccessible above it, below the ambient cutoff, so the ambient cutoff must be a limit of inaccessibles.
- If soundness means only that each finite presentation has a model, finitely many inaccessibles suffice for each, one for each nested universe, since "the family of names of a previous answer can be used as the next fixed object".

Say which statement is claimed.

**Hidden heads.** `-matching.md` §7: the telescope construction needs bodies or exported indexed comparisons for parameterised opaque definitions. For soundness this is harmless, because every opaque head has a body, which is a visible kernel term, and the model interprets that body. It matters only for an implementation that never expands. **C-8:** say "sound with opaque heads, by expansion in the model. A non-expanding implementation needs indexed comparisons exported with each opaque definition." Then a reader does not take it for a gap in soundness.

## 5. Write-ins and open items

Write-ins for the proposal's author:
- **C-1, C-2.** State that firstness is relative to rigid competitors, and why: the formation binder. Name the cost, induction with parameters.
- **C-3.** Give the reason no old signature can have a membership entry over its own carrier.
- **C-4.** Name the transfer to the reference model as an open step.
- **C-5.** State the cardinal hypothesis as a quantifier.
- **C-6.** Say that the directed universe is Theorem C applied to K and F.
- **C-7.** State literal input form as a requirement on the checker's input.
- **C-8.** State the scope of the point on hidden heads.

Open, with owners:
- Whether a competitor in Γ with one uniform formation action can be stated (C-1, C-2): "Design a universe of ω-categories".
- The transfer of soundness to the reference model (C-4): unowned until that thread or the coordinator names an owner. It is listed for the coordinator.
