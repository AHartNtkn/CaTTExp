# Independent check: round-three response on invertibility cores

Checked 2026-12-22 by thread "Check the DJ over L derivation". Files on main at c13294c9: `notes/conjectures/outbox/invertibility-cores-definability-r3-{analysis,invertibility,weights,detection,gluing}.md` and `-check.py`. Prompt: `notes/conjectures/answered/invertibility-cores-definability-r3-prompt-2026-12-22.md`.

**Verdict: PASS WITH FIXES, at argument level.** Every main claim holds as stated, and the response is honest about its scope. Question 1 is still open under both readings of item 7. The fixes are about stating inputs and readings, not about wrong mathematics.

## 0. Which claims depend on which reading of item 7

There are two readings of item 7 in play:

- **Bare:** every map that passes the recursive internal pseudo comma test is a fibration. This is Gepner–Heine's definition, and it is how the prompt reads M_{≥1}.
- **Fibre-part:** only maps whose decorations are base-and-fibre-part recursive count as fibrations. The prompt allowed this reading for fixed-degree structures.

| Claim | Bare reading | Fibre-part reading | Other inputs |
|---|---|---|---|
| (A1), (A2) derivable | yes | yes | Uses items 1–6 only, not item 7. Also needs absolute collapse (F1) and groupoid-parameter points for item 4 (F2). |
| DET_d derivable from 1–7 | open; true in the lattice-weight class (weights note) | **no**: the one-sided tensor structure, §§1–5 of the detection note | |
| DET_d derivable from 1–6 | **no**: the same structure (it needs no item 7) | **no** | |
| DET_d necessary for definability (Q3) | open | **no**: §5 and §7 of the detection note | |
| No bounded-depth list of suspension tests suffices | open | **no**: detection note §7 | |
| Gluing lemma (monic fibration plus globe lift implies equivalence) | holds | holds | p must be a fibration in the reading used. |
| Gluing note §2 (introduction half of the low-core rule) | holds | **fails**: the pullback may pass the comma tests without being a fibration | Needs the indexed-edge reading of item 6. |
| Analysis §4 (a mono that is a fibration and an epi is an equivalence) | holds | holds | |
| Q1 (main) | open | open | |

## 1. (A1) and (A2) — hold

**(A2).** The derivation is correct, and it uses no item-7 input.

- **The key identity** is R_d(M) := (M ⊗ Dᵈ) ⊔_{M⊗∂Dᵈ} ∂Dᵈ ≃ Σᵈ M, under ∂Dᵈ and natural in M. I re-derived it without mapping spaces. Write D^{a+1} = (Dᵃ ⊗ I) ⊔ poles and ∂D^{a+1} = Σ∂Dᵃ. Use associativity of ⊗, the fact that M ⊗ – preserves pushouts, and the fact that pushouts commute with pushouts. These give R_{a+1}(M) ≃ Σ R_a(M) directly.
- Naturality gives R_d(σ_m) = σ_{m+d} for m ≥ 1, under ∂Dᵈ.
- **Replacing the boundary component.** The boundary component X ⊗ Dᵐ → B, with B = Core([∂Dᵈ, Y]) groupoidal, is replaced by a map X → B. This works because [Dᵐ, B] ≃ B by induction through [ΣK, B] = [K, [I, B]] ×_{[K,B]²} B².
- **Conclusion.** After the replacement, the cell is a point of Map(X ⊗ D^{m+d}, Y) over the fixed boundary b̃. Absolute collapse at height m + d is an inclusion of components over Map(X ⊗ ∂Dᵈ, Y), and it stays one in the fibre over b̃. Taking the total space over b gives the factorisation through X ⊗ σ_m.

**(A1).** This also holds, with (A2) used at d = 1.

- **§3, the target lands in the core.** The top mixed cell of the naturality cylinder Dᵐ ⊗ I is invertible because the family factors through ×. So, by the boundary formula, s(c) invertible implies t(c) invertible.
- **§3, the family is invertible in A^I.** The map X → A₁(A) then sends every cell to an invertible cell, by (A2). Since A^I → [I, A] is mono, the cell is invertible in A^I.
- **§3, comparison with the constant edge.** K is the full sub-object of Core(A^I) on the points with invertible edge. It is groupoidal, and collapse of its generic edge gives the comparison with the constant edge.
- **§4, J ≃ G.** Triangles with uniformly invertible first edge over any X → G form a contractible space. This follows from collapse, and from the fact that precomposition with an identity is an identity. Then the section l and monicity of J ⊂ D give J ≃ G.

**F1 (state collapse as an input).** Both derivations use *absolute collapse*: the localisation of X ⊗ Dᵐ at its top cells is X ⊗ σ_m, so "invertible" means "factors through σ". The analysis §1 "recalls" a height-one argument. That argument passes between the pseudo cells of item 1 and the localisation of item 6, and the prompt never fixes how those two relate. The prompt also defines "invertible" through localisation, while localisation has to mean inverting something. So collapse is an input of the prompt's set-up, not a derived fact. Every model studied satisfies it. Label (A1) and (A2) as derived from items 1–6 plus collapse, and put collapse explicitly into item 6 in any later prompt.

**F2 (state the reading of item 4).** §3 of the invertibility note says it avoids pointwise detection. It does so only because item 4's predicate is tested at groupoid-parametrised generic points. Two steps rely on that reading:

- the edges at the vertices of the naturality cylinder are invertible as P-cells;
- the generic edge of K is invertible.

The gluing lemma uses the same reading, for F's generic point. The prompt says "generic point x : ⊤ → L", which can be read as global points only. Under that literal reading, both steps need pointwise-to-uniform invertibility.

A smaller point is J_f. It is "the full sub-object on the two factorisations", which is a disjunction, and item 4 lists only conjunctions. For (A1) this does not matter. When f is invertible, u is invertible exactly when v is, so J = {u invertible}, which is a single predicate. A later prompt should still say how J_f is formed in general, for example as an image of a coproduct.

## 2. Weights note — holds; general only within its class

I checked the two-axis construction line by line.

- **The witness t.** Set a = a_{r−1} and b its right adjoint. If a is not onto, some t has u := ab(t) < t, and then b(u) = b(t).
- **E is a valid object.** Lowering weights off the diagonal keeps threshold closure: if a composite is off the diagonal, so is one of its factors. The identity underneath, E → B, is a map.
- **The first comma comparison is an equivalence.** All 1-arrows of B are equivalences, so the two ends of a pseudo square have the same diagonal status, and w_E(c₀) ∧ w_E(c₁) = w_E(c₀) ∧ w_B(c₁).
- **The hom comparisons are equivalences.** b(w ∧ u) = b(w) ∧ b(t) = b(w) whenever w ≤ t. With variable endpoints, the endpoint weights are absorbed by the meet with the parameter weight.
- **Base change fails.** Both pullbacks to the pieces, and their pushout, map into K(ℕ²) with weight u on every nonzero cell. But the (1,1) cell of E has weight t, and t ≰ u.

Part 1 holds. The reconstruction a_{n,j} b_{n,j} = 1 then forces the inverse of a mono that receives the DET_d tests to preserve weights. In degrees ≤ d this comes from the endpoint evaluations, and above d from A_d ⊗ Dᵈ. A point worth noting: every groupoid-parametrised boundary lands in Core([∂Dᵈ, W]), so A_d receives all curried cells. B_k and T_p follow in the same way.

The note is consistent with everything already known:

- **M_{≥1}:** a_n = id, so it passes, and DET holds there.
- **Fixed-degree r ≥ 2:** L_{r−1} is trivial, so a_{r−1} misses the mark, and bare descent fails. The prompt already records this.
- **The one-sided structure:** this also has a_{r−1} not onto, which agrees with detection note §6.

**How general it is.** This is a restriction on a class of models, not a consequence of items 1–7, and the note says so. The construction of E needs:

- per-cell weights that can be assigned freely subject only to threshold closure;
- join-preserving degree maps a_n, so that each has a right adjoint b_n;
- the stated formula for residual weights;
- an ordinary ambient with globe detection.

The general lesson is that bare comma descent forbids a loss of single-cell decoration across the suspend-then-hom step, because a mixed comma test cannot see the loss but base change can. So a countermodel to DET under the bare reading must leave this class. It needs one of: decorations on non-globular shapes, propagation that does not preserve joins, or restrictions on which assignments are allowed. Since the note makes no assumption about the second tensor order, one-sided tensors cannot get around it. Recording this is the fix (**F3**).

## 3. One-sided tensor — holds for items 1–6; item 7 (fibre-part) at sketch level

- **The four tests factor through i : C^♭ → C^♯ with C = BʳN and r = d + 1.** I checked each one.
  - The globe evaluation has least-marked domain.
  - H(A) ≃ A with marks. The crossing cells of the interval-last ΣA are marked exactly when they are suspensions of marked cells, and the fixed-endpoint right residual tests only c ⊗ e. So Q_*(W) is C^♭.
  - J_j is at most 1-dimensional, and r ≥ 2, so the endpoint test domain is least-marked.
  - The marked cells of A_d(W) ⊗ Dᵈ go to degree > r, where C has only identities, or to groupoidal boundary values. Meanwhile the curried r-cells sit in degree r − d < r, where nothing is marked.
- **The cores are definable.** For the opposite order, Σ′ and the left residual give H′(A) ≃ (VA)^♯. The crossing cells e ⊗ a are never generators, and the left residual marks a cell when its vertex evaluations are marked, which holds at the poles. So Q′_S works, by ambient globe detection and pullback along the unit.
- **§7, the symmetric bounded example.** It follows from the matched-bracket sweep, which the script checks.

**Does it interpret items 1–7 under the fibre-part reading?** Items 1–6 are argued to the same standard as the earlier decorated models.

- §2 computes both residuals from the generator rule, and I agree with both.
- Associativity is reduced to generator triples (script) plus Campion 2311.00205 Cor. 3.5.

Item 7 is a transfer of the round-two all-degree descent proof. The steps where tensor order matters are only asserted, not carried out:

- the mixed evaluations in gluing with time last;
- the recursion through the right-residual homs.

I found no error in them, but they are sketches. **F4:** label item 7 for this structure as "sketch, transferred".

**The main caveat is the reading itself.** Under the fibre-part reading, "fibration" becomes a designated class, smaller than the maps passing the internal comma test. Any argument that certifies a fibration by the comma test is then unavailable; gluing note §2 is an example. So "DET_d is not derivable from 1–7 (fibre-part)" means "not derivable from 1–6 plus descent for a designated class". The prompt's item 7 ("in Gepner–Heine's sense, stated with the pseudo cotensor and the comma") favours the bare reading.

Under the bare reading the structure fails item 7 (detection §6, the same two-axis argument). It then shows only independence from items 1–6, which is still new: until now DET held in every studied model of items 1–6.

## 4. Gluing note — the lemma holds

- **Z := W ⊔_V K is groupoidal.** The legs factor through × because q kills every globe up to the comparison, and both ⊗ I and × I are left adjoints. That makes Z ⊗ I ≃ Z × I. The groupoid-core formula then gives Core(Z) = Z, because the unit lifts through j.
- **p′ is monic.** This uses only base change of the pseudo pushout along p′, and then along its pullback, by item 7.
- **p′ has a section.** F is the full sub-object of Z on the points whose fibre is contractible. Both legs land in F: l by the identity, and q because every groupoid-parametrised point of W factors through the 0-globe evaluation over Core(W). So F = Z, p′ is an equivalence, and so is p, by pullback along q.

The lemma holds under either reading, for any p that is a fibration in that reading. The inputs it uses are:

- the groupoid-parameter reading of item 4 (F2);
- a "(−2)-truncated" predicate in item 4. State that n = −2 is allowed, or use −1-truncated and inhabited.

§2 needs the bare reading and the indexed-edge reading of item 6, and the note says so. §3 is the introduction half only, and the note says that too.

## 5. Analysis §§1–4 and the script

- **§1.** The vacuous answer to Q3 with the identity test is correct. So is the Dᵈ⁺¹ argument: if every test lands in one of the two cores, all tests factor through ∂Dᵈ⁺¹.
- **§2.** M(W) is the largest compatible test, and the four-way equivalence holds. As the note says, this is relative to the chosen pair of candidates.
- **§4.** The fibration-plus-epi lemma holds.
- **Script.** It runs with no assertion failures and prints 87,904 triples, 33,750 suspension–hom cases, and 41 onto plus 648 missing, out of 689 relations. The count 689 = Σ_{m,n≤3} 2^{mn} is correct.

## Fixes (for the filing thread)

- **F1.** Label (A1) and (A2) as derived from items 1–6 plus absolute collapse. Put collapse into item 6 of any later prompt.
- **F2.** State that item 4 is read at groupoid-parametrised generic points. This is needed by (A1) §3 and by the gluing lemma. Say how J_f is formed, since item 4 has no disjunction.
- **F3.** Record the weights theorem as a restriction on a class of models, and list the four features a bare-reading countermodel must avoid.
- **F4.** Label item 7 for the one-sided structure as a sketched transfer. Record that its negative results are relative to the fibre-part reading, and that under the bare reading it gives independence from items 1–6 only.

**Consequence for a round 4 (standard 11).** Under the fibre-part reading, Q2 (DET) and Q3 are now settled negatively. The live general question is Q1 under the bare reading, with (A1) and (A2) known. A round-4 prompt should fix item 7 to the bare reading and state collapse and the item-4 reading. It should lead with Q1, and ask Q2 only as the route: whether bare comma descent forces detection outside the lattice class.
