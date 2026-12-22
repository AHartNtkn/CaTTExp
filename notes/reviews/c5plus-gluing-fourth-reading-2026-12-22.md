# C5⁺ by gluing: fourth reading (the evidence gap and the span translation)

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger E11 and C5. Subject: §§1–2 of `c5plus-gluing-third-reading-2026-12-22.md`, and (B0) of `kernel-soundness.md` §30: does the span translation work over L, and would graph cylinders suffice? Everything is at sketch level. "D" is the class of derivably `inv` cells, bare or with finite evidence.*

## 0. Verdict

**§1 passes: the gap is real. Route (B) of §2 is right, and S37(e′) does not obstruct it. (B0) is settled: the span translation of coherence heads holds over L.**

| Question | Answer |
|---|---|
| Lemma 1 (clock criterion at λ′;λ and ρ′;ρ) | **Holds**, after passing to the mirror image of r3's criterion (§1) |
| Lemma 2 (bit model) | **Holds.** One precision about completeness (§1) |
| §1.2, §1.3 | **Pass** |
| Does route (B) run into S37(e′)? | **No.** The label "P-only" in spec §9.0 and §9.3 is wrong, and is corrected in this PR (§2) |
| Does restricting to graph cylinders get around it? | **Not needed, and it would not help** (§2.3) |
| "Translation preserves D" | **Right for `inv`**, as an induction with the cases of §3. **It fails for `ps`**, which matters for FULL with ms = [ps] (§3.2) |
| §2, SUB "the same" as FULL | Not needed. SUB needs no test at the ends (§3.3) |

## 1. The gap (§1 of the third reading)

**Lemma 1.** f₁ = λ′;λ is a based 2-cell of the hom 𝓕̂(⊤, Z) at the object y₁, and t·f₁ is invertible by the declared mark. So it has the form the criterion wants. From w₀f₁ and w₀(λ;λ′) invertible, w₀λ has a left and a right inverse. The same holds for ρ. So w₀r is a two-sided inverse of w₀g, and all of it is made of derivable cells, level by level.

*A precision.* The note says the criterion "uses only the action of the words from the left". In r3, and in the kernel's rule (INV-clock) (spec §3.7), the words act on a hom F(a, b) by **pre**-composition with endomorphisms of a. Here the operations X → X act on points ⊤ → Z by **post**-composition. That is the other side, and the strips are q ⊗ u and not u ⊗ q. The criterion still holds, by duality:
- Reverse the 1-cells and apply to every hom the dual that reverses its even dimensions. This dual reverses the order of ⊗, so the result is again an oriented category, and post-composition becomes pre-composition.
- 1-cells of the homs keep their direction. So u, v, g, r and the words are unchanged. 2-cells of the homs are reversed. So λ and λ′ trade roles, and f₁ stays a based endocell. The marked contractions have the opposite direction or the same one, and they are invertible, so either serves.
- Invertibility is self-dual.

So Lemma 1 stands. The kernel's (INV-clock) as written does not cover this case. That does not matter for the theorem, which excludes every checkable certificate language.

**Lemma 2.** I recomputed the labels. In E a cell's label is at most both boundary labels, composition is meet, and identities keep the label.
- g : 1 → 0 and r : 0 → 1 have label 0. Then g;r has label 0 on the bit 1, and it is not an identity. r;g has label 0 on the bit 0, and it is the identity. So ρ, ρ′ and ρ′;ρ are identities.
- λ and λ′ have label 0. λ;λ′ is the label-0 endocell of a label-0 cell, so it is an identity. λ′;λ is the label-0 endocell of the identity on 1, so it is not.
- t acts by join with 1 and sends every cell to an identity. So all four marks hold.
- The fibre over [x] needs degree 2, and d([x]) ≥ 2.
- p_w goes to the bit 1 and q_w to the bit 0. If the machine halts, the fibre over [w₀x] has finite height, and its invertible cells are identities.

The join is symmetric in the two factors, so the model exists for the post-composition action too.

*A precision.* Fibres of infinite height are not coinductively complete. In such a copy of E every cell is coinductively invertible. So the model in 𝒱 is the completion of the one described. Completion acts on each fibre separately, is compatible with the action, and does nothing to fibres of finite height. The argument uses only the fibre over [w₀x], so nothing changes.

**The theorem and §1.2.** The recursion-theoretic step is right: Δ is fixed, w₀ is computable from w, and evidence is finite. The three consequences follow. For the pullback, the marked cone cell at a closed point is conjugate, by cells of D, to a cell p_w → q_w.

**Base change along fibrations (§1.2, item 3).** This is right, and it is needed in one more place. The first review's §2 says that G preserves cocartesian fibrations, and part of the reason given is that G carries the *marked* cotensor and comma of p to those of G(p). As the gap shows, G need not preserve marked limits: a pseudo square in GE may have a filler known only by a tower. The conclusion still holds. Given such a square p h ≅ f;k with a tower filler, lift the filler by CF-hom to h′ ≅ h. The new square is filled by CF-hom's own comparison cell, which is marked. So CF-1's universal property holds for G(p) with tower-invertible fillers. At higher levels do the same one step up the tower. §26.1 should say this.

**§1.3.** Agreed: my 𝓛^sat is not conservative for closed objects, and it is of no use as a route to C5⁺.

## 2. S37(e′) and the span translation: (B0)

### 2.1 Two different statements

- **S37(e′)** is about *relative fullness of L*: two parallel L-terms over a context with cells in different homs, with the same strict image, need not be joined by a cell. It fails for general strong Steiner contexts. It was needed for deriving couni's premise, and it has since been closed there by another route.
- **(HR)** is about *one cell per head*: for a head c of L over a pasting context Δ, the track type of c over the generic strong cylinder C_str(Δ), whose tracks are marked `inv`, is inhabited. It asks for no fullness over C_str(Δ).

(HR) for every head **of L** in every dimension, with (DES), is what `diagram-parametricity-r6` proves. Its §1 defines L with the side condition read in the free Gray-enriched category 𝔉(Δ), i.e. the kernel's two-tier L. Fullness over cylinder stacks is its Q2. That is still open, and r6's proof says it does not use it. The independent review found no gap.

### 2.2 Why the spec said "P-only", and why that is wrong

Spec §9.0 (row 9.3) and §9.3 gave two reasons: the proof assumes SSC, which is about ordinary CaTT, and relative coherence across objects fails in L.
- *SSC* is a theorem about terms of ordinary CaTT, and it is proved. r6 applies it to single homs, where L-terms are CaTT terms, as one ingredient. Using a theorem about CaTT does not restrict the conclusion to P.
- *Relative coherence across objects* was the premise of round 1 and round 2's prompt. Round 2 showed that it is false in L and replaced it by (HR). r6 proves (HR) without it.

So the span translation is **proved over L** for coherence heads. For marked limits and colimits, ⊗, both residuals, DES and INIT over bases it is round 2's Part III, whose only condition was (HR). The rows are corrected in this PR. No rule depended on them.

*Cubes.* Round 2 treats spans and spines in detail and says that the method extends to finite direct shapes, of which Λᵐ is one. For m ≥ 2 there are composable arrows, and the comparisons for composed cylinders that this needs are part of r6's Q1. One can also avoid them: translate along one span at a time. For terms without binders t^{Λ×J} := (t^Λ)^J. For binders define t^J for all J together by recursion on t, since β at J reads its body at J × Λ.

### 2.3 Graph cylinders

They are not needed, by §2.2. They also would not have helped:
- For a coherence head, the graph of h has one leg an identity and the other the strong cylinder of h. The second leg is a substitution instance of C_str(Δ), with an arbitrary map h_x at each object. So the cell needed at graphs is the cell of (HR), and an obstruction to one would obstruct the other.
- The translation does not stay at graphs. A body over Δ may contain [X, X] or an inner μΔ′ with parameter [X, X], and its value over a graph is Reynolds' arrow, which is not a graph (`parametricity.md` §6.2).

So route 2 of `kernel-soundness.md` §29 and route (B) of §30 are the same route, and it is not blocked. The planned test of the S37(e′) counterexample against graph cylinders can be dropped.

## 3. "Translation preserves D"

### 3.1 The cases that work

The induction is on derivations Γ ⊢ t inv, and it proves that every vertex component of t^J is in D. It has to be proved together with a second statement: **every transition cell of every t^J is in D.** The cases:
- *Declared marks, and the cylinder cells of Γ^J*: declared at every vertex and every arrow.
- *(COH-inv), (OP-inv), (INV-fac), (INV-obj)*: the head is the same at the vertex, and its arguments' marks are given by induction. Transition cells of heads: (HR)'s marking criterion.
- *(DES), (DES-inv)*: the recorded inverse at the vertex. Its transition is a mate of a cell in D.
- *inv-intro, `can`*: the same rule at the vertex, since identities and composites translate to themselves.
- *(INV-clock)*: the certificate translates entry by entry. Its hypotheses are cells with evidence, and x, s, t and the words translate to 1-cells of the same shape.
- *(LAM-inv)*: the vertex component of Λc is the body's translation at the initial J-model, so substitution of evidence gives the claim.
- *Closure under conjugation*: as in the third reading. If θ : t ≅ t′ is in D and t′ has evidence, then so has t.
- *`grpd_k`, `linv_p`, `trunc n`*: these are data (telescopes), and their rules compute the datum. A datum transports along an equivalence with evidence, giving a new datum. So here the evidence, and not the shortcut judgment, has to be carried.

### 3.2 The case that fails: `ps`

FULL accepts every mark list, `ps` included. Its translation at r needs closure under conjugation: the body at a point and the body at an equivalent point differ by conjugation with cells of D. For `inv` this holds. For `ps`:
- semantically it holds, since the reading of `ps` is replete (`full-any-mark.md` Lemma R);
- **derivably it does not.** The judgment `t ps` has no introduction from data. By design `ps` is "declared, never certified" (spec §3.7), and (OP-ps) concludes only for a head. So from θ : t ≅ t′ in D and t′ ps, one gets that the conjugate composite is `ps`, and nothing about t itself. For example, let t be an unmarked variable.

So FULL-uni^J at ms = [ps] has a premise that need not be derivable. This is not a counterexample to C5⁺. Two repairs:
1. Add one evidence form: *t ps by (θ, e), when θ : t ≅ t′ is `inv` and t′ is `ps` by e.* It is sound by repleteness, it is checked structurally, and it adds no term. I recommend it. It also makes FULL at `ps` invariant under equivalence inside the kernel.
2. Restrict FULL to marks closed under conjugation, as SUB was restricted to `inv`.

Until one is adopted, route (B) covers FULL at `inv` and at object marks.

### 3.3 SUB

The third reading says that SUB at r needs the same iterated test as FULL. It does not. A cell of L_r that is `inv` has `inv` images in L₀ and L₁, because whiskering by the leg preserves the mark. So Sub_r := Sub(L_r; π), and its legs come from SUB-uni. The iterated test is needed for FULL only because c may be a map or an object (`archive/reviews/theorem-r-second-reading-2026-12-22.md` §3).

## 4. What is left on route (B)

| Obligation of §30 | State after this reading |
|---|---|
| (B0) coherence heads over L | **Settled**: r6 (§2) |
| (B1) t^J for every former | Coherence heads, DES, marked limits and colimits, ⊗, residuals, INIT over bases: given by round 2 and r6. BREP's own heads: Prop. B.4 (sketch). **To write:** FULL, SUB, DESC, (LOC-fib), and chapter 8's slot laws, which depend on input (i) |
| (B2) translation preserves D | §3.1 is the plan. The statement about transition cells has to be part of the induction. **Open:** `ps` (§3.2) |
| (B3) constant data | For INIT, round 2 §III.6 gives the comparison with constant diagrams, and (1) there gives it for residuals. It holds up to cells in D. Translating relative to the bound variables avoids it for terms over Γ alone |
| (B4), (B5) | Unchanged |

I found no obstacle to (B1)–(B5) other than `ps`.

## 5. Open items

| Item | Owner |
|---|---|
| (B1)–(B5) as above; drop the graph-cylinder test; the added step for §26.1 (§1) | "Prove the whole kernel sound" (E11) |
| `ps` under conjugation: the evidence form of §3.2, or restrict FULL | asked of "Settle the kernel mark judgment", which owns the marks |
| Coherence of the slot laws | unchanged: S40 owner |
