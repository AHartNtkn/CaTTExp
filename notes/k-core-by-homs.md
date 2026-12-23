# The k-cores (k ≥ 2) and density are one question

Status: 2026-12-22, S64(c⁗)(ix). In-house sketches, checked by a second reader. The corrections are applied. §1 is a short proof. §2 is a proof from stated hypotheses. §3 is a sketch with one named gap. Items 1–8, the candidate term T and the k-test H_k are those of `conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md` (r6).

> **§4 checked 2026-12-22 (`reviews/density-infinity-one-check-2026-12-22.md`): correct, with Step 4 replaced.** The union over N of the joins is a recursion into fibrations, which items 1–8 do not give. One pushout does the work: A ≃ C ⊔_P A₁ (§2 there), and this holds for every k. A is an (∞,1)-object by its homs, not as a limit of (∞,1)-objects. The chain to the 2-core holds at sketch level, for the term with points Core(Y) and one pseudo arrow constructor. **(CONE), an earlier form of the statement in §5, is false for m ≥ 2, already in the ambient** (§6 there): the mixed cells of higher distinguished cells of P have to be inverted too. (CONE′) there replaces it and is equivalent to density. Prop. 3 and "the k-cores need only density" hold. The corrections the first check asked for are applied below.
>
> **Checked 2026-12-22 (`reviews/k-core-density-check-2026-12-22.md`).** Props. 1 and 2 are correct. To match them, collapse the high cells of W first (§2 there). **Wrong:** "The same for the low cores" in §1. Their constructor is lax, so the argument does not apply. The Remark's last term is covered only at k = 2, or when the (k − 1)-core is itself globe-generated. (Its objection to the pullback formula in §3 Step 2 was mistaken and is withdrawn.) The reduction to (SEG) holds.

**Density at W**, (D)_W: a mono v : J → W through which every groupoid-parametrised globe of W lifts, points included, is an equivalence. This is the detection form of (D) in `groupoid-core.md` §1.8. r6 lists it as open from items 1–8.

## 0. Outcome

1. If r6's candidate term T has the k-core's lifting rule at a W whose cells at every level ≥ k are invertible, then (D)_W holds (§1). So a yes to r6's main question at k = 2 already proves density for every (∞,1)-category, and a yes for all k proves it for every (∞,n)-category, n finite.
2. Conversely, if t : T → Y is monic and passes H_k, density gives the lifting rule in one step (§2). The boundary comparisons and the gluing step are not needed.
3. No new term escapes 1 by being generated from globes. This includes the term I set out to try: points Core(Y), arrows from the (k−1)-core of the homs, and kernel pairs contracted (§1, Remark).
4. Density for (∞,n)-categories reduces to one statement about a single arrow, (SEG) (§3, sketch).
5. For k ≥ 3, the k-core follows by induction from density alone (§5, sketch), and density is equivalent to one statement, (CONE′) (`reviews/density-infinity-one-check-2026-12-22.md` §6), which is open. An earlier version, (CONE), was false.
6. **(SEG) holds when W is an (∞,1)-category, so density holds there (§4, sketch, checked).** With closure this makes T the 2-core.

So r6 should lead with density, or name it as the obstruction. It is not a side remark there.

## 1. The lifting rule for T implies density

**Proposition 1.** Let k ≥ 2, let every cell of W at a level ≥ k be invertible, and suppose 1_W factors through t : T(W) → W. Then (D)_W holds.

*Proof.* Let v : J → W be a mono through which every groupoid-parametrised globe lifts. N × J → N × W is an algebra for T's signature at Y = W:
- *Evaluation.* A₀ consists of groupoid-parametrised globes of W, so A₀ → W lifts to J.
- *Shift.* The successor on N, times 1_J.
- *Cell constructors, n ≥ k.* An element of B^♮_n(N × J) is a pseudo family of n-spheres in J with an invertible filler in W. An invertible filler collapses, so it is an equivalence between the images in W of the two (n−1)-dimensional halves, relative to their common boundary. (The filler is given invertible at the points of the parameter object; the point tests of items 3 and 6 make it invertible over all of it.) [Dⁿ⁻¹, J] → [Dⁿ⁻¹, W] is monic, and so is its version for the boundary. So the equivalence lifts, and with it the filler.
- *Kernel pair.* v is monic, so the two projections of J ×_W J are identified.

By initiality there is a map X → N × J over N × W that respects the shifts. It induces u : T → J with v u ≃ t. If t σ ≃ 1_W, then v (u σ) ≃ 1_W. A mono with a section is an equivalence. ∎

The identity 1_W passes H_k, by the assumption on W. So the lifting rule for T at Y = W supplies σ.

**Remark (which terms this covers).** The proof uses only that T maps to every such J over W. That holds for each term generated from groupoid-parametrised globes by constructors that a mono J ⊂ W inherits: invertible fillers and kernel pairs. It covers the image term, r6's T, and the term with points Core(Y) and one arrow constructor over the (k−1)-cores of the homs. It does not cover terms that use Y itself, or its cotensors, as a parameter object of an INIT signature. Such a term is not excluded here.

**Not the low cores.** Their constructor is lax, so its mixed cells are arbitrary cells of W, and N × J is not an algebra. An earlier version claimed the opposite.

**For k ≥ 3** the homs-based term is covered only when the (k − 1)-core is itself globe-generated: its parameter object is then not a groupoid.

## 2. Density gives the lifting rule

**Proposition 2.** Suppose t : T → Y is monic and passes H_k, and (D)_W holds. Then every h : W → Y that passes H_k factors through t, essentially uniquely.

*Proof.* Let M := T ×_Y W → W, a mono. Let g be a groupoid-parametrised globe of W. Then h g passes H_k, so it is a point of A₀ and factors through T. So g lifts to M. By (D)_W, M → W is an equivalence, which gives the factorisation. It is unique because t is monic. ∎

**Only W with invertible cells at levels ≥ k are needed.** For general W, first collapse its globes at levels ≥ k by a pseudo pushout W → W′. Then h factors through W′, and closure at k, applied to 1 : W′ → W′, makes the cells of W′ at levels ≥ k invertible (check, §2).

What stays separate is "t passes H_k" (the closure step, `reviews/k-core-closure-check-2026-12-22.md` §3 and its k = 2 check) and "t is monic". For the second, at every k, I expect Hom_T(q x, q y) ≃ K(x, y), with K the (k−1)-core of the hom of Y, by interleaving Hom_{X_n} → K → Hom_{X_{n+1}} as in `archive/truncation-descent-derivation.md`. That is not written out. For k ≥ 3, K is not a groupoid, so the map K → Hom_{X_{n+1}} has to come from the rule at k − 1, and monicity belongs in the induction on k.

## 3. Towards density [sketch]

**Step 1: to full faithfulness.** For W an (∞,n)-category, use induction on n. For groupoid points x, y of J, Hom_J(x, y) → Hom_W(v x, v y) is a mono through which all globes lift, so it is an equivalence by the case n − 1. Then [I, J] → J² ×_{W²} [I, W] is an equivalence: it is a map of fibrations in each variable, and Lemmas D⁺ and D⁻ (`rule-replacements.md` B.2) reduce it to groupoid points. So what remains is:

> **(EF)** If v : J → W is fully faithful and every groupoid point of W lifts, then v is an equivalence.

This induction does not reach objects with non-invertible cells at every level.

**Step 2: a fibration that would force a map W → J.** This turns r6's walking triangle into an argument. Let E_W := s ↓ ΣW, the free cocartesian fibration on s : ⊤ → ΣW. Its fibres are ⊤ and W.
- For an object X let X^◁ → I be X × I with the end at 0 collapsed. Then maps A → X^◁ correspond to a map A → I together with a map A₁ → X, where A₁ is the fibre over 1. *Existence:* the pullback of cod : [I, I] → I along A → I is A ⊔_{A₁} (A₁ × I), glued along A₁ × {0}. (At A = I this is the chain 00 → 10 → 11, as it should be. The check read the gluing at the other end. Its own route, X^◁ as a cartesian fibration with transition X → ⊤, gives existence and uniqueness together and can be used instead.) This holds because pushouts of cocartesian fibrations over I, built as a fibration over I × (the span shape) and then localised (item 8), are stable under every base change. Now compose with the diagonal section. *Uniqueness:* use the connection min on X^◁.
- Put E := E_W ×_{W^◁} J^◁. It is fully faithful over E_W, with fibres ⊤ and J.
- *(CF-hom), (CF-wh)* for E → ΣW are pulled back from E_W, since E → E_W is fully faithful.
- *If (CF-1) also holds*, E is a cocartesian fibration. Its restriction along W ⊗ I → ΣW has a transition W → J. The map E → E_W preserves cocartesian arrows, so W → J → W is the transition of E_W, which is the identity. So v has a section and is an equivalence.

**Step 3: the gap.** (CF-1) asks that the target of the cocartesian lift in E_W, taken at a pseudo arrow of ΣW starting in E, lies in E. For pseudo arrows from s to t it does: these form Core(W), whose map to W lifts to J. For the identities at t it does trivially. What is missing is the mixed case, where the source moves from s to t:

> **(SEG)** Let A → I be a map and k : A → W. If k lifts to J on the fibres A₀ and A₁, then it lifts to J. Here v : J → W is fully faithful, and A₀ may be assumed groupoidal.

In the ambient this holds, because A is glued from A₀, A₁ and the arrows between them. I do not have that gluing from items 1–8 for an arbitrary A → I. The base changes that are known to preserve colimits decompose A into pieces that contain A again.

(SEG) is the case of (EF) where W has a map to one arrow and J is all of it over both ends. So (EF) and (SEG) are equivalent, given Step 2.

## 4. (SEG) and density when W is an (∞,1)-category [sketch, checked]

Let W have invertible cells at levels ≥ 2, and let v : J → W be fully faithful with all groupoid points lifting. Put X := Core(W) = Core(J). By Step 3 it is enough to prove (SEG) for the universal case of the mixed lifts. There A is an (∞,1)-object, because its homs at groupoid points are homs of X, homs of J, or Hom_W(g, w) (check, §1), and A₀ = X. Let k : A → W be the given map, and M := A ×_W J, a mono into A that contains A₀ and A₁. We show M ≃ A.

**1. The coslice is a cone.** Let C := X ↓ A, the comma of A₀ = X → A, with q : C → A the target. By r6's known list ("outgoing lax commas") q is a cocartesian fibration, since X is a groupoid. Let C → I be q followed by A → I.
- C₀ ≃ X, since A₀ is the groupoid X. Put P := C₁. Its target map goes P → A₁.
- Claim: C ≃ X ⊔_{P × {0}} (P × I) =: P^◁, the cone relative to X.
- *Maps.* κ : P^◁ → C uses the contraction K : C × I → C from the initial objects (x, 1_x) to the identity. K is a map on the product because A is an (∞,1)-object. For 2-cells θ that are not invertible it is only lax. λ : C → P^◁ is given by the universal property of the cone (Step 2, relative to X).
- *λκ ≃ 1*, since a map into P^◁ over I and X is determined by its part over 1.
- *κλ ≃ 1.* Write λ through the diagonal of C ⊔_{C₁} (C₁ × I) ⊂ C × I. Then κλ(c) = K(c, a(c)), where a : C → I. The arrows K(c, a(c) → 1) form a cell κλ ⇒ 1. Over 1 it is an identity. Over 0 it is an arrow of the groupoid X. So it is invertible at points, hence invertible.

**2. k q : C → W lifts to J.** On P × I it is a family of arrows of W whose ends lie in J: one end is in X, the other in A₁. Since v is fully faithful with arbitrary parameters, the family lifts. On X it lifts, and the lifts agree on P × {0}. So C ≃ P^◁ maps to J over W. Equivalently, q factors through M.

**3. The part over 1.** A₁ → A is the pullback of {1} → I, so it is a cocartesian fibration. It also factors through M.

**4. A is one pushout.** Let F be the pushout of A₁ ← P → C. By item 8 it is a cocartesian fibration over A, since C, A₁ and P are, and the maps out of P preserve cocartesian cells. Its fibres at groupoid points are contractible: over a in A₁ the fibre is P_a ⊔_{P_a} ⊤ = ⊤, and over x in X it is {x′ → x in X} = ⊤. By Lemma D⁺, F ≃ A. Both C → A and A₁ → A factor through M, and they agree on P because M → A is monic. So A ≃ F → M is a section of a mono, and M ≃ A. ∎

This step is the check's (§2 there). It replaces an infinite join, whose stages were a recursion into fibrations. It holds in every dimension.

**Consequence.** With Step 2, E → ΣW is a cocartesian fibration, its transition splits v, and (EF) holds at every (∞,1)-object. By Step 1, so does density. Then at k = 2:
- *the lifting rule* follows from Proposition 2, given closure and monicity;
- *monicity of t.* `groupoid-core.md` §1.23 reduces it to (EF) at Δ : T → T ×_Y T. T is an (∞,1)-object, because t passes H₂ and reflects invertibility. Hence so is T ×_Y T. So (EF) applies.

So T is the 2-core, given closure at k = 2 (checked sketch) and §1.23 (checked with §4), for the term with points Core(Y) and one pseudo arrow constructor.

**Where the lax clause is used.** In Step 2: the transition W → J of E is the restriction of E along W ⊗ I → ΣW, a lax colimit. So the argument does not contradict the countable structure, which has only pseudo descent and where density fails for the marked interval. In that structure Step 2 has to break at the transition. In decorated structures the lax clause itself fails.

**What is missing for k ≥ 3:** §5.

## 5. The induction on k, and the one missing step for k ≥ 3 [sketch; Proposition 3 checked]

Here T is the homs-based term: points Core(Y), one arrow constructor over K, the shift, and the kernel pair. K is the (k − 1)-core of Hom_Y over Core(Y)², a groupoid base. The arrow constructor is a map K → [D¹, X] over K → [D¹, Y].
- It uses only the fixed cotensor [D¹, –], so it is a legal target.
- It may be lax. The piece it attaches is K ⊗ I. Its mixed cell at a j-cell κ of K has level j + 1. If j + 1 ≥ k, then κ is invertible, and so is the mixed cell.

> **2026-12-22: `k-core-theorem.md` is the one complete proof** (closure, monicity, lifting rule and `grpd_k` for every k ≥ 2, with (EQ-pt), without SUB; not yet independently checked). It uses (EQ-pt) in place of density and of the bifibration.

> **Density is not needed here (2026-12-22, `reviews/k-core-monicity-2026-12-22.md` §3, sketch, unchecked).** Step 3 below can be replaced by a map into the bifibration [D¹, T] → T × T, tested at groupoid points. So t is monic given only the rule at k − 1 and closure at k, and the lifting rules of these terms up to k are equivalent to density for objects whose cells at levels ≥ k are invertible (§4 there).

> **Independent check of the monicity proof (2026-12-22, `reviews/k-core-monicity-independent-check-2026-12-22.md`): correct at sketch level for every k ≥ 2, given ABS(k − 1), without density.** Precisions: (P1) Q(H_n) ≃ K is the interleaving lemma of `low-cores-higher-cuts.md` §1, whose condition "composites agree over T" holds because K → Hom_Y is monic. (P2) Step 2 of the monicity proof is R1; alternatively pull back to X_s × X_t by DESC first (R2) and skip it. (P3) γ's naturality cells are invertible because γ is invertible in [P, Y], also in the lax hom. (P4) In the converse direction, (D)^{k−1} is applied to the total hom family over Core(W)², whose high cells are invertible because the base is a groupoid; globes lift with fixed ends because v is monic. With this, Prop. 3 below holds without its density hypothesis.

**Proposition 3 (monicity).** Assume the lifting rule for the (k − 1)-core, closure at k, and density for objects whose cells at levels ≥ k are invertible. Then t : T → Y is monic.

*Proof.*
1. *Homs.* Work over pairs of groupoid points.
   - X_n passes H_k by closure. So Hom_{X_n} → Hom_Y passes H_{k−1}, and it lifts to K by the rule at k − 1.
   - The constructor is a map K → Hom_{X_{n+1}} over Hom_Y.
   - K → Hom_{X_{n+1}} → K is the identity, since K → Hom_Y is monic.
   - Hom_{X_n} → K → Hom_{X_{n+1}} agrees with the shift after a bounded number of further shifts. Both have the same image in Y, so the kernel-pair constructor joins them, and one more shift corrects the end paths (as in `low-cores-higher-cuts.md` §5.2).
   - So Hom_T ≃ K, by Proposition 1 of `low-cores-higher-cuts.md` (homs of T between stage points).
2. *Δ : T → T ×_Y T is fully faithful*, since K → Hom_Y is monic. Groupoid points lift through Δ by the kernel-pair constructor (`groupoid-core.md` §1.23).
3. T has invertible cells at levels ≥ k, since t passes H_k and reflects invertibility. So does T ×_Y T. So (EF) applies to Δ. ∎

In step 1 the map K → Hom_{X_{n+1}} comes from the constructor and not from A₀. That answers the check's objection at k ≥ 3.

**So the k-cores need only density.** Suppose density holds for (∞, m)-objects, for every m ≤ k − 1. Then closure at k (given the (k − 1)-core), Proposition 3 and Proposition 2 give the k-core with its lifting rule, by induction from Core(Y) at k = 1. By §§3–4, density for (∞, m)-objects needs one statement:

> **(CONE′)** Let A → I with A₀ = X groupoidal, C := X ↓ A and P := C₁, and let c : P ⊗ I → C be the lax contraction from 1_x to p. Then every mono M′ → C through which X → C and c factor is an equivalence.

(CONE′) is from the check of §4 (`reviews/density-infinity-one-check-2026-12-22.md` §6), which shows that it is equivalent to density, dimension by dimension. It suffices because P ⊗ I → W has its ends in J, and so lifts by full faithfulness. Then C → A factors through M, and Step 4 of §4 finishes. So it reformulates density, and is not progress towards a proof.

**An earlier version, (CONE), was false.** It said that C is the pushout X ⊔_{P ⊗ {0}} (P ⊗ I), localised at the 2-cells g ⊗ I with g cocartesian. For m ≥ 2 the mixed cells of higher distinguished cells also have to be inverted. The counterexample is in the ambient: x → a′ followed by a 2-cell between two arrows a′ → a (check, §6).

The pushout lemma and (CONE′) were read independently (`reviews/pushout-lemma-and-density-2-2026-12-22.md`): both hold. §4 there has partial results for non-invertible 2-cells (sketch): (CONE′) holds when the homs from X to A₁ are groupoids.

*What fails when one tries to prove (CONE′).*
- **The contraction.** For m ≥ 2 the contraction is a map C ⊗ I → C, natural only up to a lax cell. The map c ↦ (c, a(c)) that gave λ and κλ for the product does not exist for ⊗. On a crossing arrow x → y it would have to go through y ⊗ {0}, and for g : y → y′ the two routes differ by the cell g ⊗ I, which is not invertible. The other route, through x ⊗ {1}, exists but carries no information.
- **Taking coslices again.** Step 4's pushout, applied to C, gives C ≃ C′ ⊔ P glued along the part of C′ over 1, with C′ the coslice of C under X. So it is enough that C′ → C factors through M′. But the homs of C′ from its base point are Hom_A(x, a) / u, of the same form as those of C, so nothing gets simpler.

## 6. Owners

- An independent reading of the check's pushout lemma (Step 4 of §4) and of (CONE′): coordinator to assign.
- r6's lead question: "Get the groupoid core by comprehension" (S64(c⁗)(ix)).
- (CONE′), equivalently density, for objects with non-invertible 2-cells (§5): this note's thread, "Verify coherence for homwise Steiner diagrams".
