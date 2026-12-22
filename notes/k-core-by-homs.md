# The k-cores (k ≥ 2) and density are one question

Status: 2026-12-22, S64(c⁗)(ix). In-house, **not yet checked by a second reader**. §1 is a short proof. §2 is a proof from stated hypotheses. §3 is a sketch with one named gap. Items 1–8, the candidate term T and the k-test H_k are those of `conjectures/outbox/invertibility-cores-exactness-r6.md` (r6).

> **Checked 2026-12-22 (`reviews/k-core-density-check-2026-12-22.md`).** Props. 1 and 2 are correct. To match them, collapse the high cells of W first (§2 there). **Wrong:** "The same for the low cores" in §1. Their constructor is lax, so the argument does not apply. The Remark's last term is covered only at k = 2, or when the (k − 1)-core is itself globe-generated. The pullback formula in §3 Step 2 is wrong, and a repair is given. The reduction to (SEG) holds.

**Density at W**, (D)_W: a mono v : J → W through which every groupoid-parametrised globe of W lifts, points included, is an equivalence. This is the detection form of (D) in `groupoid-core.md` §1.8. r6 lists it as open from items 1–8.

## 0. Outcome

1. If r6's candidate term T has the k-core's lifting rule at a W whose cells at every level ≥ k are invertible, then (D)_W holds (§1). So a yes to r6's main question at k = 2 already proves density for every (∞,1)-category, and a yes for all k proves it for every (∞,n)-category, n finite.
2. Conversely, if t : T → Y is monic and passes H_k, density gives the lifting rule in one step (§2). The boundary comparisons and the gluing step are not needed.
3. No new term escapes 1 by being generated from globes. This includes the term I set out to try: points Core(Y), arrows from the (k−1)-core of the homs, and kernel pairs contracted (§1, Remark).
4. Density for (∞,n)-categories reduces to one statement about a single arrow, (SEG) (§3, sketch).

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

**The same for the low cores.** With S = {1, …, d} the argument gives (D)_W for every W whose cells at levels 1 to d are invertible. So the sketch of `low-cores-higher-cuts.md` implies density for those W. This fits r6's remark that decorations in degrees ≥ 2 are excluded by pseudo base change alone. What is left for k ≥ 2 is non-invertible arrows. It is also a test for that sketch: a structure of items 1–8 with a W groupoidal at level 1 where density fails would refute it.

## 2. Density gives the lifting rule

**Proposition 2.** Suppose t : T → Y is monic and passes H_k, and (D)_W holds. Then every h : W → Y that passes H_k factors through t, essentially uniquely.

*Proof.* Let M := T ×_Y W → W, a mono. Let g be a groupoid-parametrised globe of W. Then h g passes H_k, so it is a point of A₀ and factors through T. So g lifts to M. By (D)_W, M → W is an equivalence, which gives the factorisation. It is unique because t is monic. ∎

What stays separate is "t passes H_k" (the closure step, `reviews/k-core-closure-check-2026-12-22.md` §3 and its k = 2 check) and "t is monic". For the second, at every k, I expect Hom_T(q x, q y) ≃ K(x, y), with K the (k−1)-core of the hom of Y, by interleaving Hom_{X_n} → K → Hom_{X_{n+1}} as in `truncation-descent-derivation.md`. That is not written out.

## 3. Towards density [sketch]

**Step 1: to full faithfulness.** For W an (∞,n)-category, use induction on n. For groupoid points x, y of J, Hom_J(x, y) → Hom_W(v x, v y) is a mono through which all globes lift, so it is an equivalence by the case n − 1. Then [I, J] → J² ×_{W²} [I, W] is an equivalence: it is a map of fibrations in each variable, and Lemmas D⁺ and D⁻ (`rule-replacements.md` B.2) reduce it to groupoid points. So what remains is:

> **(EF)** If v : J → W is fully faithful and every groupoid point of W lifts, then v is an equivalence.

This induction does not reach objects with non-invertible cells at every level.

**Step 2: a fibration that would force a map W → J.** This turns r6's walking triangle into an argument. Let E_W := s ↓ ΣW, the free cocartesian fibration on s : ⊤ → ΣW. Its fibres are ⊤ and W.
- For an object X let X^◁ → I be X × I with the end at 0 collapsed. Then maps A → X^◁ correspond to a map A → I together with a map A₁ → X, where A₁ is the fibre over 1. *Existence:* the pullback of [I, I] → I along A → I is A ⊔_{A₁} (A₁ × I). This holds because pushouts of cocartesian fibrations over I, built as a fibration over I × (the span shape) and then localised (item 8), are stable under every base change. Now compose with the diagonal section. *Uniqueness:* use the connection min on X^◁.
- Put E := E_W ×_{W^◁} J^◁. It is fully faithful over E_W, with fibres ⊤ and J.
- *(CF-hom), (CF-wh)* for E → ΣW are pulled back from E_W, since E → E_W is fully faithful.
- *If (CF-1) also holds*, E is a cocartesian fibration. Its restriction along W ⊗ I → ΣW has a transition W → J. The map E → E_W preserves cocartesian arrows, so W → J → W is the transition of E_W, which is the identity. So v has a section and is an equivalence.

**Step 3: the gap.** (CF-1) asks that the target of the cocartesian lift in E_W, taken at a pseudo arrow of ΣW starting in E, lies in E. For pseudo arrows from s to t it does: these form Core(W), whose map to W lifts to J. For the identities at t it does trivially. What is missing is the mixed case, where the source moves from s to t:

> **(SEG)** Let A → I be a map and k : A → W. If k lifts to J on the fibres A₀ and A₁, then it lifts to J. Here v : J → W is fully faithful, and A₀ may be assumed groupoidal.

In the ambient this holds, because A is glued from A₀, A₁ and the arrows between them. I do not have that gluing from items 1–8 for an arbitrary A → I. The base changes that are known to preserve colimits decompose A into pieces that contain A again.

(SEG) is the case of (EF) where W has a map to one arrow and J is all of it over both ends. So (EF) and (SEG) are equivalent, given Step 2.

**What I tried and what fails.** Showing directly that v is a cocartesian fibration is circular: it asks for lifts of families A × I → W with A arbitrary. Structures in which only arrows are decorated do not refute (EF): the walking triangle excludes them, because a lax transition W → J sees the decoration. So I have neither a proof nor a countermodel.

## 4. Owners

- An independent check of §§1–3: requested through the coordinator.
- r6's lead question: "Get the groupoid core by comprehension" (S64(c⁗)(ix)).
- (SEG), and the write-up of Hom_T in §2: this note's thread, "Verify coherence for homwise Steiner diagrams".
