# Check of the partial response to `invertibility-cores-definability-r5`

2026-12-22, thread "Extend classifiers and fibration colimits", at the coordinator's request. It is independent of the filing thread, "Get the groupoid core by comprehension". I checked the three response files (`-analysis.md`, `-low-cuts.md`, `-two-core.md`, now in `conjectures/outbox/`) against the prompt `conjectures/answered/invertibility-cores-definability-r5-prompt-2026-12-22.md`, reading item 7 as the prompt states it.

**Verdict.**
- The detection proposition (analysis §2) holds at argument level. It needs two readings of item 7 that the prompt leaves implicit, R1 and R2 below.
- The conditional low-cut theorem holds at argument level. Its four hypotheses hold in the ambient. Its real content is narrower than its statement suggests, though. (D) and (F) together make the low core exist *externally*, and the theorem then says that the finite algebra is sound whenever that external core exists and (B) holds.
- The 2-core note's witness test and colimit closure hold. (E) holds in the ambient. Nothing in it yields a term, as the response itself says.
- The main question stays open: neither a derivation in every interpretation nor a countermodel is given.

## 1. Detection proposition (analysis §2)

**Statement.** Let v : V → W be any map through which every groupoid-parametrised globe of W lifts. Let a : E → F be any map over W between cocartesian fibrations, with no preservation condition. If a|_V is an equivalence, then a is an equivalence.

**P := (W ⊗ I) ⊔_{V⊗I} V → W is an equivalence: holds.** Map(P, Z) is the fibre product Map(W⊗I, Z) ×_{Map(V⊗I,Z)} Map(V, Z). The map Map(V, Z) → Map(V⊗I, Z) is monic, because V ⊗ I → V × I → V is a composite of two localisations: item 3, then item 6 together with collapse I^inv ≃ ⊤ at m = 1. So Map(P, Z) is the union of the components of the cylinders b that are constant on V. Such a b is constant:
- Its mixed cells are invertible. The test lifts the **universal** k-globe Core([Dᵏ, W]) ⊗ Dᵏ → W, which is itself groupoid-parametrised. That covers the whole family at once, not only individual globes, and on the lift b factors through the projection.
- So b extends to W × I by item 3.
- Item 6 for an arbitrary X then extends it to W × I^inv ≃ W, using the point tests.

Yoneda on the mapping spaces gives P ≃ W. In the prompt's language "universal property" means mapping spaces with invertible cells, so this suffices.

**Gluing with a non-preserving transition: holds, given R1 and R2.**
- W ⊗ I is the lax colimit of 1_W over one arrow. Item 7 allows any map E → F as the transition of a lax arrow, so G glues.
- Over V ⊗ I the restricted family is (E|_V, F|_V, a|_V). It is equivalent, by (1, a|_V) with identity comparison, to the constant family. Equivalences are cocartesian, so the map clause applies.
- G and E|_V then glue over the span W⊗I ← V⊗I → V, whose arrows are pseudo. The glued fibration lives over P ≃ W. Its restriction along the leg W⊗I → P → W, which is the projection, is G.
- An equivalence of families between (E, F, a) and (K, K, 1) gives a ≅ θ₁⁻¹θ₀, so a is an equivalence.

Two readings are used that the prompt does not state:
- **R1 (restriction along a map of presentations).** The restriction of G along v ⊗ I : V⊗I → W⊗I has family (E|_V, F|_V, a|_V). This needs restriction-to-families to be natural for maps of diagrams, not only for a fixed presentation. Equivalently, the transition of a restricted fibration is its transport, and transport is stable under base change. The response says "ordinary change of base of transport", which is this reading.
- **R2 (constant families).** The family of a pullback proj*K along X ⊗ I → X is (K, K, 1). The proof uses this twice.

Both are true in the ambient and are the natural intent of the "three readings" in item 7. If the prompt is revised, they should be written into item 7. Without them the proof has a gap at exactly these two steps.

The corollary with F = 1_W is the prompt's gluing lemma, and this proof is a cleaner form of it. Analysis §3, the extension to W × I over R = (W⊗I) ⊔_{V⊗I} (V × I) using positive globes only, holds by the same argument. §4's remark is right: the proposition does not by itself detect monos that are not fibrations.

**Consistency check.** I looked for a clash with the known density failure at (BʳN)^♯ in M_{≥1} and found none. The proposition needs E → W to be a fibration, and the wide sub-object there is not claimed to be one.

## 2. Conditional low-cut theorem (low-cuts note)

**The argument (§§1, 3–6): holds at argument level.**
- *§1 (transport along a j-globe).* It is the graph transition on (G ⊗ D^{j−1}) ⊗ I, and it uses R1.
- *§3 (restriction lemma).* The lifts over the cells that h inverts are universal over equivalences, hence invertible, hence inside R. Hom levels above r are unchanged, because R is a low core. Depth r uses (B). The counit argument is correct at sketch level.
- *§4 (closure under finite pseudo colimits).* The full sub-object of W on the two (−2)-tests receives every leg and hence is W. The transported section shows that t_c(e) factors through R. At d = 1 this means it lands in U. At d > 1 the principal (d−1)-cell is invertible in R, hence in E. (T) then makes c invertible. Lower levels come from the induction hypothesis.
- *§6.* q is terminal among passing maps, so q is monic with the lifting rule: for f : T → Q, q f passes, so the fibre of Map(T, Q) → Map(T, Y) over it is contractible. Q is a model of the cut-d signature: the evaluation lifts because the globe image is sound, and the boundary operation exists by (B) at r = d. Initiality at the invertible level then gives C → Q over Y, so C is sound.

**What the theorem really says.** §6 builds Q, the colimit in the slice of all passing dense probes, and shows that it is a passing mono with the lifting rule. That object *is* the low core, constructed externally. So the logical shape is:

  (T) + (B) + §4  ⟹  closure under finite pseudo colimits;
  + (D) + (F)  ⟹  the low core exists externally;
  + (B)  ⟹  the finite algebra C is sound, and the prompt's reduction gives its lifting rule.

The last step needs only some passing mono Q that models the signature. So the sharpest consequence is: **in any interpretation where the p-low core exists externally as a mono with the lifting rule and (B) holds, the specific finite term T_p (through C) is sound and has the rule.** A countermodel to low-core definability must therefore either lack the low core even externally or violate (B). That is a real restriction on countermodels, and the filing should record it in this form. (T) is needed only to get the external core from (D) and (F), and §5 shows that at d = 1 (B) reduces to (T) plus fullness.

**Do (T), (B), (D), (F) hold in the intended semantics?** In the ambient, the coinductive (∞,ω)-categories, yes:
- **(T)** Take E := G ×_Y [I, Y] → Y, the target projection, with a as source parameter. This is the free cocartesian fibration Env(a). It uses the arrow object whose codomain projection is GH-cocartesian, i.e. the orientation of DJ-cocart_L and spec §9.2, *not* the pseudo arrow object, whose codomain projection is only 1-cocartesian above dimension 1 (`universe-classifiers-higher.md` §11.1). Take U to be the full sub-object on equivalences and e the identities.
  - Transport along c is postcomposition, so t_c(e) is c read as a D^{j−1}-family in Hom(a, b).
  - At j = 1 it is in U iff c is invertible.
  - At j > 1, the cell is vertical. A vertical cell invertible in E is invertible in the fibre, since the inverse lies over an identity and the fibre is a homotopy pullback. In Hom(a, b), the (j−1)-cell is invertible iff the j-cell is.
  - The response's sketch of (T) is right. One correction: it needs the GH-cocartesian arrow object.
- **(B)** K ⊗ D^r is a colimit of D^m ⊗ D^r over the globes of K, by density and cocontinuity of ⊗. In a Steiner tensor of globes the cells of dimension ≤ r are composites of atoms of dimension ≤ r. An atom meeting the top of D^r has dimension ≤ r only at a vertex of the first factor. L_r is closed under colimits in the ambient, because the low core exists and maps into a mono glue. So (B) holds. Fullness of item 4's sub-objects on homs also holds.
- **(D)** The coinductive Cat_ω is presentable, with dense generator Θ (or the globes). The citation is owed: Gepner–Heine 2510.10504, or Loubaton's localisation description.
- **(F)** In the ambient L_d is closed under all colimits, for the same reason as in (B). This makes (F) trivial there, so it is a strong hypothesis elsewhere. The sufficient condition "tests by compact shapes" fails as stated, because the tests quantify over all groupoidal G. It holds only if invertibility of a G-parametrised cell can be tested at the points of G, and item 6 gives that only for level-1 arrows of X × I.

In the decorated structures of the prompt (M_{≥1}, one-sided tensor structures), (D) is plausible and (B) concerns invertible cells of the underlying tensor, so it is plausible too. (T) needs Env(a) to pass the bare criterion there, which is part of the open sketch that M_{≥1} interprets item 7. (F) is the hypothesis that carries the weight: a model without a low core is exactly one where it must fail. So the conditional theorem does not exclude the expected kind of countermodel. It locates it.

**Smaller points.**
- §2's alternative to (F), "graph-rule descent for all small pseudo colimits", is an infinitary strengthening of item 7. Item 7 is finite, so this is an added rule, not a reading.
- §7's remark that the method gives no high-cut rule is right: the induction needs a lower cut on U.

## 3. The 2-core note

**§1, the witness test: holds.**
- The fibre X ×_W L_a(h) is groupoidal. The fibre of the cartesian Y^I over a pair of points is the core of the hom, because naturality squares in a cartesian product are invertible.
- The section is built by gluing a map of families. Sections between groupoidal objects are preserving, since every arrow there is invertible and so cocartesian. The map clause then applies.
- The final cancellation is right for n ≥ 2, and the response correctly notes that it fails at n = 1. The naturality cell at the principal cell θ gives σ_y ∗ F(θ) ≅ h w(θ) ∗ σ_x up to invertible face comparisons. F(θ) is invertible because F factors through G, so the left side is invertible. Whiskering by the equivalence σ_x reflects invertibility, so h w(θ) is invertible. At n = 1 the component σ_y would have to be invertible, and nothing gives that.

**§2, (E): holds in the ambient.** Equivalences in the cartesian functor object [I, Y]^♮ = Y^I are detected pointwise at the objects of I, because the mixed cells of a product are already invertible. This is the cartesian case of the arrow test (`dj-over-l.md` §16.8), which is in house modulo Lemma A. So (E) is derivable in house along that route, even without the clause "its source endpoint factors through a groupoid". The response keeps (E) as a hypothesis above dimension 1. That is the right call for arbitrary interpretations, where item 6 does not supply the pointwise test in higher dimensions. Given (E) and H(h), L_a(h) → W passes the bare criterion with every arrow universal, at sketch level.

**§3, closure under finite pseudo colimits: holds.** The map u : P → L_a(h) comes from pseudo base change along the fibration P → W, by DESC-univ, and the mapping-out property. The rest is the §4 argument of the low-cut note. With (D) and (F) for H, the colimit of passing probes is an external 2-core. As in §2 above, this is the shape "if the 2-core exists externally …". The note gives **no term**, and it cannot by limit-type means, since the prompt's walking-adjunction result already shows that. The note says this itself.

## 4. For the filing

- The response is partial. The main question is open for both families.
- Record the detection proposition as a lemma from item 7, under readings R1 and R2. It strengthens the prompt's gluing lemma to arbitrary maps between fibrations.
- Record the low-cut theorem in the sharper form of §2 above: the finite low-cut term is sound and has the rule in every interpretation where the low core exists externally and (B) holds. The open case is then models without an external low core, or models where (B) fails.
- If there is a round 6, it should lead with the low cuts. The question is whether item 7, which is finite, forces the external low core, i.e. (F) or its consequence, or whether there is an interpretation of items 1–7 with no external low core. R1 and R2 should be stated in item 7, and (T) should name the arrow object with GH-cocartesian codomain.
