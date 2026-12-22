# Check of `theorem-r-proof.md`: BREP with an open body, every dimension, general Φ, (Core_J)

*2026-12-22, ledger E11 (and E30). By "Review the Rocq port", at the coordinator's request. Text: main after PR 2277 (the version with Lemma 2.3 and P6′), read line by line. By hand, argument level.*

## Verdict

**The method is right, and I found no step that can't be repaired. The proof is not complete as written.** There are two wrong steps (T1, T2), one missing step for cell bodies (T3), and the statement claims more than is proved (T4, T5). T1 and T2 have short repairs, given below. With T1–T3 applied, Theorem R holds at argument level for bodies built from the formers of §4, in C and in the coinductively complete model. For the gluing Gl, and for bodies that contain (CYL-ind), more is owed.

| Question asked | Answer |
|---|---|
| Do fibrations lift equivalences, in the model used? | **Yes, and Lemma 2.3 is a correct proof.** It is standard in every model category (§1) |
| Does the walking equivalence exist in every model, C included? | **Yes.** H6 joins two statements. The one that (Core_J) needs holds in every model. The one that fails in C concerns only `inv` cells from towers, and only (CYL-ind) and (S-conj) use it (T6) |
| Bodies with FULL or SUB | **Covered**, relative to row 10's existence input (§3) |
| Bodies with BREP or DESC inside | **Covered.** The recursion is on terms, at all shapes at once |
| Bodies with (CYL-ind) inside | **Not covered.** There is no package for ind. One is given in T4 |
| General Φ | **The argument has a gap at the arrows of Φ** (T1). The repair makes the proof shorter |

## 1. The cited facts

**Lifting equivalences (Lemma 2.3): correct.**
- SM7 makes Map(R, A) → Map(R₀, A) ×_{Map(R₀, B)} Map(R, B) a Kan fibration, and a path lifts from its start.
- A published form that needs no simplicial structure is Hirschhorn, *Model Categories and Their Localizations*, Prop. 7.3.11 and Cor. 7.3.12(2) (read in the text): for A cofibrant and k : X → Y a fibration, if kf ≃ g then f ≃ f′ with kf′ = g. Used in the category of objects under R₀, where R is cofibrant because R₀ → R is a cofibration, it is the relative statement.
- What the use needs as well is that a path in Map(R, Y_J) is an equivalence of the tuples in 𝒱^J. That is completeness of 𝒱, and it holds because fibrant objects of 𝓜_or are nerves of complete oriented categories. One line should say it.
- *Small point.* Hirschhorn's Thm 4.1.1 is for left proper **cellular** model categories. For a combinatorial one, cite Lurie, HTT Prop. A.3.7.3 instead.

**The withdrawn pin (PR 2273) was also wrong for a second reason.** It took J's nerve with every 1-simplex marked. In marked simplicial sets a marked 1-simplex is an equivalence. So that power presents diagrams in which every arrow is invertible, and for Λ it is a path object and not the spans. This should not come back. Marking the arrows is right for 𝔼 and wrong for Λ.

**H2(b) needn't be assumed.** Let C ⊠ J be the oriented category with objects Ob C × Ob J and homs C(a, a′) × J(j, j′), for J an ordinary category. It is defined because sets, and spaces, act centrally on (∞Cat, Gray). It preserves colimits in C, so it has a right adjoint 𝒱 ↦ 𝒱^{(J)}, functorial in J, and (𝒱^{(J)})^{(K)} ≃ 𝒱^{(J×K)} follows from (C ⊠ K) ⊠ J ≃ C ⊠ (J × K). [sketch] A map D ⊠ [1] → 𝒱 is a pseudo-natural transformation, because the arrow of J commutes with the cells of D strictly.

**Wording.** 𝓜_or presents *oriented* categories (enriched in ∞Cat with the lax Gray tensor), not (∞,ω)-categories (`models-comparison-extensions.md` §B.2).

**Checked and right:** Lemma 1.1; the slices in Lemma 1.2; Lemma 2.1 by rectification and Reedy replacement; Lemma 2.2; Lemma S, including the boundary step and the degenerate case; P1–P4; Lemma 4.6; (E), (I) and (S).

## 2. Findings

### T1. Φ is not a functor on strong morphisms (H4, P5, P7, §5 steps 2 and 5)

H4 takes Φ to be a functor of the model, on strong morphisms, and π_σ is defined as Φ_J(rec_σ) ∘ λ. A cone target's *objects* are `lim` over Δ. Its *arrows* are arbitrary terms over Γ, Δ (spec §9.3: "every object in θ is `lim` over Δ"). The spec says that on arrows the action needs "their naturality along h, which is derived for cones that factor through a leg". That is not functoriality, and Lemma P does not give it: it is about the grammar of sources and targets. So Φ_J(rec_σ) is not defined yet at a Φ with a general arrow. This is the difference between Φ = X_i and general Φ.

There is a second gap in the same place. Step 2 says that the span Φ_{J×Λ}(G) "has legs Φ(l) and Φ(ρ)". The value at the apex r is not a restriction along a face, so it is not the chosen Φ_J(G_r), and the legs are not the chosen maps Φ(l), Φ(ρ). A comparison is needed, and none is chosen.

**Repair.** Define the leg by the graph. The arrows of θ are proper subterms of ∀Δ.Φ, so they have values at J × Λ by the induction hypothesis. Let G := Gr(rec_σ) and read Φ_{J×Λ}(G) as a span of the limits, with legs a₋ to Φ_J(μ) and a₊ to Φ_J(σ).
- a₋ is an equivalence: on each object of θ it is the action of the equivalence l, and limits are pointwise at r.
- Put **π_σ := a₊ ∘ a₋⁻¹ ∘ λ.**
- β: with ν the body at G, and χ : λ ∘ f ≅ ν_{e⁻},

  π_σ ∘ f = a₊ a₋⁻¹ λ f ≅ a₊ a₋⁻¹ ν_{e⁻} ≅ a₊ ν_r ≅ ν_{e⁺} = ⟦c⟧(γ, σ).

- At Φ = X_i this is ρ ∘ l⁻¹ ≅ rec_σ, so nothing changes there.

Neither functoriality of Φ nor a comparison of legs is used. For u and w (P7), replace "Φ_J of a path" by the value of θ at the (J × Λ × 𝔼)-point that the path gives, using §7's shapes. The path must be *part of the solution*. As a predicate on the cell alone ("the cell is of the form Φ_J(p)·λ") the solution space need not be contractible.

### T2. P6′: the reading of constant data is not fixed by the root rule

§4.6 and §5 step 2 say that at p*V, with p : J × Λ → J, "the root rule of Lemma S" gives the identity span. It doesn't. P6′ is a package over J with data D(J) = maps of Y_{J×Λ}. Its projections are those of J. The projection p deletes the Λ factor, which is not a direction of the index. So p*V can be non-degenerate in D(J), and its chosen reading can be any span W ← W_r → W of equivalences. The composite ι₊ ∘ ι₋⁻¹ is then an unspecified self-equivalence of W, and β is off by it. This is the problem of the first review again.

**Repair.** Let D′(J) ⊂ D(J) be the data of the form p*V. V is determined, as a restriction to e⁻. D′ is closed under the faces and projections of J. On D′ choose the identity span, which is a solution. The *relative version* of Lemma S extends this section to D. Then ι₋ = ι₊ = 1_W by choice.

**Two more points on P6 and P6′.**
- *Where solutions live.* A package's solutions are maps into Y_J. A graph is a map into Y_{J×Λ}, with both Λ-ends prescribed, so P6 is not a package as defined. Allow packages with values in any Reedy fibrant □-diagram Z_•, relative to prescribed restrictions. For Z_J := Y_{J×Λ}, the map to the boundary data is a fibration, because (∂J × Λ) ∪ (J × {e⁻, e⁺}) is a union of faces of J × Λ. The proof of Lemma S is unchanged.
- *What a reading is.* "Spans that exhibit g", as a predicate, gives the spans equivalent to g, which is not a contractible space. The equivalence between g and the span has to be part of the solution. Then the space is the fibre of an equivalence, as the text says.

### T3. Cell bodies: the boundary of β is not automatic (§5 step 6)

"Steps 1–5 apply verbatim" is not enough at k ≥ 1. For α : π_{X,Δ} ∘ f ⇒ π_{X,Δ} ∘ g, the kernel's β compares Λ(α) ▹ π_σ with α[σ], and both go from π_σ ∘ f to π_σ ∘ g *on the nose*. The composite of step 5 has on its boundary the same composite for the bodies π_{X,Δ} ∘ f and π_{X,Δ} ∘ g. That is a self-equivalence of π_σ ∘ f, not the identity.

**Repair.** Show that this loop is trivial. The body π_{X,Δ} at the graph G is the leg at G, so it comes from rec_G : p*μ → G in Mod_{J×Λ}. Its parts at e⁻, r and e⁺ are maps μ → μ, μ → G_r and μ → σ that are compatible with l and ρ. So the loop is the image of a loop at rec_σ in Map_Mod(μ, σ), which is contractible. The null-homotopies form a contractible space, so they are a package, and by induction on k they are chosen compatibly on ∂Dᵏ. At general Φ the image is taken through θ at J × Λ × 𝔼, as in T1.

### T4. "Every term t": formers with no package

§5 defines ⟦t⟧ by "a head of package h". These heads have no package: **ind and comp of (CYL-ind)**, conj, (S-∀) and the other evidence forms, certificates, (G-abs), (LOC-fib), (FIB-tr), the Trunc fillers, (GRPD-intro-rel), and opaque definitions. Most are routine. The fillers, (LOC-fib) and (FIB-tr) are unique up to contractible choice (§44.3 (b)), and opaque definitions are their bodies. Two are not routine.

**ind.** A mentions δ′, c and q, so ind binds. Package P10, over □_𝔼:
- *Data:* (δ′, c, q) read as a (J × 𝔼)-point ĉ of Π from δ to δ′; the family of values of A over the shapes; the base d.
- *Solutions:* a section a of the type ⟦A⟧(ĉ) over J × 𝔼, with a = d at the first end. The value of ind is a at the second end.
- *(S-contr):* evaluation at the first end is an equivalence, by H6, for sections as well.
- *comp:* at ĉ = (1, refl) the type ⟦A⟧(ĉ) is constant, and a is a path from d to ind.
- *Reading c as ĉ:* the extensions of an equivalence with its inverse data to 𝔼 form a contractible space. This is the only place where the cells of c have to be equivalences of the model.

This gives the diagram case of ind (§46.3 step 5) as an instance, with (E) and (I) strict.

**(G-abs)** turns a body at a point variable g of a groupoid G into a map out of G. Values at points are not enough. It needs the body on paths of G, so it needs §7's shapes too. A map of cubical sets with faces and projections has a realization, so values at all 𝔼ⁿ do give a map of spaces.

**Consequence.** Prove the theorem over □_𝔼 from the start, instead of over □ first and then again in §7. T1's u and w, ind and (G-abs) all need it, and by T6 it costs nothing.

### T5. The gluing Gl

§0 allows 𝒱 = Gl^J, but the hypotheses are stated for a presentable 𝒱^J. Gl is the comma of 𝒱 along G = 𝓕̂(⊤, –), and its syntactic component ranges over the closed objects of the syntax. So it isn't presentable, and H5's reason (Adámek–Rosický in 𝒱^J) does not apply to it.
- *What is needed:* H3 and H5 for Gl^J. The route is componentwise: J-diagrams of syntactic objects on one side, displayed initial models over them on the other (§§34.7–34.10). At a non-constant J the syntactic part uses the kernel's own INIT and limits at the apexes, as in §26.2 and `parametricity.md` §6.4.
- *Status:* a sketch in `kernel-soundness.md`, not covered by this proof. The note should say that Theorem R for Gl is relative to it. (CYL-ind) with tower evidence, C5⁺ and conservativity use Gl, so they inherit this.

Lemmas 1.2 and 1.3 are fine in Gl. The cubes are finite, so Ran and the constant diagrams need only finite limits and colimits.

### T6. H6 says two things

- **H6a.** There is an interval 𝔼, contractible with two objects, with evaluation 𝒱^{(𝔼)} → 𝒱 an equivalence. This holds in **every** model, C included: 𝔼 is equivalent to a point.
- **H6b.** Every `inv` cell of the interpretation extends to 𝔼. This holds in the coinductively complete model and in Gl. In C it holds for cells whose evidence uses no tower.

Theorem 7.1 needs only H6a. So **(Core_J) holds in C without restriction**: it is about genuine paths of parameters. H6b is needed where an `inv` cylinder is *read as* a path, i.e. in P10 (ind) and conj. §8 item 3 and the row in §9 should be changed: they restrict (Core_J) in C for no reason.

### T7. Smaller points

- *Lemma 1.2, INIT with bases.* When Δ has sorts over a base B, or targets that contain a parameter, Ran_U N is not a Δ(γ)-model at j ∉ U, because it has no map to B(j). Use the relative form Ran_U N ×_{Ran_U(B|_U)} B. It is still right adjoint to restriction, and targets preserve limits over their base. In Lemma 1.3 nothing changes, since lim_Λ p*B = B.
- *H4 at cell entries.* The boundaries of a cell entry of Δ are terms. The graph lemma needs them to act on strong morphisms along the telescope. The note should say that the spec's clause for cell entries gives this, and cite it.
- *Proof-relevant evidence at ∀-clauses* is a natural section (`cyl-ind-final-text-check-2026-12-22.md` §4). Over □_𝔼 this is automatic if evidence is a presheaf value like any other. Towers are infinite, so their package is chosen level by level, as for (DES).

## 3. FULL, SUB, DESC and nesting

- *FULL.* The test on all of j/J is right: j/J is an end face, and a point at j extends to it uniquely up to contractible choice. At an 𝔼 factor the test does not depend on the end, because marks are invariant.
- *SUB.* Right.
- *Existence.* (E_FULL) and (E_SUB) in 𝒱^J are row 10's input, as §8 item 5 says. In C they are §§29–30.
- *DESC.* P9 is right, given that row 12 is an equivalence natural in base change.
- *Nesting.* An inner β at J × Λ reads its body at J × Λ × Λ. The body is a proper subterm, and terms are treated at all shapes at once, so the recursion is well founded. The arrows of Φ, FULL's bodies and ind's A are proper subterms too.

## 4. What rests on it

- *BREP under substitution, in C and in the coinductive model:* argued, after T1–T3.
- *(CYL-ind):* argued in the coinductive model after P10. With tower evidence in the gluing it also needs T5. The verdict of `cyl-ind-final-text-check-2026-12-22.md` stands with this precision: its remaining hypothesis is Theorem R in Gl^J, which this proof does not yet give.

## 5. Open items

| Item | Owner |
|---|---|
| T1–T4, T6, T7 and the wording points of §1 | "Review the conservativity reduction proof" (author, E11) |
| T5: H3 and H5 for Gl^J written out | "Prove the whole kernel sound" |
| A second reading after the repairs, of P10 and T1 above all | the coordinator to assign |
