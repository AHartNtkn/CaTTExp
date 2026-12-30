# Check of `g-abs-and-proof-relevant-schemes.md` §§2–5: the germ relation that separates (G-abs)

*2026-12-23. Checker: "Find unbiased rules for the kernel", who did not write the note or the models it uses. Object: `conjectures/answered/g-abs-and-proof-relevant-schemes.md` at commit 9a6863d2. By hand, argument level. §7 there was not checked; §5 below uses its Lemma.*

## 0. Verdict

**§§2–5 hold, relative to Theorem R, with one repair (R1) and two precisions (R2, R3).** The input that the author asks to have audited is true: Theorem R interprets a binder on its semantic data and not on its syntax.

**Scope.** The hypothesis P has a declared mark that carries data. Since 2026-12-23 (S97) such marks are not in the kernel but in the extension of `archive/declared-marks-extension.md`. So:

| Kernel | What the note shows |
|---|---|
| with declared, uncertified marks | (G-abs)₀ with β does not follow from the other rules |
| the present kernel (seven fixed marks, all properties) | **nothing** (§4) |
| the kernel without marks (t ≡ u) | **nothing** (§4) |

No relation of this kind can separate (G-abs) in the last two (Proposition 1). In the other direction, part of (G-abs) can be derived there and in the extension: the case of families of sets (Proposition 2). The note's counterexample is a family in a 1-type, so the two results meet.

## 1. The audited input: factorization through the record

*What is asked.* For a fixed BREP pattern, the interpretation at a parameter point γ must be a function of the values of its parts: the objects, the boundaries, the arrows in limit diagrams, the base parts and the body, each as a section over the models of the preceding telescope at all shapes. It must be natural, and defined on all such records and not only on those that come from terms.

*It holds, by the form of the proof of Theorem R.*
- **Values only.** §5 of `theorem-r-proof.md`, "Definition": a binder's datum contains the body family (f : J′ → J, δ over f*γ) ↦ ⟦c⟧(f*γ, δ), over all shapes J′ → J. The clause (S) is proved from this: the datum of t[σ] at γ is literally that of t at ⟦σ⟧γ, "because data contain only values". This family is an element of the strict dependent product over the presheaf of models, which is the slot Π_p Z of the note.
- **All records.** A package is a presheaf of data D_h with a section s_h : D_h → Sol_h (Lemma S). It is chosen for all data at once, with no reference to terms. So ⟦–⟧ at the pattern is γ ↦ record ↦ s_h(record).
- **Graphs are included.** The proof evaluates the body at (p*γ, Gr(rec_σ)), at the graphs Gr_n on Λⁿ, and along paths (§§4.5–4.7). These are values of the section at shapes over J, so the record contains them. No functoriality of Φ is assumed anywhere (repair T1), so none has to be recorded.
- **Every positive record is admissible.** P4 needs an initial model for a record that is not syntactic. H4 asks that sources and targets act on strong maps and are accessible. The actions come from the formers in the pattern. What the record adds freely are the arrows inside limits, boundaries and base cells. These are natural transformations between accessible functors: a section over all shapes acts on graphs, and coherently on composites by the packages Gr_n. A condition or a limit built from them is again accessible, and targets still preserve limits. So the initial model exists. The base part has to be in the record, as the note says.

## 2. Repairs and precisions

**R1. The space direction needs simplices, not 𝔼-cubes.** The note works with presheaves of *spaces* on the Λ-shapes and forms products K × T_n and pullbacks K ×_A E there. Theorem R gives presheaves of *sets* on cubes Λᵐ × 𝔼ⁿ, with no diagonals or connections. Paths are recorded by the 𝔼 directions. But the cartesian product of such cubical sets does not have the right homotopy type (the product of two intervals is not contractible). So "K × T_n" cannot be read off the cubes.
*Repair.* Use the shapes Λᵐ × 𝔼ⁿ × 𝔼[k], where 𝔼[k] is the contractible groupoid on k + 1 points, with the maps of Δ in k.
- The shape category is a product of Eilenberg–Zilber categories, so Lemma 1.1 holds.
- Every 𝔼[j] → 𝔼[k] induces an equivalence of diagram categories, so Lemmas 1.2 and 1.3 and all packages go through with the proofs as written.
- Then D_h and Y_• are simplicial presheaves on the cubes, Reedy fibrant, and s_h is a map between them. A space T_n is a simplicial set, constant in the cube directions, and products are right.
- Slots are strict sections of fibrations over presheaves in which every object is cofibrant, so they compute the homotopy-invariant dependent products.

With R1 the third sentence of §2's second bullet ("including paths of such families") is a consequence of Theorem R, and not an extra assumption.

**R2. FULL.** In Theorem R the datum of FULL contains the body's values (P8). The note uses that the output depends only on L and on the subobject of points that pass. That is true: the package is pulled back from the one whose datum is the predicate, both have contractible solutions, and Lemma S says that two sections are joined. It should be said, since a body of FULL is a family over points and is never displayed.

**R3. The other rules with a generic point or object.** The relation needs that each of them concludes a property, or gives data that a property determines. I went through the sheet: (GLB), (MIX-intro), (tr-lift), (tr-cc), (GRPD-intro) and the ∀-clauses of `ps`, `cocart`, `cart`, `dist`, `dist-pres` and `cc` all do. BREP's apex is not a binder over points. The projections of the hom clause of `cocart` at a pair of points are data that vary with the pair, but they are an operation on (p, x, y) in the subobject where p is `cocart`, so they lift by D. No rule was missed.

## 3. The remaining steps

- **The gluing.** U preserves finite limits (filtered colimit of representable functors), and c is split by the basepoint. The diagonal D preserves finite limits.
- **(3), the dependent product.** The fibre over a given ordinary family is computed correctly on both sides. The pulled-back test is yK_a because y preserves pullbacks, and it is representable on connected tests exactly under (2). The case where Z → E is a property is right.
- **(2) for model telescopes.** Right. Every element restricts to a vertex. At a vertex the map to the base model has a graph over the constant shape. The base models form a section over K, and K is connected. The base model is a model of the record because the record contains the base part. Prefixes compose.
- **For a groupoid point,** (2) fails when G is not connected, and this is where the example lives. A map ⊤ → p*G of diagrams over Λ is a path in G, since squares of strong maps are invertible.
- **Evidence.** Taking the ∀-clause as the dependent product in the gluing, and not as the diagonal of the ordinary one, is the natural reading of Theorem 9.5′, item 3′. P satisfies (SCH), its ∀-clause needs no introduction rule, and (S-coh₁) does not apply to it, since it has a ∀-clause.
- **The example.** The evidence is a map T₀ × G → G. Its displayed lift exists because the tests are connected, so each lands in one summand and may use its own tail. A term f gives a point of Map(G, G) that is constant on one tail T_n. The ordinary value of b joins the constant loop at f(g_i), for i ≥ n, to the generating loop at a, which is not freely null. The contradiction is right. It uses the ordinary component of b only, as the note stresses.
- **A cross-check.** Suppose the target were a set. Then T_n → Map(G, G) is constant already, and the relation shows nothing. Proposition 2 derives that case, so the relation is not too strong.

What the result rests on: Theorem R in D with its hypotheses, and Theorem 9.5′ for the extension.

## 4. Properties only, and t ≡ u

> **Proposition 1.** Let every type of a kernel be an ordinary cell type, a path type, or a property over ordinary data. Then in any gluing of the form of §3 (a finite-limit preserving U, a split comparison c : y → U, ordinary types read as diagonals) every context is diagonal, every term lifts, and (G-abs) holds.

*Proof.* D preserves finite limits, so it preserves context extension by cell types and by path types. The displayed part of a property over a displayed subject is contractible when the property holds (the note's §4). So ⟦Γ⟧ in the gluing is D of the ordinary ⟦Γ⟧. An ordinary term is a map of ordinary contexts, and D of it is a lift. This includes the ordinary value of abs(t) and β for a term t in Γ, g. ∎

- **The present kernel.** Its seven marks are properties (`property-certificates.md` §§4.1–4.2), and object marks are data of maps and cells. So the proposition applies and the relation shows nothing.
- **The kernel without marks.** t ≡ u is read as a path space, Inv(t) is a property, and the fibration types are properties. The same.
- **Why.** In both, a context cannot assume a family of data over the points of G. An operation S → X in a context is a map already. P does assume such a family, through its ∀-clause.

*Could another version still separate (G-abs)?* Not by changing the relation. A separating model has to read a point variable differently, or make objects of the context non-diagonal. The model of `primitive-rules.md` §4 does the first: sheaves on profinite sets, read by global points. It separates (G-abs) from BREP, DESC₀, (FIB-tr), FULL and chapter 8, but (tr-lift) fails in it, and §4 there shows that no such model has (tr-lift) and lacks (G-abs) at truncated G. So for the present kernel the question stays open, and it is a question about derivations: is every term t(g) that the other rules can build in Γ, g the restriction of a map?

## 5. A part of (G-abs) that is derived

> **Proposition 2 [argued; relative to the Lemma of §7 of the note].** Let G and P be groupoids and r : P → G a map whose fibres are sets, i.e. whose diagonal P → P ×_G P is monic. Let Γ, g : ⊤ → G ⊢ t : ⊤ → P with an invertible cell r t ≅ g. Then there is f : G → P with r f ≅ 1 and f g ≅ t at the generic g. (G-abs) is not used.

*Proof.* For a point p of P let E_p be the pullback of the diagonal of r along (p, t(r p)). It is the object of identifications of p with t(r p) over G. The map E_p → ⊤ is monic. Put

    M := Full(P; p. (E_p → ⊤) inv),      m : M → P → G.

1. *m is monic.* The diagonal δ : M → M ×_G M is monic, because M → P is monic and so is the diagonal of r. Its target is a groupoid. A generic point of the target is (p, p′, γ : r p ≅ r p′) with p ≅ t(r p) and p′ ≅ t(r p′). By the action of the term t along γ (CYL-ind), p ≅ p′ over γ. So the point lifts through δ. By the Lemma δ is an equivalence.
2. *m is an equivalence.* It is monic into the groupoid G. The generic point g lifts to t(g): the test holds there, since E_{t(g)} → ⊤ is monic and has a point.
3. Let f be the inverse of m followed by M → P. Then f g is a point of M over g, so f g ≅ t(r f g) ≅ t(g), again by the action of t. ∎

*What it means.*
- The proof works with declared marks too, since t may use any hypothesis.
- It is sharp there. The note's family takes values in ∐ B(ℤ/2), whose components are not sets.
- In the property-only kernel the next case, families in 1-types, is the first open one.
- It covers P = G × S for a set S, which is the example that fails in the model of `primitive-rules.md` §4. That agrees with (tr-lift) and point detection failing there.

*For general r : P → Y over G* the same argument needs an object of sections of the fibres, which is a further step. I have not done it.

## 6. What to change

1. In the note: the scope is now the extension of S97 (its first claim cites user schemes in spec §3.9), and R1.
2. Ledger E28: the separation, its scope, Proposition 2, and the open case.
3. `archive/declared-marks-extension.md` could say that with declared marks (G-abs) is independent of the other rules.
