# Chapter 9. Ordinary mathematics

The criterion (`catt-survey.md` §13, in the project files): for any ordinary structure, we can **build an object that behaves like an instance of it**. This chapter lists what that needs (sets, the natural numbers with induction, quotients, families and dependent sections, colimits indexed by objects, function sets, lax functors) and how each is obtained.

Without universes, the jobs a universe would do were taken by **two general rules**: (BREP) for constructions, and (DESC) descent for exactness. Only BREP remains.
- **(BREP) representability with a binder** (§9.3) is the kernel's one universal-construction schema. Every object it forms is characterised by a universal property: with an empty bound part it gives limits (chapter 6), and through its instance **INIT**, initial models, it gives colimits (chapter 6, §6.3), free objects (chapter 7), inductive objects, truncations and object-valued recursion.
- **Descent** (formerly §9.2) said that a family of cocartesian fibrations over a colimit is the same as a compatible family over its pieces. It was stated with built-in fibration types, which were added only because no finite list of entries could state a cocartesian fibration. They were removed on 2026-12-23 with everything that rested on them (ledger S108). Gluing families over colimits, and the encode–decode arguments that used it, are open questions there. Limits and INIT do not give descent back (`notes/descent-vs-init.md` §2–3: in Set with discrete homs the circle is the point, so ΩS¹ ≄ ℤ).

Besides BREP, the chapter has the h-levels, defined as data (§9.1), with their closure clauses, two rows of the chapter 8 table (§9.6), and admissible constructions: lax functors as substitutions into a computed context (§9.8) and filler tactics (§9.9). None has definitional equations.

**Where each construction of ordinary mathematics comes from.**

| Construction | Obtained as | Status | Over L (§9.0) |
|---|---|---|---|
| Disjoint, universal coproducts (T-coprod) | formerly a theorem of DESC or DJ | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) | — |
| Effective quotients (EX) | formerly a theorem of DESC or DJ | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) | — |
| Lax colimits as Grothendieck constructions (G) | formerly a theorem of DESC or DJ | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) | — |
| G⁺ (object-labelled edges) | formerly a theorem of DESC or DJ | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) | — |
| Directed J (DJ) | formerly a theorem of DESC or DJ | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) | — |
| Truncations ‖X‖_n | instance of INIT with a `grpd` mark and a hub-and-spoke filler constructor (`⋆^{≤n}` unfolded, §9.1, S74) | proved, given INIT | same |
| Free objects on graphs and object-labelled graphs (R-A, R-A⁺) | instances of INIT | proved | same |
| ℕ, lists, finitary W-types | instances of INIT | proved | same |
| Object-valued recursion on rose trees (R-U) | formerly a theorem of DESC or DJ | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) | — |
| R-cot⁺ over a set base | formerly a theorem of DESC or DJ | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) | — |
| T-graph, T-loc | formerly a theorem of DESC or DJ | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) | — |
| Higher inductive objects (circle, spheres, suspensions, torus, ‖A‖₋₁ by a squash constructor) and their directed analogues (directed circle BN, directed spheres, Gray suspension) | instances of INIT with cell variables; dependent elimination by Theorem D of `notes/higher-inductive.md` | proved (note level, F11) | same (cells read lax) |

**Notation.** As in chapter 6 (§6.5), [⟦Θ⟧, C] is the **lax** cotensor, whose 1-cells are lax squares. So the fibre of [⟦D¹⟧, C] → C × C over (a, b) is the full Hom_C(a, b), which T-hom⁻ and INIT's higher clause need; the cartesian cotensor would give only the invertible 2-cells of C as 1-cells of that fibre (ledger F11a).

The chapter is stated over the kernel L. Its sources were written under P, the pseudo ambient. §9.0 says for each statement what it says over L and with what status, and which parts stay P-only.

## 9.0 Chapter 9 over L

The notes behind this chapter (`notes/ordinary-math.md`, `notes/universe-free-principles.md`) were written under P, the pseudo ambient. The kernel is L (chapter 2). This section says, for every statement of the chapter, what it says over L and with what status, or why it stays P-only (ledger S56). Entries marked *(S56)* were independently checked (`notes/reviews/ch9-uniform-L-2026-12-16.md`; ledger S60(b)).

**Where P and L can differ.** Two places, and only these:
1. *Cells between maps.* Under L a k-cell between maps W → C is a lax transfor W ⊗ Dᵏ → C. Under P it is pseudo, Dᵏ × W → C. Many statements of this chapter already use the lax reading: the lax cotensor of the Notation paragraph, W ⊗ Dᵏ in BREP's and INIT's higher clauses, and the marked-lax morphisms of INIT-lax. Those statements are native to L.
2. *Interchange across objects.* Under L, middle-four interchange of two cells between maps is a directed cell (chapter 2), invertible only when a factor is `inv` (INV-fac) or the target object makes it so (use_k). Under P it is an invertible coherence, and the ambient presents a homotopy 2-category.

Inside an object, interchange is an equation in both, as in 𝒦 (chapter 2).

**Lemma 9.0 (when P and L agree) (proved on paper, given SSC; `notes/collapse-lemma.md` §7, the two-tier form).** Let a P derivation satisfy (H): for every coherence coh_{Δ,A}[σ] occurring in it (types included) and every summand ΣΘᵢ of Δ, either σ(aᵢ) is `grpd_2`, or σ sends the whole summand to identity-like data (terms that mention no variable of positive dimension). Then it is a derivation of L, with the same strict images, up to invertible cells. *Argument.* The translation tr of Theorem 3.5.2 goes coherence by coherence. The comparison cells it inserts may contain coherences that send summands to identities at an unmarked object (for instance at the generic domain W = σ(a₀)). The collapse map R replaces each such coherence by the coherence over the context with those summands removed, with the same type (`collapse-lemma.md` Lemmas 2.1–2.3) and the same acceptance on SC_𝔉 (Lemma 3.1; Agda-checked by evaluation on instances, `Gray/Collapse.agda`). Every mixed Gray cell of a collapsed coherence lands in a surviving hom-target, which is `grpd_2` by (H), so it is `inv` by use_k. That is the only use Theorem 3.5.2 makes of its `ps` marks, and the reversed interchangers P uses are their derived inverses (chapter 3, §3.3). So R ∘ tr is an L derivation. With W unmarked, (H) admits unitors 1_W ; f ⇒ f and every composite padded with identities on W. A genuine endo-cell of W used as a summand still needs W `grpd_2`. In particular P and L agree on derivations in which the target of every summand that is not sent to identities has `trunc n` for some n ≤ 1 (sets, propositions, 1-categories), since `trunc 1` entails `grpd_2` (§9.1). The final target alone is not enough: use_k is applied at the 0-target of each mixed cell, which can be an intermediate object. So for discrete targets P and L agree.

**Model scope.** Every soundness claim in this chapter is a claim about Cat_ω (sometimes also strict models). Cat_ω is a model of L (chapter 2, §2.2), so these claims give soundness of L plus chapter 9 in its intended model.

**Statement by statement.**

| § | Statement | Over L | Status over L |
|---|---|---|---|
| 9.1 | `trunc n`, T-fill, T-inv, T-ctr | native: defined as the telescope (`grpd` mark, filler over P_{n+2}(C)), S74; a level-k cell into C is a lax transfor c ⊗ Dᵏ → C | definitions over L; T-fill above level n + 1 sketch (S74). The Agda instance (`src/CaTTExp/Trunc/`) has `trunc n` as a primitive and extends the P checker |
| 9.1 | T-var, T-cum, (O-init), entailments with `grpd_k` | library definitions of data (chapter 3, §3.2); `Uniform/ObjectMarks.agda` is the elaborator's algorithm | as stated |
| 9.1 | T-lim | native: closure under genuine lax limits, any marking | proved by the transfor entry lemma in V (`notes/vestigial-review.md` §8.2) |
| 9.1 | T-hom | verbatim: Hom_C(a, b) is the pullback of the lax cotensor, a marked limit, so (M) applies at its legs | as stated (proof reads only the horn shapes of §6.2, shared by P and L, and (M)) |
| 9.1 | T-unit, T-exp as closure of the data | native (S36, S51) | as stated |
| 9.1 | T-hom⁻ at n = −1 | verbatim (T-hom⁻ already uses the lax cotensor) | paper only, sound in Cat_ω, as stated |
| 9.1 | (O-colim), (O-pd), (O-init-g), T-init, (T-hom-pt), T-hom⁻ at n ≥ 1 | verbatim | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) |
| 9.1 | T-coprod | verbatim | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) |
| 9.1 | T-trunc | native (the constructor sq of ‖A‖_n) | as stated |
| 9.1 | T-graph, T-loc | verbatim | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) |
| 9.3 | BREP, INIT, INIT-lax, Prop. B.1 | native: lax cotensors, W ⊗ Dᵏ, strong morphisms; INIT-lax is marked-lax | as stated |
| 9.3 | examples: ℕ, List, W-types, ‖A‖_n, R-A⁺, HITs, addition | native. Cell constructors are read lax (filler (X × X) ⊗ ⟦D¹⟧ → X); the pseudo reading of `sq` (walking idempotent, Thm S) is the P reading | as stated. "μΔ is the free (∞,ω)-category on …" is the reading in Cat_ω |
| 9.3 | the span translation (Props. B.3, B.4) | **holds over L** (`notes/reviews/c5plus-gluing-fourth-reading-2026-12-22.md` §2). (HR) is proved for every coherence of L (`diagram-parametricity-r6`), and it uses SSC only as a theorem about ordinary CaTT terms in single homs. Relative coherence across objects, which fails in L (S37(e′)), is not used. FULL is not yet translated | not needed for any rule (B.1 derives INIT from BREP without it) |
| 9.4 | families, sections, dependent elimination (AGS; Theorem 4.1 of the note) | verbatim, with marked (pseudo) cylinders, since θ and ρ are invertible | as stated |
| 9.5 | ℤ := μ(X, z, s inv); ‖X‖_n; quotient sets | native (INIT) | as stated |
| 9.5 | ℤ ≃ Hom(x, x) in the localised loop | verbatim | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) |
| 9.5 | EX | verbatim | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) |
| 9.6 | (unit), (×-out), the lemmas for `mix`, F8 derived | native: rows of chapter 8's biclosed kernel, stated over L; "under P, F8 is derived the same way" | as stated |
| 9.7 | object-indexed colimits (lax colimit as total space, pseudo colimit as localisation, Kan extensions, sequential colimits) | verbatim | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) |
| 9.7 | R-U, R-cot⁺ over a set base | verbatim | **not derived**: it used DESC or the fibration types, removed 2026-12-23 (ledger S108) |
| 9.8 | A^lax and lax functors as substitutions A^lax ⇒ B | native (a computed context) | as stated |
| 9.8 | dcoh_S and the support criterion | verbatim (within one hom L is plain CaTT) | as stated. (Under the studied uniform core the criterion fails at non-`ord` B; `notes/reviews/ch9-uniform-L-2026-12-16.md` §3.) |
| 9.9 | graph filler, localised filler | interchange-free coherences (chapter 5, §5.0, row H1) | as stated: H1 coherences need no hypotheses |
| 9.9 | globular filler | sound as a tactic (its output is checked) | as stated |


## 9.1 h-levels

**Definition** (ledger S74, `notes/trunc-definable.md`). For n ≥ −2, "C is n-truncated" ("C is an n-category": every cell into C of level > n is invertible and fillable) is **data, not a primitive**. For m ≥ 1 let P_m(C) := lim_{(∂Dᵐ)°}(const C), the finite lax limit whose maps W → P_m(C) are parallel pairs of level-(m−1) cells of 𝒦(W, C), with legs u₀, v₀ (the universal pair; P_1(C) = C × C, u₀, v₀ = π₁, π₂). Then `C : ⋆^{≤n}` is notation for the telescope
```
n ≥ −1:   (C : ⋆)^{grpd_{max(n+1,1)}},   fill_C : u₀ → v₀        (a level-(n+2) cell of 𝒦(P_{n+2}(C), C))
n = −2:   (C : ⋆)^{grpd_1},   fill_C : π₁ → π₂ over C × C,   ctr_C : ⊤ → C
```
and `C trunc n` means that such a witness has been supplied (by a declaration, a substitution, or one of the clauses below). fill_C is HoTT's hub-and-spoke datum written with a disk; at n = −1 it is the squash constructor of Theorem C (§9.3). "Relatively trunc n" for p : E → B is the same telescope in the slice over B. `grpd_k` is not a primitive either (ledger S78): it is the cotensor datum (chapter 3, §3.2; `notes/grpd-k-cotensor.md`), so the telescope is (C, s_C, ε_C, fill_C).

Use rules, all **derived** (no new operation symbols):
```
(T-fill)  C trunc n,  u, v : B parallel cells into C of level ≥ n + 1   ⟹   fill(u, v) : u →_B v,  fill(u, v) inv
(T-inv)   C trunc n,  n ≥ 0,  u a cell into C of level n + 1             ⟹   u inv
(T-ctr)   C trunc (−2),  c : ⋆                                          ⟹   ctr(c) : c → C
```
- (T-fill) at level n + 1: fill(u, v) := β ; fill_C ∘ ⟨u, v⟩ ; β⁻ through the cone ⟨u, v⟩ : W → P_{n+2}(C); it is `inv` by use_k.
- (T-fill) at level ≥ n + 2: from the level-(n+1) datum by the HoTT argument p ≅ fill(a, a)⁻¹ · fill(a, b), with the Gray naturality cell of fill_C along the 1-cell (1_a, p) of P_{n+1}(C) (built with the collapse D¹ ⊗ Dᵐ → Dᵐ⁺¹) in the place of path induction; use_k makes that cell invertible (`notes/trunc-definable.md` §3, sketch; the algebraic step is **Agda-checked**, `Locality/TruncDefined.agda`). One finite term per level, like a coherence of a given dimension.
- (T-inv) is use_{n+1} (chapter 3, §3.3) at the `grpd_{n+1}` datum in the telescope. (T-ctr): ctr(c) := ctr_C ∘ !_c. (T-cum) and the entailment `trunc n ⇒ grpd_{n+1}` are lemmas: the first adds one level of fillers, the second is a projection of the telescope.
- (TRUNC-intro) (chapter 3, §3.9) is a substitution: a generic witness over (X, u, v) instantiated at X := P_{n+2}(C) and the universal pair is fill_C, and conversely.

**Soundness of the definition** (sketch, `notes/trunc-definable.md` §4). In Cat_ω the space of witnesses is contractible when C is n-truncated (r : [D^{n+2}, C] → P_{n+2}(C) is then an equivalence) and empty otherwise (the witness gives (TRUNC-intro)'s premise, whose soundness is `notes/grpd-locality.md` §9.3′ Q2, independently checked). So `trunc n` as data is a property, and INIT's strong morphisms see exactly the n-truncated objects.

**How the clauses below are read.** Each clause that concludes `trunc n` concludes that a witness exists. (T-lim), (T-hom), (T-hom⁻), (T-exp) and (T-unit) are lemmas: the witness is computed syntax-directedly from the object term (the constructions are those of `notes/grpd-locality.md` §9.2 for (TRUNC-intro); sketch), so the elaborator produces it and the kernel re-checks it (S62), and at the surface `⋆^{≤n}` is written like an object mark. (T-var) is the telescope. (T-trunc) and the `trunc` case of (O-init) are the generic model's constructor `sq`. For (T-init) the witness is computed from Δ by recursion on heights (`notes/truncation-of-initial-models.md`; argued, independently checked; its core **Agda-checked** for groupoids in `Descent/TInitDerived`). The elaborator builds it, and the kernel has no clause or operation symbol for it. (O-pd) is derived from (T-hom-pt), in every dimension, by encode–decode at the vertices and FULL, now the full image, (`notes/truncation-of-initial-models.md` §5.1; argued, independently checked). (T-hom-pt) is a lemma too, for every C and every n ≥ 1 (`notes/rule-replacements.md` Part B; argued, independently checked in `notes/reviews/t-hom-pt-lemma-check-2026-12-22.md`). Its premise is judged in a context extended by two points, as the former (FULL-uni)'s was by one, and it takes the datum of Hom_C(x, y) there. *Proof idea.* C is `trunc n` when the restriction r : P_{n+2}(C) → [⟦Dⁿ⟧, C] is an equivalence. The premise and (G-abs) (formerly chapter 6, §6.10, removed, ledger E32) gave this over Core(C) × Core(C). Over Core(C) × C, and then over C, it follows by gluing r into a fibration over a cylinder and descending along Core → C: DESC at v = + for the target pole, and at v = − for the source pole (§9.2). The inverse of r gives the filler. At n = 0 the statement is false, by ⟦D¹⟧. So **no rule that concludes `trunc n` is primitive.** The lemma gives the `grpd_{n+1}` datum. (T-hom-pt) and (T-init) conclude (as a **cell clause**, S78: every cell of level ≥ max(n+1, 1) into C, resp. μΔ, is `inv`, from which the `grpd_{max(n+1,1)}` datum is (GRPD-intro); `notes/grpd-k-cotensor.md` §6) and a term u₀ → v₀ over P_{n+2}(C), resp. P_{n+2}(μΔ). Neither is an operation symbol of the kernel. The elaborator does not build either term yet: the native checker still accepts (T-init) as a clause, and neither checker has (T-hom-pt) or (O-pd) (ledger E32).

Introduction and closure rules. They are of three kinds (ledger S49(h), `notes/vestigial-review.md` §7.2):
- **one principle for every atom.** (T-var) and (O-init) read declared telescopes; every clause below is a library definition of a datum, applied by the elaborator and checked by the kernel as a term (chapter 3, §3.2; ledger S90(o)). (T-cum) and the other entailments are inclusions of locality classes; `linv_p` is the exception, a coreflective class (chapter 3, §3.2). (T-lim) is one clause for every atom except `linv_p` and for every marking. For `trunc n` and `grpd_k` it is also one proof: each is the kill or invert mark of a contextual condition stable under the cone-entry operations, and the transfor entry lemma closes every such mark under genuine lax limits (`notes/vestigial-review.md` §8.2);
- **closure lemmas of particular data:** (T-unit), (T-hom), (T-hom⁻) at n = −1. These are library definitions of data (chapter 3, §3.2); none is primitive. Read `trunc n` and `grpd_k` as locality for a generator table. Then (T-hom), (T-hom⁻) (with exactly its stated exceptions), (T-lim) at these atoms and the ⊤ half of (T-unit) are its finitary introduction rules, all justified by one argument (`notes/grpd-locality.md` §5.2; Agda `Locality/HomClauses.agda`, relative to the locality definition read as an iff; ledger S51(b)). With the witnessed intros (GRPD-intro) and (TRUNC-intro) (chapter 3, §3.9), (T-unit) at ⊤, (T-lim), (T-hom), (T-hom⁻) and left (T-exp) are admissible (sketch), and are kept as syntax-directed shortcuts. Without those intros they are not derivable (the n-truncated-groupoid reading below refutes (T-hom⁻)). (T-exp), both residuals: `B trunc n ⟹ A\B trunc n, B/A trunc n` and the same for `grpd_k`, is a lemma of this kind too. Its datum comes from (GRPD-intro) and (TRUNC-intro), whose premises are the uses use_k and (T-fill) at A\B and B/A, derived below (F8; the right residual via the any-gap reading of chapter 8, §8.1). (T-lim), and a substitution into a variable with the datum, need the datum itself. Its soundness is the same closure argument (`notes/vestigial-review.md` §10). Each is a theorem about one class, not about all of them. Truncation is not closed under colimits, for example (the circle is a colimit of points), so no general colimit or INIT clause exists;
- **derived:** (T-trunc), below.
- **not derived since the removal of the fibration types (ledger S108):** (O-colim), (O-pd), (O-init-g), (T-hom-pt), (T-init), (T-hom⁻) at n ≥ 1, (T-coprod), (T-graph), (T-loc). Their derivations used descent, transport, (EQ-pt) or the k-cores. Their statements are kept in `notes/rule-replacements.md`, `notes/truncation-of-initial-models.md` and `git show ace1cb4a:spec/09-ordinary-math.md`; they are open questions in the ledger.
```
(T-var)    declarations may carry a truncation  C : ⋆^{≤n};  substitutions must certify it
(T-cum)    C trunc n  ⟹  C trunc (n+1)
(T-unit)   ⊤ trunc (−2);   ⊥ trunc (−1)
(T-lim)    every object vertex of γ has trunc n  ⟹  lim_{Γ^μ}[γ] trunc n   (any marking;
           likewise for every object mark of §3.2, the inner ones under their contextual reading, S36(a))
(O-init)   X carries the object mark m in Δ, and X is unbased or its base carries m
           ⟹  μΔ m         (read off Δ; S36; a shortcut for the generic model's datum, §9.3 "The carrier
           datum" and "The low-cell datum", S78(a3), S82). For any other sort X over B, only the
           relative datum of μΔ → B follows (§9.3, Labels)
(T-hom)    C trunc n,  a, b : ⊤ → C  ⟹  Hom_C(a, b) trunc (n − 1)          (n ≥ −1)
(T-hom⁻)   (s, t) : [⟦D¹⟧, C] → C × C  relatively trunc (n − 1)
           ⟹  C trunc n                       (n = −1)
```
Derived:
```
(T-trunc)  ‖X‖_n trunc n                                     (the constructor sq of ‖X‖_n, §9.3)
```

**Side condition and decision procedure.** Syntax-directed on the object; the level of a cell is read off its type. T-init reads the context Δ, which is finite syntax. T-hom⁻'s premise is a relative truncation judgment on the boundary map, which covers the homs over every generalised point; it is proved like any other judgment, not searched for. The range of n is read off syntactically. Stable under substitution because declared truncations are certified (T-var).

**Example.** Bool := ⊤ ⊔ ⊤, ℕ, ℤ and rose trees were shown to be sets by (T-coprod) and (T-init), and the loop L = (x, s : x → x) to have ⟦L⟧ trunc 1 by (T-graph). None of these is derived now (ledger S108).

**Relation to `grpd_k`.** `C grpd_k` (chapter 3) makes cells of hom-dimension ≥ k invertible: C is an (∞, k−1)-category. `C trunc n` makes them also fillable above level n: C is an n-truncated object. `trunc n` implies `grpd_{n+1}` (and `grpd_1` for n < 0); the converse fails. Both are lemmas (the datum is part of the telescope). `Uniform/ObjectMarks.agda` **Agda-checks** them, with the substitution lemma, for a presentation in which `trunc n` is an atom.

**Semantics.** T-inv is about cells of level ≥ 1: a level-0 cell is a map, and maps into a proposition need not be equivalences, so for n < 0 the clauses are T-fill and T-ctr only (the Agda encoding already reads it so). Closure under limits (T-lim) and homs (T-hom): proved against the specified horn shapes of §6.2 (`notes/ordinary-math.md` §2.3, F3c). T-lim needs only J1/J2; T-hom also uses the marked-leg property (M) of partially lax limits stated in §6.1 (components over a marked generator are invertible), which holds in strict models and for every `uni` cell. Invertibility of the fillers is semantic: the fillers are derivable `uni` terms. T-hom⁻: sound in its range, since n-truncation is tested on globes and the fibres of `Map(⟦Dᵏ⟧, C) → C^≃ × C^≃` are maps into homs; a k-cell of C is a (k−1)-cell of a hom, which settles every k > n when n ≥ 1, and contractible homs force C ≃ ⊤ or ∅ when n = −1. T-init: sound, since the Adámek tower stays inside n-truncated objects, which are closed under coproducts (n ≥ 0), finite products and filtered colimits, and an `inv` mark is a reflective condition closed under these. That last point is not enough by itself, because the reflection can leave the n-types. With two `inv` operations X × X → X and a parameter that is not a set it does (π₂ ≠ 0 already at n = 1). Hence `inv` operations are limited to X → X. (One such operation with several inputs, or any number at n = 0, is still true semantically, `notes/t-init-inv-operations.md` §2, but is not derived and not part of the lemma.)

**Status.**
- T-fill at level n + 1, T-inv and T-ctr are definitions; T-fill at levels ≥ n + 2 is a **sketch** (`notes/trunc-definable.md` §3), with only its algebraic step Agda-checked (`Locality/TruncDefined.agda`). `src/CaTTExp/Trunc/` **Agda-checks** all three for the presentation with primitive operation symbols, as coherences over fixed non-pasting contexts (F9). Closure under limits and homs: **proved** against the specified horn shapes, for every Γ whose horns exist (note level, F3, F3c).
- T-coprod, T-init, (T-hom-pt), (O-pd), T-hom⁻ at n ≥ 1, T-graph and T-loc: **not derived** since the removal of the fibration types (ledger S108). Their proofs used descent, transport or (EQ-pt).
- T-hom⁻: **paper only**. It is semantically sound (sketch). Without (GRPD-intro) and (TRUNC-intro) it is not derivable: if `trunc n` is read as "n-truncated groupoid" (and relative `trunc n` as "relatively n-truncated and conservative"), every other rule stays sound and T-hom⁻ fails at ⟦D¹⟧. So without T-hom⁻ not even ⟦D¹⟧ trunc 1 is derivable, and T-graph and T-loc, including their relativised forms, rest on it (proved, sketch; the 1-truncated version is in `CaTTExp.Descent.TruncGrpdModel`, which does not encode the relative premise; F10f, F10g). Non-admissibility is not claimed.
- Over L, the rest of this section holds as stated (§9.0 table).
- Open: F3b (Hedberg route), F3c.

**Source.** `notes/ordinary-math.md` §2; `notes/universe-free-principles.md` §3.3, §6a; ledger F3, F9, F10d, F10g.

## 9.2 Descent (removed)

Descent (DESC₀, DESC_{k+1}, DESC-univ, both variances), the fibration types it was stated with, (FIB-tr), (tr-mark), (tr-lift), (tr-cc) and (LOC-fib) were removed on 2026-12-23 (ledger S108). They had been added because no finite list of entries could state a cocartesian fibration. What is wanted back is an open question in the ledger: gluing families over colimits and straightening, the homs of a pushout, universal coproducts, effective quotients, fibrewise localisation, and truncated families (DESC-tr). The candidate replacement states a cocartesian fibration p : E → X as finite data, an algebra α : p ↓ X → E over X with α ∘ η ≡ 1 and the canonical cell α · ρ invertible (`descent-from-algebras.md` §1). The text of the removed section is `git show ace1cb4a:spec/09-ordinary-math.md`.

## 9.3 Representability with a binder (BREP) and initial models

The kernel has one universal-construction schema, BREP: representability with a bound context. Its bound part is a positive context, defined first. Its two pure instances are the limits of chapter 6 (empty bound part) and initial models (Φ = X), from which INIT's rules are derived (Proposition B.1). Colimits and free objects are initial models (chapter 6, §6.3; chapter 7, §7.2). DESC (§9.2) is not representability and stays a separate rule. Neither is FULL (§6.8, full sub-objects on a property of points): no limit gives it (§6.8), and it stays a separate former.

**Positive contexts (signatures).** A positive context plays the role of the signature of a (higher) inductive type. It is not the signature 𝕊 of chapter 1. A positive context is built entry by entry. Each step extends two things together: the context Δ with its distinguished object variables X₁, …, X_m (its **sorts**), and its **base model** t_Δ, a model of Δ over Γ. Write F[t] for an expression F over Δ with t_Δ substituted. (Ledger E11; proof in `notes/reviews/signatures-by-construction-2026-12-22.md`, independently checked by argument in `notes/archive/reviews/signatures-by-construction-check-2026-12-22.md`.)

Two judgments on an object F over Δ, each by the listed clauses only:
```
F acc    fixed objects (over Γ), sorts, ⊤; finite limits; colimits; ⊗ and ×; homs Hom_F(x, y); cotensors and lax cotensors by fixed objects;
         μΔ′ for a signature Δ′ over Γ, Δ, under (PAR) below; V_d(F) with F lim (as for lim)
F lim    fixed objects (over Γ), sorts, ⊤; finite limits (lax, partially lax, pseudo); homs Hom_F(x, y) at points x, y : ⊤ → F over Δ;
         cotensors and lax cotensors by fixed objects; V_d(F) := Img(G_d(F) → [⟦Dᵈ⟧, F]) with F lim, the full image of the locus of invertible d-cells (chapter 6, §6.8), and ι : V_d(F) → [⟦Dᵈ⟧, F]
```
(V_d(–) is covariant, by V_d(f) := ⟨[⟦Dᵈ⟧, f] ∘ ι⟩, the factoring of (FULL-uni) (derived from (gen), chapter 6, §6.8), with its ε as the naturality cell that fills the boundary slot in Δ^→; it preserves **pseudo** limits, not lax ones, and is accessible (`notes/reviews/sub-narrowing-section4-check-2026-12-22.md` §2, P1). Its ι is a term over Δ, so it may occur in the boundaries u, v of a (CELL).)
F lim implies F acc. The "target condition" elsewhere in the spec means `lim`. No sort occurs contravariantly in either. In a limit, the arrows of the diagram are terms over Δ.

*(PAR), nested signatures.* μΔ′ is `acc` over Δ when the sorts of Δ occur in Δ′ only in the sources S′ of its entries (and in terms over them), covariantly, by `acc` in all sorts together. No base or target of Δ′, and no source of an entry labelled `inv`, or with a `grpd_k` datum as an operation, is built from them. (The points in a hom and the arrows of a limit diagram there are terms, and may use operations of Δ.) Example: List(X) = μ(L, n : ⊤ → L, c : X × L → L), so rose trees are μ(X, node : List(X) → X). The action on maps is `rec`. (Proof in `notes/reviews/signatures-by-construction-2026-12-22.md` §7, checked in `notes/reviews/nested-signatures-check-2026-12-22.md`.)

Three entry forms:
```
(SORT)   Γ ⊢ B : ⋆                                 ⟹  Δ, (X : ⋆, p : X → B)                       t := (B, 1_B)       (B = ⊤ is an unbased sort)
(OP)     S acc,  T lim,  Γ ⊢ d♭ : S[t] → T[t]       ⟹  Δ, d : S → T,  d° : d ; T(!) ≅ s            t := d♭
(CELL)   S acc,  T lim,  u, v parallel (k−1)-cells
         S → T over Δ,  Γ ⊢ β♭ : u[t] ⇒ v[t]        ⟹  Δ, r : u ⇒ v,  r° : r ▹ T(!) ≅ β            t := β♭
```
Here ! is the map from the generic model to t_Δ, with the p_i and the d°, r° as its components, and T(!) : T → T[t] is its action. s is any term S → T[t] over Δ, over the earlier entries, with an `inv` cell s[t] ≅ d♭. The canonical choice is s := S(!) ; d♭. At t, S(!) becomes S's action on identities, which S's reflexivity cell joins to the identity. β is chosen in the same way, with an `inv` cell β[t] ≅ β♭ one level up. Its boundary is compared through T(!)'s action at t, which the reflexivity cells join to the identity. These cells are over Γ, and t_Δ takes their inverses as its companions d°, r°. The choice of cell does not matter: a different one, by a nontrivial loop for example, gives an equivalent base model and an equivalent category of models. Two conditions do matter. The cell must be `inv`, and s and β may not mention the entry being added (`notes/archive/reviews/companion-and-loc-evidence-check-2026-12-22.md`). A literal equality s[t] = d♭ would be too strict: S(!)[t] ; d♭ is a composite with an identity (`notes/archive/reviews/r222-omitted-rules-check-2026-12-22.md` F6). When T[t] is ⊤ by the clauses (no fixed object other than ⊤ and no based sort in T), d♭, d° and r° are left out. The base part is then the map S[t] → ⊤, and the condition on labels below still applies to it. An entry may be a multimap (E2): then S is the tensor of its inputs.

**Labels.** *No entry of a positive context has a type ≡.* An entry S ≡ T between objects would give A ≡ B for all A and B, and an entry d : |c| ≡ r would be an ind-term about sorts, which has no polarity. An entry that should be invertible is an arrow with a **label**, through one of the clauses below. The label changes the context that a premise over Δ works in: Γ, Δ is computed to contain the entries of Inv(r) at the label `inv`, of Inv(□_r) at `ps`, and of Inv(□_d) at `mix`. So a model supplies an element of that type, and the generic model has one, by the derived (BREP-label) below. **The base part must have the same property**: an element of the same type for d♭ or β♭ is part of the entry:
```
inv on a CELL                      β♭ inv
ps on a CELL                       β♭ ps
mix(P|Q) on a multimap OP          d♭ mix(P|Q)
inv on a unary OP                  S lim,  and d♭ inv
grpd_k on a sort X over B          no premise; read relative to B: a cell u of X of level ≥ k is inv as soon as u ▹ p is. Notation for entries, "The relative datum" below
⋆^{≤n} on a sort X over B          the telescope of §9.1 in the slice over B
linv_p on a sort X over B          no premise; read relative to B: a cell u of X of dimension d, 1 ≤ d < p (a d-cell of 𝒦(⊤, X)),
                                   is inv as soon as u ▹ p_X is. Notation for entries, "The low-cell datum" below
grpd_k on a unary OP p : S → T     S lim,  and p♭ has the relative datum; read: a cell u of S of level ≥ k is inv as soon as u ▹ p is. Notation for entries, as for sorts
```
A map p : S → T has a relative `grpd_k` datum when it is declared with one, is the structure map of a sort that carries it, is `inv`, has a source with a `grpd_k` datum, or comes from (GRPD-intro-rel) (chapter 3, §3.9), and for composites of such maps. Each case is a library definition of the datum (`notes/object-marks-as-data.md` §2.2). When B itself has the datum (`grpd_k` or `linv_p`), the relative datum is the absolute one. **The absolute datum may be concluded only then**, inside Δ for the sort X as well as for μΔ. *Example (ledger S82, D3):* for Δ = (X over ⟦D¹⟧ marked `grpd_1`, s : ⟦D¹⟧ → X over the identity), μΔ is ⟦D¹⟧. An absolute datum would make its arrow `inv`, and so every arrow of every object. No other label is allowed until a clause is given for it. `inv` on a unary OP means that the map is an equivalence, in the premise and in the conclusion. `inv` at a shape input of a multimap (chapter 8, §8.1) has no clause; in the rightmost gap declare a (CELL) instead. A clause is sound if it has one of three forms: (M1) the labelled entry is a lift that factors through an epimorphism out of its source shape, such as a localisation, natural in S (`inv` and `ps` on cells, `mix`); (M2) the entry is an equivalence between two `lim` objects; (M3) the entry, or X → B, is a map between `lim` objects that is right orthogonal to a set of maps of fixed objects.

*Why this is sound.* The conditions say that t_Δ is a model, with the entries that the labels compute. It is then the terminal model, every `lim` object preserves limits in the slice over its value at t_Δ, and each entry form keeps the category of models complete and accessible. So an initial model exists.

*What is excluded, with no separate rule.* (d : A → X)^inv, since A → ⊤ is not `inv` unless A is contractible (`checker/vignettes/27-inv-operations.ktt`). (d : X → Y)^inv with X over B and Y unbased, since B → ⊤ is not `inv`. A labelled cell over a cell of B without the property. An operation ⊤ → [K, X] with X over B and no base part (`checker/vignettes/28-based-sorts.ktt`). A `mix` entry over a multimap that is not `mix`.

**Relations between sorts.** A sort R with a map to other sorts, such as p : R → X × X in an inductive-inductive definition, needs no base that depends on X: R is unbased and p is an (OP), since X × X is `lim`. A constructor c : S → R over s : S → X × X is an (OP) into R with a (CELL) c ; p ≅ s labelled `inv`. The same works for every B(X) that is `lim` (over its value B(⊤) or B[t] as fixed base). An object datum on R alone is read relative to B[t], not to B(X). For a family R → B(X) of groupoids over a directed X, put `grpd_k` on the operation p instead. A sort over an object that is not `lim` in earlier sorts, such as a pushout of them, is not available. No use of it is known.

**Where bases are used.** Path families over a set (§9.4), R-U's family over Θ₀ (§9.7), inductive families over a non-discrete base, fibrewise truncations, and the **image** Im_B(v) of v : A → B, μ(X over B, s : A → X over v, r : π₁ ⇒ π₂ over X ×_B X, inv), the (−1)-truncation over B. Its r lies over the pullback's own cell, which is `inv`. It is ‖A‖₋₁ (§9.1) in the slice. Its models are the sub-objects of B through which v factors (`notes/groupoid-core.md` §1.7). Through it the wide sub-object of an object on any set of levels of invertible cells is definable (`notes/groupoid-core.md` §1.7).

A **model** of Δ with carrier A is a substitution σ : Δ[A/X]. A **model morphism** is a map between carriers with an **invertible** cell for each variable of Δ (the arrow context Δ^→): model morphisms are strong. The types of these cells are computed from the words in Δ, and a maximal subword over Γ counts there as one parameter, fixed by the morphism; the computation does not go into it. The variable model (X, id_Δ) is a model in context Γ, Δ.

**Rule (BREP).** Let Γ be a context and Δ a positive context over Γ (possibly empty). A **cone target** Φ is a finite diagram context Θ with a substitution θ into Θ over Γ, Δ, such that every object in θ is `lim` over Δ. Write Φ(W) := Cone(Θ; W)[θ], the cone context of chapter 5, §5.4, with apex W.
```
(BREP-form)   Δ positive,  Φ a cone target over Γ, Δ     ⟹   ∀Δ.Φ : ⋆                      (over Γ)
(BREP-leg)    Γ' ⊢ σ : Δ[A/X]                             ⟹   π_σ : Φ(∀Δ.Φ)[A/X, σ]
(BREP-cone)   Γ' ⊢ h : σ → τ  a strong model morphism,  Φ = X_i
                                                           ⟹   an invertible cell  cone_h : h ∘ π_σ ≅ π_τ  of model morphisms
(BREP-intro)  Γ, Δ ⊢ c : Φ(W),  W an object over Γ alone  ⟹   Λ_Δ c : W → ∀Δ.Φ
(BREP-β)      Γ' ⊢ σ : Δ[A/X]                             ⟹   an invertible cell  π_σ ∘ Λ_Δ c ≅ c[A/X, σ]
(BREP-η)      derived: η_f := Λ on cells of β at π_{X,Δ} ∘ f, from Λ_Δ(π_{X,Δ} ∘ f) to f  (below)
(higher)      Λ on cells: W ⊗ Dᵏ in place of W, with fixed boundary (chapter 6's horn form, §6.2). Φ(W ⊗ Dᵏ) is
              computed with the labels of Θ, so the component of a cell of cones at a labelled variable comes
              with its element of Inv, also when the cell is directed;
              the cells above are coherent at every level (derived; (C1)–(C4) below)
```
*(BREP-label) is derived* (`notes/generic-model-labels.md`, checked in `notes/reviews/generic-model-labels-check-2026-12-23.md`; ledger E33). For Φ = X_i, the generic model has an element of Inv(r_μ), or of Inv(□_{r_μ}), for its operation r_μ at each labelled entry r of Δ. The operations of the generic model are Λ-terms, so the elements come from the witnesses `lift` and `data` of (path), with the base model for components in fixed objects. Object data on sorts, absolute or relative, are entries of Δ, so the generic model has them as operations ("The carrier datum", below).

*BREP-η is derived (ledger S66(c), S83; `notes/comparison-triangles.md` §4, checked).* Λ on cells with prescribed boundary Λ_Δ(π_{X,Δ} ∘ f) and f, applied to the `inv` transfor β_{X}(π_{X,Δ} ∘ f), gives η_f, `inv` by (LAM-inv). Its triangle π_{X,Δ} · η_f ≅ β is Λ's comparison over Γ, Δ, and at a model σ it is the substitution instance. With Δ empty this is chapter 6's horn form, where (J2) is the triangle. A primitive η with no triangle would break surface conservativity by the twist of `notes/conjectures/answered/semistrict-surface-heads-r5-2026-12-22.md`. The inverses η⁻, β⁻ and cone⁻ are the derived ones (chapter 3, §3.3). (C2) is needed: it is what makes cone_h a point of a contractible space.

*(C1) is derived in the same way.* For g : W′ → W, the comparison Λc ∘ g ≅ Λ(c ∘ g) is Λ on cells applied to the `inv` transfor a ; (β_X(c) ∘ g) ; β_X(c ∘ g)⁻ˡ, where a is the rebracketing coherence from the cone π_{X,Δ} ∘ (Λc ∘ g) to (π_{X,Δ} ∘ Λc) ∘ g. Its triangle with β is Λ's comparison, and its coherence in g is Λ on cells one dimension up. It is not a separate choice of cells: without the triangle such a choice can be twisted, as η could (`notes/archive/reviews/semistrict-surface-heads-r6-collapse-test-2026-12-22.md` §3). 

*(C2) at a general Φ, and (C3), (C4) derived* (`notes/chosen-cells.md` §3.1–3.2, argument level; second reading `notes/archive/reviews/r6-chosen-cells-second-reading-2026-12-22.md`). At Φ = X_i, (C2) says that cone_h is a cell of model morphisms, with one component for each entry of Δ. At any other Φ the cone cells are derived (`notes/signatures-reduced.md` §1, checked in `notes/reviews/signatures-reduced-check-2026-12-23.md`; ledger E34). Let G be the generic model on the carriers ∀Δ.X_i, and rec_X : G → X the leg over Γ, Δ. There is a cell u : Φ(rec_X)·π_G ≅ π_{X,Δ}, and a cell w : u[G] ≅ Φ(κ)·π_G, where u[G] is u with G substituted for the variable model, and κ : rec_G ≅ 1 comes from the case X_i. *Construction:* a `lim` expression Φ over Δ is a limit of sorts and of objects over Γ. A map W → Φ(X) over Γ, Δ lifts through Φ(rec_X) to a map W → Φ(G) over Γ, by BREP at the sorts and by the lifting for fixed objects (Lemma A there). At π_{X,Δ} this gives g with Φ(rec_X)·g ≅ π_{X,Δ}, and at G it gives π_G ≅ g. This is u, and w is its value at G. The pair (u, w) is unique up to `inv` cells. For a general h : σ → τ, cone_h : Φ(h)·π_σ ≅ π_τ is **notation** for the composite of Φ(h)·u_σ⁻ˡ, Φ at the cell cone_h of the case X_i, and u_τ. (C3) and (C4) are consequences and not separate choices of cells: two `inv` cells of model morphisms with the same ends out of the initial model are joined, by INIT-J2 at the loop model.

π_σ ∘ Λ c is the cone π_σ precomposed with Λ c. Φ(h) is the action of h on cones. On the objects of θ it exists because θ is covariant in X. On the arrows of θ it needs their naturality along h, which is derived for cones that factor through a leg π_σ, and Φ(h) is used only on those (`notes/reviews/lemma-cyl-check-2026-12-22.md` §6). π_{X,Δ} is the leg at the variable model. W has no variable of Δ. The coherence clauses that "(higher)" stands for are: (C1) Λ is natural in W (derived, above), (C2) cone cells are cells of model morphisms, with the condition above at a general Φ, (C3) cone cells compose and are unital (derived, above), (C4) each of these in every dimension (derived, above), with W ⊗ Dᵏ for W (`notes/binder-representability.md` §2, B.1 step 5). They are the standard coherence of a limit's universal cone, which chapter 6 states through the transfor shapes Tr_n.

**Instances.**
- *Δ empty.* No model varies, the cone rule is vacuous, and BREP is chapter 6's limit rule: ∀().Φ = lim_Θ[θ], with the universal cone as its leg and `uni` in horn form as Λ, β, η and the higher clauses. This covers ⊤, ×, pullbacks, commas, homs, cotensors, and lax and weighted limits.
- *Θ = D⁰, θ = X_i.* Then Φ(W) = (W → X_i), and ∀Δ.X_i is the initial model μΔ (below).
- *Both nontrivial.* Semantically ∀Δ.Φ is lim_Θ[θ] evaluated at the initial model. For example ∀(X, z, s). Hom_X(z, s z) is the hom of ℕ from 0 to 1. These instances are derivable from the two pure ones through the span translation (below); stated as part of the schema they need nothing.

**BREP in the multimap judgment (E1, E2; ledger S40; `notes/chapter8-brep.md` §3, §7.2).** BREP is read in chapter 8's multimap judgment, of which unary maps are the arity-1 case.
- *(E1) List apex.* The apex may be a list Φ of objects, possibly holding shape inputs ⟦Dᵏ⟧. (Here Φ names the apex list and Ψ the cone target, written Φ in the rule above; the apex objects are over Γ alone, as W is.) BREP-intro concludes Λ c : (Φ ▸ ∀Δ.Ψ). The cone target Ψ(Φ) is a finite context of multimap entries, each of which contains the apex block Φ exactly once, as one consecutive block of inputs and never in an output; Φ may be empty (for A\ᵐC, whose entry has Φ as a block of its label `mix`, an empty Φ is read as the unit). BREP's higher clause "W ⊗ Dᵏ in place of W" is the apex (W, ⟦Dᵏ⟧).
- *(E2) Multimap entries.* A bound context Δ may contain multimap entries x : (S₁, …, S_k ▸ T), possibly with the label `mix` (chapter 8, §8.1), which (BREP-label) carries to the generic model. The entry is an (OP) whose S is the tensor of the S_i; a source may be a tensor of X with itself (e.g. (X, X ▸ X)), which is accessible: ⊗ preserves filtered colimits in each variable, so X ↦ X ⊗ X preserves sifted colimits.
- *Variance of cone targets.* In a multimap entry of a cone target, each bound sort X_i occurs only in the output, under the target condition, and the sources are X_i-free apart from the apex block. (A source occurrence would make the target contravariant in the model, and its limit over models would be the value at a terminal model.)
- *Chapter 8's instances.* U ⊗ V := μ(X, m : (U, V ▸ X)); the unit I := μ(X, x : ( ▸ X)); A\C := ∀().(e : (A, Φ ▸ C)) and C/A := ∀().(e : (Φ, A ▸ C)) with apex Φ; A\ᵐC the same as A\C with the entry labelled mix(A|Φ). Their generic models and legs are chapter 8's m, tt, e^ℓ, e^r, e^m, and its rows other than the shape-pair row, with their cut goals, are derived from BREP's universal property, curried through \ and / at other slots (chapter 8, §8.0, §8.3; the unit row at ⊤ with A1, (×-out) with C1′).
- *Soundness.* In Cat_ω, multimaps are Map(X₁ ⊗ … ⊗ Xₙ, Z) for Campion's Gray tensor, a representable closed multicategory (Hermida 2000 [recall]). (E1) instances are Gray closedness, the content of chapter 8's evaluation rows. (E2) entries are operations out of a tensor. §9.3's source condition covers them, with X ⊗ X admitted by (E2) above. An entry labelled `mix` reduces by C1′ to an ordinary one: the models of μ(X, m : (A, W ▸ X) mix(A|W)) are those of μ(X, m : A × W → X). So BREP's soundness argument applies unchanged. Derivability of the cut goals at levels ≥ 1 is as far as BREP's higher clauses reach (ledger S52(b)).

**The carrier datum (ledger S78(a3), S90; `notes/grpd-k-cotensor.md` §§5, 9).** `grpd_k` on a carrier is notation. On an unbased sort, or one whose base has the datum (so that the relative datum is the absolute one), it stands for two entries:
```
s_X : C_kX → C_{k−1}X                       an (OP)          (k = 1: s_X : [⟦D¹⟧, X] → X)
ε_X : d_X ∘ s_X ⇒ 1_{C_kX},  inv            a (CELL)
```
Here C_jX := [⟦Dʲ⟧, X], and d_X is the degeneracy (chapter 3, §3.2). `⋆^{≤n}` adds the filler fill_X (§9.1).
- *Entry forms.* The source is a finite lax limit of the sort, so it is `acc` and `lim`. The target is `lim`, and d_X is a term over Δ, so it may occur in the cell's boundary.
- *Base parts.* They are trivial on an unbased sort, since C_j⊤ = ⊤. Over a base with the datum, d♭ := s_B and β♭ := ε_B.
- *μΔ's datum.* (O-init) is (GRPD-intro) at μΔ. Its premise is that a generic level-k cell α of 𝒦(Y, μΔ) is `inv`. π_{X,Δ} ∘ α is `inv` by the use rule read from the entries. Its horn-form Λ is `inv` by (LAM-inv), its comparison by the witness `cmp`, and Lemma C finishes (`notes/grpd-datum.md` §7.1.1 (v) with the level-k use rule).
- *Proposition B.1.* It runs with these entries. The legs are strong at s by Lemma R and cotensor functoriality, and at ε because κ is natural in the object (`notes/grpd-k-cotensor.md` §5). The models of Δ with the datum are the models with carrier in Cat_{k−1}, because the datum is a property. So μΔ is the initial model among those.
- *Status:* argued, and independently checked (`notes/reviews/grpd-k-cotensor-check-2026-12-22.md`, fixes applied). Lemma D items 1–3 are argued and read for the absolute datum. Items 2–3, legs strong at s and at ε, are one instance of Lemma A of `notes/object-mark-certificates.md` §1, so every map between objects with data is strong (`notes/grpd-k-cotensor.md` §5; `notes/reviews/grpd-items-under-equiv-check-2026-12-23.md`). The relative datum (with r := ⟨d_A, C_{k−1}q⟩) and cells between strong morphisms (step 5 of Proposition B.1) are argued in the same section and not yet read.
- *No primitive use left* (ledger S90(o); `notes/object-marks-as-data.md` §§2.2, 2.6, checked in `notes/reviews/object-marks-as-data-check-2026-12-22.md`). `grpd_k` on a sort X over a base B, or on a unary operation, is **the relative datum**, two entries:
  ```
  s_X : C_kX ×_{C_kB} C_{k−1}B → C_{k−1}X        an (OP)
  ε_X : d_X ∘ s_X ⇒ π₁,  inv                      a (CELL)
  ```
  The source is the homotopy pullback of the vertical k-cells, a finite limit of the sort and the base, so it is `acc` and `lim`, as for the absolute entries and the relative `linv_p` entries below. When B has the `grpd_k` datum they are the absolute entries. Its use rule is derived at every level and gap: at level k by relative Lemma U, through the comparison p θ ≅ d_B(−) built from the element of Inv(p θ); above level k by T0 with verticality kept; in an inner gap when S is `grpd_N` for some numeral N, by the mirror test C° at X\S (`notes/reviews/components-test-check-2026-12-23.md` §5); otherwise at the last gap only, since GT′ needed (GLB) with globes on the right, which the kernel does not have (chapter 8, (CONN)).

**The low-cell datum (ledger S82, S90).** For a finite p, `linv_p` on a sort X with p_X : X → B is notation for p − 1 pairs of entries, one for each d with 1 ≤ d < p. They are over the full sub-object V_d of invertible d-cells (chapter 3, §3.2):
```
s_d : [⟦Dᵈ⟧, X] ×_{[⟦Dᵈ⟧, B]} V_d(B) → V_d(X)     an (OP);  base part π₂
ε_d : ι ∘ s_d ⇒ π₁,  inv                           a (CELL); base part the pullback's own cell, inv
```
- *Meaning.* The points of the source are a d-cell u of X, an `inv` d-cell of B and an `inv` comparison from u ▹ p_X to it, that is, by (S-conj), the d-cells u with u ▹ p_X `inv`. So the d-th pair says that such a u is `inv`. ι is mono, so the pair is a property. On an unbased sort the pair is s_d : [⟦Dᵈ⟧, X] → V_d(X) with ε_d : ι ∘ s_d ⇒ 1, `inv`. For p = ∞ the mark is `grpd_1`.
- *Generic model.* μΔ → B has the datum: the d-cell u of μΔ is `inv` as soon as its image in B is. In Γ, Δ the cell π_{X,Δ} ∘ u is `inv` by the use rule for X, so its Λ is `inv` by (LAM-inv) (chapter 3, §3.3), and u is joined to that Λ by an `inv` cell. This is the premise of the former FULL-uni into V_d(μΔ), at a generic point. With the full image, (FULL-uni) asks for the factoring over Core([⟦Dᵈ⟧, μΔ]) instead, which (CORE-uni) gives from the same invertibility; the step is reread in `notes/full-image-and-core-draft.md` §4.
- *Free sorts* (T-init, §9.1). For the signatures of (T-init), that is unbased sorts whose parameters and capped sorts have the datum, μΔ° carries `linv_p` by Lemma V of `notes/groupoid-core.md` §1.30 (checked with precisions, applied). It runs Lemma F's bounded recursion on [⟦Dᵈ⟧, μΔ°] jointly over the dependence closure of the marked sort. Lemma V used the k-cores, so this entry is **not derived** since the removal of the fibration types (ledger S108).
- *Scope.* V_d(X) is not known to be a right-strong target, so INIT's directed (higher) clause and (INIT-lax) do not cover a `linv_p` carrier with p ≥ 2.
- *Status:* argued; the entries are checked in `notes/reviews/sub-narrowing-section4-check-2026-12-22.md`, and Lemma V in `notes/reviews/lemma-v-check-2026-12-22.md`. The relative form with source [⟦Dᵈ⟧, X] ×_{[⟦Dᵈ⟧, B]} V_d(B) is the pullback that check describes in its §1, and it is argued there.

BREP binds the sorts and variables of Δ in a premise, forms an ordinary object ∀Δ.Φ, states its universal property by cells, and makes no judgment a term. It is the kind of binding former §0.2 allows, not a universe. It has the shape of a published limit rule (a former, a universal cone, a factorization with β and η cells); the binder is its one new feature.

**Initial models (INIT, derived).** Write μΔ := ∀Δ.X. INIT's rules follow from BREP at Φ = X by Freyd's argument done in the syntax (Proposition B.1 of `notes/binder-representability.md` §2): the generic model's operations are Λ-terms, o_μ := Λ_Δ(o ∘ S(π_{X,Δ})), with boundary corrections for hom-valued targets and cells; INIT-J1 is BREP-β, rec_σ := π_σ; the leg at the generic model is the identity, by BREP-η, the cone rule and Λ on cells; and INIT-J2 follows from that and the cone rule. No span translation, (HR) or SSC is used. The cone rule cannot be dropped: without it J2 fails in the βη term model of System F (Proposition B.2).
```
(INIT-form)  Δ positive in X   ⟹   μΔ : ⋆   and a model  η : Δ[μΔ/X]          (the generic model)
(INIT-J1)    Γ ⊢ σ : Δ[A/X]
             ⟹  rec_σ : μΔ → A  and an invertible cell  rec_σ ∘ η ≅ σ          (a model morphism)
(INIT-J2)    two model morphisms h, h' : μΔ → A from η to σ
             ⟹  an invertible cell  h ≅ h'  of model morphisms
(higher)     derived, under (PW) below: a level-k cell between model morphisms is a model
             morphism into the lax cotensor [⟦Dᵏ⟧, A] with the pointwise model
```
*Side condition (PW) (ledger S81, S82).* The pointwise model on the lax cotensor exists only under (PW). Call a source S *right-strong* if it has a right strength for ⊗, i.e. natural maps S(Y) ⊗ Dᵏ → S(Y ⊗ Dᵏ), and a target T right-strong if it preserves the lax cotensors –/⟦Dᵏ⟧. The rule uses the listed cases only. (PW) says that every operation w of Δ whose source mentions X satisfies one of
- (PW-rs) w has a right-strong source (X, X-free, ×, F ⊗ X, **pseudo** limits, colimits) and a right-strong target (X, ⊤, **pseudo** limits);
- (PW-inv) w is an `inv` **cell** r : u ⇒ v : S → T with S and T right-strong, and u, v built only through right-strong objects (so that u and v at A/⟦Dᵏ⟧ are the transposes of u and v at A);
- (PW-grpd) every sort w involves has the datum `grpd_1` (an ∞-groupoid; over bases with that datum, or as vertical cells over a fixed base);
- (PW-mark) w is an entry that `grpd_k` or `trunc n` unfolds to (the carrier datum s_X, ε_X, fill_X, "The carrier datum" below; not the entries of `linv_p`, p ≥ 2, which A/⟦Dᵏ⟧ need not satisfy). The datum is a property, and A/⟦Dᵏ⟧ has it by (T-exp), so no pointwise operation has to be built.

"Pseudo" matters: chapter 9's `lim` includes lax and partially lax limits, and Hom_X, a lax limit, is excluded below. Why (PW-inv) needs right-strong S and T: r at A/⟦Dᵏ⟧ is wanted as a path between two maps S(A/⟦Dᵏ⟧) ⊗ Dᵏ → T(A), and precomposing r_A with S(A/⟦Dᵏ⟧) ⊗ Dᵏ → S(A) gives it, since invertible cells are paths in mapping spaces. An `inv` cell is natural only along the squares that are arrows of S(A), so with S = X/K (maps W ⊗ K → X) an `inv` cell need not have a pointwise model. Counterexample (`notes/reviews/spec-collapse-audit-2026-12-22.md` §2, D2): K = BN, Δ = (X, p : ⊤ → X, r : const_p ⇒ const_p : X/K → X, `inv`), A = (K ⊗ ⟦D¹⟧) ⊔ BZ with p in BZ. The two ends i₀, i₁ : K → K ⊗ ⟦D¹⟧ lie in different components of A/K, so r may take the values 0 and 1 in Aut(p) = ℤ, while a pointwise r′ at the point K ⊗ ⟦D¹⟧ → A of (A/⟦D¹⟧)/K forces them equal (`CaTTExp.HIT.LaxCotensorInvPW` checks the combinatorics of the component split; the presentation of BN ⊗ ⟦D¹⟧ is cited). Likewise `grpd_k` for k ≥ 2 does not make the mismatched cells invertible: ‖A‖_n for n ≥ 1 has carrier `grpd_{n+1}` and its sq out of P_{n+2}(X) is an excluded shape, and it passes by (PW-mark), not (PW-grpd). (PW) fails for sources X ⊗ F, X ⊗ X, [K, X], X/P, cell variables out of X, and targets Hom_X or [K, X] when the source mentions X, because the Gray orientation of the cotensor's shape input cannot pass F, X or Dʲ. Counterexample: Δ = (X, x, f, g, α : f ⇒ g) at A = I ⊗ I (`notes/reviews/init-lax-level-second-reading-2026-12-22.md`; first found in `notes/reviews/kernel-soundness-2026-12-22.md` §5). Swapping the orientation does not help. No rule is unsound. INIT-J1/J2, uniqueness up to invertible cells at every level (the free-loop argument uses a pseudo limit), and BREP with its own (higher) clause (apex W ⊗ Dᵏ) hold for every positive Δ. Only this derived directed clause, and (INIT-lax) below, need (PW). (PW-inv) is for cells only: for an `inv` operation such as d : [K, X] → X the mismatch is in the shape of the source, not in a cell, and labelling d does not remove it (counterexample: `notes/archive/reviews/signatures-by-construction-check-2026-12-22.md` §4). For a sort over a fixed base B the cotensor is the one over B, [⟦Dᵏ⟧, A] ×_{[⟦Dᵏ⟧, B]} B, with the same condition (`notes/reviews/signatures-by-construction-2026-12-22.md` §5). A nested μΔ′ is a right-strong source when Δ, Δ′ together satisfy (PW), as for List(X). Examples: ℕ, lists, W-types, colimits, R-A⁺, HITs and chapter 8's objects satisfy it (PW-rs); truncations ‖A‖_n through (PW-grpd) for n ≤ 0 and (PW-mark) for n ≥ 1; the image through (PW-inv), since r : π₁ ⇒ π₂ : X ×_B X → X has right-strong source and target and passes through the projections only. The lax walking idempotent does not satisfy it (already open, F11e(c)).
The cotensor is chapter 8's A/⟦Dᵏ⟧ (maps W → [⟦Dᵏ⟧, A] are W ⊗ Dᵏ → A), with source and target the restrictions to the two faces of Dᵏ. Chapter 6's limit over (Dᵏ)° is the same object with the ends named the other way (chapter 6, §6.5; at higher levels through the shape-pair row, chapter 8, §8.4). For a context hom-shaped in X (cocone contexts, Δ_Γ), a model in this cotensor is the Gray cylinder of Δ with the entry index first (`notes/unified-engine.md` Lemma U4.5).
"Invertible" here is chapter 3's `inv`. BREP's comparison cells β and cone are arrows, `inv` by (path) with the witness `cmp`. η and the coherence cells of (C1)–(C4) are derived, and `inv` as lifts and composites. Λ on cells is `inv` when every body cell is `inv`, by (LAM-inv) (chapter 3, §3.3), which is sound because Λ on cells inverts the equivalence 𝒦(W, ∀Δ.Φ) ≃ Cone(W) on cells, and a cell of cones is invertible when all its components are. So the leg at the generic model, gen ⇒ id, is `inv` over any initial model, set or not, and so are composites such as swap ; swap ⇒ id. INIT's conclusions `rec_y inv`, `uni inv` and `uni_y inv` are derived, and their inverses come from chapter 3, §3.3, with no further formers. A model σ supplies an element of Inv at every label of Δ.

**Side condition and decision procedure.** Positivity is syntax-directed and decidable, like strict positivity for inductive types: walk the source and target of each operation and check it against the clauses for `acc` and `lim` above, and check each label's clause, which is an ordinary typing judgment over Γ. The target condition on a cone target Φ is the same walk on θ. Λ's premise is a typing judgment over Γ, Δ, and "W over Γ alone" is a syntactic check. No decidable syntax can be exact for single contexts outside this class: with a fixed BG for a finitely presented group G, `⊤ → BG` has an initial model iff G is trivial, which is undecidable (Adian–Rabin). So the kernel checks the uniform class.

**Example.**
- ℕ := μ(X, z : ⊤ → X, s : X → X); List(B) := μ(X, n : ⊤ → X, c : B × X → X); a finitary W-type is μ(X, c_i : B_i × X^{n_i} → X).
- ‖A‖_n := μ(X : ⋆^{≤n}, g : A → X), i.e. μ(X : ⋆^{grpd_{max(n+1,1)}}, g : A → X, sq : u₀ → v₀ over P_{n+2}(X)) (with ctr : ⊤ → X added at n = −2) once the notation of §9.1 is unfolded: a recursive higher constructor, the hub-and-spoke definition, with Theorem C its n = −1 case. Here INIT-J1 and INIT-J2 are the two truncation rules Tr-J1 and Tr-J2.
- The free object on an object-labelled graph is μ(X, x_v : ⊤ → X, e : B_e → Hom_X(x_v, x_w)), which is R-A⁺. The target Hom_X(x_v, x_w) is a pullback of the **lax** cotensor [⟦D¹⟧, X], so it is limit-preserving. (The fibre of the cartesian cotensor over (x_v, x_w) has only the invertible 2-cells of X as its 1-cells, so it is not the hom; F11a.) The initial model is V ⊔_{∐_e (⊤ ⊔ ⊤)} ∐_e ΣB_e.
- *Cell constructors (HITs).* A context whose sources do not mention X is a cell complex: μΔ is the iterated pushout of A ⊗ ∂⟦Dᵏ⟧ → A ⊗ ⟦Dᵏ⟧, one per cell variable (`notes/higher-inductive.md`, Thm A). Under a `grpd_k` mark, Theorems A and B are read for Δ without the datum constructors, with the result reflected into Cat_{k−1}. With the datum unfolded, s_X's source mentions X, but the initial model is the same ("The carrier datum", below). (X, b : ⊤ → X, l : b → b) is the directed circle BN, the free (∞,ω)-category on a loop; with `l inv`, or with `X : grpd` (∞-groupoids are a reflective class closed under limits and colimits; it unfolds to the constructors s_X, ε_X with the same initial model, above), it is the circle S¹ = BZ. (X, n, s : ⊤ → X, m : A → Hom_X(n, s)) is the Gray suspension ΣA. Under `grpd` the result is the CW complex of HoTT's non-recursive HITs (Thm B). Recursive cell constructors are admitted too: (X : grpd, g : A → X, sq : π₁ ⇒ π₂ : X × X → X) gives ‖A‖₋₁ (Thm C). Without `grpd`, with A = ⊤ and sq read pseudo-naturally, the initial model is the walking idempotent (Thm S); read lax, as a cell variable's filler (X × X) ⊗ ⟦D¹⟧ → X is, it is not (Prop C″), and the lax initial model is open (ledger F11e(c)). Dependent elimination for every Δ and every family p : E → μΔ follows from INIT-J1/J2 by the Awodey–Gambino–Sojakova argument (Thm D).
- *Rejected: a target that does not preserve limits.* Δ = (X, t : ⊤ → ⊤ ⊔ ⊤) has models Cat_ω ⊔ Cat_ω and no initial model. The same holds for (X, t : ⊤ → X ⊔ X).
- *Why morphisms are strong, and the lax universal property (derived).* A marked-lax morphism is lax on unmarked variables and strong on marked ones: its comparison at a variable w : S_w(X) → T_w(X) is a map S_w(A) → T_w([⟦D¹⟧, B]) from w_N ∘ S_w(h) to T_w(h) ∘ w_M, invertible when w is marked. Strict initiality among such morphisms is the wrong target: with every variable lax it fails for every non-empty μΔ without cells between bare projections (two inequivalent maps into μΔ × [1]), and the pointed-object counterexample (two maps to ([1], 1)) is its simplest case. The right lax statement holds and is **derived** from INIT, with no new rule:
```
(INIT-lax)   Δ satisfying (PW),  N a model,  (h, c) : μΔ ⇝ N  marked-lax (all unmarked comparisons in the lax orientation)
             ⟹  a cell  rec_N ⇒ h  of marked-lax morphisms, unique up to an invertible cell at every level
```
So rec_N is an initial object of the lax hom (a terminal one for the oplax orientation). Proof: cells rec_N ⇒ h are strong model morphisms into the comma B ↓ h, which carries a model built from the pointwise model on [⟦D¹⟧, B] and the comparisons, so INIT-J1/J2 apply (`notes/marked-init.md`, Theorem L; a truncated Agda version for ℕ with a lax successor, `CaTTExp.HIT.LaxRec`). Mixed orientations have no universal object (a lax and an oplax point give a coslice times a slice). Cells *declared in* Δ may be non-invertible, so directed structure is available inside models.

- *Addition, with BREP's formers.* ℕ := ∀(X, z, s).X, zero := Λ(z), suc := Λ(s ∘ π_{X,Δ}). add := Λ((m, n) ↦ π_{(X, π_{X,Δ}(n), s)}(m)) with W := ℕ × ℕ, taking the leg at the model (X, π_{X,Δ} n, s), which is a model in context Δ. BREP-β gives π_σ ∘ add ≅ the σ-iteration directly. add(zero, n) ≅ n and add(suc m, n) ≅ suc(add(m, n)) follow from B.1.

**The impredicative reading.** Write ∀Δ. X for μΔ. A map W → ∀Δ. X is the same as a family of maps W → A, one for each model (A, σ), natural along model morphisms. System F's ∀X. (ΦX → X) → X is the case Δ = (X, a : ΦX → X). The naturality is built into INIT-J2, and it is essential: without it the encoding lacks η (Awodey–Frey–Speight, arXiv:1802.02820), and the plain dinatural end is wrong already for ℕ in Set, whereas strong (Barr) dinaturals are exactly the numerals (Paré–Román 1998, Prop. 1). The end ∫_{(A,σ)} A can exist where no initial model does: for ⊤ → 2 it is ∅. So the naturality is BREP's cone rule, not a plain end, and the positivity side condition admits only contexts with an initial model, where ∀Δ.X is μΔ. A wider decidable class is not needed and not pursued (ledger S52(a); Proposition A.1 of `notes/binder-representability.md` §4 handles coproduct targets over a connected constant source).

**The span translation (admissible, not needed for the rules).** Conversely, INIT derives BREP's Φ = X instance only through relational parametricity over spans (Proposition B.3). rec_σ is a strong model morphism from η to σ, and BREP-β at an open term t says that t is natural along it. Every term of the kernel has an admissible translation over spans and finite spines of spans (Reynolds' arrow for the internal homs, INIT over bases for μ), and the graph of rec_σ is such a span, so the translation of t over it gives the cell, and the coherent cone comes from the translation over spines. So the two presentations are interderivable given SSC, with no circularity: the translation is used only in the direction INIT ⇒ BREP. Over BREP the translation stays admissible, and its clauses for BREP's own formers use only BREP over the span-model context, the derived J1/J2 and the cone rule (Proposition B.4, sketch). The restriction on W is necessary, as is the strength of the morphisms. Along lax morphisms the parametricity is directed, and it has no decidable exact side condition (`notes/parametricity.md` §5).

**Semantics.** Sound in Cat_ω for limit-preserving accessible targets, accessible sources and strong morphisms: the forgetful functor from models creates limits and is accessible, so an initial model exists (Adámek–Rosický; Kerodon 9.4.9, 9.5.1–9.5.2), extended to finite contexts with cells. The target class is maximal among uniform ones: for a constant source A, having initial models for every A is a left adjoint to the target, which forces the target to preserve limits. The dual rule, final models of copositive contexts, is unsound in general (the right adjoint to base change along the non-exponentiable {0<2} → [2] does not exist), and it is not part of the system. Some coinductive objects are derivable anyway: streams ℕ\B, and more generally SnocList(E)\A as the final coalgebra of A × (E\–) for any A and E, follow from INIT and chapter 8 alone (Agda-checked, 1-truncated: `CaTTExp.Coinductive.Streams`, `ConstArity`). Dependent-arity M-types: the coalgebra form for inductively given P needs no descent; the terminal-dialgebra form is not derivable without universality of finite coproducts, which DESC gives for finite copowers (Prop. U, §9.2; `notes/coinductive.md` §4–5, F12c). BREP's soundness is inherited: Φ = X by this theorem and B.3, the empty bound part by chapter 6, and mixed Φ at sketch level (`notes/binder-representability.md` §5).

**Status.**
- BREP as the stated rule: the decision of `notes/binder-representability.md` §6 and `notes/design-decisions.md` §13 (ledger S52). Proposition B.1 (BREP derives INIT): **proved** at level 0; the higher levels are a sketch from the coherence clauses (C1)–(C4). Agda, 1-truncated over an abstract interface: `CaTTExp.HIT.LimFormInit` (steps 1–4 of B.1, independently reviewed). Agda, binder kernel: `Binder/Brep`, `Binder/BrepCoh`, and INIT's formers as BREP terms with INIT's types on examples (`Binder/BrepInit`, `BrepInitExamples`, `BrepInitCohExamples`, `BrepInitCohComposite`); open: BinderLaws, cones over diagrams of dimension ≥ 2, uni_y, and (C1)–(C4) at a general diagram (ledger S52(b)).
- The widest sound decidable side condition for the bound part: not pursued (ledger S52(a): no design element needs a wider one).
- Soundness and maximality: **proved** (verified researcher answer). The answer states the theorem for any presentable category of carriers, "such as C, a slice, or the intersection of the specified marks", which covers several sorts over bases.
- **Not derivable** from finite limits, finite colimits and DESC: **proved** (verified researcher answer, `notes/conjectures/answered/universe-free-initial-models-r2-2026-11-22.md`). A model with full finite descent and DESC-tr (eventually-connected sequences of arrows of spaces) has no initial model for (X, a : A → X, l : X ×_{X×X} X → X). ℕ on its own *is* a theorem of DESC (ΩS¹ with Sattler–Wärn's sign construction), but which contexts follow from descent is undecidable (contractibility of finite complexes), so INIT stays one rule.
- The span translation: **proved**. The reification lemma for single coherences (HR) it needs is from a researcher answer, verified, with an independent review passed. It also uses the review-checked E5 r5 Appendices B1–B3, and it assumes SSC: prescribed-boundary fullness of ordinary CaTT on finite strong-Steiner contexts, which is RC_id(∞), settled in `notes/relative-coherence.md` (`notes/conjectures/answered/diagram-parametricity-r2-2026-12-14.md` Part III, `-r6-2026-12-15.md`; `notes/parametricity.md`; ledger S46).
- Over L: BREP, INIT and their examples are stated natively (lax cotensors, W ⊗ Dᵏ, strong morphisms). The span translation holds over L too (§9.0 row 9.3): (HR) is proved for the coherences of L, without relative coherence across objects. No rule depends on it.

**Source.** `notes/binder-representability.md`; `notes/universe-free-principles.md` §4; `notes/parametricity.md` (span translation); ledger F10, F10f, F10h, S46, S52.

## 9.4 Families, induction and the natural numbers

**Construction (no rule).** A family over B is a map p : E → B; a section is a map s : B → E with an invertible cell s ; p ≅ 1. Dependent elimination is **derived** from non-dependent universal properties (Awodey–Gambino–Sojakova's argument). For ℕ = μ(X, z, s), this gives recursion with uniqueness (INIT-J1, INIT-J2) and induction.

**Directed path induction and the Grothendieck construction (removed).** Directed J (DJ_L: the comma projection a ↓ C → C is the free cocartesian fibration on a), the Grothendieck construction G (a diagram over a graph shape glued to a cocartesian fibration, with G₁, G⁺, G_k) and encode–decode for graphs and localised graphs were stated with the fibration types and derived from descent. They are **not derived** since 2026-12-23 (ledger S108), and they are open questions there. Their former text is `git show ace1cb4a:spec/09-ordinary-math.md`.

**Status.** Dependent elimination for shapes ⟦Γ⟧ and for ℕ: **proved** (note level). Over L it holds as stated (its cylinders are invertible).

**Source.** `notes/ordinary-math.md` §4; `notes/universe-free-principles.md` §3.3, §5, §6a; ledger F1, F10b, F10d, F10f, F10g.

## 9.5 Quotients and the integers

**Construction.** ℤ := μ(X, z : ⊤ → X, s : X → X inv), the initial object with a point and an automorphism. The label `inv` gives an element of Inv(s), and with it l = s⁻ˡ and r = s⁻ʳ with λ_s : l ; s ≡ 1 and ρ_s : s ; r ≡ 1 (chapter 3, §3.3). Inv(s) is a property, and maps out of ℤ are determined by z and s (Altenkirch–Scoccola, Thm 2.4). Equivalently, ℤ ≃ Hom(x, x) in the localisation of ⟦L⟧ at s, a finite pushout (chapter 7, §7.3), by encode–decode with M = {s} inverted (§9.4).

**Truncations and quotient sets.** ‖X‖_n is an INIT instance (§9.3); its higher levels and dependent elimination are derived. A quotient set is the 0-truncation of a localisation (a pseudo coequaliser); ℚ is a quotient of ℤ × ℕ.

**Effective quotients (EX)**, that R → X ×_Q X is invertible for an equivalence relation R ↪ X × X on a set X with Q := ‖coeq(r₀, r₁)‖₀, and ℤ ≃ Hom(x, x) in the localised loop, were derived by encode–decode from descent. They are **not derived** since the removal of descent (ledger S108). ℤ ≃ Hom(x, x) is true in Cat_ω (Dwyer–Kan).

**Status.** Trunc_n's derived levels and the quotient's universal property: **proved** (note level).

## 9.6 Function sets

**Rules (rows of the chapter 8 table).** Function sets come from the marked residual A\ᵐB. Two structural principles are rows of the F.7.4 table, so they get (GB-cut) and (GB-dcut) like every other row (chapter 8, §8.3). Weakening is the unit row, because chapter 8 has one sort and its unit is ⊤ (§8.1, §8.8; ledger S40). **(×-out)** is the product row (ledger S53, `notes/no-go-reexamined.md` §1; independent check §4.1). Neither replaces a use of a universe: they relate ⊗ to ×.
```
(unit)      row: H = (L, ⊤, R ▸ Z),       B = (L, R ▸ Z)                         ⊤ = lim_ε = ⟦D⁰⟧, the unit of ⊗

(×-out)     row: H = (L, A × W, R ▸ Z),   B = (L, A, W, R ▸ Z) with mix(A|W),    r(x) = x ∘ κ_{A,W}
            no premise on A, W or Z; any L, R, shape inputs included
```
- **× is ⊗ with its mixed cells inverted.** C1′ (`notes/conjectures/gray-vs-cartesian.md`, proved and verified): κ_{A,W} : A ⊗ W → A × W is the localization of A ⊗ W at its mixed cells. This is "pseudo = L + invertibility of the mixed cells" (chapter 3, §3.5) for objects. mix(A|W) and its lemmas are in chapter 8, §8.1.
- **L-× is derived**, in every premise form. As a row it would read "A linv_p, W linv_q, B grpd_{p+q} ⟹ (A × W, S ▸ B) ≃ (A, W, S ▸ B)". It is (×-out) followed by the target lemma for `mix`. The groupoid-source forms (p = ∞ or q = ∞) are the source clause. (p, q) = (1, 1) is "B grpd_2", contraction at (∞,1)-category targets. Agda `Gray/Biclosed/ProdMarked.agda`, `clauses⇒graded`.
- **What `mix` adds beyond L-×.** A map out of A × W into an arbitrary B is a multimap whose mixed cells are invertible, so it is expressible wherever that can be shown, not only where an h-level clause shows it. For example, a pseudo-natural transformation into a 2-category B is a map D¹ × C → B, and the exact locality criteria (Theorems 1.4 and 1.5 of the locality-classes answer, which depend on B's core or on the particular map) are statements about particular multimaps rather than missing premise forms.
- The unit row at ⊤ is **weakening**: (L, ⊤, R ▸ Z) ≃ (L, R ▸ Z). From it come the projections out of ⊗, and the comparison κ_{A,W} : (A, W ▸ A × W) by ×'s `uni`. It also identifies chapter 6's elements ⊤ → C with chapter 8's points ( ▸ C).
- **Why the clauses have the bounds they have.** The target clause is maximal: if every map A ⊗ W → B inverts the mixed cells for all A, W, then `B grpd_2`. The source clause is maximal too: A is an ∞-groupoid iff κ_{A,I} is an equivalence for the interval I (Theorem 1.2 of the locality-classes answer). The graded bound is sharp for every (p, q) (Theorem 1.3). Among comparisons from a lax construction to a stricter one, the product is the only one that needs a row: the colimit members are derived from use_k and the colimit's universal property, and the members for other limits are false even at sets (the cospan pt →⁰ D¹ ←¹ pt has lax limit pt and pseudo limit ∅; `notes/vestigial-review.md` §9.2).

**Derived (F8), at every pair.** With [A, B] := A\ᵐB, the exponential rules (exp), (exp-λ) and (exp-uni) at every level are derived for **every** A and B: ev := the (×-out) cut of e^m (which is `mix` by (GB-evm)), λf := the marked-evaluation cut of f ∘ κ (`mix` by closure), and β, η and uniqueness come from the two rows. Agda `ProdMarked.ExpMix`. Where the target or source clause applies, A\ᵐB ≃ A\B, since every multimap is then `mix`. So ℕ\B is the cartesian exponential B^ℕ for every B, and A\B is the cartesian exponential for every `grpd_2` B. Under P, F8 is derived the same way.

**Side condition and decision procedure.** Template matching as in chapter 8 (Lemma GB-dec). The element of Inv(□_t) is written in the term, so nothing is searched for. The elaborator finds one from the declared data, then the target lemma with the largest p and q it can derive (finitely many atoms), then the source lemma, then closure.

**Why these rows are needed.** Without them the kernel derives no projection (A, W ▸ A), no comparison κ, and no unitor (W, ⊤ ▸ W). A graded countermodel shows this: Day convolution on ℕ-graded ω-categories, where the ⊗-unit is not ⊤. With weakening and even F8, contraction at sets is still not derivable: a filtered countermodel has A ⊗ W = y(2) and A × W = y(1). Its × and ⊗ are unrelated, so it is not a model of (×-out) either. Under any intrinsic locality definition of `grpd_k`, the filtered model still refutes contraction (`notes/grpd-locality.md` Theorem 3.1, Agda `Locality/FilteredNoKappa.agda`). These results say that (×-out) adds content. They are not evidence against it, since (×-out) is sound.

**Example.** For g : ℕ → ℕ\ℕ, the diagonal n ↦ g(n)(n) + 1 needs ev out of ℕ × (ℕ\ℕ): (×-out), with `mix` from the target lemma (ℕ is `trunc 0`, so `grpd_1`), or from the source lemma. The pointwise sum of two sequences needs only weakening.

**Semantics.** Both rows are sound in Cat_ω.
- Weakening: the unit of Campion's Gray tensor is the point, which is terminal.
- (×-out) at every gap: chapter 8, §8.3, *Semantics of the product rows* (C1′ with target L\(Z/R)).
- The clauses: target, Theorem 1.3 of the locality-classes answer through C1′, with the exponential-ideal property of Cat_{k−1} for a general gap; source, `notes/vestigial-review.md` Proposition 9.3 (an ∞-groupoid A is colim_A pt, and – ⊗ W and – × W preserve colimits, so κ_{A,W} is an equivalence).
- **Model scope:** the inductive Cat_ω and every finite n by proof (Campion's cube density); the coinductively complete model by transfer through its reflector (Campion Thm 3.14, Cor. 3.15).

**Status.**
- (×-out), the lemmas for `mix` and the marked residual: **proved** relative to the verified answers (C1′; locality classes) and Proposition 9.3; independently checked (`notes/no-go-reexamined.md` §4.1).
- Non-derivability (two countermodels) and maximality: **proved** (note level). Soundness of each countermodel for every chapter-1–9 rule is at sketch level.
- Agda (1-truncated, over the abstract model interface): `Gray/Biclosed/ProdMarked.agda` (binary, L and R empty; independently reviewed), on top of `FunSets.agda` and `FunSetsLoc.agda`. Block gaps and the cell-level reading are not in Agda; the witnessed intro is `Gray/Biclosed/MixIntro.agda` (abstract interface, independently reviewed). The atom `linv_p` is in `Uniform/ObjectMarks.agda`.
- Witnessed introduction (MIX-intro): §8.1 (sound and semantically exact at sketch level, independently checked; ledger S53).

**Source:** `notes/no-go-reexamined.md` §1, §4.1; `notes/ordinary-math.md` §6.5.1–6.5.2; `notes/vestigial-review.md` §9; ledger F8, F8a–F8d, S49(i), S53.

## 9.7 Colimits indexed by objects

**Colimits indexed by an object (not derived).** A diagram indexed by an object I was a cocartesian fibration E → I (G, §9.4), with its lax colimit as the total space, its pseudo colimit as a localisation, pointwise left Kan extensions and sequential colimits. With the fibration types removed this has no statement in the kernel (ledger S108).

Colimits *inside* an object C are declared structure: a marking with a filler rule. **Θ-density** (B as the colimit of its pasting-diagram elements) is an instance over an internal Θ and gives extensionality of transformations for arbitrary domains (F5b, F5c drafted).

**Object-valued recursion (no rule).** The internal Θ and the realisation functor (F5d) come from a family U → Θ₀ over the set of rose trees, defined by recursion. It is an INIT instance: U := μ(X, p : X → Θ₀, a : Φ_p(X) → X over Θ₀), where Φ_p(X) has fibre ∨_j ΣX_{t_j} over node(ts). Lambek's lemma and descent over the set Θ₀ gave the fibres U_{node(ts)} ≃ ∨_j ΣU_{t_j}; with descent removed this step is **not derived** (ledger S108). (Here X is a sort over the base Θ₀ in the sense of §9.3's "several sorts, over bases"; with a single unbased sort, p's constant target Θ₀ would violate the target condition. F11b.)

**R-cot⁺ over a set base (no rule).** For a set I and q : U → I, the object [q, B] → I, whose maps from W over I are the maps W ×_I U → B, is an equaliser inside I × U\(B ⊔ ⊤) (the closed-structure hom of chapter 8, read as partial maps): the i-th component lands in B and the others in ⊤. Descent over the set I split W over I (**not derived** since its removal, ledger S108), and decidable equality on I comes from INIT. Over a non-discrete base, R-cot⁺ would be a right adjoint to base change along q, which exists only for exponentiable q; it is not part of the system.

**Status.** The constructions are finite: **proved**. R-U and R-cot⁺ used descent over a set and are **not derived** now (ledger S108). **Source:** `notes/ordinary-math.md` §6; `notes/universe-free-principles.md` §4.3, §6b; ledger F5, F5a–d, F10c.

## 9.8 Lax functors

**Construction (no rule).** For a finite category A whose nerve has finitely many non-degenerate simplices (in particular ⟦P⟧ for a finite loop-free shape P), A^lax is the finite context with one variable of dimension n for each non-degenerate n-simplex σ of N(A), whose source and target are the composites given by σ's oriental boundary. It is computed from A by recursion on n, like the shapes of chapter 5 (for P it is Street's orientals glued along the simplices). A normalised oplax functor A ⇝ B is a substitution A^lax ⇒ B, equivalently a map ⟦A^lax⟧ → B.

**Derived term dcoh_S.** For parallel n-terms u, v over A^lax and a set S of non-degenerate (n+1)-simplices of N(A) with
```
∂(Σ_{σ ∈ S} σ) = w_n(v) − w_n(u)        (in the normalised chain complex Λ(A))
```
there is a term dcoh_S(u, v) : u → v: a composite of the variables σ ∈ S, whose boundaries relative coherence (chapter 5, §5.1) connects to u and v. Its strict image is the unique cell of c_∞N(A) with support S, so terms with different S are different cells, which is why the support is part of the data.

**Side condition and decision procedure.** A^lax is computed from A. The equation on S is a finite 0/1 linear system, decided by enumeration. It decides whether dcoh_S exists.

**Example.** In O₃ there are two distinct 2-cells f₀₁ ; f₁₂ ; f₂₃ ⇒ f₀₃, with supports {012, 023} and {013, 123}, related by the 3-cell. A rule "a cell u → v whenever a support condition on (u, v) holds" would identify them; that is why S is part of the data.

**Semantics.** Λ(A) is strongly loop-free unital Steiner, so c_∞N(A) ≅ νΛ(A); its (n+1)-cells u → v correspond exactly to the admissible S. A^lax is a strong-Steiner context, so it satisfies relative coherence and ⟦A^lax⟧ ≃ c_∞N(A) (chapter 5, §5.1). Sound for strict B through dimension 3 (Gagna); for weak B, maps c_∞N(A) → B are the definition of normalised oplax functors.

**Status.** Support criterion: **proved** (verified researcher answer, `notes/conjectures/answered/lax-functor-refinement-2026-11-18.md`). One mechanism (A^lax as a computed context, dcoh_S derived): **proved** (sketch, `notes/ordinary-math.md` §7.4; ledger S43). An object former A ↦ A^lax for arbitrary objects A is not part of the system and is not pursued (S43(b): nothing uses it). Over L: as stated, since within one hom L is plain CaTT. (The studied uniform core loses the criterion at non-`ord` targets: `notes/reviews/ch9-uniform-L-2026-12-16.md` §3.) **Source:** `notes/ordinary-math.md` §7; ledger F6, F6a, S43.

## 9.9 Filler tactics (admissible, no rule)

**Algorithm (graph filler).** In a graph context, two parallel cells with the same flattened path are connected by one coherence over the chain context Θ_k. This is RC(1) and its higher analogue for graphs.

**Algorithm (globular filler).** Compute strict normal forms as labelled pasting trees (merge = composition, flatten = substitution), lift by position trees, and return `coh Θ_τ (ũ → ṽ)[λ]`. That this term is well typed whenever the two cells have the same normal form is proved (`FillTotal.fill-total`), so the output needs no separate check.

**Algorithm (localised filler).** In a localised graph (inverse data as context variables), same reduced word ⇒ explicit 2-cell from graph fillers and whiskered cancellations.

**Status.** All three: **Agda-checked** as certified tactics; the graph filler is total in every dimension (`GraphFillerTotal`, `.Higher`), the globular filler succeeds on every parallel pair with the same normal form (`FillTotal.fill-ok`). The marked (pseudo) version is not pursued, because nothing uses it (ledger F4c). Over L: the graph and localised fillers emit only interchange-free coherences (chapter 5, row H1) and hold in every core; the globular filler holds as stated (§9.0 table). **Source:** `notes/ordinary-math.md` §3; ledger F2, F2a–c, F4a, F4c.

## 9.10 Open surface questions

**Q9.1. Whether `trunc n` is written or inferred.**
- *Option A: declared only* (T-var), everything else derived by the closure rules. Visible; a missing declaration is a type error.
- *Option B: inferred for every object built by limits, homs, coproducts and INIT instances,* with declarations only for variables. Less writing; inference must run the closure rules eagerly on every object.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (inferred for formers, declared for variables). The checker already runs (T-lim) and (T-init) on every object, in milliseconds per file. `linv_p` passes through limits only by way of `grpd_1`.

**Q9.2. How INIT instances are introduced.**
- *Option A: as a positive context* (`μ(X, z : ⊤ → X, s : X → X)`, with rec and the uniqueness cells as INIT's notation for BREP terms). No new syntax; the user sees the context INIT checks.
- *Option B: a declaration form* (`inductive N | zero | succ N`) elaborated to the positive context and INIT's terms. Familiar; the elaborator owns the translation, and positivity errors must refer back to the declaration.
- **Decision (evidence: `notes/surface-decisions.md`):** Option A (positive context, named with `let`). Of the vignettes' four initial models, only ℕ fits `inductive N | zero | succ N`; ℤ, S and S¹ need marks or cell constructors, which is context syntax again.

**Q9.4. Whether the filler tactics run automatically.**
- *Option A: on request* (`fill`). Predictable cost.
- *Option B: at every hole whose type is a parallel pair with the same normal form.* Least writing; a failed fill must be reported in terms of normal forms, which the user may not recognise.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (automatic at holes whose two ends have the same normal form). The globular filler is certified total on that class (`FillTotal.fill-ok`), so an automatic fill never fails where `fill` would succeed. A failure prints the two normal forms with definitions folded. The marked filler is not pursued (F4c). Built in `checker/` as the hole filler (`notes/surface-producers.md`).
