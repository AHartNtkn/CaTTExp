# Chapter 9. Ordinary mathematics

The criterion (`catt-survey.md` §13, in the project files): for any ordinary structure, we can **build an object that behaves like an instance of it**. This chapter lists what that needs (sets, the natural numbers with induction, quotients, families and dependent sections, colimits indexed by objects, function sets, lax functors) and how each is obtained.

Without universes, the jobs a universe would do are taken by two things.
- **The first or the last structure of a signature** (§9.3) is the kernel's one universal-construction schema. Last structures are limits (chapter 6) and coinductive objects. First structures are initial models, which give colimits (chapter 6, §6.3), free objects (chapter 7), inductive objects, truncations and object-valued recursion.
- **Descent** (§9.2) says that a family over a colimit is the same as a compatible family over its pieces. It is two operation symbols, over the finite definition of a fibration. Limits and INIT do not give it (`notes/descent-vs-init.md` §§2–3: in Set with discrete homs the circle is the point, so ΩS¹ ≄ ℤ).

The chapter also has the h-levels, defined as data (§9.1), with their closure clauses, two rows of the chapter 8 table (§9.6), and admissible constructions: lax functors as substitutions into a computed context (§9.8) and filler tactics (§9.9). None has definitional equations.

**Where each construction of ordinary mathematics comes from.**

| Construction | Obtained as | Status | Over L (§9.0) |
|---|---|---|---|
| Disjoint, universal coproducts (T-coprod) | a theorem of (DESC) | **derived**, read (`notes/descent-and-what-it-gives.md` §§4.6, 4.11) | — |
| Effective quotients (EX) | a theorem of (DESC) | **derived**, read, for any equivalence relation (`notes/descent-and-what-it-gives.md` §4.10) | — |
| Lax colimits as Grothendieck constructions (G) | a theorem of (DESC) | **derived**, read: a family over an object glued from a graph (`notes/descent-and-what-it-gives.md` §3), and its total object as a lax colimit (`notes/universality-new-kernel.md` §5) | — |
| G⁺ (object-labelled edges) | the same theorem: the edges form any object P over V × V | **derived**, read (`notes/descent-and-what-it-gives.md` §3) | — |
| Directed J (DJ) | terms from the telescope Fib(X) | **derived**, read: (DJ-sec_L), (DJ-uni_L) (`kernel-summary.md` §11) | — |
| Truncations ‖X‖_n | instance of INIT with the `trunc n` datum on the sort (`⋆^{≤n}` unfolded, §9.1) | proved, given INIT | same |
| Free objects on graphs and object-labelled graphs (R-A, R-A⁺) | instances of INIT | proved | same |
| ℕ, lists, finitary W-types | instances of INIT | proved | same |
| Object-valued recursion on rose trees (R-U) | instance of INIT; its fibres from disjoint, stable coproducts | **derived**, `notes/recursive-families-and-sequential-colimits.md` §§1, 2, unread | — |
| R-cot⁺ over a base I, for a fibration U → I | a last structure with source U ×_I X (§9.3) | derived, by (form) and (lift) (§9.7) | — |
| T-graph, T-loc | formerly from encode–decode with descent | **not derived** (ledger S108) | — |
| Higher inductive objects (circle, spheres, suspensions, torus, ‖A‖₋₁ by a squash constructor) and their directed analogues (directed circle BN, directed spheres, Gray suspension) | instances of INIT with cell variables; dependent elimination by Theorem D of `notes/higher-inductive.md` | proved (note level, F11) | same (cells read lax) |

**Notation.** As in chapter 6 (§6.5), [⟦Θ⟧, C] is the **lax** cotensor, whose 1-cells are lax squares. So the fibre of [⟦D¹⟧, C] → C × C over (a, b) is the full Hom_C(a, b), which T-hom⁻ and INIT's higher clause need; the cartesian cotensor would give only the invertible 2-cells of C as 1-cells of that fibre (ledger F11a).

The chapter is stated over the kernel L. Its sources were written under P, the pseudo ambient. §9.0 says for each statement what it says over L and with what status, and which parts stay P-only.

## 9.0 Chapter 9 over L

The notes behind this chapter (`notes/ordinary-math.md`, `notes/universe-free-principles.md`) were written under P, the pseudo ambient. The kernel is L (chapter 2). This section says, for every statement of the chapter, what it says over L and with what status, or why it stays P-only (ledger S56). Entries marked *(S56)* were independently checked (`notes/reviews/ch9-uniform-L-2026-12-16.md`; ledger S60(b)).

**Where P and L can differ.** Two places, and only these:
1. *Cells between maps.* Under L a k-cell between maps W → C is a lax transfor W ⊗ Dᵏ → C. Under P it is pseudo, Dᵏ × W → C. Many statements of this chapter already use the lax reading: the lax cotensor of the Notation paragraph, W ⊗ Dᵏ in the higher clauses for limits and INIT, and the marked-lax morphisms of INIT-lax. Those statements are native to L.
2. *Interchange across objects.* Under L, middle-four interchange of two cells between maps is a directed cell (chapter 2), invertible only when a factor is `inv` (INV-fac) or the target object makes it so (use_k). Under P it is an invertible coherence, and the ambient presents a homotopy 2-category.

Inside an object, interchange is an equation in both, as in 𝒦 (chapter 2).

**Lemma 9.0 (when P and L agree) (proved on paper, given SSC; `notes/collapse-lemma.md` §7, the two-tier form).** Let a P derivation satisfy (H): for every coherence coh_{Δ,A}[σ] occurring in it (types included) and every summand ΣΘᵢ of Δ, either σ(aᵢ) is `grpd_2`, or σ sends the whole summand to identity-like data (terms that mention no variable of positive dimension). Then it is a derivation of L, with the same strict images, up to invertible cells. *Argument.* The translation tr of Theorem 3.5.2 goes coherence by coherence. The comparison cells it inserts may contain coherences that send summands to identities at an unmarked object (for instance at the generic domain W = σ(a₀)). The collapse map R replaces each such coherence by the coherence over the context with those summands removed, with the same type (`collapse-lemma.md` Lemmas 2.1–2.3) and the same acceptance on SC_𝔉 (Lemma 3.1; Agda-checked by evaluation on instances, `Gray/Collapse.agda`). Every mixed Gray cell of a collapsed coherence lands in a surviving hom-target, which is `grpd_2` by (H), so it is `inv` by use_k. That is the only use Theorem 3.5.2 makes of its `ps` marks, and the reversed interchangers P uses are their derived inverses (chapter 3, §3.3). So R ∘ tr is an L derivation. With W unmarked, (H) admits unitors 1_W ; f ⇒ f and every composite padded with identities on W. A genuine endo-cell of W used as a summand still needs W `grpd_2`. In particular P and L agree on derivations in which the target of every summand that is not sent to identities has `trunc n` for some n ≤ 1 (sets, propositions, 1-categories), since `trunc 1` entails `grpd_2` (§9.1). The final target alone is not enough: use_k is applied at the 0-target of each mixed cell, which can be an intermediate object. So for discrete targets P and L agree.

**Model scope.** Every soundness claim in this chapter is a claim about Cat_ω (sometimes also strict models). Cat_ω is a model of L (chapter 2, §2.2), so these claims give soundness of L plus chapter 9 in its intended model.

**Statement by statement.**

| § | Statement | Over L | Status over L |
|---|---|---|---|
| 9.1 | `trunc n`, T-fill, T-inv, T-ctr | native: defined as the datum that δ_n is invertible (§9.1); a level-k cell into C is a lax transfor c ⊗ Dᵏ → C | definitions over L; T-fill above level n + 1 sketch (S74). The Agda instance (`src/CaTTExp/Trunc/`) has `trunc n` as a primitive and extends the P checker |
| 9.1 | T-var, T-cum, (O-init), entailments with `grpd_k` | library definitions of data (chapter 3, §3.2); `Uniform/ObjectMarks.agda` is the elaborator's algorithm | as stated |
| 9.1 | T-lim | native: closure under genuine lax limits, any marking | proved by the transfor entry lemma in V (`notes/vestigial-review.md` §8.2) |
| 9.1 | T-hom | verbatim: Hom_C(a, b) is the pullback of the lax cotensor, a marked limit, so (M) applies at its legs | as stated (proof reads only the horn shapes of §6.2, shared by P and L, and (M)) |
| 9.1 | T-unit, T-exp as closure of the data | native (S36, S51) | as stated |
| 9.1 | T-hom⁻ at n = −1 | verbatim (T-hom⁻ already uses the lax cotensor) | paper only, sound in Cat_ω, as stated |
| 9.1 | (O-pd), T-init, (O-colim) and (O-init-g) at k = 1, (T-hom-pt) over the core | from (DESC) and INIT | **derived**, read (`kernel-summary.md` §11, "Derived again with descent") |
| 9.1 | (O-colim), (O-init-g) above k = 1 | verbatim | written, read (`notes/lost-results-still-wanted.md` §1) |
| 9.1 | T-hom⁻ at n ≥ 1 | verbatim | **not derived** (ledger S108) |
| 9.1 | T-coprod | from (DESC) | **derived**, read (`notes/descent-and-what-it-gives.md` §§4.6, 4.11) |
| 9.1 | T-trunc | native (the carrier datum of ‖A‖_n) | as stated |
| 9.1 | T-graph, T-loc | verbatim | **not derived** (ledger S108) |
| 9.3 | first and last structures, INIT, INIT-lax | native: lax cotensors, W ⊗ Dᵏ, strong morphisms; INIT-lax is marked-lax | as stated |
| 9.3 | examples: ℕ, List, W-types, ‖A‖_n, R-A⁺, HITs, addition | native. Cell constructors are read lax (filler (X × X) ⊗ ⟦D¹⟧ → X); the pseudo reading of `sq` (walking idempotent, Thm S) is the P reading | as stated. "μΔ is the free (∞,ω)-category on …" is the reading in Cat_ω |
| 9.3 | the span translation (Props. B.3, B.4) | **holds over L** (`notes/reviews/c5plus-gluing-fourth-reading-2026-12-22.md` §2). (HR) is proved for every coherence of L (`diagram-parametricity-r6`), and it uses SSC only as a theorem about ordinary CaTT terms in single homs. Relative coherence across objects, which fails in L (S37(e′)), is not used. The full image is an initial model, so it is covered; (img) and (cells) are operations | not needed for any rule (the rule of §9.3 is stated without it) |
| 9.4 | families, sections, dependent elimination (AGS; Theorem 4.1 of the note) | verbatim, with marked (pseudo) cylinders, since θ and ρ are invertible | as stated |
| 9.5 | ℤ := μ(X, z, s inv); ‖X‖_n; quotient sets | native (INIT) | as stated |
| 9.5 | ℤ ≃ Hom(x, x) in the localised loop | from (DESC) by encode–decode | **derived**, read (`notes/descent-and-what-it-gives.md` §4.1) |
| 9.5 | EX | from (DESC) | **derived**, read (`notes/descent-and-what-it-gives.md` §4.10) |
| 9.6 | (unit), (×-out), the lemmas for `mix`, F8 derived | native: rows of chapter 8's biclosed kernel, stated over L; "under P, F8 is derived the same way" | as stated |
| 9.7 | object-indexed colimits (lax colimit as total space, pseudo colimit as localisation, Kan extensions, sequential colimits) | from Fib(X) and (DESC) | lax colimits and Kan extensions **derived**, read; sequential colimits **derived**, `notes/recursive-families-and-sequential-colimits.md` §§3–5, unread |
| 9.7 | R-U, R-cot⁺ | R-U from INIT, R-cot⁺ a last structure | R-U: fibres **derived**, `notes/recursive-families-and-sequential-colimits.md` §2, unread; R-cot⁺: derived (§9.7) |
| 9.8 | A^lax and lax functors as substitutions A^lax ⇒ B | native (a computed context) | as stated |
| 9.8 | dcoh_S and the support criterion | verbatim (within one hom L is plain CaTT) | as stated. (Under the studied uniform core the criterion fails at non-`ord` B; `notes/reviews/ch9-uniform-L-2026-12-16.md` §3.) |
| 9.9 | graph filler, localised filler | interchange-free coherences (chapter 5, §5.0, row H1) | as stated: H1 coherences need no hypotheses |
| 9.9 | globular filler | sound as a tactic (its output is checked) | as stated |


## 9.1 h-levels

**Definition** (`notes/rules-from-wanted-results.md` §4.4, read by "Prove SUB's binder laws", 2026-12-23). For n ≥ −2, "C is n-truncated" ("C is an n-category": every cell into C of level > n is invertible and fillable) is **data, not a primitive**. For m ≥ 1 let P_m(C) := lim_{(∂Dᵐ)°}(const C), the finite lax limit whose maps W → P_m(C) are parallel pairs of level-(m−1) cells of 𝒦(W, C), with legs u₀, v₀ (the universal pair; P₁(C) = C × C, u₀, v₀ = π₁, π₂), and P₀(C) := ⊤. Let C_jC := [⟦Dʲ⟧, C] and m := max(n, 0), and let
```
δ_n : C_mC → P_{n+2}(C),     x ↦ (1_x, 1_x)  (n ≥ 0),     x ↦ (x, x)  (n = −1),     the map to ⊤  (n = −2).
```
C is **`trunc n`** when δ_n is invertible. The datum, which `C : ⋆^{≤n}` adds to a context or a signature, is
```
s_C : P_{n+2}(C) → C_mC,     ε_C : δ_n ∘ s_C ≡ 1          (n ≥ −1)
s_C : ⊤ → C,                 ε_C : s_C ∘ ! ≡ 1_C          (n = −2)
```
For n ≥ −1 one equation is enough: δ_n has a retraction r, a source face, so s_C ≡ r ∘ δ_n ∘ s_C ≡ r, and s_C ∘ δ_n ≡ 1. So the datum is a property. "Relatively trunc n" for p : E → B is the same in the slice over B. `grpd_k` has the same form, with d_C : C_{k−1}C → C_kC in place of δ_n (chapter 3, §3.2).

*The invertibility and the filler.* The datum gives, for n ≥ −1,
- the `grpd_{max(n+1,1)}` datum: for n ≥ 0 and u a cell of level n + 1, (u, u) ≡ (1_x, 1_x), so u is degenerate. For n = −1 any two maps into C are joined by ≡, so [⟦D¹⟧, C] ≃ C;
- the filler **fill_C** : u₀ → v₀ over P_{n+2}(C): contract the cell (u₀, v₀) ≡ δ_n ∘ s_C, which gives u₀ ≡ v₀ with the boundary fixed.

Conversely the two give the datum. At n = −2, ctr_C := s_C, and ε_C gives fill_C and the `grpd_1` datum.

Use rules, all **derived** (no new operation symbols):
```
(T-fill)  C trunc n,  u, v : B parallel cells into C of level ≥ n + 1   ⟹   fill(u, v) : u →_B v,  fill(u, v) inv
(T-inv)   C trunc n,  n ≥ 0,  u a cell into C of level n + 1             ⟹   u inv
(T-ctr)   C trunc (−2),  c : ⋆                                          ⟹   ctr(c) : c → C
```
- (T-fill) at level n + 1: fill(u, v) := β ; fill_C ∘ ⟨u, v⟩ ; β⁻ through the cone ⟨u, v⟩ : W → P_{n+2}(C); it is `inv` by use_k.
- (T-fill) at level ≥ n + 2: from the level-(n+1) datum by the HoTT argument p ≅ fill(a, a)⁻¹ · fill(a, b), with the Gray naturality cell of fill_C along the 1-cell (1_a, p) of P_{n+1}(C) (built with the collapse D¹ ⊗ Dᵐ → Dᵐ⁺¹) in the place of path induction; use_k makes that cell invertible (`notes/trunc-definable.md` §3, sketch; the algebraic step is **Agda-checked**, `Locality/TruncDefined.agda`). One finite term per level, like a coherence of a given dimension.
- (T-inv) is use_{n+1} (chapter 3, §3.3) at the `grpd_{n+1}` datum above. (T-ctr): ctr(c) := ctr_C ∘ !_c. (T-cum) and the entailment `trunc n ⇒ grpd_{n+1}` are lemmas: the first adds one level of fillers, the second is shown above.
- (TRUNC-intro) (chapter 3, §3.9) is a substitution: a generic witness over (X, u, v) instantiated at X := P_{n+2}(C) and the universal pair is fill_C, and conversely.

**Soundness of the definition** (sketch, `notes/trunc-definable.md` §4). In Cat_ω the space of witnesses is contractible when C is n-truncated (r : [D^{n+2}, C] → P_{n+2}(C) is then an equivalence) and empty otherwise (the witness gives (TRUNC-intro)'s premise, whose soundness is `notes/grpd-locality.md` §9.3′ Q2, independently checked). So `trunc n` as data is a property, and INIT's strong morphisms see exactly the n-truncated objects.

**How the clauses below are read.** Each clause that concludes `trunc n` concludes that a witness exists. (T-lim), (T-hom), (T-hom⁻), (T-exp) and (T-unit) are lemmas: the witness is computed syntax-directedly from the object term (the constructions are those of `notes/grpd-locality.md` §9.2 for (TRUNC-intro); sketch), so the elaborator produces it and the kernel re-checks it (S62), and at the surface `⋆^{≤n}` is written like an object mark. (T-var) is the datum. (T-trunc) and the `trunc` case of (O-init) are the generic model's own s_X and ε_X. For (T-init) the witness is computed from Δ by recursion on heights (`notes/truncation-of-initial-models.md`; argued, independently checked; its core **Agda-checked** for groupoids in `Descent/TInitDerived`). The elaborator builds it, and the kernel has no clause or operation symbol for it. (O-pd) is derived from (T-hom-pt), in every dimension, by encode–decode at the vertices and FULL, now the full image, (`notes/truncation-of-initial-models.md` §5.1; argued, independently checked). (T-hom-pt) is a lemma too, for every C and every n ≥ 1 (`notes/rule-replacements.md` Part B; argued, independently checked in `notes/reviews/t-hom-pt-lemma-check-2026-12-22.md`). Its premise is judged in a context extended by two points, as the former (FULL-uni)'s was by one, and it takes the datum of Hom_C(x, y) there. *Proof idea.* C is `trunc n` when the restriction r : P_{n+2}(C) → [⟦Dⁿ⟧, C] is an equivalence. The premise and (G-abs) (formerly chapter 6, §6.10, removed, ledger E32) gave this over Core(C) × Core(C). Over Core(C) × C, and then over C, it follows by gluing r into a fibration over a cylinder and descending along Core → C: DESC at v = + for the target pole, and at v = − for the source pole (§9.2). The inverse of r gives the filler. At n = 0 the statement is false, by ⟦D¹⟧. So **no rule that concludes `trunc n` is primitive.** The lemma gives the `grpd_{n+1}` datum. (T-hom-pt) and (T-init) conclude (as a **cell clause**, S78: every cell of level ≥ max(n+1, 1) into C, resp. μΔ, is `inv`, from which the `grpd_{max(n+1,1)}` datum is (GRPD-intro); `notes/grpd-k-cotensor.md` §6) and a term u₀ → v₀ over P_{n+2}(C), resp. P_{n+2}(μΔ). Neither is an operation symbol of the kernel. The elaborator does not build either term yet: the native checker still accepts (T-init) as a clause, and neither checker has (T-hom-pt) or (O-pd) (ledger E32).

Introduction and closure rules. They are of three kinds (ledger S49(h), `notes/vestigial-review.md` §7.2):
- **one principle for every atom.** (T-var) and (O-init) read declared data; every clause below is a library definition of a datum, applied by the elaborator and checked by the kernel as a term (chapter 3, §3.2; ledger S90(o)). (T-cum) and the other entailments are inclusions of locality classes. (T-lim) is one clause for every atom and for every marking. For `trunc n` and `grpd_k` it is also one proof: each is the kill or invert mark of a contextual condition stable under the cone-entry operations, and the transfor entry lemma closes every such mark under genuine lax limits (`notes/vestigial-review.md` §8.2);
- **closure lemmas of particular data:** (T-unit), (T-hom), (T-hom⁻) at n = −1. These are library definitions of data (chapter 3, §3.2); none is primitive. Read `trunc n` and `grpd_k` as locality for a generator table. Then (T-hom), (T-hom⁻) (with exactly its stated exceptions), (T-lim) at these atoms and the ⊤ half of (T-unit) are its finitary introduction rules, all justified by one argument (`notes/grpd-locality.md` §5.2; Agda `Locality/HomClauses.agda`, relative to the locality definition read as an iff; ledger S51(b)). With the witnessed intros (GRPD-intro) and (TRUNC-intro) (chapter 3, §3.9), (T-unit) at ⊤, (T-lim), (T-hom), (T-hom⁻) and left (T-exp) are admissible (sketch), and are kept as syntax-directed shortcuts. Without those intros they are not derivable (the n-truncated-groupoid reading below refutes (T-hom⁻)). (T-exp), both residuals: `B trunc n ⟹ A\B trunc n, B/A trunc n` and the same for `grpd_k`, is a lemma of this kind too. Its datum comes from (GRPD-intro) and (TRUNC-intro), whose premises are the uses use_k and (T-fill) at A\B and B/A, derived below (F8; the right residual via the any-gap reading of chapter 8, §8.1). (T-lim), and a substitution into a variable with the datum, need the datum itself. Its soundness is the same closure argument (`notes/vestigial-review.md` §10). Each is a theorem about one class, not about all of them. Truncation is not closed under colimits, for example (the circle is a colimit of points), so no general colimit or INIT clause exists;
- **derived:** (T-trunc), below.
- **derived again from (DESC) and INIT, and read (ledger S108):** (O-pd), (T-init) for initial models with operations K × ∏ⱼ [Aⱼ, X] and for ℤ, (O-colim) and (O-init-g) at k = 1, (T-hom-pt) over the core, (T-coprod) (`kernel-summary.md` §11, "Derived again with descent"). **Written and read:** (O-colim) and (O-init-g) above k = 1 (`notes/lost-results-still-wanted.md` §1; `notes/reviews/colimits-fibre-by-fibre-check-2026-12-23.md`). **Not derived:** (T-hom⁻) at n ≥ 1, (T-graph), (T-loc). Their former statements are in `notes/rule-replacements.md`, `notes/truncation-of-initial-models.md` and `git show ace1cb4a:spec/09-ordinary-math.md`.
```
(T-var)    declarations may carry a truncation  C : ⋆^{≤n};  substitutions must certify it
(T-cum)    C trunc n  ⟹  C trunc (n+1)
(T-unit)   ⊤ trunc (−2);   ⊥ trunc (−1)
(T-lim)    every object vertex of γ has trunc n  ⟹  lim_{Γ^μ}[γ] trunc n   (any marking;
           likewise for every object mark of §3.2, the inner ones under their contextual reading, S36(a))
(O-init)   X carries the object mark m in Δ, and X is unbased or its base carries m
           ⟹  μΔ m         (read off Δ; S36; a shortcut for the generic model's datum, §9.3 "The carrier
           datum", S78(a3)). For any other sort X over B, only the
           relative datum of μΔ → B follows (§9.3, Labels)
(T-hom)    C trunc n,  a, b : ⊤ → C  ⟹  Hom_C(a, b) trunc (n − 1)          (n ≥ −1)
(T-hom⁻)   (s, t) : [⟦D¹⟧, C] → C × C  relatively trunc (n − 1)
           ⟹  C trunc n                       (n = −1)
```
Derived:
```
(T-trunc)  ‖X‖_n trunc n                                     (the carrier datum of ‖X‖_n, §9.3)
```

**Side condition and decision procedure.** Syntax-directed on the object; the level of a cell is read off its type. T-init reads the context Δ, which is finite syntax. T-hom⁻'s premise is a relative truncation judgment on the boundary map, which covers the homs over every generalised point; it is proved like any other judgment, not searched for. The range of n is read off syntactically. Stable under substitution because declared truncations are certified (T-var).

**Example.** Bool := ⊤ ⊔ ⊤ is a set by (T-coprod), and ℕ, ℤ and rose trees are sets by (T-init). That the loop L = (x, s : x → x) has ⟦L⟧ trunc 1 is (T-graph), which is not derived (ledger S108).

**Relation to `grpd_k`.** `C grpd_k` (chapter 3) makes cells of hom-dimension ≥ k invertible: C is an (∞, k−1)-category. `C trunc n` makes them also fillable above level n: C is an n-truncated object. `trunc n` implies `grpd_{n+1}` (and `grpd_1` for n < 0); the converse fails. Both are lemmas (the first is shown above). `Uniform/ObjectMarks.agda` **Agda-checks** them, with the substitution lemma, for a presentation in which `trunc n` is an atom.

**Semantics.** T-inv is about cells of level ≥ 1: a level-0 cell is a map, and maps into a proposition need not be equivalences, so for n < 0 the clauses are T-fill and T-ctr only (the Agda encoding already reads it so). Closure under limits (T-lim) and homs (T-hom): proved against the specified horn shapes of §6.2 (`notes/ordinary-math.md` §2.3, F3c). T-lim needs only J1/J2; T-hom also uses the marked-leg property (M) of partially lax limits stated in §6.1 (components over a marked generator are invertible), which holds in strict models and for every `uni` cell. Invertibility of the fillers is semantic: the fillers are derivable `uni` terms. T-hom⁻: sound in its range, since n-truncation is tested on globes and the fibres of `Map(⟦Dᵏ⟧, C) → C^≃ × C^≃` are maps into homs; a k-cell of C is a (k−1)-cell of a hom, which settles every k > n when n ≥ 1, and contractible homs force C ≃ ⊤ or ∅ when n = −1. T-init: sound, since the Adámek tower stays inside n-truncated objects, which are closed under coproducts (n ≥ 0), finite products and filtered colimits, and an `inv` mark is a reflective condition closed under these. That last point is not enough by itself, because the reflection can leave the n-types. With two `inv` operations X × X → X and a parameter that is not a set it does (π₂ ≠ 0 already at n = 1). Hence `inv` operations are limited to X → X. (One such operation with several inputs, or any number at n = 0, is still true semantically, `notes/t-init-inv-operations.md` §2, but is not derived and not part of the lemma.)

**Status.**
- T-fill at level n + 1, T-inv and T-ctr are definitions; T-fill at levels ≥ n + 2 is a **sketch** (`notes/trunc-definable.md` §3), with only its algebraic step Agda-checked (`Locality/TruncDefined.agda`). `src/CaTTExp/Trunc/` **Agda-checks** all three for the presentation with primitive operation symbols, as coherences over fixed non-pasting contexts (F9). Closure under limits and homs: **proved** against the specified horn shapes, for every Γ whose horns exist (note level, F3, F3c).
- T-coprod, T-init, (T-hom-pt) over the core, (O-pd), and (O-init-g) and (O-colim) at k = 1: **derived** from (DESC) and INIT, read (the list above).
- T-hom⁻ at n ≥ 1, T-graph and T-loc: **not derived** (ledger S108).
- T-hom⁻: **paper only**. It is semantically sound (sketch). Without (GRPD-intro) and (TRUNC-intro) it is not derivable: if `trunc n` is read as "n-truncated groupoid" (and relative `trunc n` as "relatively n-truncated and conservative"), every other rule stays sound and T-hom⁻ fails at ⟦D¹⟧. So without T-hom⁻ not even ⟦D¹⟧ trunc 1 is derivable, and T-graph and T-loc, including their relativised forms, rest on it (proved, sketch; the 1-truncated version is in `CaTTExp.Descent.TruncGrpdModel`, which does not encode the relative premise; F10f, F10g). Non-admissibility is not claimed.
- Over L, the rest of this section holds as stated (§9.0 table).
- Open: F3b (Hedberg route), F3c.

**Source.** `notes/ordinary-math.md` §2; `notes/universe-free-principles.md` §3.3, §6a; ledger F3, F9, F10d, F10g.

## 9.2 Descent

The fibration types and the old descent rules (DESC₀, DESC_{k+1}, DESC-univ), with (FIB-tr), (tr-mark), (tr-lift), (tr-cc) and (LOC-fib), were removed on 2026-12-23 (ledger S108). They had been added because no finite list of entries could state a cocartesian fibration. A finite list does state it: a fibration is a map with a lift ℓ for the universal cell of its lax comma, where Inv of one map of objects says that ℓ is a lift. This is the context Fib(X) of `kernel-summary.md` §7 (`notes/fibrations-by-lifts.md`). An older form, by an algebra on the lax comma, agrees with it (`notes/fib-two-forms-agree.md`). Transport along lax cells, base change, composites, the free fibration a ↓ C → C and directed path induction are built from that context with no new rule (`notes/descent-from-algebras.md` §2).

Descent is a genuine assumption. Limits and INIT hold in Set with discrete homs, where ΩS¹ is the point (`notes/descent-vs-init.md`). It is one rule with a fixed arity, **(effective)**: every gluing datum over a glued base gives a fibration with those restrictions. That its transport along a directed cell is the given map follows (`notes/descent-one-rule.md` §2, read). The other half of descent as it is stated for ∞-topoi, **(universal)**, that every fibration over a glued base is the gluing of its restrictions, is a theorem. It follows from last structures with a source N ×_P X and from (lift) at an arrow, and so does the rule for cartesian fibrations (`notes/descent-is-effectivity.md`, read). At a gluing cell of type ≡ the base is a pseudo pushout and the datum an equivalence; at type → the base is the Gray cylinder A ⊗ ⟦D¹⟧ and the datum an arbitrary map. The operations **(DESC)**, which glues B and C along one cell between maps A → S of type → or ≡, and **(DESC-maps)**, which says that the map object between any two fibrations over the glued base is the pullback of the map objects of the pieces, are derived from it for every span (`kernel-summary.md` §11; `notes/descent-comparison-form.md`, read). The results below are proved from them. The statement of the rule is in `kernel-summary.md` §7, and its consequences are in `notes/descent-and-what-it-gives.md`. Every colimit over a finite index is reached by attaching one cell at a time, using (DESC) at most twice per cell and never along a cell of dimension ≥ 2 (`notes/descent-finite-colimits.md`, read with fixes). Results marked **not derived** in §§9.1, 9.4, 9.5, 9.7 are the ones whose proofs from these rules are not done (ledger S108; `notes/lost-results-triage.md`). The former text is `git show ace1cb4a:spec/09-ordinary-math.md`.

## 9.3 Objects with a universal property: the first and the last structure of a signature

The kernel has one universal-construction schema. A **signature** is a list of operations and cells on a variable object. The rule gives the *first* structure of a signature, the one with a map to every other, or the *last* one, the one with a map from every other. Limits are last structures (chapter 6). Initial models are first structures, and colimits and free objects are among them (chapter 6, §6.3; chapter 7, §7.2). Coinductive objects are last structures too. A second part of the rule, (nat), says that every term over a variable structure is natural. Descent (§9.2) and the rules (img) and (cells) (§6.8) are separate.

### Signatures

A **signature** Δ over Γ (in older notes a positive context) is a context that extends Γ by entries:
```
(SORT)   X : ⋆                                 a carrier, or sort
(OP)     d : (S₁, …, Sₙ ▸ T)      n ≥ 0        an operation
(CELL)   r : u → v,   r : u ≡ v                a cell, u and v parallel terms over the earlier entries, between multimaps (S₁, …, Sₙ ▸ T)
```
The sources Sᵢ and the targets T are **covariant expressions**:
```
F ::= K | X | μΔ′ | ∀Δ′            K an object over Γ,  X a carrier of Δ
                                   Δ′ first, with the carriers of Δ in its sources only and its base over Γ
                                   Δ′ last, with the carriers of Δ in its targets only
```
"In its sources only" speaks of the types of the entries of Δ′. The terms u, v and those inside Δ′ are any terms, so opaque definitions may occur in them. ⊤, limits, homs at points and the cotensors A\F, F/A, A\ᵐF by an object A over Γ are cases of ∀Δ′. Tensors, products with K, |X|, coproducts and pushouts are cases of μΔ′.
- An expression is a **`lim` expression** if no carrier of Δ occurs in it inside a μΔ′. So Core(X) = ∀(Y; e : Y → X; Y `grpd_1`) is one: it has no μ. The "target condition" elsewhere in the spec means `lim`.
- An expression is **linear** if it is a source over a carrier, defined under "Linear sources" below. It contains one carrier, exactly once.

A signature is
- **first**, if every target T is `lim`. A **base** t is then displayed, see below;
- **last**, if in every entry exactly one Sᵢ is linear, and the other sources are objects over Γ. Besides these entries, a carrier may have the datum `grpd_k` ("The carrier datum" below).

*Why.* The targets of a first signature preserve limits of structures over t, and the sources of a last one preserve colimits of structures. Three examples in sets show that the conditions are needed.
- *The grammar.* "Every map of carriers acts on it" is not enough: it admits X ↦ (X → 2) → 2, and (X, ((X → 2) → 2) → X) has no first structure, by Cantor's argument.
- *The base.* (X, z : ⊤ → X, p : X → A) has no first structure when A has two elements, since a morphism preserves p(z).
- *Exactly one linear source.* (X, m : (X, X ▸ A)) has no last structure when A = {a, b}. In it a single point p would have m(p, p) = a, and a structure with points x, y, m(x, x) = m(y, y) = a and m(x, y) = b has nowhere to go.

**Entries of type ≡.** u and v are parallel maps S → T, or parallel cells between such maps. The conditions on S and T are those for r : u → v. There is no entry S ≡ T between objects: with X ≡ A and X ≡ B it would give A ≡ B for all A and B (`notes/invertible-cells-by-coherence.md` §4).

**The base of a first signature** is a structure t of Δ over Γ. Structures of Δ are structures σ with a morphism ! : σ → t, and morphisms are over t. Structures and morphisms are defined below. In entries this reads: a sort X has a map p : X → B to the object B := t_X, and each operation and each cell has a cell that compares it with its value in t,
```
d° : d ; T(!) ≡ S(!) ; t_d          r° : r ▹ T(!) ≡ S(!) ◃ t_r,   moved along the d° of the ends
```
p, d° and r° count as entries of Δ. So υ has them, a term c in (nat) may use them, and p may be used in the types of later entries. At the base itself p is 1, and in the type of a morphism h the cell between p and h ; p moves it. *Example:* the entry c : p ; s → p ; t of the family of all disks (chapter 6, §6.8). When no object over Γ occurs in a target, other than as the A of a cotensor A\F, F/A or A\ᵐF, t is ⊤ and all of this is left out. A sort with B = ⊤ is **unbased**. An object over Γ in a target is constant, and a constant does not preserve limits. With the base, the structures are those of a slice, where limits exist (`notes/brep-without-higher-cells.md` §5).

**Labels** are abbreviations for entries. They are used in the text and are no part of a signature.

| Label | Entries |
|---|---|
| `inv` on a cell r : u → v | r : u ≡ v |
| `inv` on an operation d : S → T | s, s′ : T → S, l : s ; d ≡ 1, r : d ; s′ ≡ 1 |
| `ps` on a cell r | the two entries of Inv(□_r) (chapter 3) |
| `mix(P\|Q)` on a multimap operation m | the two entries of Inv(□^{P\|Q}_m) |
| `grpd_k` on a sort X over B | the two entries of Inv(ev_k), for the universal vertical k-cell of X ("The carrier datum" below) |
| ⋆^{≤n} on a sort X over B | the datum of §9.1 in the slice over B |

By `notes/signatures-reduced.md` §2 these give the same models as the labels that the kernel had before.

**Sources with a colimit, a ⊗ or a nested initial model** can be written with `lim` sources only (`notes/signatures-reduced.md` §3).
- *A colimit in a source.* A map out of L ⊗ colim_Γ[γ] ⊗ R, or out of P × colim_Γ[γ] with P `lim`, is one entry for each object of Γ and one cell for each cell of Γ.
- *A ⊗ in a source.* A map out of U ⊗ V is a multimap.
- *A nested initial model.* For μΔ′(X) in a source, add the sorts and entries of Δ′ to Δ. *Example:* rose trees over A are μ(X, L, n : ⊤ → L, c : X × L → L, node : A × L → X), in place of node : A × List(X) → X. This is a rewriting whenever the boundaries of cells use μΔ′(X) only through its operations and its recursor.

**The relative datum** of a map p : S → T is an element of Inv(ev_k) for the universal vertical k-cell of S over T, as for a sort over B below. A term that uses it displays it, so the kernel has nothing to search for. It is constructed for the structure map of a sort that carries it, for invertible maps, for maps whose source has a `grpd_k` datum, by (GRPD-intro-rel) (chapter 3, §3.9), and for composites of such maps. Each is a library definition (`notes/object-marks-as-data.md` §2.2). When B itself has the datum (`grpd_k`), the relative datum is the absolute one. **The absolute datum may be concluded only then**, inside Δ for the sort X as well as for μΔ. *Example (ledger S82, D3):* for Δ = (X over ⟦D¹⟧ with the relative `grpd_1` datum, s : ⟦D¹⟧ → X over the identity), μΔ is ⟦D¹⟧. An absolute datum would make its arrow `inv`, and so every arrow of every object.

*Why this is sound.* t is the terminal object of the structures over t. Every `lim` expression preserves limits in the slice over its value at t, and each entry form keeps the category of structures complete and accessible. So a first structure exists.

*What is excluded, with no separate rule.* An invertible operation d : A → X with X unbased, since the base t has no such operation: A → ⊤ is not invertible unless A is contractible (`checker/vignettes/27-inv-operations.ktt`). An invertible d : X → Y with X over B and Y unbased, since B → ⊤ is not invertible. A cell of type ≡ over a cell of B that is not one. An operation ⊤ → [K, X] with X over B and no value in t (`checker/vignettes/28-based-sorts.ktt`).

**Relations between sorts.** A sort R with a map to other sorts, such as p : R → X × X in an inductive-inductive definition, needs no base that depends on X: R is unbased and p is an (OP), since X × X is `lim`. A constructor c : S → R over s : S → X × X is an (OP) into R with a (CELL) c ; p ≅ s labelled `inv`. The same works for every B(X) that is `lim` (over its value B(⊤) or B[t] as fixed base). An object datum on R alone is read relative to B[t], not to B(X). A sort over an object that is not `lim` in earlier sorts, such as a pushout of them, is not available. No use of it is known.

**Where bases are used.** Path families over a set (§9.4), R-U's family over Θ₀ (§9.7), inductive families over a non-discrete base, fibrewise truncations, and the **image** Im_B(v) of v : A → B, μ(X over B, s : A → X over v, r : π₁ ⇒ π₂ over X ×_B X, inv), the (−1)-truncation over B. Its r lies over the pullback's own cell, which is `inv`. It is ‖A‖₋₁ (§9.1) in the slice. Its models are the sub-objects of B through which v factors (`notes/groupoid-core.md` §1.7). Through it the wide sub-object of an object on any set of levels of invertible cells is definable (`notes/groupoid-core.md` §1.7).

**Linear sources.** Let W be a carrier. A **linear source** over W is
- W, or
- N ×_P W, for an object P and a fibration N → P over Γ, of either variance (§9.2), with W an object over P by an earlier entry W → P of Δ. The source displays the fibration data of N → P, and the last structure is formed over P. Every map to a groupoid is a fibration, so N ×_K W over a groupoid K is a case. The data are built from the `grpd_1` datum of K. A × W is the case P = ⊤.

An object A tensored with W is a list of sources, (A, W) or (W, A). The **natural maps** between sources are those given by maps of parameters and by projections. A source that nests these can be replaced: maps out of L₁(L₂(W)) into T are maps out of L₂(W) into ∀(L₁(V) ▸ T). For operations this is a rewriting. For cells between operations with different nestings it is a sketch, and no result that we want uses one (`notes/what-could-still-go.md` §1.2).

*Why the condition.* Maps W → C turn colimits in W into limits. So an object that represents the maps S(W) → T for every T exists exactly when S preserves colimits. In a presentable model the condition implies that (`notes/reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` §§1–3). For S(W) = A ⊔ W it fails. For N ×_P W it holds because base change along a fibration preserves colimits (Gepner–Heine arXiv:2608.02592, Theorem 4.7.3; `notes/reviews/wanted-rows-derivations-check-2026-12-23.md` §1), and it can fail when N → P is any map: for P = [2], which is [1] ⊔ [1] glued at the middle object, and N = {0, 2} with its arrow. *What this source gives:* an equivalence of fibrations, and full faithfulness of a map, can be tested on objects, and universal arrows at each object give an adjoint (`notes/wanted-rows-derivations.md` §§2, 3). Linear entries alone do not give the core (`notes/core-and-points-operations.md` §2C). For it a carrier may have the datum `grpd_1` (chapter 6, §6.9).

**Moving a cell.** Let m : a → b, or m : a ≡ b, be a cell, with cells k_a : a ≡ a′ and k_b : b ≡ b′ at its ends. Then mv(m; k_a, k_b) : a′ → b′, or a′ ≡ b′, is the coherence over the generic context (a, a′, b, b′, k_a, k_b, m), which contracts along k_a and k_b. When a and b are cells whose own ends are moved, the generic context has a cell of type ≡ at every end of every lower dimension, and k_a, k_b are cells between the moved a and a′, and between the moved b and b′. "Moved along" in this section always means this coherence, substituted at the cells named. It is one coherence for each dimension and each of → and ≡, and its type does not contain the words that a, b and m are written with. So writing an entry with other brackets, or with an identity, changes only what is substituted.

**Structures.** A **structure** of Δ on A, also called a **model**, is a substitution σ : Δ[A/X]. The variable structure (X, id_Δ) is one in the context Γ, Δ. A **morphism** h : σ → τ has a map h_X for each carrier, a cell
```
σ_d ; T(h) ≡ (S₁(h), …, Sₙ(h)) ; τ_d
```
for each operation d, and for each cell r a cell of type ≡ between mv(σ_r ▹ T(h); h_u, h_v) and S(h) ◃ τ_r, where u and v are the ends of r and h_u, h_v the cells that move them along h. So morphisms are strong. A cell of type ≡ between two morphisms is a cell for each carrier, and one level up for each entry. *Examples.* For z : ⊤ → X, s : X → X, h preserves z and s. For a : W → A, b : W → B, h satisfies σ_a ≡ h ; τ_a and σ_b ≡ h ; τ_b, so it is a map of cones.

*The action T(h)* of a covariant expression is h_X at a carrier. At an object over Γ it is absent, and nothing is composed there. At ∀Δ′ and μΔ′ it is the map that (lift) gives for the structure of Δ′ moved along h. So at a cotensor it is composition with F(h), and at a limit it is given by the cone with the legs e_i ; T_i(h) and the cells of the limit applied to h, with their ends moved along h.

*The cell h_u : u[σ] ; T(h) ≡ S(h) ; u[τ]* that moves a term u over the earlier entries along h is computed from u:
- at an entry d it is h_d, and at a term over Γ the identity;
- at a coherence or a composite whose object arguments are all covariant expressions, it is the composite of the cells of its arguments, put in one after the other, from the last to the first. Each step is one instance of the coherence rule. For u = f₁ ; … ; f_n, step i has the cell κ : f_i ; h_i ≡ q in its context, with q a variable. The rule contracts along κ, and q is then substituted by h_{i−1} ; f_i[τ]. One instance for all steps would not do, since κ_{i+1} ends in a composite that contains h_i. In higher dimensions the lower ends are moved by mv, and at a multimap the steps are done for each input (`notes/reviews/section-6-and-last-structures-check-2026-12-23.md` §1);
- in every other case it is nat_u(h), below: at S(h), T(h), another former, an opaque definition, and a composite that passes through an object that is not covariant. *Example of the last:* ev ∘ (X, ⌜s⌝) : X → X for ⌜s⌝ : ⊤ → X\X the name of s. There is no h_{X\X}, so ev and ⌜s⌝ have no cells of their own, but the composite has.

The terms u inside the type of an entry are over the entries before it. So the program recurses on the length of Δ, then on the dimension of u, then on its size and that of T, and it stops (`notes/ad-hoc-primitives.md` §2.3). (nat) is not used at an entry d: that it gives h_d there is a consequence of (nat-β), whose proof needs a morphism whose type already moves d by h_d (`notes/reviews/theorem-r-new-packages-check-2026-12-23.md` §6).

### The rule

```
(form)     Δ first or last                          ⟹   U_Δ : ⋆ for each carrier,   υ : Δ[U_Δ]
(lift)     σ : Δ[A]                                 ⟹   [σ] : υ → σ   if Δ is first,       [σ] : σ → υ   if Δ is last
(unit)     f : (L, U, R ▸ A),   Δ first             ⟹   [υ ; f] ≡ f                       ([υ] ≡ 1_υ is the case f = 1)
           f : (W₁, …, Wₙ ▸ U),   Δ last            ⟹   [f ; υ] ≡ f
(nat)      Δ any signature,   Γ, Δ ⊢ c : (S₁, …, Sₙ ▸ T),   h : σ → τ a morphism
                                                    ⟹   nat_c(h) : c[σ] ; T(h) ≡ (S₁(h), …, Sₙ(h)) ; c[τ]
           the same Δ and h,   Γ, Δ ⊢ c : a → b  or  c : a ≡ b,   a, b between such multimaps
                                                    ⟹   nat_c(h) : mv(c[σ] ▹ T(h); h_a, h_b) ≡ S(h) ◃ c[τ]
(nat-β)    the same c,   σ : Δ[A]                   ⟹   nat_c(1_σ) ≡ the unit cell   c[σ] ; T(1) ≡ S(1) ; c[σ],   or its form for a cell c
```
**Arrows into a limit.** (lift) and (unit) also say what an arrow between two maps into a limit is. Let Δ = (Δ₀, r) be a cone (below), without a `grpd_k` datum on its carrier, whose last entry r : u → v or u ≡ v is a cell of dimension j ≥ 1 between multimaps with source X. Put U := ∀Δ and U₀ := ∀Δ₀, and let p : U → U₀ forget r.
```
(lift)     f, f′ : W → U,   φ : f ; p → f′ ; p,   m : ∂(φ, r)
                                               ⟹  [φ, m] : f → f′,     [φ, m] ; p ≡ φ,     mv([φ, m] ; υ_r) ≡ m
(unit)     λ : f → f′                          ⟹  [λ ; p, mv(λ ; υ_r)] ≡ λ
```
In words: an arrow into U is an arrow φ into U₀ with a cell that fills the square of φ and r. φ stands in the gap after W and r in the gap after X, or both before, so that their shapes stand together. For r : u → v the type ∂(φ, r) is (f ; υ_r) · (φ ; v) → (φ ; u) · (f′ ; υ_r). In general it is A_T[ρ], for the chain T of an arrow and a cell of dimension j (chapter 3, §3.2, operation case) and ρ given by φ, f ; υ_r, f′ ; υ_r, and u and v at the structure of U₀. The checker computes it and compares syntactically. The faces at f and f′ are moved along the cells h_u : u[υ|Δ₀] ≡ p ; u[υ₀] and h_v, computed as for the type of a morphism from the components of υ|Δ₀ ≡ p ; υ₀. In the conclusions mv is the same move, for [φ, m] ; υ_r also along the cell [φ, m] ; p ≡ φ, so that the result has type ∂. It is one coherence. For r : u ≡ v it has type ≡. W may be a list where the rule for maps allows it. *An operation needs no such clause:* its cells are its values at the source S(W, ⟦Dᵏ⟧), by the rule for maps and (shape). *With the datum* the clause would be false: a square with a cell that is not invertible is no arrow into Core([⟦D¹⟧, A]). Nothing is needed there, since every cell of level ≥ k into such an object is |c| for a cell c of type ≡, and those are given by uniqueness. *A cell entry r : u → v with another source S(X), or in another gap,* has no such clause. If its arrows are wanted, the signature is written with an operation S(X) → [⟦Dʲ⟧, T] in its place and entries of type ≡ for its ends. (With E beside X in the source, the function object is the one for the gap of r.) This clause is an assumption about ⊗: it says that ⟦D¹ ⊗ Dʲ⟧ → ⟦D¹⟧ ⊗ ⟦Dʲ⟧ is invertible, and from this the same follows for all pairs of disks (`notes/reviews/cells-of-structures-design-check-2026-12-23.md` §1.2, read in `notes/reviews/cells-of-structures-check-2026-12-23.md` §6) (`notes/cells-of-structures.md` §5, which also has the reason for the clause and the counterexample to a stronger one).

A conclusion that is a structure or a morphism stands for one operation symbol for each carrier and each entry. All of it is stable under substitution in Γ. A signature can be both first and last, so the direction is part of the term.
- **(nat) and (nat-β)** are stated for every signature with covariant sources and targets, whether or not it is first or last. S and T are covariant expressions. The context of c is exactly Γ, Δ, and c is any multimap, or any cell of any dimension between multimaps. The clause for cells adds no strength ("Naturality of cells" below). It is there because the program for h_u ends with nat_u(h), u may be a cell, and the type of a morphism needs that term with its ends moved along h_a and h_b (`notes/reviews/opaque-unfolding-check-2026-12-23.md`, P1). h is a morphism, never a cell between morphisms.
- **The unit cell.** It is the cell c[σ] ; T(1) ≡ S(1) ; c[σ] in (nat-β). It is made from cells T(1) ≡ 1 and S(1) ≡ 1. They are found by recursion on the expression. At a carrier the map is 1. At μΔ′ and ∀Δ′ the structure moved along 1 is joined to the structure itself, by the same cells for the smaller expressions in Δ′ and by (nat-β) for the terms in it, and then (unit) for Δ′ applies. The recursion is the one that computes the type of a morphism.
- **What (nat-β) is for.** Without it nothing says which cell (nat) gives, and canonicity fails. It is the same clause as (coh-β) for the coherence rule: it says what the new cell is at an identity. It determines nat_c(h) for every c and h (`notes/ad-hoc-primitives.md` §2.3, Lemma).
- **Structures in multimaps.** In two cases a structure σ may be taken in multimaps, and f in (unit) may be one. For every other signature (unit) has only the case f = 1.
  ```
  Δ first, with one carrier X, unbased, every target X and every Sᵢ over Γ:
             σ a structure in the multimaps (L, –, R ▸ A)              [σ] : (L, U, R ▸ A)
  Δ last, a cone in which every linear source is X itself:
             σ a structure on a list W₁, …, Wₙ                         [σ] : (W₁, …, Wₙ ▸ U)
  ```
  - *What such a structure is.* In the first case an operation gives a multimap (L, S₁, …, Sₙ, R ▸ A), and a cell gives a cell between such multimaps, with the ends that u and v take on the earlier values. So u and v must be built from the earlier entries and terms over Γ by composites and coherences. Then X stands in them as a target only, and the coherence rule over planar trees carries L and R along. In the second case an entry gives a multimap with the list in place of X, and u and v may also use lifts [–] into limits.
  - *Why one carrier.* With several carriers and sources over Γ, the entries at different carriers have nothing to do with each other, so the signature is a list of signatures with one carrier.
  - *Other linear sources.* For a source A × X, or N ×_P X, and when the carrier has the `grpd_k` datum, the carrier has to be one object, and it is the tensor of the list.
  - *No added strength.* The first case follows from the second and from (lift) without L and R, given that a k-cell between multimaps is a multimap with one more input ⟦Dᵏ⟧: curry σ to a structure on L\A/R, its cells by "Cells of maps into a limit" below, lift, and evaluate. That statement is itself the first case at Δ := Θ (*Diagrams as inputs* below). (`notes/sheet-as-one-design.md` §2; read in `notes/reviews/sheet-as-one-design-s2-check-2026-12-23.md`.)
  - Below, "W" stands for a list where this is allowed.

**Notation.** The rest of the spec uses these names.

| | Written | In the rule |
|---|---|---|
| initial model | μΔ, η, rec_σ | U_Δ, υ, [σ], for a first signature |
| limit of a cone, coinductive object | ∀Φ, π, Λc | U_Φ, υ, [c], for a last signature. The carrier is written W |
| limit of a diagram | lim_Θ[θ], its cone λ | ∀ at the cone that the elaborator writes from Θ (chapter 5, §5.4) |

A **cone** is a last signature with all targets over Γ. A structure on W is a cone with apex W, written c : Φ(W), and c ∘ f is c with f : V → W put before it. *Cones over a diagram.* For a finite context Θ and θ : Θ over Γ, the cone Cone(Θ; W)[θ] of chapter 5, §5.4 is a cone in this sense. The elaborator writes it, and a label `inv` at a variable of Θ makes the entry at that variable one of type ≡. Every cone with sources W is a finite limit. A cell of type ≡ between two cones is a list of such cells, one for each entry, each moved along the cells at its ends (mv above). A **k-cell of cones** from π ∘ u to π ∘ u′, for parallel (k−1)-cells u, u′ of maps W → ∀Φ, is a cone θ with apex W ⊗ ⟦Dᵏ⟧ and one cell b : θ|_∂ ≡ π ∘ ū of cones with apex W ⊗ ⟦∂Dᵏ⟧, where ū : W ⊗ ⟦∂Dᵏ⟧ → ∀Φ is the pair (u, u′). The apex may be written as the list (W, ⟦Dᵏ⟧) where the carrier may be a list. b is one cell and not one for each end: for k ≥ 2 the ends share their boundary, and two cells could differ there, so that no lift exists. For directed cells θ is not a list of cells, one for each entry. For the sources W ⊗ A, A × W, N ×_P W and |W| such a list would be something else, and the apex form is the one wanted (`notes/higher-from-lemma-u.md` §3). In the model, at a diagram Θ, this is a k-transfor of cones over Θ (chapter 5, §5.4.3). At an entry r : u → v it is a cell between multimaps out of (W, ⟦Dᵏ⟧). That such a cell is given by the square of a transfor is (lift) at an arrow, above.

**Derived** (`notes/ad-hoc-primitives.md` §2.3).
- **Naturality of cells from that of maps.** For a cell c of any dimension, directed or not, between multimaps, (nat) for maps gives a cell between c[σ] ▹ T(h) and S(h) ◃ c[τ], moved along nat_a(h) and nat_b(h) at its ends. By (shape), c is a multimap with one more input ⟦Dᵏ⟧ (`notes/reviews/sheet-section-6-draft-check-2026-12-23.md` §2).
- **At an entry,** nat_d(h) ≡ h_d.
- **Uniqueness.** Any two morphisms h, h′ : υ → σ (first), or σ → υ (last), are ≡, and so are any two cells of type ≡ between them, at every level (Lemma U). *Proof of the first level.* [–] is a term over the variable structure. For *first*, (nat) gives [υ] ; h ≡ [σ], and [υ] ≡ 1. For *last* it gives h ; [υ] ≡ [σ].
- **Change of structure.** For h : σ → τ: [σ] ; h ≡ [τ] (first), h ; [τ] ≡ [σ] (last).
- **Composites.** nat_c(f ; h) is the composite of nat_c(f) and nat_c(h), and T(f) ; T(h) ≡ T(f ; h).
- **(uniq), for cones.** Λc satisfies π ∘ Λc ≡ c, which is that it is a morphism. If f, g : W → ∀Φ and θ : π ∘ f ≡ π ∘ g, there is u(θ) : f ≡ g with π ∘ u(θ) ≡ θ: f and g are both morphisms to υ from the cone π ∘ f, g by θ, and uniqueness joins them as morphisms. At θ := the cell of Λ(π ∘ f) this is η_f : Λ(π ∘ f) ≡ f. Naturality of Λ in W is derived in the same way.
- **Terms over a variable structure.** Let c : W → T be a term over Γ, Δ, with W over Γ, T a `lim` expression, and Δ first. Then c[η] : W → T(μΔ) satisfies c[η] ; T(rec_σ) ≡ c[σ], by (nat) at rec_σ, and it is the only such map. So μΔ is the limit of the carriers of all models: a map W → μΔ is a family of maps W → A, one for each model, natural along morphisms.

*The binder of older notes.* They have one former ∀Δ.Φ, a cone Φ over a variable model of Δ, with rules (BREP-form), (BREP-leg), (BREP-cone), (BREP-intro), (BREP-β) and (uniq). All of it is derived:

| Old | New |
|---|---|
| ∀Δ.Φ | ∀(Φ[μΔ, η]) |
| ∀Δ.X and ∀().Φ | μΔ and ∀Φ |
| the leg π_σ | π followed by T(rec_σ) at each target T of Φ |
| Λ_Δ c | Λ(c[μΔ, η]) |
| β_σ | π ∘ Λ ≡ 1, then (nat) for c at rec_σ |
| cone_h | rec_σ ; h ≡ rec_τ |

**Diagrams as inputs, (shape).** Let Θ be a finite list of points and cells, of type → or ≡, whose boundaries are parallel terms over the earlier ones: variables, identities, refl, composites. ⟦Θ⟧ is the first structure of Θ, with the points placed as operations x : ( ▸ X). A **Θ-diagram** in the multimaps (A, –, B ▸ T) is a structure of Θ there: a multimap (A, B ▸ T) for each point and a cell for each cell. So (lift) and (unit) with inputs beside the carrier say
```
              ϑ a Θ-diagram in (A, –, B ▸ T)              ⟹   [ϑ] : (A, ⟦Θ⟧, B ▸ T),   [ϑ]|_Θ ≡ ϑ
              f : (A, ⟦Θ⟧, B ▸ T)                         ⟹   [f|_Θ] ≡ f
```
where f|_Θ is υ ; f, the restriction of f to the generators. This instance is called (shape), and [ϑ] is also written rec ϑ. It says that a k-cell between multimaps is a multimap with one more input ⟦Dᵏ⟧. Boundaries must be terms and not only variables: the free object on an n-loop, n ≥ 2, is Sⁿ = ⟦x, c : refl ≡ refl⟧. That points are operations ( ▸ X) and not maps ⊤ → X matters: with maps, the first line would say that an input ⊤ can be left out, which is (A1).

**Cells of maps into a limit.** Arrows between maps W → ∀Φ are given by (lift) at an arrow ("Arrows into a limit" above), and k-cells follow by iteration (`notes/cells-of-structures.md` §5.3). For an entry r : u → v an arrow is an arrow φ of the earlier entries with a filler of the square of φ and r. For an operation, such as the evaluation of A\C, a k-cell is a value at the sources with ⟦Dᵏ⟧ added, by the rule for maps and (shape), with its ends corrected by uniqueness. The description of a k-cell as a structure on (W, ⟦Dᵏ⟧) with given ends agrees with this (`kernel-summary.md` §11, "Cells of cones"; `notes/higher-from-lemma-u.md`). A cell so given is written Λθ. It is unique up to ≡, it has the direction of θ, and it is invertible when θ is.

For a first signature, cells of dimension ≥ 1 between model morphisms are treated under "Initial models" below. For a coinductive object, a map into it is a structure, so a k-cell between maps into it is a structure on W ⊗ ⟦Dᵏ⟧ with given ends.

**Multimaps.** The rule is read in chapter 8's multimap judgment, of which unary maps are the arity-1 case (`notes/chapter8-brep.md` §3, §7.2).
- *Entries.* A signature may contain multimap entries x : (S₁, …, S_k ▸ T). In the model S is the tensor of the Sᵢ. In a first signature a source may be a tensor of X with itself (e.g. (X, X ▸ X)), which is accessible: ⊗ preserves filtered colimits in each variable, so X ↦ X ⊗ X preserves sifted colimits.
- *Chapter 8's instances.* U ⊗ V := μ(X, m : (U, V ▸ X)); the unit I := μ(X, x : ( ▸ X)); A\C := ∀(e : (A, W ▸ C)) and C/A := ∀(e : (W, A ▸ C)); A\ᵐC := ∀(e : A × W → C). Their structures are chapter 8's m, tt, e^ℓ, e^r, e^m, and its rows other than the shape-pair row, with their cut goals, are derived from the rule, curried through \ and / at other slots (chapter 8, §8.0, §8.3; the unit row at ⊤ with A1, (×-out) with C1′).
- *Soundness.* In Cat_ω, multimaps are Map(X₁ ⊗ … ⊗ Xₙ, Z) for Campion's Gray tensor, a representable closed multicategory (Hermida 2000 [recall]). The instances with a list carrier are Gray closedness, the content of chapter 8's evaluation rows. An entry labelled `mix` reduces by C1′ to an ordinary one: the models of μ(X, m : (A, W ▸ X) mix(A|W)) are those of μ(X, m : A × W → X). The cut goals at levels ≥ 1 come from "Cells of maps into a limit" above, which reaches every level. That this closes every goal is argued, and not yet read, in `notes/reviews/cut-goals-higher-levels-2026-12-23.md` (ledger S40(e1)).

**The carrier datum** (`notes/what-could-still-go.md` §1.3; ledger S78(a3), S90, S109). `grpd_k` on a carrier X over B is notation for the two entries of Inv(ev_k^B):
```
c : u ≡ v,     |c| ≡ ev_k^B            ev_k^B : u → v  the universal vertical k-cell of X over B
```
Here C_jX := [⟦Dʲ⟧, X], and ev_k^B is the universal k-cell of X restricted to C_kX ×_{C_kB} C_{k−1}B, the k-cells whose image in B is an identity. For B = ⊤ it is the universal k-cell ev_k, and the datum is the one of chapter 3, §3.2. At k = 1 that is c : src ≡ tgt and |c| ≡ ev. When B has the `grpd_k` datum, the datum over B is the absolute one. `⋆^{≤n}` adds the datum of §9.1 instead.
- *Entry forms.* The source is a finite limit of the sort and the base, so it is `lim`. The target is X. In a **first** signature these are ordinary entries.
- *In a **last** signature* the source is not linear, and the datum is allowed for another reason. It is a property, so the structures are those of the other entries whose carrier has the property. Objects with it are closed under colimits, so colimits of structures are still formed on carriers (`notes/reviews/core-as-last-groupoid-soundness-2026-12-23.md`; `notes/theorem-r-proof.md` S.6′; canonicity: `notes/canonicity-new-kernel-assembled.md` §16). No other entry with a source that is not linear is allowed.
- *Base.* The image of ev_k^B in B is an identity, so the values of the entries in t are given.
- *μΔ's datum.* (O-init) says that μΔ has the datum. For X over B it is the datum over B.
- *Morphisms.* Every map between carriers with the datum is a morphism at these entries, because Inv is a property. The models of Δ with the datum are the models whose carrier has it.
- *An equivalent form,* used in the lemmas of chapter 3 and in older notes: a section s_X : C_kX ×_{C_kB} C_{k−1}B → C_{k−1}X of the degeneracy, with one cell ε_X. From c, put s_X := u, and contract c. From s_X, ev_k^B is a degenerate cell, so it is |c| for some c.
- *Use.* That every vertical cell of level ≥ k is invertible is derived at every level and gap: at level k through the comparison p θ ≅ d_B(−) built from the element of Inv(p θ); above level k by T0 with verticality kept; in an inner gap when S is `grpd_N` for some numeral N, by the mirror test C° at X\S (`notes/reviews/components-test-check-2026-12-23.md` §5); otherwise at the last gap only, where the connections it uses come from (lift) at arrows (chapter 8, §8.1).

(nat) and (nat-β) bind the sorts and variables of Δ in the premise c. (form) and (lift) bind nothing beyond the entries of the signature itself, form an ordinary object, and make no judgment a term. It is the kind of binding former §0.2 allows, not a universe.

### Initial models

INIT's rules are the clauses for a first signature.
```
(INIT-form)  Δ a signature     ⟹   μΔ : ⋆   and a model  η : Δ[μΔ/X]          (the generic model)
(INIT-J1)    Γ ⊢ σ : Δ[A/X]
             ⟹  rec_σ : μΔ → A  and an invertible cell  rec_σ ∘ η ≅ σ          (a model morphism)
(INIT-J2)    two model morphisms h, h' : μΔ → A from η to σ
             ⟹  an invertible cell  h ≅ h'  of model morphisms
(higher)     derived, under (PW) below: a level-k cell between model morphisms is a model
             morphism into the lax cotensor [⟦Dᵏ⟧, A] with the pointwise model
```
(INIT-form) is (form), (INIT-J1) is that [σ] is a morphism, and (INIT-J2) is uniqueness.

*Side condition (PW) (ledger S81, S82).* The pointwise model on the lax cotensor exists only under (PW). Call a source S *right-strong* if it has a right strength for ⊗, i.e. natural maps S(Y) ⊗ Dᵏ → S(Y ⊗ Dᵏ), and a target T right-strong if it preserves the lax cotensors –/⟦Dᵏ⟧. The rule uses the listed cases only. (PW) says that every operation w of Δ whose source mentions X satisfies one of
- (PW-rs) w has a right-strong source (X, X-free, ×, F ⊗ X, **pseudo** limits, colimits) and a right-strong target (X, ⊤, **pseudo** limits);
- (PW-inv) w is an `inv` **cell** r : u ⇒ v : S → T with S and T right-strong, and u, v built only through right-strong objects (so that u and v at A/⟦Dᵏ⟧ are the transposes of u and v at A);
- (PW-grpd) every sort w involves has the datum `grpd_1` (an ∞-groupoid; over bases with that datum, or as vertical cells over a fixed base);
- (PW-mark) w is an entry that `grpd_k` or `trunc n` unfolds to ("The carrier datum" above). The datum is a property, and A/⟦Dᵏ⟧ has it by (T-exp), so no pointwise operation has to be built.

"Pseudo" matters: chapter 9's `lim` includes lax and partially lax limits, and Hom_X, a lax limit, is excluded below. Why (PW-inv) needs right-strong S and T: r at A/⟦Dᵏ⟧ is wanted as a path between two maps S(A/⟦Dᵏ⟧) ⊗ Dᵏ → T(A), and precomposing r_A with S(A/⟦Dᵏ⟧) ⊗ Dᵏ → S(A) gives it, since invertible cells are paths in mapping spaces. An `inv` cell is natural only along the squares that are arrows of S(A), so with S = X/K (maps W ⊗ K → X) an `inv` cell need not have a pointwise model. Counterexample (`notes/reviews/spec-collapse-audit-2026-12-22.md` §2, D2): K = BN, Δ = (X, p : ⊤ → X, r : const_p ⇒ const_p : X/K → X, `inv`), A = (K ⊗ ⟦D¹⟧) ⊔ BZ with p in BZ. The two ends i₀, i₁ : K → K ⊗ ⟦D¹⟧ lie in different components of A/K, so r may take the values 0 and 1 in Aut(p) = ℤ, while a pointwise r′ at the point K ⊗ ⟦D¹⟧ → A of (A/⟦D¹⟧)/K forces them equal (`CaTTExp.HIT.LaxCotensorInvPW` checks the combinatorics of the component split; the presentation of BN ⊗ ⟦D¹⟧ is cited). Likewise `grpd_k` for k ≥ 2 does not make the mismatched cells invertible: ‖A‖_n for n ≥ 1 has carrier `grpd_{n+1}` and its sq out of P_{n+2}(X) is an excluded shape, and it passes by (PW-mark), not (PW-grpd). (PW) fails for sources X ⊗ F, X ⊗ X, [K, X], X/P, cell variables out of X, and targets Hom_X or [K, X] when the source mentions X, because the Gray orientation of the cotensor's shape input cannot pass F, X or Dʲ. Counterexample: Δ = (X, x, f, g, α : f ⇒ g) at A = I ⊗ I (`notes/reviews/init-lax-level-second-reading-2026-12-22.md`; first found in `notes/reviews/kernel-soundness-2026-12-22.md` §5). Swapping the orientation does not help. No rule is unsound. INIT-J1/J2, uniqueness up to invertible cells at every level (the free-loop argument uses a pseudo limit), and (higher) for limits (apex W ⊗ Dᵏ) hold for every signature. Only this derived directed clause, and (INIT-lax) below, need (PW). (PW-inv) is for cells only: for an `inv` operation such as d : [K, X] → X the mismatch is in the shape of the source, not in a cell, and labelling d does not remove it (counterexample: `notes/archive/reviews/signatures-by-construction-check-2026-12-22.md` §4). For a sort over a fixed base B the cotensor is the one over B, [⟦Dᵏ⟧, A] ×_{[⟦Dᵏ⟧, B]} B, with the same condition (`notes/reviews/signatures-by-construction-2026-12-22.md` §5). A nested μΔ′ is a right-strong source when Δ, Δ′ together satisfy (PW), as for List(X). Examples: ℕ, lists, W-types, colimits, R-A⁺, HITs and chapter 8's objects satisfy it (PW-rs); truncations ‖A‖_n through (PW-grpd) for n ≤ 0 and (PW-mark) for n ≥ 1; the image through (PW-inv), since r : π₁ ⇒ π₂ : X ×_B X → X has right-strong source and target and passes through the projections only. The lax walking idempotent does not satisfy it (already open, F11e(c)).
The cotensor is chapter 8's A/⟦Dᵏ⟧ (maps W → [⟦Dᵏ⟧, A] are W ⊗ Dᵏ → A), with source and target the restrictions to the two faces of Dᵏ. Chapter 6's limit over (Dᵏ)° is the same object with the ends named the other way (chapter 6, §6.5; at higher levels through the shape-pair row, chapter 8, §8.4). For a context hom-shaped in X (cocone contexts, Δ_Γ), a model in this cotensor is the Gray cylinder of Δ with the entry index first (`notes/unified-engine.md` Lemma U4.5).
All cells that the rule gives have type ≡. The lift Λθ of a cell θ of cones is `inv` when every component of θ is, by (LAM-inv) (chapter 3, §3.3), since a cell of cones is invertible when all its components are.

**Side condition and decision procedure.** The conditions on a signature are syntax-directed and decidable, like strict positivity for inductive types: walk the source and target of each entry and check it against the grammar of covariant, `lim` and linear expressions. The base of a first signature is checked by an ordinary typing judgment over Γ. The premise of (nat) is a typing judgment over Γ, Δ, and the type of a morphism is computed by the program above. No decidable syntax can be exact for single contexts outside this class: with a fixed BG for a finitely presented group G, `⊤ → BG` has an initial model iff G is trivial, which is undecidable (Adian–Rabin). So the kernel checks the uniform class.

**Example.**
- ℕ := μ(X, z : ⊤ → X, s : X → X); List(B) := μ(X, n : ⊤ → X, c : B × X → X); a finitary W-type is μ(X, c_i : B_i × X^{n_i} → X).
- ‖A‖_n := μ(X : ⋆^{≤n}, g : A → X), i.e. μ(X, g : A → X, s_X : P_{n+2}(X) → C_mX, ε_X : δ_n ∘ s_X ≡ 1) for n ≥ −1 once the notation of §9.1 is unfolded. By §9.1 this is the hub-and-spoke definition, the filler sq : u₀ → v₀ over P_{n+2}(X) with the `grpd_{max(n+1,1)}` datum, and Theorem C is its n = −1 case. Here INIT-J1 and INIT-J2 are the two truncation rules Tr-J1 and Tr-J2.
- The free object on an object-labelled graph is μ(X, x_v : ⊤ → X, e : B_e → Hom_X(x_v, x_w)), which is R-A⁺. The target Hom_X(x_v, x_w) is a pullback of the **lax** cotensor [⟦D¹⟧, X], so it is limit-preserving. (The fibre of the cartesian cotensor over (x_v, x_w) has only the invertible 2-cells of X as its 1-cells, so it is not the hom; F11a.) The initial model is V ⊔_{∐_e (⊤ ⊔ ⊤)} ∐_e ΣB_e.
- *Cell constructors (HITs).* A context whose sources do not mention X is a cell complex: μΔ is the iterated pushout of A ⊗ ∂⟦Dᵏ⟧ → A ⊗ ⟦Dᵏ⟧, one per cell variable (`notes/higher-inductive.md`, Thm A). Under a `grpd_k` mark, Theorems A and B are read for Δ without the datum constructors, with the result reflected into Cat_{k−1}. With the datum unfolded, s_X's source mentions X, but the initial model is the same ("The carrier datum", below). (X, b : ⊤ → X, l : b → b) is the directed circle BN, the free (∞,ω)-category on a loop; with `l inv`, or with `X : grpd` (∞-groupoids are a reflective class closed under limits and colimits; it unfolds to the constructors s_X, ε_X with the same initial model, above), it is the circle S¹ = BZ. (X, n, s : ⊤ → X, m : A → Hom_X(n, s)) is the Gray suspension ΣA. Under `grpd` the result is the CW complex of HoTT's non-recursive HITs (Thm B). Recursive cell constructors are admitted too: (X : grpd, g : A → X, sq : π₁ ⇒ π₂ : X × X → X) gives ‖A‖₋₁ (Thm C). Without `grpd`, with A = ⊤ and sq read pseudo-naturally, the initial model is the walking idempotent (Thm S); read lax, as a cell variable's filler (X × X) ⊗ ⟦D¹⟧ → X is, it is not (Prop C″), and the lax initial model is open (ledger F11e(c)). Dependent elimination for every Δ and every family p : E → μΔ follows from INIT-J1/J2 by the Awodey–Gambino–Sojakova argument (Thm D).
- *Rejected: a target that does not preserve limits.* Δ = (X, t : ⊤ → ⊤ ⊔ ⊤) has models Cat_ω ⊔ Cat_ω and no initial model. The same holds for (X, t : ⊤ → X ⊔ X).
- *Why morphisms are strong, and the lax universal property (derived).* A marked-lax morphism is lax on unmarked variables and strong on marked ones: its comparison at a variable w : S_w(X) → T_w(X) is a map S_w(A) → T_w([⟦D¹⟧, B]) from w_N ∘ S_w(h) to T_w(h) ∘ w_M, invertible when w is marked. Strict initiality among such morphisms is the wrong target: with every variable lax it fails for every non-empty μΔ without cells between bare projections (two inequivalent maps into μΔ × [1]), and the pointed-object counterexample (two maps to ([1], 1)) is its simplest case. The right lax statement holds and is **derived** from INIT, with no new rule:
```
(INIT-lax)   Δ satisfying (PW),  N a model,  (h, c) : μΔ ⇝ N  marked-lax (all unmarked comparisons in the lax orientation)
             ⟹  a cell  rec_N ⇒ h  of marked-lax morphisms, unique up to an invertible cell at every level
```
So rec_N is an initial object of the lax hom (a terminal one for the oplax orientation). Proof: cells rec_N ⇒ h are strong model morphisms into the comma B ↓ h, which carries a model built from the pointwise model on [⟦D¹⟧, B] and the comparisons, so INIT-J1/J2 apply (`notes/marked-init.md`, Theorem L; a truncated Agda version for ℕ with a lax successor, `CaTTExp.HIT.LaxRec`). Mixed orientations have no universal object (a lax and an oplax point give a coslice times a slice). Cells *declared in* Δ may be non-invertible, so directed structure is available inside models.

- *Addition.* add : ℕ × ℕ → ℕ is a map out of A × ℕ for A := ℕ, which is an initial model with parameters by A\ᵐ–. Its value at a model σ is the σ-iteration, by (nat).

### Coinductive objects

A last structure whose targets contain the carrier is a coinductive object.
- *Streams.* Str(A) := ∀(hd : X → A, tl : X → X). A structure (C, h, t) gives [h, t] : C → Str(A) with [h, t] ; hd ≡ h and [h, t] ; tl ≡ t ; [h, t]. For C = ℕ, h = 1 and t = suc it is n ↦ (n, n + 1, …). Uniqueness is coinduction: interleaving the even and the odd part of a stream gives the stream back, because both maps are morphisms from one structure.
- *Trees whose branching depends on the label:* a : X → A and b : E ×_A X → X, for a map E → A to a groupoid A.
- *Conatural numbers:* p : X → ⊤ ⊔ X. The target is covariant and not `lim`.
- *Invertibility by an infinite tower is not ≡.* An object of cells with inverses at every level, all the way up, can be formed. A point of it does not give a cell of type ≡, and no rule may say so: it is false in the model. (eqv) asks for l and r of type ≡.

**The impredicative reading.** By "Terms over a variable structure", a map W → μΔ is the same as a family of maps W → A, one for each model (A, σ), natural along model morphisms. System F's ∀X. (ΦX → X) → X is the case Δ = (X, a : ΦX → X). The naturality is essential: without it the encoding lacks η (Awodey–Frey–Speight, arXiv:1802.02820), and the plain dinatural end is wrong already for ℕ in Set, whereas strong (Barr) dinaturals are exactly the numerals (Paré–Román 1998, Prop. 1). The end ∫_{(A,σ)} A can exist where no initial model does: for ⊤ → 2 it is ∅. The conditions on a signature admit only contexts with an initial model. A wider decidable class is not needed and not pursued (ledger S52(a); Proposition A.1 of `notes/binder-representability.md` §4 handles coproduct targets over a connected constant source).

**What (nat) adds.** For a term without opaque definitions, the cell of (nat) can be found by a translation outside the kernel: every term has an admissible translation over spans and finite spines of spans (Reynolds' arrow for the internal homs, INIT over bases for μ), and the graph of a morphism is such a span (`notes/parametricity.md`; Propositions B.3 and B.4 of `notes/binder-representability.md`). It reads the bodies of opaque definitions. (nat) gives the cell from the arity and the type alone, so a library can hide a body and its users can still use naturality. Along lax morphisms the statement would be directed, and it has no decidable exact side condition (`notes/parametricity.md` §5).

**Semantics.** Sound in Cat_ω for limit-preserving accessible targets, accessible sources and strong morphisms: the forgetful functor from models creates limits and is accessible, so an initial model exists (Adámek–Rosický; Kerodon 9.4.9, 9.5.1–9.5.2), extended to finite contexts with cells. The target class is maximal among uniform ones: for a constant source A, having initial models for every A is a left adjoint to the target, which forces the target to preserve limits. For a last signature, linear sources preserve colimits, so colimits of structures are formed on the carriers, the structures form a presentable category, and it has a last object. Without the condition on sources the rule is unsound: the right adjoint to base change along the non-exponentiable {0<2} → [2] does not exist. (nat) is parametricity along the graph of a morphism (`notes/theorem-r-proof.md`). Some coinductive objects are also derivable from initial models and chapter 8 alone: streams ℕ\B, and more generally SnocList(E)\A as the final coalgebra of A × (E\–) for any A and E, (Agda-checked, 1-truncated: `CaTTExp.Coinductive.Streams`, `ConstArity`). Dependent-arity M-types: the coalgebra form for inductively given P needs no descent; the terminal-dialgebra form is not derivable without universality of finite coproducts, which DESC gives for finite copowers (Prop. U, §9.2; `notes/coinductive.md` §4–5, F12c).

**Status.**
- **The rule is argued and read, and not machine-checked.** Soundness, last structures included: `notes/theorem-r-proof.md`, `notes/reviews/section-6-and-last-structures-check-2026-12-23.md` §4 (existence, for every allowed target), `notes/reviews/first-or-last-structure-check-2026-12-23.md`. It gives everything that the binder ∀Δ.Φ gave: `notes/reviews/binder-and-one-rule-check-2026-12-23.md` §§3, 6. (nat-β) determines (nat), Lemma U, "Composites": the same review, `notes/reviews/theorem-r-new-packages-check-2026-12-23.md` §6 and `notes/reviews/first-or-last-structure-check-2026-12-23.md` §8. Canonicity: `notes/canonicity-new-kernel-assembled.md` §10, `notes/reviews/canonicity-first-last-structures-check-2026-12-23.md`.
- Last structures with a target that is not `lim`, such as ⊤ ⊔ X, in the gluing that the canonicity proof uses: argued and read (`notes/canonicity-new-kernel-assembled.md` §12).
- Naturality of cells from (nat) for maps: argued and read (`notes/reviews/sheet-section-6-draft-check-2026-12-23.md` §2).
- *Machine-checked, for the earlier form with a binder:* INIT from it, 1-truncated over an abstract interface, `CaTTExp.HIT.LimFormInit`; binder kernel, `Binder/Brep`, `Binder/BrepCoh`, and INIT's formers on examples (`Binder/BrepInit`, `BrepInitExamples`, `BrepInitCohExamples`, `BrepInitCohComposite`).
- The widest sound decidable condition on signatures: not pursued (ledger S52(a): no design element needs a wider one).
- Soundness and maximality: **proved** (verified researcher answer). The answer states the theorem for any presentable category of carriers, "such as C, a slice, or the intersection of the specified marks", which covers several sorts over bases.
- **Not derivable** from finite limits, finite colimits and DESC: **proved** (verified researcher answer, `notes/conjectures/answered/universe-free-initial-models-r2-2026-11-22.md`). A model with full finite descent and DESC-tr (eventually-connected sequences of arrows of spaces) has no initial model for (X, a : A → X, l : X ×_{X×X} X → X). ℕ on its own *is* a theorem of DESC (ΩS¹ with Sattler–Wärn's sign construction), but which contexts follow from descent is undecidable (contractibility of finite complexes), so INIT stays one rule.
- The span translation: **proved**. The reification lemma for single coherences (HR) it needs is from a researcher answer, verified, with an independent review passed. It also uses the review-checked E5 r5 Appendices B1–B3, and it assumes SSC: prescribed-boundary fullness of ordinary CaTT on finite strong-Steiner contexts, which is RC_id(∞), settled in `notes/relative-coherence.md` (`notes/conjectures/answered/diagram-parametricity-r2-2026-12-14.md` Part III, `-r6-2026-12-15.md`; `notes/parametricity.md`; ledger S46).
- Over L: the rule and its examples are stated natively (lax cotensors, W ⊗ Dᵏ, strong morphisms). The span translation holds over L too (§9.0 row 9.3): (HR) is proved for the coherences of L, without relative coherence across objects. No rule depends on it.

**Source.** `notes/binder-representability.md`; `notes/universe-free-principles.md` §4; `notes/parametricity.md` (span translation); ledger F10, F10f, F10h, S46, S52.

## 9.4 Families, induction and the natural numbers

**Construction (no rule).** A family over B is a map p : E → B; a section is a map s : B → E with an invertible cell s ; p ≅ 1. Dependent elimination is **derived** from non-dependent universal properties (Awodey–Gambino–Sojakova's argument). For ℕ = μ(X, z, s), this gives recursion with uniqueness (INIT-J1, INIT-J2) and induction.

**Directed path induction (derived).** For an object a of C, the projection a ↓ C → C is the free fibration on a: a map of fibrations out of it into E → C is a point of E over a. It is a term built from Fib(X) and (lift) at arrows (`kernel-summary.md` §11, "Transport and fibrations"). The same holds for the free fibration on any map Y → C.

**The Grothendieck construction over graphs (derived).** Let C be glued from a groupoid V of vertices and an object P of edges over V × V, with some edges invertible. By (DESC), a fibration over C is an object F_V over V with a map P ×_V F_V → F_V over the target of each edge, an equivalence at the invertible edges (`notes/descent-and-what-it-gives.md` §3). *Example.* Over one arrow, a fibration is a map F₀ → F₁, and its total object is the lax colimit of that map. The same description of the family c ↦ Hom_C(s, c) gives **encode–decode**: the homs of C are an initial model over V, the paths of edges (Theorem 2 there). Every finite labelled index is reached by attaching cells (`notes/descent-finite-colimits.md`).

*Open:* that these homs are truncated when the graph is a set (T-graph, T-loc, §9.1; ledger S108).

**Status.** Dependent elimination for shapes ⟦Γ⟧ and for ℕ: **proved** (note level). Over L it holds as stated (its cylinders are invertible).

**Source.** `notes/ordinary-math.md` §4; `notes/universe-free-principles.md` §3.3, §5, §6a; ledger F1, F10b, F10d, F10f, F10g.

## 9.5 Quotients and the integers

**Construction.** ℤ := μ(X, z : ⊤ → X, s : X → X inv), the initial object with a point and an automorphism. The label `inv` gives an element of Inv(s), and with it l = s⁻ˡ and r = s⁻ʳ with λ_s : l ; s ≡ 1 and ρ_s : s ; r ≡ 1 (chapter 3, §3.3). Inv(s) is a property, and maps out of ℤ are determined by z and s (Altenkirch–Scoccola, Thm 2.4). Equivalently, ℤ ≃ Hom(x, x) in the localisation of ⟦L⟧ at s, a finite pushout (chapter 7, §7.3), by encode–decode with M = {s} inverted (§9.4).

**Truncations and quotient sets.** ‖X‖_n is an INIT instance (§9.3); its higher levels and dependent elimination are derived. A quotient set is the 0-truncation of a localisation (a pseudo coequaliser); ℚ is a quotient of ℤ × ℕ.

**Effective quotients (EX)**, that R → X ×_Q X is invertible for an equivalence relation R ↪ X × X on a set X with Q := ‖coeq(r₀, r₁)‖₀, and ℤ ≃ Hom(x, x) in the localised loop, are derived by encode–decode from (DESC), and read (`notes/descent-and-what-it-gives.md` §§4.10, 4.1).

**Status.** Trunc_n's derived levels and the quotient's universal property: **proved** (note level).

## 9.6 Function sets

**Rules (rows of the chapter 8 table).** Function sets come from the marked residual A\ᵐB. Two structural principles are rows of the F.7.4 table, so they get (GB-cut) and (GB-dcut) like every other row (chapter 8, §8.3). Weakening is the unit row, because chapter 8 has one sort and its unit is ⊤ (§8.1, §8.8; ledger S40). **(×-out)** is the product row (ledger S53, `notes/no-go-reexamined.md` §1; independent check §4.1). Neither replaces a use of a universe: they relate ⊗ to ×.
```
(unit)      row: H = (L, ⊤, R ▸ Z),       B = (L, R ▸ Z)                         ⊤ = lim_ε = ⟦D⁰⟧, the unit of ⊗

(×-out)     row: H = (L, A × W, R ▸ Z),   B = (L, A, W, R ▸ Z) with mix(A|W),    r(x) = x ∘ κ_{A,W}
            no premise on A, W or Z; any L, R, shape inputs included
```
- **× is ⊗ with its mixed cells inverted.** C1′ (`notes/conjectures/gray-vs-cartesian.md`, proved and verified): κ_{A,W} : A ⊗ W → A × W is the localization of A ⊗ W at its mixed cells. This is "pseudo = L + invertibility of the mixed cells" (chapter 3, §3.5) for objects. mix(A|W) and its lemmas are in chapter 8, §8.1.
- **L-×** is (×-out) followed by a lemma for `mix`. As a row it would read "B grpd_2 ⟹ (A × W, S ▸ B) ≃ (A, W, S ▸ B)", contraction at (∞,1)-category targets, by the target lemma of chapter 8, §8.1, which is not derived at present, and the same with "A grpd_1" in place of "B grpd_2", by the source lemma. Agda `Gray/Biclosed/ProdMarked.agda`, `clauses⇒graded`.
- **What `mix` adds beyond L-×.** A map out of A × W into an arbitrary B is a multimap whose mixed cells are invertible, so it is expressible wherever that can be shown, not only where an h-level clause shows it. For example, a pseudo-natural transformation into a 2-category B is a map D¹ × C → B, and the exact locality criteria (Theorems 1.4 and 1.5 of the locality-classes answer, which depend on B's core or on the particular map) are statements about particular multimaps rather than missing premise forms.
- The unit row at ⊤ is **weakening**: (L, ⊤, R ▸ Z) ≃ (L, R ▸ Z). From it come the projections out of ⊗, and the comparison κ_{A,W} : (A, W ▸ A × W) by ×'s `uni`. It also identifies chapter 6's elements ⊤ → C with chapter 8's points ( ▸ C).
- **Why the clauses have the bounds they have.** The target clause is maximal: if every map A ⊗ W → B inverts the mixed cells for all A, W, then `B grpd_2`. The source clause is maximal too: A is an ∞-groupoid iff κ_{A,I} is an equivalence for the interval I (Theorem 1.2 of the locality-classes answer). Among comparisons from a lax construction to a stricter one, the product is the only one that needs a row: the colimit members are derived from use_k and the colimit's universal property, and the members for other limits are false even at sets (the cospan pt →⁰ D¹ ←¹ pt has lax limit pt and pseudo limit ∅; `notes/vestigial-review.md` §9.2).

**Derived (F8), at every pair.** With [A, B] := A\ᵐB, the exponential rules (exp), (exp-λ) and (exp-uni) at every level are derived for **every** A and B: ev := the (×-out) cut of e^m (which is `mix` by (GB-evm)), λf := the marked-evaluation cut of f ∘ κ (`mix` by closure), and β, η and uniqueness come from the two rows. Agda `ProdMarked.ExpMix`. Where the target or source clause applies, A\ᵐB ≃ A\B, since every multimap is then `mix`. So ℕ\B is the cartesian exponential B^ℕ for every B, and A\B is the cartesian exponential for every `grpd_2` B. Under P, F8 is derived the same way.

**Side condition and decision procedure.** Template matching as in chapter 8 (Lemma GB-dec). The element of Inv(□_t) is written in the term, so nothing is searched for. The elaborator finds one from the declared data, then the target lemma, then the source lemma, then closure.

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
- Agda (1-truncated, over the abstract model interface): `Gray/Biclosed/ProdMarked.agda` (binary, L and R empty; independently reviewed), on top of `FunSets.agda` and `FunSetsLoc.agda`. Block gaps and the cell-level reading are not in Agda; the witnessed intro is `Gray/Biclosed/MixIntro.agda` (abstract interface, independently reviewed).
- Witnessed introduction (MIX-intro): §8.1 (sound and semantically exact at sketch level, independently checked; ledger S53).

**Source:** `notes/no-go-reexamined.md` §1, §4.1; `notes/ordinary-math.md` §6.5.1–6.5.2; `notes/vestigial-review.md` §9; ledger F8, F8a–F8d, S49(i), S53.

## 9.7 Colimits indexed by objects

**Colimits indexed by an object.** A diagram of objects indexed by an object I is a fibration E → I (`kernel-summary.md` §7). Its lax colimit is the total object E, and its pseudo colimit is the localisation of E at the transport cells of every dimension (the arrows alone are not enough: `notes/reviews/localisation-of-families-check-2026-12-23.md` L-2). For f : I → J, the left Kan extension has as its fibre at b the object E ×_I (f ↓ b), localised at the transport arrows.
- *Derived, read:* the total object as a lax colimit (`notes/universality-new-kernel.md` §5), left Kan extension of families (`notes/yoneda-kan-and-quotients.md` §3) and its pointwise formula (`notes/lost-results-still-wanted.md` §2).
- *Derived, unread:* sequential colimits, the case where I is glued from ℕ along n → n + 1: families over them, their total objects, colimits of sequences of families fibre by fibre, and their homs (`notes/recursive-families-and-sequential-colimits.md` §§3–5).

Colimits *inside* an object C are declared structure: a marking with a filler rule. **Θ-density** (B as the colimit of its pasting-diagram elements) is an instance over an internal Θ and gives extensionality of transformations for arbitrary domains (F5b, F5c drafted).

**Object-valued recursion (no rule).** The internal Θ and the realisation functor (F5d) come from a family U → Θ₀ over the set of rose trees, defined by recursion. It is an INIT instance: U := μ(X, p : X → Θ₀, a : Φ_p(X) → X over Θ₀), where Φ_p(X) has fibre ∨_j ΣX_{t_j} over node(ts). Its fibres are U_{node(ts)} ≃ ∨_j ΣU_{t_j} (`notes/recursive-families-and-sequential-colimits.md` §§1, 2, unread): a is an equivalence, node : List(Θ₀) → Θ₀ is one too, and Φ_p(U) is computed over List(Θ₀) by splitting lists. The first step holds for a family by recursion over any inductive index that is a groupoid, and uses no descent. (Here X is a sort over the base Θ₀ in the sense of §9.3's "several sorts, over bases"; with a single unbased sort, p's constant target Θ₀ would violate the target condition. F11b.)

**R-cot⁺ (no rule).** For a fibration q : U → I of either variance, [q, B] → I is the object over I whose maps from W over I are the maps U ×_I W → B. It is the last structure ∀(X → I, e : U ×_I X → B), and U ×_I X is a linear source (§9.3). So it exists by (form), and its universal property is (lift) and (unit). Every map to a groupoid is a fibration, so for I a set, or any groupoid, q can be any map. *Example.* For I a point it is the function object U\ᵐB. For a map q that is not a fibration, [q, B] need not exist: the right adjoint to base change along q exists only if q is exponentiable.

**Status.** The constructions are finite: **proved**. The fibres of R-U and sequential colimits are derived again (unread). **Source:** `notes/ordinary-math.md` §6; `notes/universe-free-principles.md` §4.3, §6b; ledger F5, F5a–d, F10c.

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
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (inferred for formers, declared for variables). The checker already runs (T-lim) and (T-init) on every object, in milliseconds per file.

**Q9.2. How INIT instances are introduced.**
- *Option A: as a signature* (`μ(X, z : ⊤ → X, s : X → X)`, with rec and the uniqueness cells of §9.3). No new syntax; the user sees the context that the kernel checks.
- *Option B: a declaration form* (`inductive N | zero | succ N`) elaborated to the signature and INIT's terms. Familiar; the elaborator owns the translation, and errors about the conditions on signatures must refer back to the declaration.
- **Decision (evidence: `notes/surface-decisions.md`):** Option A (a signature, named with `let`). Of the vignettes' four initial models, only ℕ fits `inductive N | zero | succ N`; ℤ, S and S¹ need marks or cell constructors, which is context syntax again.

**Q9.4. Whether the filler tactics run automatically.**
- *Option A: on request* (`fill`). Predictable cost.
- *Option B: at every hole whose type is a parallel pair with the same normal form.* Least writing; a failed fill must be reported in terms of normal forms, which the user may not recognise.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (automatic at holes whose two ends have the same normal form). The globular filler is certified total on that class (`FillTotal.fill-ok`), so an automatic fill never fails where `fill` would succeed. A failure prints the two normal forms with definitions folded. The marked filler is not pursued (F4c). Built in `checker/` as the hole filler (`notes/surface-producers.md`).
