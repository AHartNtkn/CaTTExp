# Chapter 9. Ordinary mathematics

The criterion (`catt-survey.md` §13, in the project files): for any ordinary structure, we can **build an object that behaves like an instance of it**. This chapter lists what that needs (sets, the natural numbers with induction, quotients, families and dependent sections, colimits indexed by objects, function sets, lax functors) and how each is obtained.

Without universes, the jobs a universe would do are taken by **two general rules**. They are not split as limits versus colimits: limits and colimits are both instances of the first rule, and the second is not a universal construction.
- **(BREP) representability with a binder** (§9.3) is the kernel's one universal-construction schema. Every object it forms is characterised by a universal property: with an empty bound part it gives limits (chapter 6), and through its instance **INIT**, initial models, it gives colimits (chapter 6, §6.3), free objects (chapter 7), inductive objects, truncations and object-valued recursion. This is the *construction* job.
- **(DESC) descent** (§9.2) is not a universal construction. The total space of a glued family already exists as a colimit of the pieces' total spaces; what DESC adds is an equivalence (its heads are lifts against restriction R_μ): a family of cocartesian fibrations over a colimit S is the same as a compatible family over its pieces, Fib(colim γ) ≃ lim Fib(γ), and base change along a cocartesian fibration preserves pseudo colimits. This is the *exactness* job: encode–decode arguments define their families by DESC. With a universe it would say that the universe sends colimits to limits; without one, Fib(S) is not an object of 𝒦, so the statement cannot be an instance of the limit rule and is a rule of its own.

Neither rule implies the other (`notes/descent-vs-init.md` §2–3). In particular, all limit and colimit rules, with INIT, hold in models where DESC fails (in Set with discrete homs the circle is the point, so ΩS¹ ≄ ℤ), so grouping the kernel as "limits and colimits" alone would lose descent.

The list is fixed. A new inductive object, quotient, truncation or recursively defined family is a new **instance** of DESC or of INIT, never a new rule. Besides these two, the chapter has the h-levels, defined as data (§9.1), with their closure clauses, two rows of the chapter 8 table (§9.6), and admissible constructions: lax functors as substitutions into a computed context (§9.8) and filler tactics (§9.9). None has definitional equations.

**Where each construction of ordinary mathematics comes from.**

| Construction | Obtained as | Status | Over L (§9.0) |
|---|---|---|---|
| Disjoint, universal coproducts (T-coprod) | theorem of DESC (Prop. U, §9.2) | proved (sketch) | same |
| Effective quotients (EX) | theorem of DESC with DESC-tr | proved (sketch) | same (groupoid bases) |
| Lax colimits as Grothendieck constructions (G) | DESC + the edge case G₁, itself a theorem of DESC at a lax marking and DJ | paper only | **false as stated in Cat_ω (2026-12-22):** for the edge diagram 1_I over D¹ the glued fibration is I × D¹, while the lax (Gray) colimit is I ⊗ I. Holds when every fibre is a groupoid, which covers ch. 9's set-fibred uses. Repair in progress (S59; `notes/dj-over-l.md` §11.4) |
| G⁺ (object-labelled edges) | DESC + G₁ relative to a base, from DESC at a lax marking along the Gray cylinder | paper only | derived given CF-L (sketch; S58) |
| Directed J (DJ) | theorem of the limit rules (Riehl–Verity) | Agda-checked 1-truncated; higher levels paper only | DJ-cocart and DJ-uni false as stated (Agda-checked counterexamples); replaced by DJ_L, derived given CF-L (sketch; S58) |
| Truncations ‖X‖_n | instance of INIT with a `grpd` mark and a hub-and-spoke filler constructor (`⋆^{≤n}` unfolded, §9.1, S74) | proved, given INIT | same |
| Free objects on graphs and object-labelled graphs (R-A, R-A⁺) | instances of INIT | proved | same |
| ℕ, lists, finitary W-types | instances of INIT (ℕ is also a theorem of DESC) | proved | same |
| Object-valued recursion on rose trees (R-U) | instance of INIT + DESC over a set (Lemma G0) | proved (sketch) | same (set base) |
| R-cot⁺ over a set base | closed-structure hom + DESC over a set (Lemma G0, Prop. U) + INIT | proved (sketch) | same (set base) |
| T-graph, T-loc | encode–decode from DESC, DJ and INIT, plus the closure clauses T-init and T-hom⁻ | paper only (F10d, F10g) | derived: encode–decode uses only DJ-sec_L and invertible DJ-uni_L (sketch, given CF-L; S58) |
| Higher inductive objects (circle, spheres, suspensions, torus, ‖A‖₋₁ by a squash constructor) and their directed analogues (directed circle BN, directed spheres, Gray suspension) | instances of INIT with cell variables; dependent elimination by Theorem D of `notes/higher-inductive.md` | proved (note level, F11) | same (cells read lax) |

**Notation.** As in chapter 6 (§6.5), [⟦Θ⟧, C] is the **lax** cotensor, whose 1-cells are lax squares. So the fibre of [⟦D¹⟧, C] → C × C over (a, b) is the full Hom_C(a, b), which T-hom⁻, the definition of cocartesian fibration and INIT's higher clause all need; the cartesian cotensor would give only the invertible 2-cells of C as 1-cells of that fibre (ledger F11a). The **marked** cotensor [⟦Θ⟧, C]^♮ (generating cells marked, cells between maps are pseudo squares) is used alongside it in the definition of cocartesian fibration (CF-L, §9.2).

The chapter is stated over the kernel L. Its sources were written under P, the pseudo ambient. §9.0 says for each statement what it says over L and with what status, and which parts stay P-only.

## 9.0 Chapter 9 over L

The notes behind this chapter (`notes/ordinary-math.md`, `notes/universe-free-principles.md`) were written under P, the pseudo ambient. The kernel is L (chapter 2). This section says, for every statement of the chapter, what it says over L and with what status, or why it stays P-only (ledger S56, audit of 2026-12-16; written when the kernel was L and restated for L on 2026-12-16, which removes every point about interchange inside an object). Claims marked *(this audit)* were independently checked on 2026-12-16 (`notes/reviews/ch9-uniform-L-2026-12-16.md`; ledger S60(b)). All hold. The arguments for the groupoid-base remark, Lemma G0, T-coprod and EX were repaired as recorded below.

**Where P and L can differ.** Two places, and only these:
1. *Cells between maps.* Under L a k-cell between maps W → C is a lax transfor W ⊗ Dᵏ → C. Under P it is pseudo, Dᵏ × W → C. Many statements of this chapter already use the lax reading: the lax cotensor of the Notation paragraph, the Gray cylinder in Desc^μ(Γ; γ), W ⊗ Dᵏ in BREP's and INIT's higher clauses, and the marked-lax morphisms of INIT-lax. Those statements are native to L.
2. *Interchange across objects.* Under L, middle-four interchange of two cells between maps is a directed cell (chapter 2), invertible only when a factor is `inv` (INV-fac) or the target object makes it so (OBJ-k). Under P it is an invertible coherence, and the ambient presents a homotopy 2-category.

Inside an object, interchange is an equation in both, as in 𝒦 (chapter 2).

**Lemma 9.0 (when P and L agree) (proved on paper, given SSC; `notes/collapse-lemma.md` §7, the two-tier form).** Let a P derivation satisfy (H): for every head coh_{Δ,A}[σ] occurring in it (types included) and every summand ΣΘᵢ of Δ, either σ(aᵢ) is `grpd_2`, or σ sends the whole summand to identity-like data (terms that mention no variable of positive dimension). Then it is a derivation of L, with the same strict images, up to invertible cells. *Argument.* The translation tr of Theorem 3.5.2 is head by head. Its joining terms may contain heads that send summands to identities at an unmarked object (for instance at the generic domain W = σ(a₀)). The collapse map R replaces each such head by the head over the context with those summands removed, with the same type (`collapse-lemma.md` Lemmas 2.1–2.3) and the same acceptance on SC_𝔉 (Lemma 3.1; Agda-checked by evaluation on instances, `Gray/Collapse.agda`). Every mixed Gray cell of a collapsed head lands in a surviving hom-target, which is `grpd_2` by (H), so it is `inv` by (OBJ-k). That is the only use Theorem 3.5.2 makes of its `ps` marks, and the reversed interchangers P uses come from (DES). So R ∘ tr is an L derivation. With W unmarked, (H) admits unitors 1_W ; f ⇒ f and every composite padded with identities on W. A genuine endo-cell of W used as a summand still needs W `grpd_2`. In particular P and L agree on derivations in which the target of every summand that is not sent to identities has `trunc n` for some n ≤ 1 (sets, propositions, 1-categories), since `trunc 1` entails `grpd_2` (§9.1). The final target alone is not enough: (OBJ-k) is applied at the 0-target of each mixed cell, which can be an intermediate object. This is the precise form of the old remark "for discrete targets P and L agree".

**Families over a groupoid base (this audit, sketch; checked).** For a family over a base Y with `Y grpd_1`, the cells of the classifying data are transfors Dᵏ ⊗ Y → C. In Cat_ω, κ_{Y,W} : Y ⊗ W → Y × W is an equivalence when Y is an ∞-groupoid (`notes/vestigial-review.md` Proposition 9.3), so over a groupoid base the lax and pseudo readings of descent data and of maps of families coincide at every level. In the kernel this is the source clause of the gap mark (§9.6). (The naturality cell at an invertible arrow is the level-1 case. (INV-fac) alone does not give the higher levels.) This covers Prop. U, the groupoid-indexed case of §9.2, DESC-tr, EX, R-U and R-cot⁺. **Lemma G0** is not covered by it, since its cells are those of the arbitrary total space E. It holds over L by explicit adjunction data: ℓ(e, f) := 1_e, unit (1_e, f⁻¹), and counit ev ∘ ([⟦D¹⟧, E] ⊗ m) for the connection m : D¹ ⊗ D¹ → D¹. The counit is lax natural, with the square's own cell as its naturality cell, so it is not pseudo (`notes/reviews/ch9-uniform-L-2026-12-16.md` §2.2).

**Model scope.** Every soundness claim in this chapter is a claim about Cat_ω (sometimes also strict models). Cat_ω is a model of L (chapter 2, §2.2), so these claims give soundness of L plus chapter 9 in its intended model.

**Statement by statement.**

| § | Statement | Over L | Status over L |
|---|---|---|---|
| 9.1 | `trunc n`, T-fill, T-inv, T-ctr | native: defined as the telescope (`grpd` mark, filler over P_{n+2}(C)), S74; a level-k cell into C is a lax transfor c ⊗ Dᵏ → C | definitions over L; T-fill above level n + 1 sketch (S74). The old primitive form's Agda instance (`src/CaTTExp/Trunc/`) extends the P checker |
| 9.1 | T-var, T-cum, (O-init), entailments with `grpd_k` | native (chapter 3, `Uniform/ObjectMarks.agda`) | as stated |
| 9.1 | T-lim | native: closure under genuine lax limits, any marking | proved by the transfor entry lemma in V (`notes/vestigial-review.md` §8.2) |
| 9.1 | T-hom | verbatim: Hom_C(a, b) is the pullback of the lax cotensor, a marked limit, so (M) applies at its legs | as stated (proof reads only the horn shapes of §6.2, shared by P and L, and (M)) |
| 9.1 | T-unit, (O-colim), (O-pd), (O-init-g), T-exp in mark form | native (S36, S51) | as stated |
| 9.1 | T-hom⁻, T-init | verbatim (T-hom⁻ already uses the lax cotensor; T-init's morphisms are strong) | paper only, sound in Cat_ω, as stated |
| 9.1 | T-coprod | verbatim | derived, as under P (this audit; checked): the derivation uses DESC₀ and DESC-univ along a discrete index, where Desc^μ has no positive-dimensional cells, and Prop. U over the set ⊤ ⊔ ⊤ (Lemma G0, above). A cell W ⊗ Dᵏ → A ⊔ B splits, by U-⊔ and since − ⊗ Dᵏ preserves coproducts, as a coproduct of cells W_A ⊗ Dᵏ → A and W_B ⊗ Dᵏ → B. Fillers are built piecewise |
| 9.1 | T-trunc | native (the constructor sq of ‖A‖_n) | as stated |
| 9.1 | T-graph, T-loc | verbatim | derived over L (sketch, given CF-L): their encode–decode (§9.4) uses DJ only through DJ-sec_L and the invertible case of DJ-uni_L for maps into a comma, which are automatically strongly cocartesian (`notes/dj-over-l.md` §6). Sound in Cat_ω. Independently checked (`notes/reviews/dj-over-l-2026-12-16.md`). Ledger S58 |
| 9.2 | DESC₀, DESC-univ | verbatim (object-level) | sound, as stated (Loubaton) |
| 9.2 | DESC_{k+1}, DESC at a general μ | native shape (Gray cylinder); the k-cells of Fib(S) are Gray cylinders, i.e. lax | **DESC₁ for all maps at a lax marking is false in Cat_ω (2026-12-22):** with Desc^μ's Gray comparison cells, the universal Gray cocone of 1_I over D¹ is not the restriction of a map over D¹ (`notes/dj-over-l.md` §11.4; researcher answer `notes/conjectures/answered/fibrations-with-lax-interchange-2026-12-22.md`, Response 3). It is sound for cocartesian maps and for groupoid fibres. Repair in progress (S59). Earlier text: sound at citation level: Gepner–Heine Def. 3.3.6 gives the Gray mapping object of an oriented colimit for every marking, the all-marked one included. Under CF-L, Fib(S)'s 1-cells with `inv` comparison are the cocartesian maps, matching the objects of Gepner–Heine Cor. 1.8.4 (`notes/dj-over-l.md` §9.3, sketch). The match on higher cells is open. Cor. 1.8.4's higher cells must themselves be cocartesian, i.e. pseudo along cocartesian arrows (their Lemma 2.3.29), and their orientation (D^{k−1} ⊠ E, oplax by `notes/conventions.md`) must be reconciled with Fib(S)'s (review `notes/reviews/fib-cells-lax-straightening-2026-12-16.md` §1). DESC₀ outputs the full CF-L data. DESC_{k+1} over *all* maps of fibrations (lax comparison): sound for (∞,1)-categorical data (base and fibres ∞-categories, μ = all) by Haugseng–Hebestreit–Linskens–Nuiten (arXiv:2011.08808, Thm E) together with cocontinuity of the Gray tensor (sketch, `notes/dj-over-l.md` §9.4). For (∞,2) data, Abellán–Gagna–Haugseng (arXiv:2404.03971, Thm A) cover only the maps that **preserve cartesian 2-morphisms**, which is a strictly smaller class: over D² there is a map of (0,1)-fibrations outside it (review §3). At μ = all, DESC_{k+1} over all maps follows from DESC-univ and the universal properties of colimits and pullbacks at every level, for every kind of data (sketch, `notes/dj-over-l.md` §9.6). For a partially lax μ no source is known for all maps. The right general class (maps preserving cartesian cells at every hom level) is out to researchers (`conjectures/outbox/lax-straightening-all-functors.md`, rewritten). Ledger S59(a) |
| 9.2 | DESC-tr, Lemma G0, U-⊔, U-∅, groupoid-indexed descent | verbatim | as stated: the base is a groupoid, where lax and pseudo agree (above); Lemma G0 by its explicit lax adjunction (above) |
| 9.2 | counterexample to unrestricted descent; non-derivability from INIT | verbatim | as stated (object-level) |
| 9.3 | BREP, INIT, INIT-lax, Prop. B.1 | native: lax cotensors, W ⊗ Dᵏ, strong morphisms; INIT-lax is marked-lax | as stated |
| 9.3 | examples: ℕ, List, W-types, ‖A‖_n, R-A⁺, HITs, addition | native. Cell constructors are read lax (filler (X × X) ⊗ ⟦D¹⟧ → X); the pseudo reading of `sq` (walking idempotent, Thm S) is the P reading | as stated. "μΔ is the free (∞,ω)-category on …" is the reading in Cat_ω |
| 9.3 | the span translation (Props. B.3, B.4) | **P-only** as proved: it assumes SSC, prescribed-boundary fullness of ordinary CaTT, and relative coherence across objects fails in L (Conjecture U4.6-L, ledger S37(e′)) | not needed for any rule (B.1 derives INIT from BREP without it) |
| 9.4 | families, sections, dependent elimination (AGS; Theorem 4.1 of the note) | verbatim, with marked (pseudo) cylinders, since θ and ρ are invertible | as stated |
| 9.4 | DJ | **statement changes**: DJ_L (§9.4) | DJ-cocart (all cells cocartesian) and DJ-uni (unique among lax cells) are **false** over L (Agda-checked, `Descent/DJLaxCounterexamples`). DJ_L: cocartesian cells of a ↓ C are those with invertible filler; uniqueness is among pseudo-square extensions, for strongly cocartesian maps (the review's counterexample shows that preservation of cocartesian cells is not enough). Derived over L by Riehl–Verity's argument on the marked cotensors, given CF-L (§9.2), with interchange only at invertible factors (sketch, `notes/dj-over-l.md` §4.2, §5, independently checked). DJ-sec_L's h is strongly cocartesian: proved for a locally posetal ambient, general case sketched (`notes/dj-over-l.md` §5.1). Ledger S58 |
| 9.4 | G, G₁, G₁-tot, G⁺, G_k | DESC at a lax marking is native (Gepner–Heine) | G₁'s existence, transport and uniqueness: from DESC, as stated. G₁-tot, and through it G, G⁺, G_k: derived over L given CF-L (sketch). G₁-tot applies invertible DJ-uni_L to maps into the glued triple, which are DJ-sec_L's h, strongly cocartesian by `notes/dj-over-l.md` §5.1 (proved for a locally posetal ambient, the general step sketched). Ledger S58 |
| 9.4 | encode–decode for graphs | verbatim | derived given CF-L (sketch, independently checked): uses DJ-sec_L, DJ-uni_L at an invertible ρ for endomaps of a ↓ ⟦Γ⟧, and G₁ (not G₁-tot). Ledger S58 |
| 9.5 | ℤ := μ(X, z, s inv); ‖X‖_n; quotient sets | native (INIT) | as stated |
| 9.5 | ℤ ≃ Hom(x, x) in the localised loop | verbatim | true in Cat_ω (Dwyer–Kan); by encode–decode, derived over L given CF-L (sketch; S58) |
| 9.5 | EX | verbatim | proved (sketch), as under P (this audit; checked): the families glued in steps 1–2 lie over groupoid bases with propositional fibres (above); X × − preserves colimits because F8 is derived at every pair (§9.6). Step 3 uses only whiskerings, vertical composites (interchange-free heads, chapter 5, §5.0, H1) and (T-fill) in sets, so it needs neither Lemma 9.0 nor S60(c) |
| 9.6 | (unit), (×-out), gap-mark clauses, F8 derived | native: rows of chapter 8's biclosed kernel, stated over L; "under P, F8 is derived the same way" | as stated |
| 9.7 | object-indexed colimits (lax colimit as total space, pseudo colimit as localisation, Kan extensions, sequential colimits) | verbatim | for a groupoid index, as stated (groupoid base). For a general index they read the diagram as a cocartesian fibration through G, so over L they follow from G₁-tot (sketch, given CF-L; `notes/dj-over-l.md` §5.1; S58) |
| 9.7 | R-U, R-cot⁺ over a set base | verbatim | as stated (set base) |
| 9.8 | A^lax and lax functors as substitutions A^lax ⇒ B | native (a computed context) | as stated |
| 9.8 | dcoh_S and the support criterion | verbatim (within one hom L is plain CaTT) | as stated. (Under the studied uniform core the criterion fails at non-`ord` B; `notes/reviews/ch9-uniform-L-2026-12-16.md` §3.) |
| 9.9 | graph filler, localised filler | interchange-free heads (chapter 5, §5.0, row H1) | as stated: H1 heads need no marks |
| 9.9 | globular filler | sound as a tactic (its output is checked) | as stated |


## 9.1 h-levels

**Definition** (2026-12-16, ledger S74, `notes/trunc-definable.md`). For n ≥ −2, "C is n-truncated" ("C is an n-category": every cell into C of level > n is invertible and fillable) is **data, not a primitive**. For m ≥ 1 let P_m(C) := lim_{(∂Dᵐ)°}(const C), the finite lax limit whose maps W → P_m(C) are parallel pairs of level-(m−1) cells of 𝒦(W, C), with legs u₀, v₀ (the universal pair; P_1(C) = C × C, u₀, v₀ = π₁, π₂). Then `C : ⋆^{≤n}` is notation for the telescope
```
n ≥ −1:   (C : ⋆)^{grpd_{max(n+1,1)}},   fill_C : u₀ → v₀        (a level-(n+2) cell of 𝒦(P_{n+2}(C), C))
n = −2:   (C : ⋆)^{grpd_1},   fill_C : π₁ → π₂ over C × C,   ctr_C : ⊤ → C
```
and `C trunc n` means that such a witness has been supplied (by a declaration, a substitution, or one of the clauses below). fill_C is HoTT's hub-and-spoke datum written with a disk; at n = −1 it is the squash constructor of Theorem C (§9.3). "Relatively trunc n" for p : E → B is the same telescope in the slice over B. `grpd_k` is not a primitive either since ledger S78: it is the retract datum over SUB's k-core (chapter 3, §3.2; `notes/grpd-datum.md`), so the telescope is (C, s_C, ε_C, fill_C).

Use rules, all **derived** (no heads):
```
(T-fill)  C trunc n,  u, v : B parallel cells into C of level ≥ n + 1   ⟹   fill(u, v) : u →_B v,  fill(u, v) inv
(T-inv)   C trunc n,  n ≥ 0,  u a cell into C of level n + 1             ⟹   u inv
(T-ctr)   C trunc (−2),  c : ⋆                                          ⟹   ctr(c) : c → C
```
- (T-fill) at level n + 1: fill(u, v) := β ; fill_C ∘ ⟨u, v⟩ ; β⁻ through the cone ⟨u, v⟩ : W → P_{n+2}(C); it is `inv` by (OBJ-k).
- (T-fill) at level ≥ n + 2: from the level-(n+1) datum by the HoTT argument p ≅ fill(a, a)⁻¹ · fill(a, b), with the Gray naturality cell of fill_C along the 1-cell (1_a, p) of P_{n+1}(C) (built with the collapse D¹ ⊗ Dᵐ → Dᵐ⁺¹) in the place of path induction; (OBJ-k) makes that cell invertible (`notes/trunc-definable.md` §3, sketch; the algebraic step is **Agda-checked**, `Locality/TruncDefined.agda`). One finite term per level, like a coherence of a given dimension.
- (T-inv) is (OBJ-k) at the `grpd_{n+1}` mark in the telescope. (T-ctr): ctr(c) := ctr_C ∘ !_c. (T-cum) and the entailment `trunc n ⇒ grpd_{n+1}` are lemmas: the first adds one level of fillers, the second is a projection of the telescope.
- (TRUNC-intro) (chapter 3, §3.9) is a substitution: a generic witness over (X, u, v) instantiated at X := P_{n+2}(C) and the universal pair is fill_C, and conversely.

**Soundness of the definition** (sketch, `notes/trunc-definable.md` §4). In Cat_ω the space of witnesses is contractible when C is n-truncated (r : [D^{n+2}, C] → P_{n+2}(C) is then an equivalence) and empty otherwise (the witness gives (TRUNC-intro)'s premise, whose soundness is `notes/grpd-locality.md` §9.3′ Q2, independently checked). So `trunc n` as data is a property, and INIT's strong morphisms see exactly the n-truncated objects.

**The clauses below under the definition.** Each clause that concludes `trunc n` now concludes that a witness exists, and is read as follows. (T-lim), (T-hom), (T-hom⁻), (T-exp), (T-unit) and (T-coprod) are lemmas: the witness is computed syntax-directedly from the object term (the constructions are those of `notes/grpd-locality.md` §9.2 for (TRUNC-intro); sketch), so the elaborator produces it and the kernel re-checks it (S62), and `⋆^{≤n}` reads at the surface exactly as before. (T-var) is the telescope. (T-trunc) and the `trunc` case of (O-init) are the generic model's constructor `sq`. (T-init) and (O-pd) are facts about particular objects and are not derived: they stay clauses, concluding (since S78, as a **cell clause** like (SUB-tail): every cell of level ≥ max(n+1, 1) into μΔ, resp. ⟦Γ′⟧, is `inv`, from which the `grpd_{max(n+1,1)}` datum is SUB-uni at 1; `notes/grpd-datum.md` §4) and a witness head `trinit_Δ`, resp. `trpd_{Γ′}`, of type u₀ → v₀ over P_{n+2}(μΔ), resp. P_{n+2}(⟦Γ′⟧) (§1.6). Derivations from other rules are sketched in `notes/trunc-definable.md` §7 (S74(b)): (O-pd) by induction on dimension through encode–decode with G⁺ and T-hom⁻, with gaps inherited from T-graph's; (T-init) without `inv` marks by a shapes-and-labels decomposition over set bases, modulo one open lemma (witness families over a set). Until they are checked, both clauses and their heads stay.

Introduction and closure rules. They are of three kinds (ledger S49(h), `notes/vestigial-review.md` §7.2):
- **one principle for every atom.** (T-var) and (O-init) read declared marks. (T-cum) and the other entailments are inclusions of locality classes (U3, §3.9); `linv_p` is the exception, a coreflective class (chapter 3, §3.2). (T-lim) is one clause for every atom except `linv_p` and for every marking. For `trunc n` and `grpd_k` it is also one proof: each is the kill or invert mark of a contextual condition stable under the cone-entry operations, and the transfor entry lemma closes every such mark under genuine lax limits (`notes/vestigial-review.md` §8.2);
- **closure certificates of particular schemes**, with the same status as Inv's closure rules in §3.9: (T-unit), (T-hom), (T-hom⁻), (T-init), (O-colim), (O-pd), (O-init-g). Read `trunc n` and `grpd_k` as locality for a generator table. Then (T-hom), (T-hom⁻) (with exactly its stated exceptions), (T-lim) at these atoms and the ⊤ half of (T-unit) are its finitary introduction rules, all justified by one argument (`notes/grpd-locality.md` §5.2; Agda `Locality/HomClauses.agda`, relative to the locality definition read as an iff; ledger S51(b)). With the witnessed intros (GRPD-intro) and (TRUNC-intro) (chapter 3, §3.9), (T-unit) at ⊤, (T-lim), (T-hom), (T-hom⁻) and left (T-exp) are admissible (sketch), and are kept as syntax-directed shortcuts. Without those intros they are not derivable (the n-truncated-groupoid reading below refutes (T-hom⁻)). (T-exp), both residuals, in mark form: `B trunc n ⟹ A\B trunc n, B/A trunc n` and the same for `grpd_k`, is a certificate of this kind too. Every use of these marks ((OBJ-k), (T-fill) at A\B or B/A) is derived (below, F8; the right residual via the any-gap reading of chapter 8, §8.1), but the mark itself is not, for the same reason, and rules that take it as a premise ((T-lim), substitution into a marked variable) need the certificate, or its admissible derivation from (GRPD-intro)/(TRUNC-intro): the derived uses at A\B and B/A are exactly the intro witnesses. Its soundness is the same closure argument (`notes/vestigial-review.md` §10). Each is a theorem about one class, not about all of them. Truncation is not closed under colimits, for example (the circle is a colimit of points), so no general colimit or INIT clause exists;
- **derived:** (T-coprod), (T-trunc), (T-graph), (T-loc), below. Over L, (T-graph) and (T-loc) are derived (sketch) given the repaired definition CF-L of §9.2, through DJ_L (§9.0; ledger S58).
```
(T-var)    declarations may carry a truncation  C : ⋆^{≤n};  substitutions must certify it
(T-cum)    C trunc n  ⟹  C trunc (n+1)
(T-unit)   ⊤ trunc (−2);   ⊥ trunc (−1)
(T-lim)    every object vertex of γ has trunc n  ⟹  lim_{Γ^μ}[γ] trunc n   (any marking;
           likewise for every object mark of §3.2, the inner ones under their contextual reading, S36(a))
(O-init)   X carries the object mark m in Δ  ⟹  μΔ m         (read off Δ; S36)
(O-colim)  every object vertex of γ grpd_k; every positive-dimensional variable of Γ marked by μ
           or inv  ⟹  colim^μ_Γ[γ] grpd_k;  likewise the pseudo colimit over an object I
           of a family with grpd_k fibres, for any I       (S36, object-marks.md §7)
(O-pd)     Γ′ a pasting context of dimension n  ⟹  ⟦Γ′⟧ trunc n   (S36, object-marks.md §8.1)
(O-init-g) Δ as in T-init, X unmarked, fixed objects of the sources grpd_k, ⊗ only at k = 1
           ⟹  μΔ grpd_k                                    (S36, object-marks.md §7)
           (since S78, (O-colim) and (O-init-g) are lemmas computing the datum by SUB-uni and
           couni / INIT-J2, grpd-datum.md §4, sketch; colimit sources in (O-init-g) open, S78(a4))
(T-hom)    C trunc n,  a, b : ⊤ → C  ⟹  Hom_C(a, b) trunc (n − 1)          (n ≥ −1)
(T-hom⁻)   (s, t) : [⟦D¹⟧, C] → C × C  relatively trunc (n − 1)
           ⟹  C trunc n                       (n = −1 or n ≥ 1; at n = 0 also C grpd_1)
(T-init)   Δ positive in X (§9.3); every operation has target X and a source built from
           coproducts, finite products and parameters with trunc n (n ≥ 0); no cell
           variables except inv marks given by bi-invertibility data
           ⟹  μΔ trunc n
```
Derived:
```
(T-coprod) A, B trunc n,  n ≥ 0  ⟹  A ⊔ B trunc n            (from DESC, Prop. U, §9.2; also T-init at μ(X; A ⊔ B → X))
(T-trunc)  ‖X‖_n trunc n                                     (the constructor sq of ‖X‖_n, §9.3)
(T-graph)  Γ a finite graph context  ⟹  ⟦Γ⟧ trunc 1         (encode–decode, §9.4)
(T-loc)    the same with a set M of edges inverted  ⟹  ⟦Γ⟧[M⁻¹] trunc 1
```

**Side condition and decision procedure.** Syntax-directed on the object; the level of a cell is read off its type. T-init reads the context Δ, which is finite syntax. T-hom⁻'s premise is a relative truncation judgment on the boundary map, which covers the homs over every generalised point; it is proved like any other judgment, not searched for. The range of n is read off syntactically. Stable under substitution because declared truncations are certified (T-var).

**Example.** Bool := ⊤ ⊔ ⊤ is a set (T-coprod). ℕ := μ(X, z : ⊤ → X, s : X → X) is a set (T-init, n = 0). ℤ := μ(X, z : ⊤ → X, s : X → X inv) is a set (T-init; the `inv` mark is given by bi-invertibility data, §9.5). The loop L = (x, s : x → x) has ⟦L⟧ trunc 1 (T-graph).

**Why T-hom⁻ excludes n = 0.** The walking arrow [1] has every hom a proposition (Hom(0, 1) = ⊤, Hom(1, 0) = ∅, endo-homs ⊤), but it is not trunc 0, because its arrow is not invertible. Invertibility of the homs' cells says nothing about C's 1-cells, so at n = 0 the rule needs C to be a groupoid. Every use (T-graph, T-loc) is at n = 1.

**Why T-init has no cell variables.** With arbitrary invertible cells T-init is false. The context (X, z, s, s⁻¹, s ; s⁻¹ ≅ 1, s⁻¹ ; s ≅ 1), with quasi-inverse data instead of bi-invertibility data, has an initial model that is not a set: the higher inductive integers without their coherence constructor (Altenkirch–Scoccola, arXiv:2007.00167, §1.2).

**No complete clause with cell variables.** Allowing cell variables makes `trunc n` undecidable: (X : grpd, X : ⋆^{≤1}, b, g_i : b → b, ρ_j : w_j ⇒ 1_b) has μΔ = BG for the presented group G, which is trunc 0 iff G is trivial (Adian–Rabin). So extensions of T-init can only be sound sufficient conditions; candidates (Gersten's weight test for groupoidal 2-dimensional contexts, homotopical polygraphs for directed ones, ledger B24) are in `notes/higher-inductive.md` §7 (F11d).

**Relation to `grpd_k`.** `C grpd_k` (chapter 3) makes cells of hom-dimension ≥ k invertible: C is an (∞, k−1)-category. `C trunc n` makes them also fillable above level n: C is an n-truncated object. `trunc n` implies `grpd_{n+1}` (and `grpd_1` for n < 0); the converse fails. Under the definition both are lemmas (the mark is part of the telescope). Before S74 they were entailments of one judgment, **Agda-checked** with the substitution lemma (`Uniform/ObjectMarks.agda`), which still models the old atom.

**Semantics.** T-inv is about cells of level ≥ 1: a level-0 cell is a map, and maps into a proposition need not be equivalences, so for n < 0 the clauses are T-fill and T-ctr only (the Agda encoding already reads it so). Closure under limits (T-lim) and homs (T-hom): proved against the specified horn shapes of §6.2 (`notes/ordinary-math.md` §2.3, F3c). T-lim needs only J1/J2; T-hom also uses the marked-leg property (M) of partially lax limits stated in §6.1 (components over a marked generator are invertible), which holds in strict models and for every `uni` cell. Invertibility of the fillers is semantic: the fillers are derivable `uni` terms, but the `inv` judgment is not closed under inv-intro (§3.7). T-hom⁻: sound in its range, since n-truncation is tested on globes and the fibres of `Map(⟦Dᵏ⟧, C) → C^≃ × C^≃` are maps into homs; a k-cell of C is a (k−1)-cell of a hom, which settles every k > n when n ≥ 1, and contractible homs force C ≃ ⊤ or ∅ when n = −1. T-init: sound, since the Adámek tower stays inside n-truncated objects, which are closed under coproducts (n ≥ 0), finite products and filtered colimits, and an `inv` mark is a reflective condition closed under these.

**Status.**
- T-fill, T-inv, T-ctr: before S74, as primitive heads, **Agda-checked** as coherences over fixed non-pasting contexts (`src/CaTTExp/Trunc/`, F9). Under the definition, T-fill at level n + 1, T-inv and T-ctr are definitions; T-fill at levels ≥ n + 2 is a **sketch** (`notes/trunc-definable.md` §3), with only its algebraic step Agda-checked (`Locality/TruncDefined.agda`). Closure under limits and homs: **proved** against the specified horn shapes, for every Γ whose horns exist (note level, F3, F3c).
- T-coprod: **proved**, from DESC (Prop. U).
- T-init and T-hom⁻: **paper only**. Both are semantically sound (sketch) and are introduction rules of `trunc` in their own right, as T-coprod is for ⊔. T-hom⁻ is not derivable: if `trunc n` is read as "n-truncated groupoid" (and relative `trunc n` as "relatively n-truncated and conservative"), every other rule stays sound and T-hom⁻ fails at ⟦D¹⟧. So without T-hom⁻ not even ⟦D¹⟧ trunc 1 is derivable, and T-graph and T-loc, including their relativised forms, rest on it (proved, sketch; the 1-truncated shadow is in `CaTTExp.Descent.TruncGrpdModel`, which does not encode the relative premise; F10f, F10g). Non-admissibility is not claimed. T-init is derivable by encode–decode only for groupoid parameters, and then only given a clause that μΔ is a groupoid when its parameters are, now the object-mark clause (O-init-g) of §9.1, and an n = −2 base case; for directed parameters no derivation is known. So T-init stays a clause (F10g).
- T-graph and T-loc: **paper only**, by encode–decode (§9.4) relative to T-init and T-hom⁻ (F10d). Over L it goes through with DJ_L, given CF-L (sketch, `notes/dj-over-l.md` §6; ledger S58).
- Over L, the rest of this section holds as stated (§9.0 table).
- Open: F3b (Hedberg route), F3c.

**Source.** `notes/ordinary-math.md` §2; `notes/universe-free-principles.md` §3.3, §6a; ledger F3, F9, F10d, F10g.

## 9.2 Descent (DESC)

*Status 2026-12-22 (S58; `notes/dj-over-l.md` §11.2–§11.3).* Read at full height, the hom-wise adjunction below forces every cell of dimension ≥ 3 to be distinguished, so CF-L defines only the cocartesian fibrations with (∞,2)-categorical fibres, and DJ-cocart_L fails (π_a over D⁴). The decided repair replaces the lax adjunction by Gepner–Heine's definition: the marked clause together with a recursive cartesian condition on hom maps. That rewrite is in progress. At the strict height (2-categories with lax transformations) the definition below is correct, and its last clause follows from the others.

**Rule.** A cocartesian fibration p : E → X (**CF-L**) is a map with a left adjoint ℓ to r : `[⟦D¹⟧, E] → p ↓ X` whose unit is invertible, such that ℓ restricts to the marked comma and cotensor: a map ℓ^♮ : (p ↓ X)^♮ → [⟦D¹⟧, E]^♮ with an invertible cell j ℓ^♮ ≅ ℓ j, left adjoint to the restriction r^♮ with the same unit and a counit ε^♮ marked `inv` (so its naturality cells are invertible) whose components are pseudo squares, and ε restricts to ε^♮ (an invertible cell j ε^♮ ≅ ε j over the comparison; so ε's components are pseudo squares). The last clause holds in Cat_ω. It also makes the counit's naturality cell at its own components the identity (the swallowtail: that cell is always idempotent, and the clause makes it invertible), so the lax adjunction is a hom-wise adjunction r ⊣ ε ∘ ℓ(–). Without the clause, the triangle identities do not give this (`Descent/LaxAdjSwallowtail`; `notes/dj-over-l.md` §5.1 (a)). In locally posetal antisymmetric 2-categories it follows from the others (`Descent/DJSecStrong`, `ε≡ε♮`). Whether it follows in general is open, and it is equivalent to the general case of DJ-sec_L's strong cocartesianness (`notes/dj-over-l.md` §5.1; ledger S58). Here (–)^♮ is the partially lax limit of chapter 6 with the generating cell of ⟦D¹⟧ marked, so its cells between maps are the pseudo squares. This is finite data over limits, not a new judgment. Write Fib(X) for the context of a cocartesian fibration over X: (E : ⋆, p : E → X, ℓ, ℓ^♮, the comparison cell, the unit and ε^♮, marked `inv`). Its k-cells are read componentwise, each component lying over the components of the variables its type mentions. The component on a variable typed by a map into a marked limit is typed into that marked limit. In particular the ℓ^♮-component of a k-cell with total-space component α has pseudo squares as its 1-cell components, so α is pseudo along cocartesian arrows, which is Gepner–Heine's condition on higher cells (`notes/dj-over-l.md` §9.6 (A)). A 2-cell into E is *cocartesian* if it is in the essential image of ℓ^♮.

*Why the marked clause.* Over L a left adjoint in the ambient is a lax adjunction, which gives hom-wise adjunctions, not equivalences, and does not determine ℓ: in strict 2-categories with lax transformations, E → ⊤ for a four-arrow E has two non-isomorphic left adjoints of r with invertible unit, one of which lifts an identity to a non-invertible arrow, so DJ-sec fails for it already over ⊤ (**Agda-checked**, `Descent/DJLaxCounterexamples`, Part 1; `notes/dj-over-l.md` §2). The marked clause gives the classical universal property of cocartesian arrows against pseudo squares, which determines them, and it holds in Cat_ω (Loubaton's cocartesian arrows have it). Under P the two clauses coincide. Ledger S58.

*The descent-data shape.* Let Γ be a finite context with a marking μ of some of its positive-dimensional variables, γ a diagram over Γ, and S := colim^μ_Γ[γ] the partially lax colimit of chapter 6, lax along the unmarked variables. The context **Desc^μ(Γ; γ)** is computed from Γ: take the Gray cylinder Γ ⊗ D¹ of chapter 5, substitute γ for its end Γ × {1}, and mark `inv` every transversal cell over a positive-dimensional variable; for each object variable x add the cocartesian structure of the transversal map p_x : E_x → γ(x); for each marked 1-cell variable f : x → y mark `inv` the comparison E_x → γ(x) ×_{γ(y)} E_y. A substitution into Desc^μ(Γ; γ) is a Γ-shaped diagram of cocartesian fibrations over γ, with any maps over unmarked arrows and pullback squares over marked ones. Restriction along the colimit's legs is a substitution map R_μ : Fib(S) → Desc^μ(Γ; γ).

*The schema.* DESC is the LIFT schema of chapter 7, §7.1, for R_μ, with named heads, plus one mark clause and the truncation clause:
```
(DESC₀)      e : Desc^μ(Γ; γ)
             ⟹  glue^μ_Γ(e) : ⋆,   gp^μ_Γ(e) : glue^μ_Γ(e) → S  with its cocartesian structure
                 (all of Fib(S)'s data: ℓ, ℓ^♮, the comparison j ℓ^♮ ≅ ℓ j, the unit and ε^♮),
                 and an invertible cell  R_μ(glue^μ_Γ(e), gp^μ_Γ(e)) ≅ e
(DESC_{k+1}) u, u′ parallel k-cells of Fib(S),   θ : R_μ u → R_μ u′
             (the components of u, u′ on ℓ and ℓ^♮ are the mates of their total-space components;
              equivalently u, u′ are k-cells over S between the total-space maps)
             ⟹  a cell  v : u → u′  over S,  and an invertible cell  R_μ v ≅ θ
(DESC-univ)  μ marks every positive-dimensional variable of Γ
             ⟹  the comparison  colim_Γ[E] → glue^μ_Γ(e)  induced by the restricted cocone is inv
(DESC-tr)    Y a groupoid: families over Y with n-truncated fibres descend uniquely
             along the unit  Y → ‖Y‖_{n+1}
```
DESC₀ is gluing; DESC₁ says that maps over S between glued fibrations are glued from compatible maps over the pieces, and with DESC₀ it gives uniqueness of gluing; the higher levels are uniqueness at every level. With μ marking everything, DESC₀ and DESC_{≥1} are descent along a pseudo colimit; with a general μ they are lax gluing along a partially lax (oriented) colimit, with no universality clause. DESC-univ says that base change along a cocartesian fibration preserves pseudo colimits; it is a mark clause on the heads, like (UNI-inv) in chapter 6.

*Derived, not rules.*
- **DESC-pb** (pullbacks of cocartesian fibrations are cocartesian): a theorem of the definition (Riehl–Verity, FYL §5.2).
- **Every map into a groupoid is cocartesian** (Lemma G0, `notes/universe-free-principles.md` §3.4): take ℓ(e, f) := 1_e, using the inverse of f. So the schema applies to every map over a diagram of groupoids, with no cocartesian condition.
- **Universality and disjointness of finite coproducts, for every map** (Prop. U there): disjointness by gluing id_A with ∅ → B; every map into ⊤ ⊔ ⊤ is cocartesian; universality for any W → A ⊔ B through W → ⊤ ⊔ ⊤. At a two-element and at the empty index set this is
```
(U-⊔)   f : W → A ⊔ B   ⟹   the comparison  (W ×_{A⊔B} A) ⊔ (W ×_{A⊔B} B) → W  inv
(U-∅)   f : W → ∅       ⟹   f inv          (the initial object is strict)
```
  derived rules, not kernel rules (ledger F12d). Facts that matter only if DESC is ever restricted: they are not derivable from the non-DESC rules (Models D and R), they are strictly weaker than descent for all maps along groupoid-indexed colimits (the frame 2 satisfies them but not disjointness), and they are sound in strict ω-categories (Agda: `Descent/CoprodUniversality`, `Descent/CoprodUniversalityOmega`; independently checked). `notes/descent-vs-init.md` §5b.
- **Descent for all maps along a groupoid-indexed colimit** of arbitrary objects: as for coproducts, through colim_K ⊤, which is a groupoid for every K by the object-mark clause (O-colim) of §9.1 (`notes/object-marks.md` §7; ledger S36, S42(b)).

Localisations and sequential colimits are finite pushouts (§9.7), so DESC for finite diagrams already covers colimits indexed by objects.

**Side condition and decision procedure.** The diagram and its marking are finite syntax, and Desc^μ(Γ; γ) is computed from Γ by the cylinder construction, so checking a gluing datum e is ordinary type checking against a generated context, as for chapter 6's cone shapes. "Groupoid" (for DESC-tr and Lemma G0) is read off marks (`grpd_1`, chapter 3).

**Example.** *Why DESC is restricted to cocartesian fibrations.* Pull the pushout `[2] = {a0<a1} ⊔_{a1} {a1<a2}` back along f : [1] → [2], b0 ↦ a0, b1 ↦ a2. The pieces pull back to {b0}, {b1} and ∅, whose pushout is the discrete {b0, b1}, while the pullback of [2] is [1]. So "every colimit is universal" is false in Cat_ω, and f is not a cocartesian fibration.

*Disjointness of coproducts, derived.* The inclusion i_A : A → A ⊔ B is a cocartesian fibration (no arrow leaves A). DESC₀ (μ = all, along the coproduct) glues id_A over A with ∅ → B over B to a map E → A ⊔ B, and DESC-univ gives E ≃ A, so A ×_{A⊔B} B ≃ ∅. Together with universality of the coproduct, this proves T-coprod.

**Semantics.** Sound in Cat_ω.
- Cocartesian fibrations over X are the underlying category of [X, ω] (natural straightening, Loubaton Thm 4.1.4.2, Cor. 4.1.4.3), and [–, ω] sends colimits to limits. This gives DESC₀ and DESC_{≥1} at μ = all along every small colimit. DESC-univ: Loubaton Thm 3.2.3.15, Cor. 3.2.3.16. Sattler–Wärn (arXiv:2603.28688) prove the (∞,1) case and derive straightening from it.
- Lemma G0 and the groupoid-indexed case: for a groupoid K, colim_K F is the Grothendieck construction ∫F, and every map into a groupoid is a cocartesian fibration up to equivalence.
- DESC-tr: n-types are classified by an (n+1)-type. The shift by one is optimal (`* → K(ℤ/2, n+1)`).
- DESC₀/DESC_{≥1} at a general μ: at the oriented colimit, the Gray mapping object into the classifier is the oriented limit of the pieces' mapping objects (Gepner–Heine, arXiv:2608.02592, Def. 3.3.6, Thm 1.8.1–1.8.2). Lax gluing fails at the ordinary colimit: the constant point over the walking arrow has colimit a point, and ∅ → * cannot descend. Universality fails at the oriented colimit: pulling back along E = [1] → * gives E × [1], not the Gray E ⊠ [1]. So DESC-univ is stated only for μ = all.
- Exponentiable maps do not descend in general (a counterexample over `* ← {0<2} → [3] ← {1<3} → *`), so DESC is stated for cocartesian fibrations.

**Status.**
- Soundness of every clause: **proved** (verified researcher answer, `notes/conjectures/answered/universe-free-descent-and-initial-models-2026-11-21.md`). The schema says what the earlier seven clauses said, now over a computed shape with named heads (ledger S41(b), S42; `notes/universe-free-principles.md` §3.4).
- Lemma G0, U-⊔ and U-∅ from DESC: **proved** (sketch, §3.4 there). The groupoid-indexed case for arbitrary objects uses the object-mark clause (O-colim) for colim_K ⊤ (proved, `notes/object-marks.md` §7).
- Whether DESC-tr follows from the finite-colimit schema: **open**. A first researcher round (`notes/conjectures/answered/truncation-descent-2026-12-14.md`, partial): TD(−1) is fully faithful from finite descent alone, and all levels follow from van Kampen external sequential colimits, which the kernel does not have. A follow-up (`notes/conjectures/answered/truncation-descent-r2-2026-12-14.md`, partial): external sequential van Kampen colimits are not necessary, and with local cartesian closure TD(n) is fully faithful at every level; essential surjectivity (the monic-point criterion) is open, so DESC-tr stays a clause.
- The counterexample to unrestricted descent: **Agda-checked** (`CaTTExp.Descent.PushoutNotUniversal`; that [2] is that pushout is cited, Ayala–Francis Ex. 1.6).
- Agda for the derivations from DESC (T-coprod, EX, encode–decode): open (F10f part 3).
- Over L: DESC₀, DESC-univ, DESC-tr and the groupoid-base results as stated. DESC_{≥1} reads the k-cells of Fib(S) as Gray cylinders. Between cocartesian maps, their 1-cells match Gepner–Heine's morphisms of classified families (Cor. 1.8.4; `notes/dj-over-l.md` §9.3, sketch). The match on higher cells is open (cocartesian condition on higher cells, and orientation; review `notes/reviews/fib-cells-lax-straightening-2026-12-16.md`). Over all maps of fibrations, DESC_{≥1} is sound for (∞,1)-categorical data by lax straightening (§9.0 row). For (∞,2) data only the cartesian-2-morphism-preserving maps are covered (AGH Thm A). At μ = all, all maps are covered for every kind of data, as a consequence of DESC-univ (sketch, `notes/dj-over-l.md` §9.6). The partially lax case for all maps is open (ledger S59(a)).
- **Not derivable** from INIT and the other non-DESC rules: **proved** (sketch, `notes/descent-vs-init.md` §3, F12). INIT holds in every locally presentable cartesian closed category with discrete homs. In Set, gluing along a non-identity automorphism fails (ΩS¹ ≄ ℤ there); in the lattice 2, disjointness of coproducts fails; in Pos, universality and EX fail. Agda, 0-truncated shadow: `CaTTExp.Descent.InitNotDesc` (F12a).

**Source.** `notes/universe-free-principles.md` §3; ledger F10, F10a, F10f.

## 9.3 Representability with a binder (BREP) and initial models

The kernel has one universal-construction schema, BREP: representability with a bound context. Its bound part is a positive context, defined first. Its two pure instances are the limits of chapter 6 (empty bound part) and initial models (Φ = X), from which INIT's rules are derived (Proposition B.1). Colimits and free objects are initial models (chapter 6, §6.3; chapter 7, §7.2). DESC (§9.2) is not representability and stays a separate rule. Neither is FULL (§6.8, full sub-objects on a mark property of points): no limit gives it (§6.8), and it stays a separate former.

**Positive contexts.** A **positive context** is a finite context Δ (the context grammar of chapters 1–9: object, map and cell variables, and marks such as `⋆^{≤n}` and `inv`) with a distinguished object variable X, such that:
- in the **target** of every operation, X occurs only under limit-preserving operations: X itself, ⊤, Hom_X(x, y) for points given by earlier variables, cotensors and lax cotensors [A, X] by objects A not mentioning X, and finite limits of these. Not coproducts, pushouts, ⊗, or a constant other than ⊤;
- in the **source** of every operation, X occurs under any accessible covariant operation: finite limits, colimits, ⊗ and × with fixed objects, and cotensors by fixed objects;
- a **cell** variable is a cell (of any dimension, invertible or not) between composites of earlier operations, and its target obeys the target condition;
- a **mark** restricts X to a reflective class closed under limits and filtered colimits (`⋆^{≤n}`), or marks an operation invertible (`inv`, the declaration mark of chapter 3, §3.2, whose destructors (DES) are bi-invertibility data);
- X occurs nowhere contravariantly (no [X, –], no Hom with X in the first argument).

**Several sorts, over bases.** More generally Δ may distinguish finitely many object variables X₁, …, X_m, each optionally **over a fixed base** B_i (a structure map X_i → B_i, with operations into X_i taken over B_i). The conditions above apply to each X_i, with B_i in place of ⊤ as the terminal target for X_i. This covers multi-sorted contexts over a set (§9.4), R-U's family over Θ₀ (§9.7), inductive families over a non-discrete base, and inductive-inductive definitions (a sort R with p : R → X × X declared with X). Models live in ∏_i Cat_ω/B_i, which is presentable, so the soundness argument below applies unchanged (`notes/higher-inductive.md` §8, F11b).


A **model** of Δ with carrier A is a substitution σ : Δ[A/X]. A **model morphism** is a map between carriers with an **invertible** cell for each variable of Δ (the arrow context Δ^→): model morphisms are strong. The variable model (X, id_Δ) is a model in context Γ, Δ.

**Rule (BREP).** Let Γ be a context and Δ a positive context over Γ (possibly empty). A **cone target** Φ is a finite diagram context Θ with a substitution θ into Θ over Γ, Δ, such that every object in θ satisfies the target condition above in the sorts X_i: X_i occurs only under X_i, ⊤, Hom_{X_i}(x, y), cotensors and lax cotensors by objects not mentioning X, and finite limits of these. Write Φ(W) := Cone(Θ; W)[θ], the cone context of chapter 5, §5.4, with apex W.
```
(BREP-form)   Δ positive,  Φ a cone target over Γ, Δ     ⟹   ∀Δ.Φ : ⋆                      (over Γ)
(BREP-leg)    Γ' ⊢ σ : Δ[A/X]                             ⟹   π_σ : Φ(∀Δ.Φ)[A/X, σ]
(BREP-cone)   Γ' ⊢ h : σ → τ  a strong model morphism     ⟹   an invertible cell  Φ(h)·π_σ ≅ π_τ,
              coherent with composition of model morphisms and with the β cells
(BREP-intro)  Γ, Δ ⊢ c : Φ(W),  W an object over Γ alone  ⟹   Λ_Δ c : W → ∀Δ.Φ
(BREP-β)      Γ' ⊢ σ : Δ[A/X]                             ⟹   an invertible cell  π_σ ∘ Λ_Δ c ≅ c[A/X, σ]
(BREP-η)      f : W → ∀Δ.Φ                                ⟹   an invertible cell  Λ_Δ(π_{X,Δ} ∘ f) ≅ f
(higher)      Λ on cells: W ⊗ Dᵏ in place of W, with fixed boundary (chapter 6's horn form, §6.2);
              the cells above are coherent at every level (clauses (C1)–(C4) below)
(BREP-mark)   for Φ = X_i:  each operation of the generic model carries its mark of Δ,
              and ∀Δ.X_i carries the object marks of X_i
```
π_σ ∘ Λ c is the cone π_σ precomposed with Λ c. Φ(h) is the action of h on cones, which exists because θ is covariant in X. π_{X,Δ} is the leg at the variable model. W has no variable of Δ. The coherence clauses that "(higher)" stands for are: (C1) Λ is natural in W, (C2) cone cells are cells of model morphisms, (C3) cone cells compose and are unital, (C4) each of these in every dimension, with W ⊗ Dᵏ for W (`notes/binder-representability.md` §2, B.1 step 5). They are the standard coherence of a limit's universal cone, which chapter 6 states through the transfor shapes Tr_n.

**Instances.**
- *Δ empty.* No model varies, the cone rule is vacuous, and BREP is chapter 6's limit rule: ∀().Φ = lim_Θ[θ], with the universal cone as its leg and `uni` in horn form as Λ, β, η and the higher clauses. This covers ⊤, ×, pullbacks, commas, homs, cotensors, and lax and weighted limits.
- *Θ = D⁰, θ = X_i.* Then Φ(W) = (W → X_i), and ∀Δ.X_i is the initial model μΔ (below).
- *Both nontrivial.* Semantically ∀Δ.Φ is lim_Θ[θ] evaluated at the initial model. For example ∀(X, z, s). Hom_X(z, s z) is the hom of ℕ from 0 to 1. These instances are derivable from the two pure ones through the span translation (below); stated as part of the schema they need nothing.

**BREP in the multimap judgment (E1, E2; ledger S40; `notes/chapter8-brep.md` §3, §7.2).** BREP is read in chapter 8's multimap judgment, of which unary maps are the arity-1 case.
- *(E1) List apex.* The apex may be a list Φ of objects, possibly holding time slots ⟦Dᵏ⟧. (Here Φ names the apex list and Ψ the cone target, written Φ in the rule above; the apex objects are over Γ alone, as W is.) BREP-intro concludes Λ c : (Φ ▸ ∀Δ.Ψ). The cone target Ψ(Φ) is a finite context of multimap entries, each of which contains the apex block Φ exactly once, as one consecutive block of inputs and never in an output; Φ may be empty. BREP's higher clause "W ⊗ Dᵏ in place of W" is the apex (W, ⟦Dᵏ⟧).
- *(E2) Multimap entries.* A bound context Δ may contain multimap entries x : (S₁, …, S_k ▸ T), possibly with gap marks (chapter 8, §8.1), which BREP-mark carries to the generic model. Positivity is read with T as the target and the S_i as sources; a source may be a tensor of X with itself (e.g. (X, X ▸ X)), which is accessible: ⊗ preserves filtered colimits in each variable, so X ↦ X ⊗ X preserves sifted colimits.
- *Variance of cone targets.* In a multimap entry of a cone target, each bound sort X_i occurs only in the output, under the target condition, and the sources are X_i-free apart from the apex block. (A source occurrence would make the target contravariant in the model, and its limit over models would be the value at a terminal model.)
- *Chapter 8's instances.* U ⊗ V := μ(X, m : (U, V ▸ X)); the unit I := μ(X, x : ( ▸ X)); A\C := ∀().(e : (A, Φ ▸ C)) and C/A := ∀().(e : (Φ, A ▸ C)) with apex Φ; A\ᵐC the same as A\C with the entry marked mix(A|Φ). Their generic models and legs are chapter 8's m, tt, e^ℓ, e^r, e^m, and its rows other than the probe-pair row, with their cut goals, are derived from BREP's universal property, curried through \ and / at other slots (chapter 8, §8.0, §8.3; the unit row at ⊤ with A1, (×-out) with C1′).
- *Soundness.* In Cat_ω, multimaps are Map(X₁ ⊗ … ⊗ Xₙ, Z) for Campion's Gray tensor, a representable closed multicategory (Hermida 2000 [recall]). (E1) instances are Gray closedness, the content of chapter 8's evaluation rows. (E2) entries are operations out of a tensor. §9.3's source condition covers them, with X ⊗ X admitted by (E2) above. A gap-marked entry reduces by C1′ to an ordinary one: the models of μ(X, m : (A, W ▸ X) mix(A|W)) are those of μ(X, m : A × W → X). So BREP's soundness argument applies unchanged. Derivability of the cut goals at levels ≥ 1 is as far as BREP's higher clauses reach (ledger S52(b)).

**The carrier mark (ledger S78(a3)).** BREP-mark's object half ("∀Δ.X_i carries the object marks of X_i") and a `grpd_k` mark on a carrier are the one place the `grpd_k` atom is still primitive (chapter 3, §3.2). The planned replacement (Option A of `notes/grpd-datum.md` §7.1, sketch) adds inv-profile SUB objects Sub(X; π) to the target and cone-target conditions, allows ι in the boundary of a cell variable, and replaces the mark by two constructors s_X : X → X^{≃k}, (ε_X : ι ∘ s_X ⇒ 1_X)^{inv}; μΔ's datum is then computed from the generic model. Until its additions are written out and checked, the carrier mark stays.

BREP binds the sorts and variables of Δ in a premise, forms an ordinary object ∀Δ.Φ, states its universal property by cells, and makes no judgment a term. It is the kind of binding former §0.2 allows, not a universe. It has the shape of a published limit rule (a former, a universal cone, a factorization with β and η cells); the binder is its one new feature.

**Initial models (INIT, derived).** Write μΔ := ∀Δ.X. INIT's rules follow from BREP at Φ = X by Freyd's argument done in the syntax (Proposition B.1 of `notes/binder-representability.md` §2): the generic model's operations are Λ-terms, o_μ := Λ_Δ(o ∘ S(π_{X,Δ})), with boundary corrections for hom-valued targets and cells; INIT-J1 is BREP-β, rec_σ := π_σ; the leg at the generic model is the identity, by BREP-η, the cone rule and Λ on cells; and INIT-J2 follows from that and the cone rule. No span translation, (HR) or SSC is used. The cone rule cannot be dropped: without it J2 fails in the βη term model of System F (Proposition B.2).
```
(INIT-form)  Δ positive in X   ⟹   μΔ : ⋆   and a model  η : Δ[μΔ/X]          (the generic model)
(INIT-J1)    Γ ⊢ σ : Δ[A/X]
             ⟹  rec_σ : μΔ → A  and an invertible cell  rec_σ ∘ η ≅ σ          (a model morphism)
(INIT-J2)    two model morphisms h, h' : μΔ → A from η to σ
             ⟹  an invertible cell  h ≅ h'  of model morphisms
(higher)     derived: a level-k cell between model morphisms is a model morphism into the
             lax cotensor [⟦Dᵏ⟧, A] with the pointwise model
```
The cotensor is chapter 8's A/⟦Dᵏ⟧ (maps W → [⟦Dᵏ⟧, A] are W ⊗ Dᵏ → A), with source and target the restrictions to the two faces of Dᵏ. Chapter 6's limit over (Dᵏ)° is the same object with the ends named the other way (chapter 6, §6.5; at higher levels through the probe-pair row, chapter 8, §8.4). For a context hom-shaped in X (cocone contexts, Δ_Γ), a model in this cotensor is the Gray cylinder of Δ with the entry index first (`notes/unified-engine.md` Lemma U4.5).
"Invertible" here is chapter 3's judgment `inv`. BREP's comparison cells β, η and cone come with their inverses as formers, and are `inv` by the head-mark clause. Λ on cells is `inv` when every body cell is `inv`, by (LAM-inv) (chapter 3, §3.3), which is sound because Λ on cells inverts the equivalence 𝒦(W, ∀Δ.Φ) ≃ Cone(W) on cells, and a cell of cones is invertible when all its components are. So the leg at the generic model, gen ⇒ id, is `inv` over any initial model, set or not, and so are composites such as swap ; swap ⇒ id. INIT's conclusions `rec_y inv`, `uni inv` and `uni_y inv` are derived, and their inverses and witnesses at every level come from (DES) and (DES-inv), with no further formers. A model σ must certify every `inv` mark of Δ, since substitutions preserve marks (§3.2). The head-mark clauses are syntax-directed axioms, like (mark), so `inv` stays decidable: it is not closed under inv-intro, which is what the saturation theorem of §3.7 needs for undecidability. Where a model's mark needs a cell that is invertible only by data, the evidence layer of §3.7 supplies it.

**Side condition and decision procedure.** Positivity is syntax-directed and decidable, like strict positivity for inductive types: walk the source and target of each operation and check every occurrence of X against the two lists above. The target condition on a cone target Φ is the same walk on θ. Λ's premise is a typing judgment over Γ, Δ, and "W over Γ alone" is a syntactic check. No decidable syntax can be exact for single contexts outside this class: with a fixed BG for a finitely presented group G, `⊤ → BG` has an initial model iff G is trivial, which is undecidable (Adian–Rabin). So the kernel checks the uniform class.

**Example.**
- ℕ := μ(X, z : ⊤ → X, s : X → X); List(B) := μ(X, n : ⊤ → X, c : B × X → X); a finitary W-type is μ(X, c_i : B_i × X^{n_i} → X).
- ‖A‖_n := μ(X : ⋆^{≤n}, g : A → X), i.e. μ(X : ⋆^{grpd_{max(n+1,1)}}, g : A → X, sq : u₀ → v₀ over P_{n+2}(X)) (with ctr : ⊤ → X added at n = −2) once the notation of §9.1 is unfolded: a recursive higher constructor, the hub-and-spoke definition, with Theorem C its n = −1 case. Here INIT-J1 and INIT-J2 are the two truncation rules Tr-J1 and Tr-J2.
- The free object on an object-labelled graph is μ(X, x_v : ⊤ → X, e : B_e → Hom_X(x_v, x_w)), which is R-A⁺. The target Hom_X(x_v, x_w) is a pullback of the **lax** cotensor [⟦D¹⟧, X], so it is limit-preserving. (The fibre of the cartesian cotensor over (x_v, x_w) has only the invertible 2-cells of X as its 1-cells, so it is not the hom; F11a.) The initial model is V ⊔_{∐_e (⊤ ⊔ ⊤)} ∐_e ΣB_e.
- *Cell constructors (HITs).* A context whose sources do not mention X is a cell complex: μΔ is the iterated pushout of A ⊗ ∂⟦Dᵏ⟧ → A ⊗ ⟦Dᵏ⟧, one per cell variable (`notes/higher-inductive.md`, Thm A). (X, b : ⊤ → X, l : b → b) is the directed circle BN, the free (∞,ω)-category on a loop; with `l inv`, or with the mark `X : grpd` (∞-groupoids are a reflective class closed under limits and colimits), it is the circle S¹ = BZ. (X, n, s : ⊤ → X, m : A → Hom_X(n, s)) is the Gray suspension ΣA. Under `grpd` the result is the CW complex of HoTT's non-recursive HITs (Thm B). Recursive cell constructors are admitted too: (X : grpd, g : A → X, sq : π₁ ⇒ π₂ : X × X → X) gives ‖A‖₋₁ (Thm C). Without `grpd`, with A = ⊤ and sq read pseudo-naturally, the initial model is the walking idempotent (Thm S); read lax, as a cell variable's filler (X × X) ⊗ ⟦D¹⟧ → X is, it is not (Prop C″), and the lax initial model is open (ledger F11e(c)). Dependent elimination for every Δ and every family p : E → μΔ follows from INIT-J1/J2 by the Awodey–Gambino–Sojakova argument (Thm D).
- *Rejected: a target that does not preserve limits.* Δ = (X, t : ⊤ → ⊤ ⊔ ⊤) has models Cat_ω ⊔ Cat_ω and no initial model. The same holds for (X, t : ⊤ → X ⊔ X).
- *Why morphisms are strong, and the lax universal property (derived).* A marked-lax morphism is lax on unmarked variables and strong on marked ones: its comparison at a variable w : S_w(X) → T_w(X) is a map S_w(A) → T_w([⟦D¹⟧, B]) from w_N ∘ S_w(h) to T_w(h) ∘ w_M, invertible when w is marked. Strict initiality among such morphisms is the wrong target: with every variable lax it fails for every non-empty μΔ without cells between bare projections (two inequivalent maps into μΔ × [1]), and the pointed-object counterexample (two maps to ([1], 1)) is its simplest case. The right lax statement holds and is **derived** from INIT, with no new rule:
```
(INIT-lax)   N a model,  (h, c) : μΔ ⇝ N  marked-lax (all unmarked comparisons in the lax orientation)
             ⟹  a cell  rec_N ⇒ h  of marked-lax morphisms, unique up to an invertible cell at every level
```
So rec_N is an initial object of the lax hom (a terminal one for the oplax orientation). Proof: cells rec_N ⇒ h are strong model morphisms into the comma B ↓ h, which carries a model built from the pointwise model on [⟦D¹⟧, B] and the comparisons, so INIT-J1/J2 apply (`notes/marked-init.md`, Theorem L; Agda shadow for ℕ with a lax successor, `CaTTExp.HIT.LaxRec`). Mixed orientations have no universal object (a lax and an oplax point give a coslice times a slice). Cells *declared in* Δ may be non-invertible, so directed structure is available inside models.

- *Addition, with BREP's formers.* ℕ := ∀(X, z, s).X, zero := Λ(z), suc := Λ(s ∘ π_{X,Δ}). add := Λ((m, n) ↦ π_{(X, π_{X,Δ}(n), s)}(m)) with W := ℕ × ℕ, taking the leg at the model (X, π_{X,Δ} n, s), which is a model in context Δ. BREP-β gives π_σ ∘ add ≅ the σ-iteration directly. add(zero, n) ≅ n and add(suc m, n) ≅ suc(add(m, n)) follow from B.1.

**The impredicative reading.** Write ∀Δ. X for μΔ. A map W → ∀Δ. X is the same as a family of maps W → A, one for each model (A, σ), natural along model morphisms. System F's ∀X. (ΦX → X) → X is the case Δ = (X, a : ΦX → X). The naturality is built into INIT-J2, and it is essential: without it the encoding lacks η (Awodey–Frey–Speight, arXiv:1802.02820), and the plain dinatural end is wrong already for ℕ in Set, whereas strong (Barr) dinaturals are exactly the numerals (Paré–Román 1998, Prop. 1). The end ∫_{(A,σ)} A can exist where no initial model does: for ⊤ → 2 it is ∅. So the naturality is BREP's cone rule, not a plain end, and the positivity side condition admits only contexts with an initial model, where ∀Δ.X is μΔ. Whether a wider decidable class is sound for BREP is open (ledger S52(a); Proposition A.1 of `notes/binder-representability.md` §4 handles coproduct targets over a connected constant source).

**The span translation (admissible, not needed for the rules).** Conversely, INIT derives BREP's Φ = X instance only through relational parametricity over spans (Proposition B.3). rec_σ is a strong model morphism from η to σ, and BREP-β at an open term t says that t is natural along it. Every term of the kernel has an admissible translation over spans and finite spines of spans (Reynolds' arrow for the internal homs, INIT over bases for μ), and the graph of rec_σ is such a span, so the translation of t over it gives the cell, and the coherent cone comes from the translation over spines. So the two presentations are interderivable given SSC, with no circularity: the translation is used only in the direction INIT ⇒ BREP. Over BREP the translation stays admissible, and its clauses for BREP's own heads use only BREP over the span-model context, the derived J1/J2 and the cone rule (Proposition B.4, sketch). The restriction on W is necessary, as is the strength of the morphisms. Along lax morphisms the parametricity is directed, and it has no decidable exact side condition (`notes/parametricity.md` §5).

**Semantics.** Sound in Cat_ω for limit-preserving accessible targets, accessible sources and strong morphisms: the forgetful functor from models creates limits and is accessible, so an initial model exists (Adámek–Rosický; Kerodon 9.4.9, 9.5.1–9.5.2), extended to finite contexts with cells. The target class is maximal among uniform ones: for a constant source A, having initial models for every A is a left adjoint to the target, which forces the target to preserve limits. The dual rule, final models of copositive contexts, is unsound in general (the right adjoint to base change along the non-exponentiable {0<2} → [2] does not exist), and it is not part of the system. Some coinductive objects are derivable anyway: streams ℕ\B, and more generally SnocList(E)\A as the final coalgebra of A × (E\–) for any A and E, follow from INIT and chapter 8 alone (Agda-checked, 1-truncated: `CaTTExp.Coinductive.Streams`, `ConstArity`). Dependent-arity M-types are open: every known route uses descent over a set or universality of coproducts (Prop. U, §9.2; `notes/coinductive.md`, F12b–F12c). BREP's soundness is inherited: Φ = X by this theorem and B.3, the empty bound part by chapter 6, and mixed Φ at sketch level (`notes/binder-representability.md` §5).

**Status.**
- BREP as the stated rule: the decision of `notes/binder-representability.md` §6 and `notes/design-decisions.md` §13 (ledger S52). Proposition B.1 (BREP derives INIT): **proved** at level 0; the higher levels are a sketch from the coherence clauses (C1)–(C4). Agda, 1-truncated over an abstract interface: `CaTTExp.HIT.LimFormInit` (steps 1–4 of B.1, honesty review passed). Agda, binder kernel: `Binder/Brep`, `Binder/BrepCoh`, and INIT's formers as BREP terms with INIT's types on examples (`Binder/BrepInit`, `BrepInitExamples`, `BrepInitCohExamples`, `BrepInitCohComposite`); open: BinderLaws, cones over diagrams of dimension ≥ 2, uni_y, and (C1)–(C4) at a general diagram (ledger S52(b)).
- The widest sound decidable side condition for the bound part: open (ledger S52(a), `conjectures/outbox/large-limits-of-model-forgetful-functors.md`).
- Soundness and maximality: **proved** (verified researcher answer). The answer states the theorem for any presentable category of carriers, "such as C, a slice, or the intersection of the specified marks", which covers several sorts over bases.
- **Not derivable** from finite limits, finite colimits and DESC: **proved** (verified researcher answer, `notes/conjectures/answered/universe-free-initial-models-r2-2026-11-22.md`). A model with full finite descent and DESC-tr (eventually-connected sequences of arrows of spaces) has no initial model for (X, a : A → X, l : X ×_{X×X} X → X). ℕ on its own *is* a theorem of DESC (ΩS¹ with Sattler–Wärn's sign construction), but which contexts follow from descent is undecidable (contractibility of finite complexes), so INIT stays one rule.
- The span translation: **proved**. The head-local reification lemma (HR) it needs is from a researcher answer, verified, with an independent review passed. It also uses the review-checked E5 r5 Appendices B1–B3, and it assumes SSC: prescribed-boundary fullness of ordinary CaTT on finite strong-Steiner contexts, which is RC_id(∞), settled in `notes/relative-coherence.md` (`notes/conjectures/answered/diagram-parametricity-r2-2026-12-14.md` Part III, `-r6-2026-12-15.md`; `notes/parametricity.md`; ledger S46).
- Agda for the DESC derivations over the abstract model interface: open (F10f).
- Over L: BREP, INIT and their examples are stated natively (lax cotensors, W ⊗ Dᵏ, strong morphisms). The span translation is P-only as proved: SSC is fullness of ordinary CaTT, and relative coherence across objects fails in L (S37(e′)). No rule depends on it (§9.0).

**Source.** `notes/binder-representability.md`; `notes/universe-free-principles.md` §4; `notes/parametricity.md` (span translation); ledger F10, F10f, F10h, S46, S52.

## 9.4 Families, induction and the natural numbers

**Construction (no rule).** A family over B is a map p : E → B; a section is a map s : B → E with an invertible cell s ; p ≅ 1. Dependent elimination is **derived** from non-dependent universal properties (Awodey–Gambino–Sojakova's argument). For ℕ = μ(X, z, s), this gives recursion with uniqueness (INIT-J1, INIT-J2) and induction.

**Theorem (DJ_L, directed J).** For a : ⊤ → C, the comma projection π_a : a ↓ C → C (a lax slice: its cells (g, θ : g ∘ f ⇒ f′) have arbitrary fillers θ) is the free cocartesian fibration on a:
- *DJ-cocart_L:* π_a is a cocartesian fibration (CF-L), and a cell τ into a ↓ C is π_a-cocartesian iff its filler Θ_τ : π τ ∘ φx ⇒ φy is invertible;
- *DJ-sec_L:* for a cocartesian q : E → C and e over a, there is a cocartesian-preserving h : a ↓ C → E over C with h ∘ ι ≅ e, where ι = (a, 1_a);
- *DJ-uni_L:* for strongly cocartesian h, h′ over C (h commutes with ℓ up to invertible cell, [⟦D¹⟧, h] ℓ ≅ ℓ (h ↓ C), i.e. h preserves cocartesian families along lax squares too, which is automatic for maps into a comma), any cell ρ : h(ι) → h'(ι) over a extends to a cell κ : h ⇒ h' over C whose square against the universal cell φ̃ : ι ! ⇒ 1 is pseudo, uniquely up to invertible cell among such κ; κ is invertible iff ρ is; higher levels by the marked cotensors fibrewise.

Under P these are Riehl–Verity's DJ. Over L the P statements fail: DJ-cocart's "every cell of a ↓ C is π_a-cocartesian" fails in the lax slice of the walking 2-cell, and DJ-uni's "extends uniquely to a transformation" fails for lax transformations, which are not unique (**Agda-checked**, `Descent/DJLaxCounterexamples`, Parts 2 and 3; `notes/dj-over-l.md` §3–4). The hypothesis "strongly cocartesian" cannot be weakened to preservation of cocartesian cells as defined in §9.2: over D² there is a CF-L fibration E and two such maps 0 ↓ D² → E that agree at ι, with no lax transformation between them extending the identity (exhaustive check, `scripts/s58/dj_uni_lax_counterexample.py`; review `notes/reviews/dj-over-l-2026-12-16.md` §3). Nothing downstream uses the dropped content.

DJ_L follows from the limit rules (commas, lax and marked cotensors by ⟦D¹⟧, pullbacks, ⊤) and CF-L, by Riehl–Verity's proof of Yoneda (FYL §6.2, Lemmas 6.2.9 and 6.2.12) run on the marked cotensors: h is the target of the cocartesian lift of the comma cell, and h preserves cocartesian cells because ℓ^♮ sends the universal cocartesian cell of a ↓ C (identity filler) to a pseudo square, followed by left cancellation. Every interchange used has an invertible factor (INV-fac). This makes h cocartesian-preserving along pseudo squares. h is also *strongly* cocartesian, which DJ-uni_L needs when it is applied to h with a target that is not a comma: the counit's naturality cell along h of a lax square is invertible because ℓ is monotone on a 2-cell of the comma and precomposition with a cocartesian cell is injective by (♮) (`notes/dj-over-l.md` §5.1; proved when the ambient is locally posetal, sketched in general). DJ-uni_L itself follows from the lax adjunction (existence) and (♮) (uniqueness). The middle-four interchange with an arbitrary τ that P's proof uses is not needed, since the cells τ with non-invertible filler are not cocartesian (`notes/dj-over-l.md` §4.2, §5, sketch, independently checked with the repair above; ledger S58). It is not a rule.

**Theorem (G, lax colimits are Grothendieck constructions).** A diagram γ over a graph shape ⟦Γ⟧ has a lax colimit, which is the total space of a cocartesian fibration E → ⟦Γ⟧ with fibres γ_x and transport γ_f (clauses G-fib, G-fibre, G-transport, G-nat). Proof: ⟦Γ⟧ is a pushout of vertices and edges. Over an edge, the collage of γ_f is a cocartesian fibration (the edge case **G₁**). DESC₀ glues the collages, DESC-univ identifies the total space with the lax colimit, and DESC-uni gives G-nat. G₁ is itself a theorem: its existence, transport and uniqueness come from DESC at the lax marking of D¹, since ⟦D¹⟧ is the lax colimit of the point over D¹; that the total space is the collage (G₁-tot) follows from DESC at a lax marking, for left fibrations over the collage, read as a cocomma, together with DJ, which shows that k(a) ↓ cyl(f) is the glued triple (a ↓ A, fa ↓ B, f) and so computes the collage's homs (as in Sattler–Wärn §2.16, Lemma 6.1). G⁺ (object-labelled edges ΣB_e) reduces by DESC₀ to G₁ relative to the base B_e. In every dimension (G_k, `notes/higher-inductive.md` §6): with A ⊠ ⟦Θ⟧ := colim^lax_Θ[const A], Fib(A ⊠ ⟦Dᵏ⟧) ≃ Desc^∅(Dᵏ; const A) is DESC₀/DESC_{≥1} itself, and Fib(⟦Γ⟧) ≃ Desc^∅(Γ; ⊤) (lax Γ-diagrams of objects) for every finite polygraph Γ; identifying these colimits with the free objects is B6 at Dᵏ, resp. Γ (proved for graphs).

**Example.** *Encode–decode for a graph.* Let Γ be a finite graph, a a vertex, and Π the initial model of the multi-sorted context (X_v for v ∈ V, nil : ⊤ → X_a, snoc_e : X_v → X_w), read over the finite set V by DESC (Prop. U), or directly as a multi-sorted INIT instance (§9.3). Π_v is the set of paths from a to v.
1. DESC₀, with G₁ over each edge, builds a cocartesian fibration E → ⟦Γ⟧ with fibres Π_v and transport snoc_e.
2. DJ-sec_L gives a cocartesian-preserving enc : a ↓ ⟦Γ⟧ → E with enc ∘ ι ≅ nil.
3. INIT-J1, applied to the model v ↦ Hom(a, v), gives dec fibrewise; DESC₁ assembles it over ⟦Γ⟧.
4. dec is cocartesian-preserving (its fibrewise maps commute with transport by INIT-J1), so DJ-uni_L at the invertible ρ : dec(enc(ι)) ≅ ι gives dec ∘ enc ≅ 1, and INIT-J2 gives enc ∘ dec ≅ 1.

So Hom_{⟦Γ⟧}(a, b) ≃ Π_b, a set by T-init. The same argument in the slice over W gives the homs between generalised points, and T-hom⁻ then gives T-graph. Lists over any B: List(B) ≃ ∐ Bⁿ from R-A⁺ and G⁺.

**Semantics.** DJ: Riehl–Verity's Yoneda lemma. G: Abellán–Haugseng–Martini and Loubaton; Sattler–Wärn derive straightening from descent in the same way.

**Status.**
- Dependent elimination for shapes ⟦Γ⟧ and for ℕ: **proved** (note level).
- DJ: **Agda-checked, 1-truncated**: DJ-cocart and the lemmas on cocartesian arrows (`CaTTExp.Descent.CocartLemmas`), DJ-sec and the directed DJ-uni (`CaTTExp.Descent.DJOneTruncated`: `dj-sec`, `dj-ext`, `dj-uni`, `dj-ext-uni`). Higher levels: **paper only** (F10b).
- G and G⁺ from DESC and DJ, including G₁-tot and G₁ relative to a base (absolute DESC at a lax marking along the Gray cylinder B_e ⊗ ⟦D¹⟧, read as a cocomma): **paper only** (sketch, F10g).
- Encode–decode for graphs and localised graphs: **paper only** (F10d; Agda in F10f part 3).
- **Over L.** Dependent elimination holds as stated (its cylinders are invertible). DJ as stated under P fails (DJ-cocart's all-cells clause and DJ-uni's uniqueness among lax cells: **Agda-checked** counterexamples, `CaTTExp.Descent.DJLaxCounterexamples`). DJ-cocart_L, DJ-sec_L (preservation along pseudo squares) and DJ-uni_L (strongly cocartesian maps) are derived given CF-L (**paper only**, sketch, independently checked). DJ-sec_L with a strongly cocartesian h: **paper only**, proved for a locally posetal ambient, sketched in general (`notes/dj-over-l.md` §5.1). The 1-truncated Agda shadow is in the case where P and L agree (Lemma 9.0) and does not witness DJ_L. Encode–decode uses DJ only through DJ-sec_L and DJ-uni_L at an invertible ρ for maps into a ↓ ⟦Γ⟧, which are automatically strongly cocartesian. So encode–decode, T-graph, T-loc and ℤ ≃ Hom(x, x) are derived over L given CF-L (**paper only**, sketch). G₁-tot applies DJ-uni_L to maps into the glued triple, which are DJ-sec_L's h. So G₁-tot, G, G⁺ and object-indexed colimits are derived over L given CF-L when the ambient is locally posetal (**paper only**, §5.1 independently checked, `notes/reviews/dj-sec-strong-cocart-2026-12-16.md`). In general they wait on §5.1's coherence step, which is open (`notes/dj-over-l.md` §5.1, §6; ledger S58).

**Source.** `notes/ordinary-math.md` §4; `notes/universe-free-principles.md` §3.3, §5, §6a; ledger F1, F10b, F10d, F10f, F10g.

## 9.5 Quotients and the integers

**Construction.** ℤ := μ(X, z : ⊤ → X, s : X → X inv), the initial object with a point and an automorphism. The `inv` mark is chapter 3's declaration mark: its destructors give l = s⁻ˡ and r = s⁻ʳ with λ_s : l ; s → 1 and ρ_s : s ; r → 1, all themselves inv (DES, DES-inv). Invertibility is a judgment, so it is a property rather than data, and maps out of ℤ are determined by z and s (Altenkirch–Scoccola, Thm 2.4). Equivalently, ℤ ≃ Hom(x, x) in the localisation of ⟦L⟧ at s, a finite pushout (chapter 7, §7.3), by encode–decode with M = {s} inverted (§9.4).

**Truncations and quotient sets.** ‖X‖_n is an INIT instance (§9.3); its higher levels and dependent elimination are derived. A quotient set is the 0-truncation of a localisation (a pseudo coequaliser); ℚ is a quotient of ℤ × ℕ.

**Theorem (EX, effective quotients).** For a set X and an equivalence relation R ↪ X × X, let q : X → Q := ‖coeq(r₀, r₁)‖₀. Then the canonical map R → X ×_Q X is invertible. The proof is encode–decode against the family x ↦ R(x, –), which DESC builds where HoTT uses univalence:
1. DESC₀ (every map into a set is cocartesian, Lemma G0) glues R → X × X, with the descent cells R(x, r₀ρ) ≃ R(x, r₁ρ), to a family over X × coeq(r₀, r₁);
2. its fibres are propositions, so DESC-tr descends it to X × Q;
3. transport along q x ≅ q y gives X ×_Q X → R, inverse to the canonical map because both are subobjects of X × X.

**Status.** ℤ ≃ Hom(x, x) in the localised loop: **proved** (Dwyer–Kan); by encode–decode, **paper only** (F10d). Trunc_n's derived levels and the quotient's universal property: **proved** (note level). EX from DESC: **proved** (sketch), over L as well (§9.0). Over L, encode–decode for ℤ is derived given CF-L (sketch, S58). Without DESC, EX is not derivable from limits, colimits, R-A and Trunc (countermodel in posets, verified); that model fails DESC. **Source:** `notes/ordinary-math.md` §5; `notes/universe-free-principles.md` §3.3, §6a; ledger F4, F4b, F10d.

## 9.6 Function sets

**Rules (rows of the chapter 8 table).** Function sets come from the marked residual A\ᵐB. Two structural principles are rows of the F.7.4 table, so they get (GB-cut) and (GB-dcut) like every other row (chapter 8, §8.3). Weakening is the unit row, because chapter 8 has one sort and its unit is ⊤ (§8.1, §8.8; ledger S40). **(×-out)** is the product row (ledger S53, `notes/no-go-reexamined.md` §1; independent check §4.1 passed). Neither replaces a use of a universe: they relate ⊗ to ×.
```
(unit)      row: H = (L, ⊤, R ▸ Z),       B = (L, R ▸ Z)                         ⊤ = lim_ε = ⟦D⁰⟧, the unit of ⊗

(×-out)     row: H = (L, A × W, R ▸ Z),   B = (L, A, W, R ▸ Z) with mix(A|W),    r(x) = x ∘ κ_{A,W}
            no premise on A, W or Z; any L, R, time slots included
```
- **× is ⊗ plus marks.** C1′ (`notes/conjectures/gray-vs-cartesian.md`, proved and verified): κ_{A,W} : A ⊗ W → A × W is the localization of A ⊗ W at its mixed cells. This is "pseudo = L + marks" (chapter 3, §3.5) for objects. The gap mark mix(A|W) and its clauses are chapter 8, §8.1.
- **L-× is derived**, in every premise form. As a row it would read "A linv_p, W linv_q, B grpd_{p+q} ⟹ (A × W, S ▸ B) ≃ (A, W, S ▸ B)". It is (×-out) followed by the target clause of the gap mark. The groupoid-source forms (p = ∞ or q = ∞) are the source clause. (p, q) = (1, 1) is "B grpd_2", the original contraction at (∞,1)-category targets. Agda `Gray/Biclosed/ProdMarked.agda`, `clauses⇒graded`.
- **What the mark adds beyond L-×.** A map out of A × W into an arbitrary B is a multimap whose mixed cells are invertible, so it is expressible wherever that can be shown, not only where an h-level clause shows it. For example, a pseudo-natural transformation into a 2-category B is a map D¹ × C → B, and the exact locality criteria (Theorems 1.4 and 1.5 of the locality-classes answer, which depend on B's core or on the particular map) are statements about particular multimaps rather than missing premise forms.
- The unit row at ⊤ is **weakening**: (L, ⊤, R ▸ Z) ≃ (L, R ▸ Z). From it come the projections out of ⊗, and the comparison κ_{A,W} : (A, W ▸ A × W) by ×'s `uni`. It also identifies chapter 6's elements ⊤ → C with chapter 8's points ( ▸ C).
- **Why the clauses have the bounds they have.** The target clause is maximal: if every map A ⊗ W → B inverts the mixed cells for all A, W, then `B grpd_2`. The source clause is maximal too: A is an ∞-groupoid iff κ_{A,I} is an equivalence for the interval I (Theorem 1.2 of the locality-classes answer). The graded bound is sharp for every (p, q) (Theorem 1.3). Among comparisons from a lax construction to a stricter one, the product is the only one that needs a row: the colimit members are derived from (OBJ-k) and the colimit's universal property, and the members for other limits are false even at sets (the cospan pt →⁰ D¹ ←¹ pt has lax limit pt and pseudo limit ∅; `notes/vestigial-review.md` §9.2).

**Derived (F8), at every pair.** With [A, B] := A\ᵐB, the exponential rules (exp), (exp-λ) and (exp-uni) at every level are derived for **every** A and B: ev := the (×-out) cut of e^m (which is marked by (GB-evm)), λf := the marked-evaluation cut of f ∘ κ (marked by the closure clause), and β, η and uniqueness come from the two rows. Agda `ProdMarked.ExpMix`. Where the target or source clause applies, A\ᵐB ≃ A\B, since every multimap is then marked. So ℕ\B is the cartesian exponential B^ℕ for every B, and A\B is the cartesian exponential for every `grpd_2` B. Under P, F8 is derived the same way and stops being a primitive.

**Side condition and decision procedure.** Template matching as in chapter 8 (Lemma GB-dec). The gap mark is decided by its clauses: declared marks, then the target clause with the largest derivable p and q (finitely many atoms), then the source clause, then closure. All are syntax-directed (chapter 3), so the side condition stays decidable.

**Why new rules.** Without them the kernel derives no projection (A, W ▸ A), no comparison κ, and no unitor (W, ⊤ ▸ W). A graded countermodel shows this: Day convolution on ℕ-graded ω-categories, where the ⊗-unit is not ⊤. With weakening and even F8, contraction at sets is still not derivable: a filtered countermodel has A ⊗ W = y(2) and A × W = y(1). Its × and ⊗ are unrelated, so it is not a model of (×-out) either. Under any intrinsic locality definition of `grpd_k`, the filtered model still refutes contraction (`notes/grpd-locality.md` Theorem 3.1, Agda `Locality/FilteredNoKappa.agda`). These results say that (×-out) adds content. They are not evidence against it, since (×-out) is sound.

**Example.** For g : ℕ → ℕ\ℕ, the diagonal n ↦ g(n)(n) + 1 needs ev out of ℕ × (ℕ\ℕ): (×-out) with the mark from the target clause (ℕ is `trunc 0`, so `grpd_1`), or from the source clause. The pointwise sum of two sequences needs only weakening.

**Semantics.** Both rows are sound in Cat_ω.
- Weakening: the unit of Campion's Gray tensor is the point, which is terminal.
- (×-out) at every gap: chapter 8, §8.3, *Semantics of the product rows* (C1′ with target L\(Z/R)).
- The clauses: target, Theorem 1.3 of the locality-classes answer through C1′, with the exponential-ideal property of Cat_{k−1} for a general gap; source, `notes/vestigial-review.md` Proposition 9.3 (an ∞-groupoid A is colim_A pt, and – ⊗ W and – × W preserve colimits, so κ_{A,W} is an equivalence).
- **Model scope:** the inductive Cat_ω and every finite n by proof (Campion's cube density); the coinductively complete model by transfer through its reflector (Campion Thm 3.14, Cor. 3.15).

**Status.**
- (×-out), the gap-mark clauses and the marked residual: **proved** relative to the verified answers (C1′; locality classes) and Proposition 9.3; independent check passed with four fixes, all applied here (`notes/no-go-reexamined.md` §4.1).
- Non-derivability (two countermodels) and maximality: **proved** (note level). Soundness of each countermodel for every chapter-1–9 rule is at sketch level.
- Agda (1-truncated, over the abstract model interface): `Gray/Biclosed/ProdMarked.agda` (binary, L and R empty; honesty review passed with fixes), on top of `FunSets.agda` and `FunSetsLoc.agda`. Block gaps and the cell-level reading are not in Agda; the witnessed intro is `Gray/Biclosed/MixIntro.agda` (abstract interface, honesty review passed with fixes). The atom `linv_p` is in `Uniform/ObjectMarks.agda`.
- Witnessed introduction (MIX-intro): adopted in §8.1 (sound and semantically exact at sketch level, independently checked; ledger S53).

**Source:** `notes/no-go-reexamined.md` §1, §4.1; `notes/ordinary-math.md` §6.5.1–6.5.2; `notes/vestigial-review.md` §9; ledger F8, F8a–F8d, S49(i), S53.

## 9.7 Colimits indexed by objects

**Construction (no new rule).** A diagram indexed by an object I is a cocartesian fibration E → I (G, §9.4). Then
- the lax colimit is the total space E;
- the pseudo colimit is a finite localisation of E at the cocartesian cells of every dimension (for an index with non-invertible higher cells, inverting only the cocartesian arrows is not enough: I = ⟦ΣD¹⟧ with fibres ⊤, `notes/object-marks.md` §7.3);
- a left Kan extension is a comma object followed by a localisation;
- a sequential colimit is a pseudo coequaliser of the total family.

Colimits *inside* an object C are declared structure: a marking with a filler rule. **Θ-density** (B as the colimit of its pasting-diagram elements) is an instance over an internal Θ and gives extensionality of transformations for arbitrary domains (F5b, F5c drafted).

**Object-valued recursion (no rule).** The internal Θ and the realisation functor (F5d) come from a family U → Θ₀ over the set of rose trees, defined by recursion. It is an INIT instance: U := μ(X, p : X → Θ₀, a : Φ_p(X) → X over Θ₀), where Φ_p(X) has fibre ∨_j ΣX_{t_j} over node(ts). Lambek's lemma and DESC over the set Θ₀ (Lemma G0, Prop. U) give the fibres U_{node(ts)} ≃ ∨_j ΣU_{t_j}. (Here X is a sort over the base Θ₀ in the sense of §9.3's "several sorts, over bases"; with a single unbased sort, p's constant target Θ₀ would violate the target condition. F11b.)

**R-cot⁺ over a set base (no rule).** For a set I and q : U → I, the object [q, B] → I, whose maps from W over I are the maps W ×_I U → B, is an equaliser inside I × U\(B ⊔ ⊤) (the closed-structure hom of chapter 8, read as partial maps): the i-th component lands in B and the others in ⊤. DESC over the set I (Prop. U) splits W over I, and decidable equality on I comes from INIT. Over a non-discrete base, R-cot⁺ would be a right adjoint to base change along q, which exists only for exponentiable q; it is not part of the system.

**Status.** The constructions are finite: **proved**. Agreement with semantic colimits: checked at statement level against Loubaton, Gepner–Heine and AHM (F5a, done), with the finding that AHM's "lax" colimit inverts cartesian arrows. R-U and R-cot⁺ from INIT and DESC: **proved** (sketch; F10c). Over L: as stated for set bases and groupoid indices; a general index goes through G, derived given CF-L (sketch; S58, §9.0). **Source:** `notes/ordinary-math.md` §6; `notes/universe-free-principles.md` §4.3, §6b; ledger F5, F5a–d, F10c.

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

**Status.** Support criterion: **proved** (verified researcher answer, `notes/conjectures/answered/lax-functor-refinement-2026-11-18.md`). One mechanism (A^lax as a computed context, dcoh_S derived): **proved** (sketch, `notes/ordinary-math.md` §7.4; ledger S43). An object former A ↦ A^lax for arbitrary objects A is not part of the system and is open (S43(b)). Over L: as stated, since within one hom L is plain CaTT. (The studied uniform core loses the criterion at non-`ord` targets: `notes/reviews/ch9-uniform-L-2026-12-16.md` §3.) **Source:** `notes/ordinary-math.md` §7; ledger F6, F6a, S43.

## 9.9 Filler tactics (admissible, no rule)

**Algorithm (graph filler).** In a graph context, two parallel cells with the same flattened path are connected by one coherence over the chain context Θ_k. This is RC(1) and its higher analogue for graphs.

**Algorithm (globular filler).** Compute strict normal forms as labelled pasting trees (merge = composition, flatten = substitution), lift by position trees, and return `coh Θ_τ (ũ → ṽ)[λ]`. That this term is well typed whenever the two cells have the same normal form is proved (`FillTotal.fill-total`), so the output needs no separate check.

**Algorithm (localised filler).** In a localised graph (inverse data as context variables), same reduced word ⇒ explicit 2-cell from graph fillers and whiskered cancellations.

**Status.** All three: **Agda-checked** as certified tactics; the graph filler is total in every dimension (`GraphFillerTotal`, `.Higher`), the globular filler succeeds on every parallel pair with the same normal form (`FillTotal.fill-ok`). The marked (pseudo) version is open (ledger F4c). Over L: the graph and localised fillers emit only interchange-free heads (chapter 5, row H1) and hold in every core; the globular filler holds as stated (§9.0 table). **Source:** `notes/ordinary-math.md` §3; ledger F2, F2a–c, F4a, F4c.

## 9.10 Open surface questions

**Q9.1. Whether `trunc n` is written or inferred.**
- *Option A: declared only* (T-var), everything else derived by the closure rules. Visible; a missing declaration is a type error.
- *Option B: inferred for every object built by limits, homs, coproducts and INIT instances,* with declarations only for variables. Less writing; inference must run the closure rules eagerly on every object.
- **Settled by evidence (2026-12-16, `notes/surface-decisions.md`):** Option B (inferred for formers, declared for variables). The checker already runs (T-lim) and (T-init) on every object, in milliseconds per file. `linv_p` passes through limits only by way of `grpd_1`.

**Q9.2. How INIT instances are introduced.**
- *Option A: as a positive context* (`μ(X, z : ⊤ → X, s : X → X)`, with rec and the uniqueness cells as INIT's notation for BREP terms). No new syntax; the user sees the context INIT checks.
- *Option B: a declaration form* (`inductive N | zero | succ N`) elaborated to the positive context and INIT's terms. Familiar; the elaborator owns the translation, and positivity errors must refer back to the declaration.
- **Settled by evidence (2026-12-16, `notes/surface-decisions.md`):** Option A (positive context, named with `let`). Of the vignettes' four initial models, only ℕ fits `inductive N | zero | succ N`; ℤ, S and S¹ need marks or cell constructors, which is context syntax again.

**Q9.3. How descent data are supplied.**
- *Option A: explicitly,* as a gluing datum e : Desc^μ(Γ; γ) of DESC₀. Every family over a colimit is visible as its pieces.
- *Option B: by recursion syntax* (a family over ⟦Γ⟧ defined by cases on vertices and edges), elaborated to DESC₀. Closer to HoTT's families by recursion into a universe; the elaborator must produce the higher compatibility cells.
- **Settled by evidence (2026-12-16, `notes/surface-decisions.md`):** Option B (recursion syntax elaborating to DESC₀), with explicit gluing data still writable; the same choice as Q7.2. Over discrete colimits it is built in `checker/` (2026-12-16, `notes/surface-producers.md`): `fam S { op => fibre | … }` elaborates to DESC₀'s gluing datum. Producing the higher compatibility cells over diagrams with arrows is the open part, ledger S73(a), waiting on DESC over such diagrams in the checker.

**Q9.4. Whether the filler tactics run automatically.**
- *Option A: on request* (`fill`). Predictable cost.
- *Option B: at every hole whose type is a parallel pair with the same normal form.* Least writing; a failed fill must be reported in terms of normal forms, which the user may not recognise.
- **Settled by evidence (2026-12-16, `notes/surface-decisions.md`):** Option B (automatic at holes whose two ends have the same normal form). The globular filler is certified total on that class (`FillTotal.fill-ok`), so an automatic fill never fails where `fill` would succeed. A failure prints the two normal forms with definitions folded. The marked filler is still open (F4c). Built in `checker/` as the hole filler (2026-12-16, `notes/surface-producers.md`).
