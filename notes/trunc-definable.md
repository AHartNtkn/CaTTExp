# Truncation is definable: `trunc n` as a filler datum (ledger S74)

*Thread "Define truncation instead of a primitive", 2026-12-16. Anthony asked: truncation in HoTT is defined, so why can't it be defined here?*

Markers: **[proved here]**, **[sketch]**, **[cited]** as in `universe-free-principles.md`.

## 0. Answer

- **The truncation object was already defined.** ‖A‖_n := μ(X : ⋆^{≤n}, g : A → X) is an INIT instance (spec §9.3), and the HoTT squash definition of ‖A‖₋₁ is Theorem C of `higher-inductive.md`. What was primitive is the **h-level predicate** `trunc n`: the built-in scheme Trunc_n of spec §3.9, with the heads `fill` and `ctr`, the intro (TRUNC-intro), and its entailments. HoTT defines that predicate too (isContr, then isTrunc (n+1) A := Π x y. isTrunc n (x = y)). Here it was primitive only because no one had written down a definition. Nothing in the kernel forces it to be primitive.
- **Definition (§2).** For n ≥ −1, "C is n-truncated" is the telescope
  `(C : ⋆)^{grpd_{max(n+1,1)}},  fill_C : u₀ → v₀`,
  where u₀, v₀ are the two legs of the universal parallel pair of level n + 1 over the object P_{n+2}(C) of such pairs. For n = −2 add a point `ctr_C : ⊤ → C`. The cell `fill_C` is the HoTT hub-and-spoke datum, written with a disk (hub plus spokes is a filler of a sphere). At n = −1 it is literally Theorem C's `sq : π₁ ⇒ π₂ : C × C → C`.
- **Why one level suffices (§3).** The fillers at every higher level are derived from fill_C by the HoTT argument "p = c(a)⁻¹ · c(b)". The Gray naturality cell of fill_C along p takes the place of path induction, and (OBJ-k) at `grpd_{n+1}` makes it invertible **[sketch; the algebraic core is Agda-checked, `Locality/TruncDefined.agda`]**.
- **It is the right notion (§4).** In Cat_ω the datum is a property (its space is empty or contractible), and an object carries it iff it is n-truncated. The proof reuses the soundness of (TRUNC-intro) (`grpd-locality.md` §9.3′ Q2, independently checked) **[sketch]**.
- **Consequences (§5).** `trunc n` stops being a kernel atom. The heads `fill`, `ctr`, the scheme Trunc_n, (TRUNC-intro), (T-trunc) and the trunc half of (O-init) are removed: they are definitions or substitutions. ‖A‖_n := μ(X : ⋆^{grpd_{max(n+1,1)}}, g : A → X, sq : u₀ → v₀), a recursive higher constructor exactly like Theorem C. The per-former clauses (T-lim), (T-hom), (T-hom⁻), (T-exp), (T-unit) become lemmas that compute the witness (`grpd-locality.md` §9.2, which already gives the witnesses). **Two facts about particular objects stay axioms**, now concluding a witness instead of a mark: (T-init) (e.g. ℕ is a set) and (O-pd) (⟦Γ′⟧ of a pasting context of dimension n is n-truncated). They were already primitive clauses. §7 (S74(b)) reduces (O-pd) to gaps inherited from T-graph's encode–decode, and (T-init) without `inv` marks to one open lemma (sketch).
- **What is not definable this way.** `grpd_k` stays primitive here (but see ledger S78: it is definable from SUB's k-core, `primitive-audit.md` §2). The datum needs the grpd mark (without it the squash is the walking idempotent, Prop C′/Thm S of `higher-inductive.md`), and `grpd_k` is a condition at every dimension above k (a 2-category whose only 1-cell is the identity can have non-invertible 2-cells), so one generic cell cannot carry it (§5.3).

## 1. Where the primitive was

Spec §9.1 stated `C trunc n` as a judgment ("one atom of the family of object marks"), and §3.9 made it the built-in scheme

```
Trunc_n(C : ⋆) := ∀ u, v parallel cells into C of level ≥ n + 1. ∃ f : u → v [Inv]
```

with (T-fill), (T-ctr) its projections (heads `fill`, `ctr`, spec §1.6), (T-inv) via the entailment `trunc n ⇒ grpd_{n+1}`, and (TRUNC-intro) as its witnessed ∀-intro. INIT then used the mark on the carrier: ‖A‖_n := μ(X : ⋆^{≤n}, g : A → X). So the object was defined, but by restricting the models to a primitive class.

The reason recorded in `grpd-locality.md` §9.3 for keeping Trunc_n a scheme with a ∀ over every level is that the in-house attempt to get the higher levels from one level by genericity in X failed: a filler of u ∘ q → v ∘ q in 𝒦(X ⊗ D¹, C) need not factor through the collapse q. The soundness of (TRUNC-intro) was then proved semantically (Q2), but the kernel still got the higher fillers only as projections of the primitive scheme. §3 below derives them syntactically by a different route, naturality in the boundary instead of genericity in X.

## 2. The definition

Notation. For m ≥ 1 let P_m(C) := lim_{(∂Dᵐ)°}(const C), the lax limit of the constant diagram over the finite context ∂Dᵐ (two parallel (m−1)-cells and their common boundary; chapter 6, a finite limit). A map W → P_m(C) is a parallel pair of level-(m−1) cells of 𝒦(W, C). Its legs at the two top generators are the **universal pair** u₀, v₀, level-(m−1) cells of 𝒦(P_m(C), C). P_0(C) = ⊤ (empty context). P_1(C) = C × C with u₀, v₀ = π₁, π₂.

**Definition (Trunc_n as data).**
```
n ≥ −1:   C : ⋆^{≤n}   :=   (C : ⋆)^{grpd_{max(n+1,1)}},   fill_C : u₀ → v₀            (a level-(n+2) cell of 𝒦(P_{n+2}(C), C))
n = −2:   C : ⋆^{≤−2}  :=   (C : ⋆)^{grpd_1},   fill_C : π₁ → π₂ over C × C,   ctr_C : ⊤ → C
```
`⋆^{≤n}` is notation for the telescope. A substitution into it supplies an object with the `grpd` mark and a witness term. "Relatively n-truncated" for p : E → B (used by (T-hom⁻) and DESC-tr) is the same telescope in the slice over B: P_m is computed in the slice (a finite limit over B), so the pairs are vertical.

Derived use rules (all definitions, no heads):
- (T-fill) at level n + 1: fill(u, v) := β ; fill_C ∘ ⟨u, v⟩ ; β⁻, where ⟨u, v⟩ : W → P_{n+2}(C) is the cone (lim's `uni`) and the β are its invertible comparison cells. It is `inv` by (OBJ-k), since its level n + 2 is ≥ n + 1.
- (T-fill) at level ≥ n + 2: §3.
- (T-inv): (OBJ-k) at the `grpd_{n+1}` mark, which is part of the telescope.
- (T-ctr): ctr(c) := ctr_C ∘ !_c.
- (T-cum), i.e. `⋆^{≤n} ⇒ ⋆^{≤n+1}`: `grpd_{n+1} ⇒ grpd_{n+2}`, and fill at level n + 3 from §3. From n = −2 to n = −1: forget ctr_C.
- (TRUNC-intro): from a generic witness Γ, X, u, v ⊢ f : u → v, substitute X := P_{n+2}(C) and (u, v) := (u₀, v₀). Conversely fill_C gives the generic witness by precomposition. So (TRUNC-intro) is a substitution.

## 3. Higher fillers from one level (the J-replacement) [sketch; core Agda-checked]

Let m := n + 1 ≥ 0. Fix W, two parallel level-m cells a, b of 𝒦(W, C), and two level-(m+1) cells p, q : a → b. We build an invertible level-(m+2) cell p → q. Applied with W := P_{m+2}(C) and (p, q) the universal pair, this gives the datum one level up, and induction on the (external) level gives (T-fill) at every level. Each instance is a finite term, like a coherence of a given dimension.

1. *The 1-cell w_p.* The Steiner collapse q : D¹ ⊗ Dᵐ → Dᵐ⁺¹ sends 0 ⊗ Dᵐ and 1 ⊗ Dᵐ to the source and target faces and D¹ ⊗ ∂Dᵐ to identities. So p ∘ (W ⊗ q) transposes to a 1-cell of 𝒦(W, [Dᵐ, C]) from a to b, and 1_a ∘ (W ⊗ q) to one from a to a. They agree on D¹ ⊗ ∂Dᵐ (both are degenerate there), so together they form a 1-cell w_p : (a, a) → (a, b) of 𝒦(W, P_{m+1}(C)).
2. *Naturality.* fill_C is a level-(m+1) cell of 𝒦(P_{m+1}(C), C). Its whiskering along w_p (the Gray cell of w_p ⊗ fill_C, a coherence of L) is a level-(m+2) cell N of 𝒦(W, C). Its boundary is read off the image of the top generator e ⊗ t of D¹ ⊗ Dᵐ⁺¹: 0 ⊗ t ↦ fill(a, a), 1 ⊗ t ↦ fill(a, b), e ⊗ (target m-face) ↦ p, e ⊗ (source m-face) ↦ 1_a, lower generators ↦ identities. So, up to unitors, N : fill(a, a) · p ⇛ fill(a, b), where · is composition at level m. N is directed (lax), but its level is m + 2 ≥ n + 1, so it is `inv` by (OBJ-k).
3. *Conclusion.* fill(a, a) is `inv` by (OBJ-k) (level m + 1 ≥ n + 1). So p ≅ fill(a, a)⁻¹ · fill(a, b), by unitors, λ, associators and N. The same for q, so p ≅ q by an invertible cell. ∎

At n = −1 (m = 0), step 1 is trivial: w_p = (1_a, p) is a 1-cell of C × C. Step 2 is the naturality square of Theorem C's sq at (1_a, p), and step 3 is the usual groupoid argument.

*What is checked by machine.* `archive/agda/src/CaTTExp/Locality/TruncDefined.agda` (Agda 2.6.3, `--safe`, type-checked locally) proves step 3 over an abstract hom: a groupoid up to a relation ≈ (the hypothesis that stands for (OBJ-k)), and a filler family with `nat : fill a b · p ≈ fill a b′` (the hypothesis that stands for step 2). Conclusion `fill-unique : p ≈ q`. Non-vacuity: the trivial groupoid has such a family, and ℤ/2 on one object has none.

*Steps 1–2 as kernel terms (S74(a), 2026-12-16; `checker/vignettes/18-trunc-defined.ktt`, native checker, coherence heads cross-checked against the certified Agda checker by `checker/cross-check.sh`).*
- **The collapse is the Λ-on-cells components.** A 1-cell of 𝒦(W, P_{m+1}(C)) is Λ on cells (BREP higher clause; `LamC`) with one component per generator of the diagram ∂D^{m+1}: the transfor shape Tr_1 over each generator. For w_p the components at the lower generators are the degenerate cylinders of a, and at the top generator the cylinder of p. These are exactly the images of the generators e ⊗ x of D¹ ⊗ Dᵐ under q, and each is one coherence over a disk: at m = 0 the components are (1_a, p) and no coherence is needed; at m = 1 they are `kappa1d(a)` (a coherence over D²) and `kappa1(p)`, an operation coherence over D³ of type (b · ρ⁻) · (1_{g₀} ▹ id) ⇛ 1_{f₀} · (b′ · ρ⁻), p padded by the cylinder's degenerate faces. In general the component at the top generator is the operation coherence over D^{m+1} whose type is the top face of e ⊗ c in D¹ ⊗ Dᵐ with the e ⊗ (lower) generators replaced by identities, applied to p. So no separate collapse map of shapes is needed in the kernel: q appears only through these components.
- **N is one Gray coherence.** The naturality cell of fill_C along w_p is the operation coherence over the wedge (W →_{w_p} P) ∨ (P →_{fill_C} C) whose type is the boundary of e ⊗ t in D¹ ⊗ D^{m+1}: at m = 0 the interchanger `ich(w_p, fill_C)` (a 3-cell), at m = 1 `ich2(w_p, fill_C)` (a 4-cell). Both are accepted, their reverses rejected (lax), and with C `grpd_{max(m,1)}` they are `inv` by (OBJ-k); without the mark (DES) refuses their inverse.
- **The boundary reading** needs, besides N, the comparison between w_p ▹ λ_g (the image of w_p under the universal cone at generator g) and the component at g, through β. At an object generator this is J2's comparison (spec §6.2) read through β, i.e. β on a 2-cell between cones; the native checker now has it (`betaC` over a limit, object entries only; marked `inv` as a head).
- **m = 0 (n = −1) is complete in the kernel.** For C `grpd 1` with fill_C : π₁ ⇒ π₂ over C × C, the vignette builds fill(u, v) := β_a⁻¹ · (⟨u, v⟩ ◃ fill_C) · β_b, w_p := Λ(1_u, p), N, the two β-cylinders, the 3-cell N̄ : fill(u, v) · p ⇛ fill(u, v′), canon : p ⇛ fill(u, u)⁻¹ · fill(u, v), and `fill-unique : p ⇛ q` for any parallel p, q : u ⇒ v of 𝒦(W, C), with its inverse. The only inputs are fill_C, the mark, the β, Λ and (DES) heads and coherences. Negative controls: without the mark, N and fill(u, u) are not invertible and the derivation is refused.
- **m = 1 (n = 0) is complete in the native checker (2026-12-22).** The β-cylinder at the arrow generators of ∂D² is a native rule (`kernel-checker.md` K21, `checker/vignettes/38-betac-arrow.ktt`). The core naturality 4-cell is checked (K22, `39-trunc-m1`). The decoding is checked too (K23, `40-trunc-m1-unique`): from fill_C over P₂(C), any two parallel 3-cells of 𝒦(W, C) are joined by a 4-cell. It is not "m = 0 one dimension up". At m = 1 both arrows of ∂D² end at y, so β(y) occurs at both ends of fill's whiskering, and the y-leg cylinder has to be cancelled against itself. That needs a zig-zag identity for the inverse data of an invertible 2-cell, after a half-adjoint correction of its counit (HoTT 4.2.3 in a hom 2-category). Then fibre contractibility of the pairs (T, Cy : T · e₂ ⇛ e₁ · 1) moves the right-hand side to a P-free form, and cancellations finish. The Agda half waits on K21's Agda side (S77(e)).
- **General m (S74(a″)).** The three generic steps are statements about invertible cells in a hom of a grpd-marked object, one dimension up for each m: the zig-zag for the corrected counit of an invertible level-m cell, contractibility of the pairs (T, Cy) at the top object generator, and naturality of the right-hand side in (T, Cy). What m ≥ 2 adds to the kernel is the β-cylinder at the generators of ∂D^{m+1} of dimension ≥ 2 (at m = 2, the two 2-cells of ∂D³), which the native checker does not have yet.

> **A shorter route for every m, 2026-12-22 (unchecked):** `object-mark-certificates.md` §4. The restriction [Dᵐ⁺¹, C] → P_{m+1}(C) is an equivalence, because it has a section (fill_C) and degenerate cells give it a left inverse. The higher levels follow by taking diagonals. No naturality cell of fill_C is needed.

## 4. Soundness: the datum is the h-level [sketch]

Read in Cat_ω (spec `trunc n`: n-truncated and in Cat_n).
- *If C is n-truncated,* the restriction r : [D^{n+2}, C] → P_{n+2}(C) is an equivalence, because for each W its fibre over (u, v) is the space of level-(n+2) fillers of (u, v) in 𝒦(W, C), which is contractible. A cell variable fill_C : u₀ → v₀ is a point of the fibre of r_* : Map(P, [D^{n+2}, C]) → Map(P, P) over the identity, so the space of data is contractible. The `grpd_{max(n+1,1)}` mark holds since `trunc n ⇒ grpd_{n+1}` for n ≥ 0; for n ≤ −1 the object is ∅ or ⊤ up to equivalence, which is `grpd_1`.
- *If C carries the datum,* then C ∈ Cat_n (the mark) and every parallel pair of level n + 1 in every 𝒦(X, C) has a filler (precompose fill_C with ⟨u, v⟩). That is the premise of (TRUNC-intro), so C is n-truncated by its soundness proof (`grpd-locality.md` §9.3′ Q2, independently checked 2026-12-15). At n = −2 the point ctr_C makes the (−1)-truncated C inhabited, hence contractible.
- *INIT.* Model morphisms are strong. A morphism structure at fill is an invertible cell between two fillers of the same pair in the target, i.e. a path in a contractible space. So the models of Δ_n(A) := (X : ⋆^{grpd_{max(n+1,1)}}, g : A → X, sq : u₀ → v₀) form the full subcategory of n-truncated objects under A, and μΔ_n(A) is the n-truncation ‖A‖_n. Positivity: the source P_{n+2}(X) is a finite limit of X (accessible, covariant), and sq is a recursive cell constructor of the kind Theorem C already uses. The `grpd` carrier mark is admitted (spec §9.3, ∞-groupoids are reflective and closed under limits and colimits; for `grpd_k` the same, `object-marks.md`).

## 5. What changes in the kernel

### 5.1 Removed
- the built-in scheme Trunc_n (§3.9), its projections, i.e. the heads `fill` and `ctr` (§1.6);
- (TRUNC-intro) (a substitution, §2);
- `trunc n` as an object-mark atom and its entailment rows (`trunc n ⇒ trunc n′`, `trunc n ⇒ grpd_k`); they are now lemmas (§2);
- (T-trunc) and the `trunc` half of (O-init): the generic model's `sq` is the witness for μΔ.

### 5.2 Kept, now producing witnesses
- (T-lim), (T-hom), (T-hom⁻), (T-exp), (T-unit) (⊤, ⊥), (T-coprod): their witnesses are the ones `grpd-locality.md` §9.2 constructs for (TRUNC-intro) (sketch; GrpdIntro/TruncIntro/TruncIntroGen Agda shadows). They stay syntax-directed: the elaborator can compute the witness from the object term, and the kernel re-checks it (trust policy S62). So `⋆^{≤n}` declarations read exactly as before at the surface.
- (T-init) and (O-pd) are not derived from anything else. They become witness clauses: under their existing side conditions, they give the `grpd_{max(n+1,1)}` mark (a mark clause) and a head whose type is the filler `u₀ → v₀` over P_{n+2}(μΔ), respectively over P_{n+2}(⟦Γ′⟧). These are facts about particular objects (ℕ is a set), the analogue of a proof of isSet ℕ in HoTT, and they were primitive before too.
- (T-graph), (T-loc): derived from (T-hom⁻) by encode–decode, unchanged.

### 5.3 Why `grpd_k` does not go the same way
A one-cell datum works for `trunc n` because the higher levels follow from one level once everything above n + 1 is invertible, and that invertibility is the `grpd` mark. For `grpd_k` itself, inverse data for the universal hom-dimension-k cell α₀ over [D^k, C] gives invertibility at hom-dimension k only. A 2-category with one object, one 1-cell and a non-invertible 2-cell has every 1-cell invertible, so dimension k does not give dimension k + 1. (GRPD-intro) gets the higher dimensions from genericity in X (X ⊗ Dʲ), which needs a datum at every X ⊗ Dʲ, i.e. a ∀ over an external j. Defining `grpd_k` would need a datum indexed by every j, or a primitive. This is not a proof that no definition exists; it is the reason this one does not extend. Owner: none needed beyond this record, unless someone proposes a candidate (standard 1). **Candidate (2026-12-16, ledger S78, `primitive-audit.md` §2):** not a generic cell but a map into a sub-object. `grpd_k` is the retract datum s_C : C → C^{≃k}, ε_C : ι ∘ s_C ⇒ 1_C (ε_C inv), using SUB's k-core.

*Independent check (2026-12-16, subagent review of PR #1027):* Agda PASS; §3 (including N's boundary and lax direction, which (OBJ-k) makes irrelevant) and §4 hold at sketch level; wording fixes applied.

## 6. Open items (ledger S74)
- (a) **Steps 1–2 of §3 in the kernel.** Done at m = 0 (the whole J-replacement for n = −1 is a checked kernel derivation); at m = 1 the collapse (as Λ-on-cells components) and N are checked kernel terms (§3). Done at m = 1 in the native checker (2026-12-22, §3: K21–K23). Remaining (a″): general m (the β-cylinder at generators of dimension ≥ 2, then the three generic steps one dimension up), and the Agda half of m = 1.
- (b) **Derive (T-init) and (O-pd) witnesses.** Reduced (§7, independently checked; first draft overclaimed, repaired): (O-pd) by induction on dimension, through encode–decode with G⁺ and T-hom⁻, with gaps inherited from T-graph (generalised points, general G⁺); (T-init) without `inv` marks by shapes and labels over set bases, modulo **lemma W** (witness families over a set), which the groupoid case also needs. Open: lemma W; signatures with `inv` marks beyond the parameter-free case.
- (c) **Checker.** `checker/` implements `trunc n` as a mark atom. It should elaborate `⋆^{≤n}` to the telescope and compute witnesses for the per-former clauses, or keep the atom as an untrusted surface shortcut whose output the kernel re-checks.
- (d) **Agda.** Done for formation (2026-12-16): `archive/agda/src/CaTTExp/Binder/TruncInit.agda` (`--safe`, no postulates; independent honesty review passed with nits, fixed) extends the one-signature INIT positivity (OneTop) by one clause, sources that are limits of the sorts with identity or X-free arrows, and states Δ₋₁(A) (sq : π₁ ⇒ π₂ over X × X) and Δ₀(A) (sq : λ_f ⇛ λ_g, a 3-cell over P_2(X)): μ, η_g, η_sq and rec are typed, a carrier without the grpd mark is not a model, OneTop's side condition rejects both telescopes. Remaining: rec_y at sq, uni and uni_y need the cylinder of a limit leg along a model morphism (lim's functoriality), which `Binder.Cyl` does not build; the binder laws for the new clause are not re-proved.

## 7. Deriving (T-init) and (O-pd) (S74(b), 2026-12-16) [sketch, with gaps]

> **Superseded for (T-init), 2026-12-22:** `truncation-of-initial-models.md` derives it without Lemma W, with `inv` operations X → X and directed parameters included. §5.1 there derives (O-pd) from (T-hom-pt) and replaces §7.1 from step 2 on.

Both clauses now conclude a witness (a `grpd` mark plus a filler head). The question is whether that witness is computed from other rules. Answer so far: **(O-pd) reduces to inherited gaps of T-graph's encode–decode; (T-init) without `inv` marks reduces to one missing lemma (the witness-family lemma W below), which the already-"derived" groupoid case also needs.** Independent check 2026-12-16 (subagent review of this section): the first draft claimed both as derived; the repairs below are the review's.

### 7.1 (O-pd) by induction on dimension

Induction on n ≥ 1, starting at n = 1 with the same argument (not by citing T-graph, whose encode–decode uses T-init for its path sets). n = 0 is T-unit and T-cum (⟦pt⟧ ≃ ⊤). Let Γ′ be a pasting context of dimension n ≥ 1, written as a globular sum: a spine x₀, …, x_k and, for each i, the desuspended sub-context Γ_i of the cells from x_{i−1} to x_i, a pasting context of dimension ≤ n − 1 (at n = 1 each Γ_i is a point).
1. *⟦Γ′⟧ is the free object on a labelled spine* [OK]. S := μ(X, x₀, …, x_k : ⊤ → X, e_i : ⟦Γ_i⟧ → Hom_X(x_{i−1}, x_i)), an R-A⁺ instance (the wedge Σ⟦Γ₁⟧ ∨ … ∨ Σ⟦Γ_k⟧). Models correspond, up to unitors, through the identity-endpoint fibre of the lax cotensor that defines Hom (T-hom's construction): a Γ_i-shaped family of cells between c_{i−1} and c_i is a map ⟦Γ_i⟧ → Hom_C(c_{i−1}, c_i) by INIT for ⟦Γ_i⟧. Strong morphisms correspond too, using INIT's cell-level universal property of ⟦Γ_i⟧ (invertible cells between maps out of ⟦Γ_i⟧ are invertible model cylinders) and conjugating Hom along the invertible point cells. So the two initial objects are equivalent.
2. *Its homs.* For a fixed source x_i, a cocartesian family over S (as in spec §9.4; Hom is contravariant in its first argument, so the family is over S for each fixed source, not over S × S), built by G⁺, with fibre ∏_{i<l≤j} ⟦Γ_l⟧ over x_j for j ≥ i and ∅ for j < i (on a spine there is one path, so no coproduct over paths; composition of homs is cartesian, the Gray tensor enters only in mapping objects). Encode by DJ-sec_L. Decode is composition of the e_l; enc ∘ dec ≅ 1 by induction on j using that enc preserves cocartesian cells; dec ∘ enc ≅ 1 by DJ-uni_L at an invertible cell, as in §9.4. G⁺ is needed in its general form (label-dependent edges over a directed B_e), which is the open part of F10f part 4 and waits on `dj-over-l.md` §5.1.
3. *Relative truncation.* At global points the fibres are finite products of trunc (n − 1) objects (induction hypothesis, T-lim, T-cum). At generalised points W → S × S the argument is T-graph's slice-over-W encode–decode, a sketch there too; this gap is inherited, not closed here.
4. *Conclusion* [OK]. T-hom⁻ at n ≥ 1 (inside its range; the n = 0 failure does not arise) gives S trunc n, with the `grpd_{n+1}` mark from its conclusion (through GRPD-intro). Hence ⟦Γ′⟧ trunc n.

Inputs: R-A⁺; G⁺ in general form and DJ_L (sketch, waiting on `dj-over-l.md` §5.1, S58); T-graph's generalised-point step (sketch); T-hom⁻ (paper only); T-lim. No T-init. This does not settle `object-marks.md` §8.1's open semantic input (n-truncation on the lax mapping objects 𝒦(X, ⟦Γ′⟧)): it moves it into T-hom⁻'s soundness, which was argued on globes of C, not on 𝒦(W, C).

### 7.2 (T-init) without `inv` marks, by shapes and labels

Let Δ satisfy (T-init)'s side condition, with no `inv` marks, parameters trunc n, n ≥ 0.
1. *Normal form* [OK]. Distribute × over ⊔ (U-⊔ from DESC; F8), with the coproduct universal property on cells for strong morphisms: operations o_j : A_j × X^{k_j} → X, A_j finite products of parameters.
2. *Shapes* [gap]. T := μ(X, t_j : X^{k_j} → X) is a set by the groupoid case of (T-init). That case is itself partial: its encode–decode (`universe-free-principles.md` §6a) still needs the codes over T × T to be relatively trunc (n − 1), and a base case at n = −2. For parameter-free T at n = 0 this is lemma W at m = −1.
3. *Labels* [OK]. Lab → T by object-valued recursion (R-U; sort-over-base INIT, Lambek for T and Lab, U-⊔; general finitary W-types, set-ness of T not needed here), with Lab over t_j(s) ≃ A_j × ∏ Lab(s_i).
4. *μΔ ≃ Lab* [OK]. p := rec : μΔ → T; μΔ → Lab lies over T up to the cell that uni of μΔ supplies, read as a model 2-cell; with it both composites are endomorphisms of initial objects (over T for Lab), so ≅ id.
5. *Truncation.* (i) [gap: lemma W] Lab → T relatively trunc n. (ii) [OK] Fillers: a parallel pair in the total object projects to 𝒦(W, T), a groupoid since T is `grpd_1` (cotensor); fill there, lift by Lemma G0, fill vertically. (iii) The `grpd_{n+1}` mark does not follow from a relatively truncated map over a set; it comes from (O-init-g) at k = n + 1 on Δ (X unmarked, parameters `grpd_{n+1}` by their telescopes, no ⊗).

**Lemma W (witness families over a set; open).** A family over a set T whose fibres are, by its recursion equations, finite products of trunc m objects is relatively trunc m (m ≥ −2). Induction over T produces maps, not cell data, so the proof must make the fill witnesses into an object over T (fill data through residuals, R-cot⁺ over a set base), give it a T-algebra structure, and take a section by dependent elimination. Plausible, unwritten. Lemma W closes both step 2 and step 5(i).

No directed transport is used: every base is T, T × T or 𝒦(W, T), all groupoids. This is what the route gains over F10g's encode–decode, whose code family over μΔ × μΔ is directed when parameters are.

Not covered: any `inv` mark beyond the purely parameter-free case. With a parametrised inverted operation, Lab(t⁻¹s) would need A × Lab(t⁻¹s) ≃ Lab(s), which has no solution unless A ≃ ⊤; and mixed signatures such as μ(X, z : A → X, s : X → X inv) ≃ A × ℤ are covered by neither route. Soundness for k-ary parameter-free `inv` operations is not established either (F10f covers unary).

### 7.3 What stays primitive

If lemma W is proved and 7.1's inherited gaps close, `trpd_{Γ′}` can be removed, and `trinit_Δ` can be removed except for signatures with `inv` marks (beyond the purely parameter-free case). Until then both clauses and heads stay.
