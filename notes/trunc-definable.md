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
- **Consequences (§5).** `trunc n` stops being a kernel atom. The heads `fill`, `ctr`, the scheme Trunc_n, (TRUNC-intro), (T-trunc) and the trunc half of (O-init) are removed: they are definitions or substitutions. ‖A‖_n := μ(X : ⋆^{grpd_{max(n+1,1)}}, g : A → X, sq : u₀ → v₀), a recursive higher constructor exactly like Theorem C. The per-former clauses (T-lim), (T-hom), (T-hom⁻), (T-exp), (T-unit) become lemmas that compute the witness (`grpd-locality.md` §9.2, which already gives the witnesses). **Two facts about particular objects stay axioms**, now concluding a witness instead of a mark: (T-init) (e.g. ℕ is a set) and (O-pd) (⟦Γ′⟧ of a pasting context of dimension n is n-truncated). They were already primitive clauses, and deriving them is open (§6).
- **What is not definable this way.** `grpd_k` stays primitive. The datum needs the grpd mark (without it the squash is the walking idempotent, Prop C′/Thm S of `higher-inductive.md`), and `grpd_k` is a condition at every dimension above k (a 2-category whose only 1-cell is the identity can have non-invertible 2-cells), so one generic cell cannot carry it (§5.3).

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

*What is checked by machine.* `src/CaTTExp/Locality/TruncDefined.agda` (Agda 2.6.3, `--safe`, type-checked locally) proves step 3 over an abstract hom: a groupoid up to a relation ≈ (the hypothesis that stands for (OBJ-k)), and a filler family with `nat : fill a b · p ≈ fill a b′` (the hypothesis that stands for step 2). Conclusion `fill-unique : p ≈ q`. Non-vacuity: the trivial groupoid has such a family, and ℤ/2 on one object has none. Steps 1–2 (that the collapse and the Gray naturality cell exist with this boundary in the kernel) are paper only.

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
A one-cell datum works for `trunc n` because the higher levels follow from one level once everything above n + 1 is invertible, and that invertibility is the `grpd` mark. For `grpd_k` itself, inverse data for the universal hom-dimension-k cell α₀ over [D^k, C] gives invertibility at hom-dimension k only. A 2-category with one object, one 1-cell and a non-invertible 2-cell has every 1-cell invertible, so dimension k does not give dimension k + 1. (GRPD-intro) gets the higher dimensions from genericity in X (X ⊗ Dʲ), which needs a datum at every X ⊗ Dʲ, i.e. a ∀ over an external j. Defining `grpd_k` would need a datum indexed by every j, or a primitive. This is not a proof that no definition exists; it is the reason this one does not extend. Owner: none needed beyond this record, unless someone proposes a candidate (standard 1).

*Independent check (2026-12-16, subagent review of PR #1027):* Agda PASS; §3 (including N's boundary and lax direction, which (OBJ-k) makes irrelevant) and §4 hold at sketch level; wording fixes applied.

## 6. Open items (ledger S74)
- (a) **Steps 1–2 of §3 in the kernel**: the collapse D¹ ⊗ Dᵐ → Dᵐ⁺¹ as a kernel map (chapter 5's transfor shapes and the end collapse of `grpd-locality.md` §5.2 are the candidates) and the boundary of the Gray naturality cell. Paper sketch only.
- (b) **Derive (T-init) and (O-pd) witnesses.** (T-init) by encode–decode is known only for groupoid parameters (spec §9.1, F10g). (O-pd) rests on Campion's pasting theorem semantically. If both are derived, truncation has no primitive left at all.
- (c) **Checker.** `checker/` implements `trunc n` as a mark atom. It should elaborate `⋆^{≤n}` to the telescope and compute witnesses for the per-former clauses, or keep the atom as an untrusted surface shortcut whose output the kernel re-checks.
- (d) **Agda beyond the shadow**: the INIT instance Δ_n(A) with its `sq` constructor in the binder kernel (`Binder/Init` already admits cell variables, S26b).
