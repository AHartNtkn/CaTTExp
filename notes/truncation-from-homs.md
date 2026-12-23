# Truncation from homs at points: what the partial response adds, and what remains

2026-12-22, thread "Verify coherence for homwise Steiner diagrams". Ledger S82. By hand, in presentable models. **Checked 2026-12-22** (`reviews/truncation-from-homs-note-check-2026-12-22.md`): holds at argument level. Its repairs N1 and N2 are applied.

Question: let n ≥ 1 and let Hom_C(x, y) be `trunc (n − 1)` at all points x, y. Is C `trunc n`? This is (T-hom-pt). **Answer: yes, and it is a lemma of the kernel** (spec §9.1; `rule-replacements.md` Part B, independently checked). This note records how the proof was found.

Sources: the [partial response](conjectures/answered/truncation-from-homs-at-points-analysis-2026-12-22.md) (checked: `reviews/truncation-from-homs-response-check-2026-12-22.md`, every claim holds at argument level), `truncation-of-initial-models.md` §5.3, and the detection proposition of the cores line (`reviews/invertibility-cores-r5-response-2026-12-22.md` §1).

## 0. Result

This assumes the test (GLT) of §2. **If C is `grpd_m` for some finite m, (GLT) can be replaced by the weaker point test (P) of §2.1, which is not a kernel rule either. Item 1 then needs only (P), and items 2 and 3 also need (Cyl) of §2.1.** The proofs also use §5.3 of `truncation-of-initial-models.md`: built parameters, Propositions Q and E and Lemma C, and through them (D2).

1. **C is `grpd_{n+1}`.** That is the first half of `trunc n`, for every C.
2. **Hom_C(x, y) is `trunc (n − 1)` for x : U → C with U a groupoid and y : W → C arbitrary.** Before, both had to come from groupoids.
3. **If descent also holds for cartesian fibrations (its coop mirror), then C is `trunc n`.** So (T-hom-pt) follows from the coop mirror of descent and (GLT).

*The mirror [corrected 2026-12-22].* It is coop, which reverses the cells of every positive dimension and keeps the order of ⊗. So cartesian fibrations are meant in Gepner–Heine's sense: cartesian lifts of 1-cells, and homs that are cocartesian fibrations. Earlier versions said op, which reverses odd cells and swaps the factors of ⊗. That gives statements about maps D¹ ⊗ V → C, which do not feed into Corollary 5.

**Later on 2026-12-22 (§2.2, checked, `reviews/truncation-from-homs-points-only-check-2026-12-22.md`; its fixes are applied): (P) alone replaces both (GLT) and (Cyl), for every C.** So (T-hom-pt) follows from the coop mirror of descent and (P).

From descent as stated, the case that is left has a generic source x : W → C and a groupoidal target y.

## 1. The response's reduction

Put B = [Dⁿ, C] and E = [∂Dⁿ⁺², C], with r : E → B the restriction to one n-face and d its section. Then C is `trunc n` iff r is an equivalence, iff the swap σ of E ×_B E is homotopic to 1. For fixed poles x, y the same holds for r_{x,y} and Hom_C(x, y).

*Combined with our result over groupoids.* By item 2 of the corollary to Proposition Q, r is an equivalence over U → C × C for every groupoid U. So σ ≃ 1 there, coherently over U. This also follows over K × K for K := Core(C). It says nothing yet about a generic W → C × C.

## 2. Detection over a generic base

    (GLT)   A map W ⊗ D¹ → Z factors through the collapse W ⊗ D¹ → W as soon as its restriction along
           every U ⊗ Dᵏ → W, with U a groupoid and k ≥ 0, factors through the collapse.

(GLT) is step 1 of the detection proposition (P := (W ⊗ I) ⊔_{V ⊗ I} V → W is an equivalence, for V as below). It follows from two tests:
- *mixed cells:* a map W ⊗ D¹ → Z extends to W × D¹ if it inverts the mixed cells of the groupoid-parametrised globes of W;
- *points:* a map W × D¹ → Z extends to W if its arrows at the groupoid-parametrised points of W are invertible.

**Status of (GLT).** The cores prompts assume both tests: there a "cell" has a groupoidal parameter by definition, and item 6 has the point test. The truncation prompt and the kernel do *not* state the first one. In the prompt's item 6, and in (MIX-intro) of spec §8.1, the mixed cells to be tested are those of u : X ⊗ D¹ → W for **every** X. For X built from groupoids and globes this follows from the globes. For a generic X it is a density statement, for the one mono Map(W × D¹, Z) → Map(W ⊗ D¹, Z). It holds in Cat_ω, in Cat_ω(𝒳), and in the decorated structures, where invertibility is that of the underlying ω-category. So (GLT) is an input here, and whether it follows from the kernel's rules is open. The cores line depends on it as well.

The *points* test, called (P) in §2.1, is not a kernel rule either. §2.1 derives (GLT) for bounded targets from (P) and the kernel's form of the mixed test.

**Proposition 1 (detection, r5).** Let V → W receive every groupoid-parametrised globe of W. A map a : E → F over W between cocartesian fibrations is an equivalence if a|_V is.

**Proposition 2 (points suffice for cocartesian maps).** Let a : E → F be a *cocartesian* map between cocartesian fibrations over W. If a is an equivalence over every point U → W, U a groupoid, then a is an equivalence.

*Proof.* Let V := ∐_k G_k ⊗ Dᵏ → W with G_k := Core([Dᵏ, W]), by evaluation. Every map U ⊗ Dᵏ → W with U a groupoid factors through V. By Proposition 1 it is enough that a is an equivalence over each G ⊗ Dᵏ, G := G_k. For k = 0 this is the hypothesis. For k ≥ 1, present Dᵏ as Dᵏ⁻¹ ⊗ D¹ with its two ends collapsed to points. The functor G ⊗ – preserves colimits, so G ⊗ Dᵏ is the pseudo pushout of (G ⊗ Dᵏ⁻¹) ⊗ D¹ along its two ends, each collapsed to G. Descent is used twice.
- *Pushout clause:* a is an equivalence over G ⊗ Dᵏ if it is one over (G ⊗ Dᵏ⁻¹) ⊗ D¹ and over the two copies of G.
- *Lax colimit clause:* (G ⊗ Dᵏ⁻¹) ⊗ D¹ is the lax colimit of an identity over one arrow. A cocartesian map over it is an equivalence if its components over the two ends are. These are pulled back from the two copies of G.

The copies of G are groupoid-parametrised points of W. ∎

For maps that are not cocartesian the last step fails, and Proposition 1 has to be used with all globes.

### 2.1 Detection without (GLT), for bounded fibres [argued; checked 2026-12-22, `reviews/truncation-from-homs-bounded-detection-check-2026-12-22.md`: holds for monos. Its repairs are applied, and P3 is reduced to (Cyl); the reduction and the role of (P) are checked, `reviews/truncation-followup-request-and-cyl-check-2026-12-22.md`]

Here the kernel's own tests are used: (MIX-intro) at every parameter X, and the point test for pseudo cells. The arguments are in presentable models.

    (P)   A map W × D¹ → Z factors through the projection W × D¹ → W as soon as its restriction
          along every U → W, U a groupoid, does.

**The kernel does not have (P)** (2026-12-22, found through the researchers' [second response](conjectures/answered/truncation-from-homs-at-points-followup-analysis-2026-12-22.md), §2). FULL-uni, spec §6.8, gives Full(D¹\ᵐZ; inv) and lifts into it any h that is `inv` at a point variable. FULL-mark gives the mark back only at points ⊤ → L that factor through ι. `Binder/FullExamples` rejects `inv` for ι itself. So the equation Full(D¹\ᵐZ; inv) ≃ Z, which an earlier version of Lemma A cited, is (P) and not a rule. It holds in Cat_ω. (MIX-intro) and the localisation of spec §9.7 quantify over generic parameters, so they do not give it either.

**Lemma A.** *Given (P) for bounded targets,* (GLT) holds for every target Z that is `grpd_m` for some finite m. (The converse holds too: response 2, §2.) More generally, for j ≥ 1, a cell h : W ⊗ Dʲ → Z is `inv` if it is `inv` along every U ⊗ Dᵏ → W.

*Proof.* Downward induction on j, for all W at once. For j ≥ m every j-cell into Z is `inv`. Assume the claim for j + 1.
1. *Transpose.* Present Dʲ as D¹ ⊗ Dʲ⁻¹ with D¹ ⊗ ∂Dʲ⁻¹ collapsed to ∂Dʲ⁻¹. Then h is a map h′ : W ⊗ D¹ → [Dʲ⁻¹, Z], and h is `inv` iff h′ factors through W, as in Proposition 3.
2. *The mixed cell.* Let a : X ⊗ D¹ → W be generic. The mixed cell of h′ at a is a map X ⊗ D² ⊗ Dʲ⁻¹ → Z. On X ⊗ D² ⊗ ∂Dʲ⁻¹ it is constant in the second direction of the square. So it factors through X ⊗ Q, where Q is D² ⊗ Dʲ⁻¹ with D² ⊗ ∂Dʲ⁻¹ collapsed to D¹ ⊗ ∂Dʲ⁻¹. Q consists of two copies of D¹ ⊗ Dʲ⁻¹ glued along their boundary, with one (j + 1)-cell θ between their top cells. Inverting θ gives D¹ ⊗ Dʲ⁻¹. (Q and Q/θ are pushouts of globes in Cat_ω, and 𝒞 → 𝒦 and X ⊗ – preserve them.) So the mixed cell is `inv` iff the (j + 1)-cell θ* : X ⊗ Dʲ⁺¹ → Z is.
   *The right parameter.* (MIX-intro) asks for the square at every b : D¹ ⊗ Y → D¹ as well. This follows from the case above. By that case, Φ := h′ ∘ (a ⊗ 1) : X ⊗ D¹ ⊗ D¹ → [Dʲ⁻¹, Z] inverts the generating square, so it factors as Φ̄ through X ⊗ (D¹ × D¹). The square at (a, b) is then Φ̄ ∘ (X ⊗ g) for a cell g : D² ⊗ Y → D¹ × D¹, and D¹ × D¹ is `grpd_2`. So g is `inv`.
3. *Induction.* Along U ⊗ Dᵏ → X, θ* is computed from h along U ⊗ (Dᵏ ⊗ D¹) → W. That parameter is a colimit of objects U ⊗ Dⁱ, so h is `inv` along it, and so is θ*. By the claim for j + 1, θ* is `inv`.
4. By (MIX-intro), h′ extends to a map W × D¹ → Z′ with Z′ := [Dʲ⁻¹, Z], which is `grpd_m` again. Its arrows at groupoidal points are `inv`. By (P) for Z′ it factors through W, so h′ does. ∎

For an unbounded Z the level rises at each step and there is no last one. Given (P), this is the only obstacle to (GLT) that I see. A proof would need a coinductive form of (MIX-intro).

**Lemma B (bounded families).** Let k ≥ 1, and let L_m be the localisation at the maps A ⊗ σ_j : A ⊗ Dʲ → A ⊗ Dʲ⁻¹, for all A and all j ≥ m. Its local objects are the `grpd_m` objects. For m ≥ k + 1, base change along P → L_m P is an equivalence between cocartesian fibrations with relatively `grpd_k` fibres over L_m P and over P, with their cocartesian maps.

*Status.* Proved for monic families, without (P). For k ≥ 1 it depends on the statement (Cyl) below, which is open.

*Proof, given (Cyl) if the families are not monic.* L_m P is built from P by (transfinite) pushouts along the maps A ⊗ σ_j. By descent it is enough to treat one A ⊗ σ_j with j ≥ k + 1. A family over A ⊗ Dʲ consists of families E₀, E₁ over A and a map τ : C_i(E₀) → E₁ over A, with i := j − 1 and C_K(E) := (A ⊗ K) ×_A E, compatible with the collapsed ends. It comes from A ⊗ Dʲ⁻¹ iff τ factors through C(σ_i) : C_{Dⁱ}(E₀) → C_{Dⁱ⁻¹}(E₀).
- *Monic families.* τ is determined by its value at one vertex of Dⁱ, since E₁ → A is monic. So it factors.
- *In general.* Let q_K : E₀ ⊗ K → C_K(E₀) be the canonical map. Then τ ∘ q is an i-cell of E₁ over A, and i ≥ k, so it is `inv`. Let δ : Dⁱ⁻¹ → Dⁱ be a face, a section of σ_i. Since τ ∘ q factors through E₀ ⊗ σ_i, it is equal to τ ∘ q ∘ (E₀ ⊗ δσ_i) ≃ τ ∘ C(δσ_i) ∘ q. If q is an epimorphism, τ ≃ (τ ∘ C(δ)) ∘ C(σ_i). That is the factorisation, and it is unique because C(σ_i) is an epimorphism.

Maps of families are treated in the same way. ∎

    (Cyl)   For every cocartesian fibration E → A, the map E ⊗ D¹ → (A ⊗ D¹) ×_A E is an epimorphism.

*Why D¹ is enough.* Base change along E → A preserves colimits, so C_K(E) preserves colimits in K, and epimorphisms are closed under colimits and retracts of maps. Dⁱ is a retract of a cube, and C_{K ⊗ D¹}(E) = C_{D¹}(C_K(E) → A ⊗ K). So q for K ⊗ D¹ is the composite of q_K ⊗ D¹ with the map of (Cyl) for the fibration C_K(E) → A ⊗ K.

*What is known about (Cyl).* It is weaker than the cylinder formula P3 of the check, which says that the map is the localisation at the vertical mixed cells. The section δ makes the epimorphism sufficient.
- It holds for a product family E = A × B. The localisation B ⊗ (A ⊗ D¹) → B × (A ⊗ D¹) is an epimorphism and factors through (B × A) ⊗ D¹, so the second factor is one too.
- It holds for A = ⊤, for E = A, and for fibre products of slices over pasting objects (Lemma C of §5.3).
- It is closed under retracts over A. The lax comma p ↓ A of p : E → A is the free cocartesian fibration on p. The identity of E induces a cocartesian map p ↓ A → E over A that is a retraction of the unit. So E is a retract over A of p ↓ A. So it is enough to prove it for free fibrations Q ↓ A, with Q → A arbitrary.
- For a generic A I have no proof. A map out of (A ⊗ D¹) ×_A E is a vertical arrow of the fibrewise mapping object, and the question is whether such an arrow is determined by its value at the universal element of E.

**Proposition 1′.** Let V → W receive every groupoid-parametrised globe of W. Let a : E → F be a map over W between cocartesian fibrations that are relatively `grpd_k` over W for some finite k. If a|_V is an equivalence, then a is an equivalence. This does not use (GLT). It uses (P) for bounded targets, through Lemma A. For k ≥ 1, that is when E and F are not monic over W, it uses (Cyl).

*Proof.* Put P := (W ⊗ D¹) ⊔_{V ⊗ D¹} V. By Lemma A, Map(W, Z) → Map(P, Z) is an equivalence for every Z that is `grpd_m`. So L_m P ≃ L_m W for every m. Glue E and F along a over W ⊗ D¹, and then with E|_V over P, as in Proposition 1. The result has relatively `grpd_k` fibres: the bound says that comparisons between fibrewise cotensors are equivalences, these are cocartesian maps, and descent checks them on the pieces. So for m ≥ k + 1 it is pulled back from L_m P ≃ L_m W, hence from W. Its restriction to W ⊗ D¹ is therefore the constant family, and a is an equivalence. ∎

Proposition 2 follows for such E and F in the same way.

**What this covers.**

| Use of detection | Fibres | (GLT) needed, given (P)? |
|---|---|---|
| Gluing lemma of the cores line: a monic cocartesian fibration that receives the globes is an equivalence | a mono E → W is relatively `grpd_1` | no |
| Boundary test of the cores line (`-boundary` §1) | – | no: it uses that transitions are natural under base change, and the lax detection lemma, which works one cell at a time |
| Propositions 3 and 4, Corollary 5 and Theorem 6, for C `grpd_m` for some finite m | those of [D¹, C] and its cotensors, `grpd_m` | no; Proposition 3 needs only Lemma A, the others need (Cyl) |
| The same for C with no known bound | no bound | yes |

So **the detection steps of the low-cut reduction do not need (GLT), given (P)** (the check read (P) as a kernel rule, and it is not one). The tail clause of the k-cores, (SUB-tail) at every W (SUB is no longer a rule; the k-cores' tail is now the k-core theorem, `k-core-theorem.md`), is a different instance of (GLT) and is not covered. In the truncation line only an object C that is not known to be `grpd_m` for any m needs (GLT).

A rule with that bound as an extra premise would be:

    (T-hom-pt^b)   C `grpd_m` for some m,   Hom_C(x, y) `trunc (n − 1)` at generic points   ⟹   C `trunc n`

By Theorem 6 it follows from the coop mirror of descent, (P) and (Cyl).

### 2.2 Cocartesian maps are detected at points, given only (P) [argued; checked 2026-12-22, `reviews/truncation-from-homs-points-only-check-2026-12-22.md`; its fixes F1 and F2 are applied]

Proposition 2 used (GLT), and the bounded version used (P) and (Cyl). Neither (GLT) nor (Cyl) nor a bound is needed. The point is to glue a cocartesian map over W × D¹ and not over W ⊗ D¹. Then only the arrows at points of W have to be inverted, and that is (P).

**Lemma E (extension by ⊤).** Let p : E → W be a cocartesian fibration. There is a cocartesian fibration cof(E) → W × D¹ such that maps X → cof(E) over W × D¹ are maps X₀ → E over W, with X₀ := X ×_{D¹} {0}. It is stable under base change in W. It restricts to E over the end 0 and to W over the end 1. A map E → F over W that preserves cocartesian cells induces a map cof(E) → cof(F) that preserves them.

*Proof.*
1. *Existence.* {0} → D¹ is the slice D¹ ↓ 0. By the first step of Proposition D (`truncation-of-initial-models.md` §5.3), X ↦ X₀ preserves colimits. So the right adjoint exists. In the notation there, cof(E) = D_E(D¹ ↓ 0) ×_{D_W(D¹ ↓ 0)} (W × D¹). Base change and the two ends are read off from the universal property, since {0} ×_{D¹} {1} = ∅.
2. *The part over 0 of a cylinder.* Let V ⊙ D¹ → D¹ be given, with ⊙ either × or ⊗. Let V₀ ⊆ V be the part where the end 0 of the cylinder lies over 0, and V₀₀ ⊆ V₀ the part where both ends do. Then

       (V ⊙ D¹)₀  ≃  V₀ ⊔_{V₀₀} (V₀₀ ⊙ D¹),   glued at the end 0.        (Dec)

   Since V is generic this cannot be read off from cells. The proof is in the check, §2. In outline: maps from either side to Z are maps V₀ → A and V₀ → A′ over D¹, for two cocartesian fibrations over D¹. A is a pullback of the cotensor of cof(Z) by D¹, and A′ = (Z × D¹) ×_{cof(Z)} cof(B), where B is the cotensor of Z by D¹ for ⊙. The comparison A → A′ preserves cocartesian cells and is an equivalence at both vertices, so it is an equivalence by DESC₁. Only cof(Z) over D¹ is used, which is a DESC₀ gluing, so there is no circle.

   *(CF-1).* Let a : X × D¹ → W × D¹ be a family of arrows with a lift of its source. By (Dec) for ×, a lift is a map to E that is given on X₀ and has to be extended over X₀₀ × D¹. Take the cocartesian lift in E. The counit is that of E on X₀₀ and constant on X₀.
3. *(CF-hom), (CF-wh).* These are relative to the parameter T of the two objects x, y. The fibred hom over T is the extension by ⊤, from the part of T where y lies over 0, of the fibred hom of E → W. This uses (Dec) for ⊗. For a cell T′ ⊗ D¹ that is vertical over T, the part over 0 is T′₀ ⊗ D¹. So the lifts are those of E → W over T′₀, and there is nothing to lift elsewhere. ∎

**Lemma F (cylinder over the product).** Let a : E → F be a map over W that preserves cocartesian cells. Put

    M(a) := (F × D¹) ×_{cof(F)} cof(E)  →  W × D¹,

where F × D¹ → cof(F) corresponds to 1_F. It is a cocartesian fibration, a pullback of such along maps that preserve the cells. Its ends are E and F. The map E × D¹ → M(a) given by a × D¹ and 1_E is 1_E at the end 0 and a at the end 1, and it preserves cocartesian cells. If a is an equivalence, then M(a) ≃ F × D¹. All of this is stable under base change in W.

For a map a that does not preserve cocartesian cells, cof(E) → cof(F) does not either, and M(a) need not be a fibration. So the argument below does not apply to such maps. It should not: over W = D¹ a map can be an equivalence on both fibres and not be one.

**Proposition 2′.** Assume (P). Let a : E → F be a map of cocartesian fibrations over W that preserves cocartesian cells. If a is an equivalence over every U → W with U a groupoid, then a is an equivalence.

*Proof.*
1. Let V be the coproduct of the maps U → W with U a groupoid in a small set of κ-compact ones. For κ large, groupoids are closed under κ-filtered colimits, and every groupoid is a κ-filtered colimit of groupoids in that set. So a map W × D¹ → Z that collapses over V collapses over every groupoid U → W. (No groupoid core is needed.)
2. Put P₁ := (W × D¹) ⊔_{V × D¹} V. By 1 and (P), P₁ → W is an equivalence.
3. Over V, a is an equivalence, so M(a) restricts to F|_V × D¹ over V × D¹. By descent for pushouts, M(a) and F|_V glue to a cocartesian fibration over P₁ ≃ W. So M(a) ≃ N × D¹ for a cocartesian fibration N → W.
4. The map E × D¹ → M(a) ≃ N × D¹ preserves cocartesian cells, so its component E × D¹ → N inverts the arrows along D¹, and it is constant along D¹. At the end 0 it is an equivalence E ≃ N, by Lemma F. So it is one at the end 1, where it is a followed by F ≃ N. ∎

**Theorem 7.** Assume (P), and descent for cartesian fibrations as well as for cocartesian ones. Then (T-hom-pt) holds, for every C.

*Proof.* Let x : U → C with U a groupoid.
1. The comma U ↓ C → U × C is a cocartesian fibration, and so are its fibrewise cotensors. The collapse maps between them, and the restriction r that expresses the filler, preserve cocartesian cells. Over every groupoid mapping to U × C they are equivalences in the degrees that `trunc (n − 1)` asks for, by the corollary to Proposition Q. By Proposition 2′ they are equivalences over U × C. This is Proposition 4 with (P) in place of (GLT), and it includes the groupoid half.
2. Mirror under coop. (P) is its own mirror image, and so are the hypothesis on homs and the globes. By 1 in the mirrored structure, the same maps are equivalences over C × U for every groupoid U → C.
3. The maps [Dʲ, C] → [Dʲ⁺¹, C] for j ≥ n, and r : [∂Dⁿ⁺², C] → [Dⁿ, C], are maps of cocartesian fibrations over C by the target pole that preserve the cells (§5). By 2 they are equivalences over every groupoid U → C. By Proposition 2′ they are equivalences. ∎

So (GLT), (Cyl) and Lemma B are no longer needed for truncation. For the gluing lemma of the cores line, the mono V → W is itself a cocartesian map of fibrations over W, so Proposition 2′ covers it with (P) alone and with no bound. (GLT) is still what Proposition 1 uses, for maps that do not preserve cocartesian cells.

### 2.3 How far (P) follows from the rules [argued 2026-12-22, not checked]

Let b : W × D¹ → Z have `inv` arrows at the points of W, and let M → W be the pullback of Z → Z^{D¹} along the transpose of b. It is a mono, and (P) says M = W.

1. **An object without points is ∅.** Let W have no map ⊤ → W. If the arrow of D¹ is `inv`, every object is a groupoid, and Lemma M at S = ∅ applies. Otherwise let e : 0 ⇒ 1 be the arrow of D¹, a cell between points ⊤ → ⟦D¹⟧, and F := Full(⊤; y. (y ; e) inv), whose body mentions its point as FULL-form requires (ledger S93). A point p of F gives (p ; e) inv by (FULL-mark), and p ≅ 1_⊤, so e would be `inv` by (S-conj). So F has no points. F → ⊤ is a mono, so F is `grpd_1`, and Lemma M at S = ∅ gives F = ∅. By (FULL-uni), whose premise is vacuous, W → ⊤ factors through F. So W = ∅.
2. **M meets everything.** If X → W has X ×_W M = ∅, then X has no points, since every point of W lies in M. So X = ∅ by 1.
3. **M is full in W.** Let c : X ⊗ Dᵏ → W, k ≥ 1, send X ⊗ ∂Dᵏ into M. Transposing X, the map (X ⊗ Dᵏ) × D¹ → Z restricted along X ⊗ (Dᵏ × D¹) is a natural transformation in an object of Cat_ω, with `inv` components at the vertices of Dᵏ. So it is `inv`, and c factors through M.

So a counterexample to (P) is a full mono M → W that contains all points, is met by every nonempty X → W, and is not an equivalence. Item 1 rules out a detached phantom part. What is missing is a step from "met by everything" to "everything".

*Attempts that return to (P).* (a) Proposition 2′ for the maps z ↓ f → z ↓ g induced by b: the proof uses (P) again. (b) (LOC-fib) at the arrows indexed by V ↓ W, the closure of the points under transport: the localisation is a fibration over W that is an equivalence at points, and concluding needs Proposition 2′. (c) A classifying map W → D¹ for a cosieve K ⊆ W: with it, FULL gives K = W, but in general it does not exist, as Cat_ω(𝒳) shows. (In presentable models a classifier Ω of cosieves does exist, but it is not D¹; see §9.3.)

## 3. The groupoid half, for every C

**Proposition 3.** Under the hypothesis on homs and (GLT), C is `grpd_{n+1}`.

*Proof.* Let h : W ⊗ Dᵐ → C with m ≥ n + 1. Present Dᵐ as D¹ ⊗ Dᵐ⁻¹ with D¹ ⊗ ∂Dᵐ⁻¹ collapsed to ∂Dᵐ⁻¹. The collapse σ_m of the top cell is then the collapse of the factor D¹. So h is a map h′ : W ⊗ D¹ → [Dᵐ⁻¹, C], and h is `inv` iff h′ factors through W. (The conditions on the boundary agree, because Map(W, Z) → Map(W ⊗ D¹, Z) is a mono.) Restrict h along U ⊗ Dᵏ → W with U a groupoid. The parameter is now built, so the restriction is `inv` by §5.3 ("Built parameters"). By (GLT), h′ factors through W. ∎

So case 1 of the response's §6, a proper cap U → C, does not occur under (GLT). In the remaining case E ≃ B ×_P B with P = [∂Dⁿ⁺¹, C], and the obstruction is a nontrivial group object over B, trivial over all built parameters.

## 4. A groupoidal source and a generic target

**Proposition 4.** Under the same assumptions, r is an equivalence over K × C, for K = Core(C) → C in the source variable. So Hom_C(x, y) is `trunc (n − 1)` for x : U → C with U a groupoid and every y : W → C.

*Proof.* Let E_K and B_K be the pullbacks of E and B to K × C. They are the fibrewise cotensors, by ∂Dⁿ⁺¹ and Dⁿ⁻¹, of the outgoing comma K ↓ C → K × C. This is a cocartesian fibration, since K is a groupoid, and so are its fibrewise cotensors (§5.3, proof of Proposition E, step 3). Restriction to a face, r_K, is a cocartesian map. By §1 it is an equivalence over every point of K × C. Proposition 2 applies. ∎

## 5. The other variable, and the coop mirror

The target projections E → C and B → C are cocartesian fibrations as well, and r is a cocartesian map between them. For this, write F := [D¹, C] → C for the target projection, the free fibration on 1_C, and A for ∂Dⁿ⁺¹ or Dⁿ⁻¹. The fibrewise cotensor of F by A over C is cocartesian. E and B are its pullbacks along Δ : C → [A, C] in the source, that is, the part where the source is constant along A. The cocartesian cells have an identity as their source component, so they restrict to this part. By Proposition 2:

**Corollary 5.** C is `trunc n` iff r_y : E_y → B_y is an equivalence for every y : U → C with U a groupoid. Here E_y and B_y have a fixed target pole and a source pole that varies over all of C.

E_y → C and B_y → C are *cartesian* fibrations in the source, and r_y is an equivalence over every point of C.

**Theorem 6.** Suppose descent holds also for cartesian fibrations, that is, the coop mirror of 𝒦 satisfies descent too. Then, with (GLT), (T-hom-pt) holds.

*Proof.* Apply Proposition 4 in the reversed structure. The hypothesis on homs is symmetric in x and y. So r is an equivalence over C × K, which is the condition of Corollary 5. ∎

So a countermodel must violate (GLT) in one of its two orders, or treat the two variances differently. Cat_ω and Cat_ω(𝒳) do neither.

*Why the dual trick does not replace the coop mirror.* Proposition D turns a cartesian fibration X → S into the cocartesian D_Z(X). It needs – ×_S X to preserve colimits. For S = C generic and X = C ↓ y this is not known: – ×_C (C ↓ y) sends q to q ↓ y, and that colimits of free fibrations are computed on underlying objects was shown only over pasting objects and images of ι. It also fails to cover the cotensors E_y for n ≥ 1, as in §5.3 ("What is missing for n ≥ 3").

## 6. The loop test

The response's §5 glues H = E ×_B E to itself along σ over the circle S and asks for a cocartesian map to S × H over S.
- Over K × C and over built parameters the family is trivial, by §§1 and 4.
- Proposition 2 shows that a *given* map of families is an equivalence once it is one at points. It does not produce a map. So detection alone cannot finish the loop test, and the missing map has to come from descent in the source variable.
- The approach through automorphisms has the same limit. A self-homotopy l of f : x ⇒ y that is trivial on built parameters acts trivially on Hom(k, –) for groupoidal k, by Proposition 4. To conclude l ≃ 1 one evaluates at k = x, which is generic.

The check states the open step as (Canc): does σ e_H ≃ e_H imply σ ≃ 1? That uses the hypothesis only on globes. Item 1 below keeps the stronger information, that σ is trivial over every groupoidal source with a generic target, and it names the axiom that is missing.

## 7. What is open

*By §2.2 (checked), only 1 and (P) matter for truncation. By the third response (§8, checked), only (P) does.*

1. **Is the coop mirror of descent derivable, or is descent for the source variable alone (Corollary 5) derivable?** A weaker form is enough: a map of cartesian fibrations over C that preserves cartesian cells, and is an equivalence at points, is an equivalence.
2. **(GLT) in the kernel**, that is, the test of mixed cells on groupoid-parametrised globes. By §2.1 it matters only for an object C with no known bound on the dimension of its non-invertible cells.
   For a bounded C, **(P)** and **(Cyl)** of §2.1 are open instead.
3. *Design.* The coop mirror is sound in Cat_ω. If it is adopted as a rule (descent for cartesian fibrations), and (P) is available, (T-hom-pt) becomes a lemma at the level of models. It would exchange one truncation clause for a rule family that restores the coop symmetry of chapter 9. The proof uses an infinite family of globes, so it gives no kernel term as it stands.
4. *The second response* ([file](conjectures/answered/truncation-from-homs-at-points-followup-analysis-2026-12-22.md), checked) does not close 1 or (Cyl).
   - Its §5 reduces the source variable to representing L ↦ Map(L ×_S A, A) for one cartesian fibration A → S. That is base change along a cartesian fibration again.
   - Its suspension argument (§3) computes one hom of ΣY with the arbitrary-map clause of descent. (Cyl) concerns cells A ⊗ D¹ over a generic base, and I found no form of it as a suspension.
   - Its §3 gives a case of cell detection that needs neither (P) nor (GLT): a 2-cell over W is `inv` if it is at every point, when the ordinary cells of W are invertible and the target is bounded.
5. *Design.* (P) says that a pseudo transformation is `inv` if its components at points are. As a rule its premise would have the same form as FULL-uni's, one point variable. It is sound in Cat_ω. With it, item 2 is needed only for unbounded C.

Owner of 1–5: this thread. The revised request (`conjectures/answered/truncation-from-homs-at-points-request.md`) asks about 1, given (P), and about (P).

## 8. The third response: only (P) is left [2026-12-22; the response is checked, §§8.1–8.2 are not]

Source: [the response](conjectures/answered/truncation-from-homs-at-points-source-variable-2026-12-22.md). Both parts are checked independently and hold at sketch level: §§1–5 in `reviews/truncation-source-variable-check-2026-12-22.md`, and §6 in `reviews/truncation-source-variable-section6-check-2026-12-22.md`.

**What it says.**
1. *Source variable.* Pullback along any map Q → S, followed by the total space, preserves colimits of cocartesian fibrations and preserving maps. This uses (LOC-fib) with base change along every map. Hence a cartesian fibration X → S has a dual D_Z(X) → S for every Z, which is cocartesian and functorial for preserving maps. With Proposition 2′, cartesian-preserving maps are then detected at points too, given (P). So descent for cartesian fibrations is not needed as an assumption.
2. *Consequence.* **In presentable models, (P) ⟹ (T-hom-pt), for every C and with no bound.**
3. *Smallest case of (P).* If a 2-groupoidal object with all ordinary arrows `inv` is not a groupoid, then there is such an object T with an initial point 0, a contractible space of points, and T ≠ ⊤.

### 8.1 The reduced case [attempts, not settled]

- *What T looks like.* Every map U ⊗ Dᵏ → T with U a groupoid is constant at 0. So T is invisible to the groupoid-parametrised cells, but not trivial. The point 0 : ⊤ → T is a full mono that contains all points.
- *The new test does not iterate.* For A = 0 ↓ T the test of the response's §6 is T itself, since 0 is initial.
- *The dual test.* A version of §6 for cartesian fibrations would allow A = T ↓ 0 as well, and would replace T by an object with a zero object. There the maps x → 0 → x are natural idempotents ε_x, invertible at points, and the question is whether ε = 1. That is (P) again.
- *(Cyl) settles it.* The check of §6 shows, in its §4, that (Cyl) of §2.1 implies that T = ⊤. Second reading, 2026-12-22, by this thread: **correct**. The steps are:
  - The free fibration s ↓ ΣY has fibres ⊤ and Y and transition 1_Y, and it is relatively `grpd_2`.
  - Lemma B at k = 2, m = 3 descends it to the localisation Z of ΣY at `grpd_3`. This is the only use of (Cyl).
  - The target clause at (2, 1) inverts the mixed cells of Y ⊗ D¹ → Z at every parameter X. So the transition along the 2-cell given by an arrow X ⊗ D¹ → Y is `inv`, and this transition is the arrow itself.

  Only the pullbacks of s ↓ ΣY along maps A → ΣY are used. This does not give (P) for general W and Z.
- *What §3 of the response adds to (Cyl).* For free fibrations q ↓ A both sides of (Cyl) preserve colimits in q : Q → A, by its formula (2). Both sides also turn colimits in A into colimits. So (Cyl) is local in A and in Q. For the pullbacks of s ↓ ΣY, the map of (Cyl) is an epimorphism over each end of A → ΣY → D¹, by the cases A = ⊤ and E = A × B of §2.1. What is missing is the part between the ends.
- *Models.* T can exist only in a model that is not generated by the U ⊗ Dᵏ, so not in Cat_ω(𝒳), 𝒳 an ∞-topos. ω-categories enriched over Cat_ω(𝒳), with spaces of objects, contain a candidate: BM, for a monoid M in 𝒳 whose only global element is 1. They are not a model, because descent fails. An arrow of the base that is not global has no required lift. For U, V without global elements, Σ(U × V) → ΣU ∨ ΣV is a fibration there, and base change along it does not preserve the pushout. BM is also excluded by §6, as its slice under the point is ⊤.

### 8.2 What this gives the kernel

**(P) as a rule.** In the kernel's language (P) says when a pseudo cell between maps is `inv`:

    (INV-pt)   α : f ⇒ g a k-cell of 𝒦(W, Z), k ≥ 1, as a cell between maps,   α ps,
               Γ, w : ⊤ → W ⊢ (w ; α) inv
               ⟹   α inv

- *Form.* The premise binds one point variable, as FULL-uni's does. The conclusion is a mark. It adds no term, no definitional equality and no universe, and the mark judgment decides it.
- *Soundness* [argument level; checked twice, `reviews/inv-pt-check-2026-12-22.md` and `reviews/inv-pt-independent-check-2026-12-22.md`]. In Cat_ω, α ps says that the adjunct W ⊗ Dᵏ → Z inverts c ⊗ τ_k for every cell c of W of dimension ≥ 1 (Theorem 2.2′ of `invertibility-markings.md`). The premise says the same for the objects c. Together they say that it factors through W ⊗ σ_k.
- *Strength.* The case k = 1 is (P). Whether the higher cases follow from it is not shown here.
- *The converse* is already available: (INV⇒PS), and stability of `inv` under composition with w. So a cell between maps would be `inv` exactly when it is `ps` and `inv` at a generic point.

**Which one should be primitive?**

| | (T-hom-pt) | (INV-pt) |
|---|---|---|
| Says | homs at points truncated ⟹ C truncated | pseudo and `inv` at points ⟹ `inv` |
| Adds a term former | yes, trhom_C | no |
| Gives the other in presentable models | not known | yes, by item 2 above |
| Gives the other as a finite kernel derivation | not known | **not known** |
| Used by the cores line (gluing lemma, restriction of testing fibrations) | no | yes |
| Used by (Inv-ff), `universe-classifiers-higher.md` §8 | no | yes, with (Ps×) |

So (INV-pt) is the better primitive in content. It is smaller, it serves both lines, and it explains (T-hom-pt). But it cannot replace (T-hom-pt) in the kernel yet. `trunc n` is a structure, so the kernel needs the filler as a term, and the proof in presentable models gives none. **Status:** (INV-pt) is in the kernel (spec §3.3), so the kernel has (P). (T-hom-pt) stays until there is a finite derivation (§8.4). If (P) turns out to be derivable, only the finite derivation is missing.

**What a finite derivation needs.** The filler is the inverse of r. These are the steps of the proof that are infinite or give no term, or look so:
1. *Generators.* Proposition 2′ takes a coproduct of small groupoids as V. With (INV-pt), Core(W) from SUB can be used instead, since every point factors through it.
2. *cof(E), M(a) and the gluing over P₁.* These are finite terms from DESC₀ and pullbacks (check of §2.2, §2).
3. *The dual D_Z(X), for X = C ↓ y and its cotensors.* This is the real gap. The response gets it from the adjoint functor theorem. In the kernel it is a dependent product along the cartesian fibration X → S, and no current rule is known to form it over a generic base.
4. *The resolution of X by free cartesian fibrations.* It is used because the cotensor of C ↓ y by ∂Dⁿ⁺¹ is not free. A former for item 3 that applies to every cartesian fibration would make it unnecessary.

So the question for the kernel is whether D_Z(X) can be built by finitely many rules for one cartesian fibration X, with Z = X. A new rule for exponentials along cartesian fibrations would do, but it is a larger addition than (T-hom-pt).

### 8.3 What is open

1. (T-hom-pt) as a lemma. Every rule it needs is in the kernel: (G-abs), and descent at v = − (DESC^−, written DESC^∘ below; spec §9.2). The proof is in `rule-replacements.md` Part B, independently checked (`reviews/t-hom-pt-lemma-check-2026-12-22.md`), and the spec states it as a lemma. Left: the clause in the native checker. Owner: this thread.
2. (P) from the other rules, at a general W (§9.3). Nothing is waiting for it: the kernel has (INV-pt). Owner: this thread.

### 8.4 Towards a finite derivation of (T-hom-pt) [argued 2026-12-22; read in `reviews/truncation-request-fourth-revision-read-2026-12-22.md` and, for (G-abs), in `reviews/g-abs-check-2026-12-22.md`; its repairs R1–R3 are applied here]

The kernel now has (P) as (INV-pt). The question is whether the filler, that is an inverse of r, can be built by finitely many rules.

**What is finite.**
1. *Cocartesian detection* (Proposition 2′), with V := Core(W): DESC₀ over D¹, pullbacks, one pushout and (INV-pt).
2. *Colimits along a cartesian fibration, one diagram at a time.* This is the method of the cut-one note (`conjectures/answered/invertibility-cores-exactness-r6-revised-localisation-2026-12-22.md` §1). Let S be the colimit of a finite diagram u_j : U_j → S, and X → S a cartesian fibration. Then U_j ×_S X is a retract of (u_j ↓ S) ×_S X, naturally in j: insert the identity, and return (w, g : u_j w → s, x) to (w, g*x). The free fibrations u_j ↓ S have colimit S ↓ S among cocartesian fibrations, and – ×_S X preserves this one colimit, by (LOC-fib) as in the third response, §3. ((LOC-fib) is now derived from universality along cartesian fibrations, `localisation-from-descent.md`, so that universality is a kernel rule and this argument is not a derivation of it.) So X is the colimit of the U_j ×_S X. No bar construction and no change of variance is used.
3. *Sieves are detected at points.* Let K → S be a mono and a cartesian fibration through which all points factor. Then K = S. The map K ↓ S → S ↓ S is a cocartesian map over the target. Over a groupoid point u it is an equivalence, also with parameters: S ↓ u is the free cartesian fibration on u, so the lift of u to K extends to a map S ↓ u → K over S. By item 1 it is an equivalence, and its fibre at the identities is K = S.

**Does the cut-one method work for r_y? No, not by itself.** There, the comparison to be inverted is between two colimits, and item 2 computes both sides. Here r_y is a map X → Y of cartesian fibrations that is an equivalence over Core(S). To invert it one has to extend a map from the part over Core(S) to all of Y. Item 2 applied to S = (S × D¹) ⊔_{V × D¹} V only says X = (X × D¹) ⊔_{X_V × D¹} X_V, which is (P) for X. It gives no map Y → X. What is needed is effectivity: a cartesian fibration over S × D¹ that is constant over V × D¹ comes from S. For cocartesian fibrations DESC₀ gives this. For cartesian ones it is descent in the coop mirror, for this one pushout. In the kernel the mirror is the symmetry D_{2,3,…}, so this gap is S64(b′)(ii), the dual of DESC's gluing. `kernel-duality.md` finds no derivation of it from the other rules. **It is a kernel rule since 2026-12-22**: DESC₀^− at this fully marked pushout (spec §9.2; soundness checked, `reviews/kernel-duality-check-2026-12-22.md`). With it, the cartesian detection is item 1 under the symmetry.

The trick of item 3 does not extend to other maps either. It reduces a : X → Y over S to its pullbacks over S ↓ u for groupoid points u. For a sieve these are full because u ∈ K. For a general X the part over S ↓ u is not determined by the fibre over u.

**A second gap, before that.** The proof starts from: r is an equivalence over groupoids in both poles (Proposition Q). The rule's premise gives the filler at two point variables x, y. To get an inverse of r over Core(C) × Core(C), Proposition Q uses the object of inverse data over a groupoid base. That needs mapping objects over a groupoid base. `universe-classifiers-higher.md` (J1) has these over a set base only, and over a general groupoid base they are open there. (INV-pt) does not help. It marks a given cell, and here the inverse map has to be constructed. The gap is a dependent product along the diagonal G → G × G. Over a set the diagonal is a mono, and the product is a restriction. Otherwise only the adjoint functor theorem is known to give it. No duality helps, since every duality preserves groupoids.

**What closes it.** Two things, and both are in the kernel now: DESC^− for the second step, and (G-abs) for the first. Mapping objects over groupoid bases would be enough for the first, but less is needed.

**(G-abs), abstraction over the points of a groupoid** [checked at argument level: sound, no collapse found; **in the kernel**, spec §6.10, with C5⁺ row 51 in `kernel-soundness.md` §44]. It is stated in LIFT form, like (FIB-tr).

```
(G-abs)   Γ ⊢ G grpd_1,   Γ ⊢ Y → G,   Γ ⊢ P → Y,      G, Y, P not mentioning g
          R : Sect_Γ(P → Y) → Sect_{Γ, g : ⊤ → G}(P_g → Y_g),   s ↦ s|_{Y_g}
          ⟹  LIFT for R
```

LIFT₀ gives, for a section t over Y_g in context Γ, g, a section abs(t) of P → Y in Γ and an `inv` cell β_t : abs(t)|_{Y_g} ⇒ t. LIFT₁ says that two sections of P → Y with the same restriction are joined, and so on for higher cells. A form with abs(t) and β_t only would have no η-law, which breaks conservativity (spec §6.8).
- *Sound in Cat_ω.* G is a space, so it is the colimit of its points, and Y = colim_g Y_g since pullback along Y → G preserves colimits over a groupoid. So sections of P → Y are the limit over g ∈ G of the sections of P_g → Y_g. A term in context Γ, g is interpreted as a family over the space of points of G, which is an element of this limit.
- *It closes the first gap in two uses.* Let a : X → Y be a map over G, with an inverse of a_g at the variable g. Take P := the object of (x, y, a(x) ≃ y) over Y. The abstraction gives s with a ∘ s ≃ 1. For the other side, take P′ → X to be the pullback along (s ∘ a, 1) of Full([D¹, X]^♮; inv), with the *marked* cotensor. The second abstraction gives a pseudo cell s ∘ a ⇒ 1 that is `inv` at the points, and (INV-pt) makes it `inv`. The lax cotensor would not do: a section of it is a lax cell with invertible components, which need not be `inv`. With G = Core(C) × Core(C), this gives Proposition Q from the premise of (T-hom-pt).
- *The hypothesis on G is needed.* For G = D¹ the points give no transition, so the conclusion fails for P → Y = G with fibres ⊤, ⊤ and no arrow between them.
- *Cost.* It is a term former, as (T-hom-pt) is, but it does not mention truncation or homs. It gives no map on its own over a base that is not a groupoid. For G finitely presented it is admissible, so its content is at abstract G such as Core(C).
- *Constraint on later rules.* A rule that gives a path b → g at a generic point g of G, for example from connectedness, would collapse together with (G-abs): over BZ it would give a section of the universal cover.

So (T-hom-pt) follows from (G-abs) and DESC^−: Proposition Q by abstraction, then item 1 for the target pole, then item 1 under D_{2,3,…} for the source pole. The proof is written out in `rule-replacements.md` Part B, and it is independently checked (`reviews/t-hom-pt-lemma-check-2026-12-22.md`). It is in spec §9.1 as a lemma.

## 9. The last two answers: a split-map rule, and the smallest case of (P) [2026-12-22]

Filed as [finite](conjectures/answered/truncation-from-homs-at-points-finite-2026-12-22.md) and [cylinders](conjectures/answered/truncation-from-homs-at-points-cylinders-2026-12-22.md). Both are independently checked and correct (`reviews/truncation-finite-and-cylinders-check-2026-12-22.md`), and the check reaches the same choice of route. The merge of (INV-pt) with (FULL-mark) in §9.3 is checked too (`reviews/inv-pt-full-mark-merge-check-2026-12-22.md`) and is in spec §6.8. Its conclusion is at evidence. The spec edits are written out in `rule-replacements.md`.

### 9.1 The split-map rule (SPL)

*Input.* A preserving map a : X → Y of cartesian fibrations over S with a preserving section b. Put e := b ∘ a.

*Output.* A cocartesian B → S with a preserving endomorphism w, a section k with θ : w²k ≃ wk, and a map D : B ×_S X → X with D(k, 1) ≃ 1 and D(wk, 1) ≃ e. If a is invertible after a base change h, then so is w.

I read the finite construction (its §2) step by step and found no gap. Its new idea is to test invertibility of a by the object H of paths k ≃ wk over S. H → S is a mono, because a becomes invertible over H itself. So the groupoid step needs only the mono test, and no object of inverses. Then cocartesian detection applies to w.

**Do (G-abs) and DESC^∘ derive (SPL)?**
- *Where a is invertible at points: yes.* This is the only case in which (SPL) is used. By (G-abs) and cocartesian detection for the target pole, and cartesian detection (DESC^∘) for the source pole, a is an equivalence and e ≃ 1. Then B := S, w := 1, k := 1 and D := the projection to X satisfy every clause.
- *For an arbitrary split a: no derivation known.* These trivial data would force e ≃ 1. The output is then a part of the dual D_X(X), a dependent product along X → S, which neither rule forms.
- *Conversely,* (SPL) gives neither of ours by any route I see. It says something only about a map that already has a section, and only over the base where it is given. (G-abs) constructs sections, and DESC^∘ constructs fibrations.

So for detection ours are the more general rules: (SPL) detects split maps, while ours detect every preserving map. As a statement about all split maps, (SPL) is not a consequence of ours that we can prove.

### 9.2 Which route gives the smallest kernel

| Route | Rules added | Rules removed | Remarks |
|---|---|---|---|
| 0. Keep (T-hom-pt) | none | none | One former, trhom_C. |
| 1. (SPL) | One rule with outputs B, w, k, θ, D, two comparisons and a mark clause | (T-hom-pt) | B has no universal property. Two choices of the output are not joined by any cell, which is the shape that R1 repaired in (G-abs). |
| 2. (G-abs) and DESC^∘ | DESC^∘, the D-image of the descent block; (G-abs) is already in the kernel | (T-hom-pt) | Both have universal properties and other uses. The kernel becomes closed under D_{2,3,…}. |

- *Route 1 is not smaller than route 0.* It trades one former for five and two comparison cells, for the same purpose. Confining it to the incoming comparison of (T-hom-pt) does not change this. Giving B its universal property makes it the dual D_X(X), which is a stronger rule.
- *Route 2 is the smallest if DESC^∘ is adopted for its own sake.* The reason to adopt it is duality (`kernel-duality.md`), not truncation. DESC^∘ is the mirror of rules that are already there, so it adds no new kind of rule, but it adds more rules than the one it removes.
- *If DESC^∘ is not adopted, keep (T-hom-pt).*

**Outcome:** DESC^∘ is adopted (spec §9.2, v = −), so route 2 is taken: (T-hom-pt) is a lemma. `rule-replacements.md` Part B has the proof, which is independently checked. (SPL) is not added.

### 9.3 How far the cylinder result goes towards deriving (INV-pt)

The result, from items 1–7 only, in presentable models:
- *The smallest case.* (Cyl) holds for every pullback of a cocartesian fibration on a suspension. So a 2-groupoidal object with all ordinary arrows invertible is a groupoid, and T = ⊤.
- *Bounded objects.* A bounded object with all ordinary positive cells invertible is a groupoid. The core of W is Core(W) (spec §6.9).
- *Cosieves.* A monic cocartesian fibration M → W that contains all points is all of W, for every W. This uses a classifier Ω of cosieves.
- *(P) for every W with target Ω.*

**This does not make (INV-pt) derivable.** Two things are missing.
1. *A general W.* Let M → W be the locus where a given arrow is invertible (§2.3). M is full and contains all points, but it need not be closed under arrows out of it, so the result on cosieves does not apply. What it adds is that the smallest cosieve containing M is all of W. So in a counterexample M generates W under arrows, and still is not W.
2. *A finite proof.* The proofs use representing objects, monadicity and a transfinite localisation. Even the bounded case is a fact about models, and not yet a derivation. With DESC^∘ and (LOC-fib) the bounded case may become finite: cartesian detection over a suspension is then the graph clause, and one use of (LOC-fib) would replace the transfinite localisation. That is not worked out, and (INV-pt) covers its uses.

**What the result does give.** The only candidate we had for a model without (P) is excluded. There is now no known obstruction to (P) following from 1–7 in presentable models.

**(INV-pt) can be merged with (FULL-mark).** Let α : f ⇒ g be a pseudo cell between maps W → Z, and let ι : Full(W; w. (w ; α) inv) → W. (FULL-mark) says that p ; α is `inv` for a *point* p that factors through ι. Consider the wider form:

```
(FULL-mark⁺)   h : V → W a composite ending in ι,   α ps   ⟹   (h ; α) inv
```

- *It gives (INV-pt).* If (w ; α) inv holds at a generic point, (FULL-uni) gives i : W → Full with ι ∘ i ≅ 1_W. By (FULL-mark⁺), i ; ι ; α is `inv`, so α is.
- *(INV-pt) gives it.* ι ; α is pseudo by whiskering, and it is `inv` at a generic point of Full by (FULL-mark). So it is `inv` by (INV-pt), and then h ; α is.

So the two rules are interderivable over FULL. The kernel can state one clause of (FULL-mark) in place of a separate rule with its own binder: the point variable is then bound only in (FULL-uni). The domain check of (FULL-mark) stays for everything that is not a pseudo cell. In particular c(x) = x at a map into Full stays rejected. This saves a rule in the presentation, and it does not reduce the assumptions. The decision procedure needs a look. The side condition of (INV-pt) at W = ⊤ disappears, but the use of (FULL-mark⁺) for (INV-pt) goes through a conjugation by ε, so it needs evidence (spec §3.7) where (INV-pt) is found by search.
