# Truncation from homs at points: what the partial response adds, and what remains

2026-12-22, thread "Verify coherence for homwise Steiner diagrams". Ledger S82. By hand, in presentable models. **Checked 2026-12-22** (`reviews/truncation-from-homs-note-check-2026-12-22.md`): holds at argument level. Its repairs N1 and N2 are applied.

Question: let n ≥ 1 and let Hom_C(x, y) be `trunc (n − 1)` at all points x, y. Is C `trunc n`? This is (T-hom-pt), the one truncation rule that is still primitive (spec §9.1).

Sources: the [partial response](conjectures/answered/truncation-from-homs-at-points-analysis-2026-12-22.md) (checked: `reviews/truncation-from-homs-response-check-2026-12-22.md`, every claim holds at argument level), `truncation-of-initial-models.md` §5.3, and the detection proposition of the cores line (`reviews/invertibility-cores-r5-response-2026-12-22.md` §1).

## 0. Result

This assumes the test (GLT) of §2, and for item 3 its form in both orders of ⊗. **If C is `grpd_m` for some finite m, (GLT) is not needed (§2.1, not checked).** The proofs also use §5.3 of `truncation-of-initial-models.md`: built parameters, Propositions Q and E and Lemma C, and through them (D2).

1. **C is `grpd_{n+1}`.** That is the first half of `trunc n`, for every C.
2. **Hom_C(x, y) is `trunc (n − 1)` for x : U → C with U a groupoid and y : W → C arbitrary.** Before, both had to come from groupoids.
3. **If descent also holds for cartesian fibrations (its op mirror), then C is `trunc n`.** So (T-hom-pt) follows from the op mirror of descent and (GLT).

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

§2.1 proves (GLT) for bounded targets from the kernel's form of the test.

**Proposition 1 (detection, r5).** Let V → W receive every groupoid-parametrised globe of W. A map a : E → F over W between cocartesian fibrations is an equivalence if a|_V is.

**Proposition 2 (points suffice for cocartesian maps).** Let a : E → F be a *cocartesian* map between cocartesian fibrations over W. If a is an equivalence over every point U → W, U a groupoid, then a is an equivalence.

*Proof.* Let V := ∐_k G_k ⊗ Dᵏ → W with G_k := Core([Dᵏ, W]), by evaluation. Every map U ⊗ Dᵏ → W with U a groupoid factors through V. By Proposition 1 it is enough that a is an equivalence over each G ⊗ Dᵏ, G := G_k. For k = 0 this is the hypothesis. For k ≥ 1, present Dᵏ as Dᵏ⁻¹ ⊗ D¹ with its two ends collapsed to points. The functor G ⊗ – preserves colimits, so G ⊗ Dᵏ is the pseudo pushout of (G ⊗ Dᵏ⁻¹) ⊗ D¹ along its two ends, each collapsed to G. Descent is used twice.
- *Pushout clause:* a is an equivalence over G ⊗ Dᵏ if it is one over (G ⊗ Dᵏ⁻¹) ⊗ D¹ and over the two copies of G.
- *Lax colimit clause:* (G ⊗ Dᵏ⁻¹) ⊗ D¹ is the lax colimit of an identity over one arrow. A cocartesian map over it is an equivalence if its components over the two ends are. These are pulled back from the two copies of G.

The copies of G are groupoid-parametrised points of W. ∎

For maps that are not cocartesian the last step fails, and Proposition 1 has to be used with all globes.

### 2.1 Detection without (GLT), for bounded fibres [argued; checked 2026-12-22, `reviews/truncation-from-homs-bounded-detection-check-2026-12-22.md`: holds for monos; for k ≥ 1 conditional on P3 there]

Here the kernel's own tests are used: (MIX-intro) at every parameter X, and the point test for pseudo cells. The arguments are in presentable models.

**Lemma A.** (GLT) holds for every target Z that is `grpd_m` for some finite m. More generally, for j ≥ 1, a cell h : W ⊗ Dʲ → Z is `inv` if it is `inv` along every U ⊗ Dᵏ → W.

*Proof.* Downward induction on j, for all W at once. For j ≥ m every j-cell into Z is `inv`. Assume the claim for j + 1.
1. *Transpose.* Present Dʲ as D¹ ⊗ Dʲ⁻¹ with D¹ ⊗ ∂Dʲ⁻¹ collapsed to ∂Dʲ⁻¹. Then h is a map h′ : W ⊗ D¹ → [Dʲ⁻¹, Z], and h is `inv` iff h′ factors through W, as in Proposition 3.
2. *The mixed cell.* Let a : X ⊗ D¹ → W be generic. The mixed cell of h′ at a is a map X ⊗ D² ⊗ Dʲ⁻¹ → Z. On X ⊗ D² ⊗ ∂Dʲ⁻¹ it is constant in the second direction of the square. So it factors through X ⊗ Q, where Q is D² ⊗ Dʲ⁻¹ with D² ⊗ ∂Dʲ⁻¹ collapsed to D¹ ⊗ ∂Dʲ⁻¹. Q consists of two copies of D¹ ⊗ Dʲ⁻¹ glued along their boundary, with one (j + 1)-cell θ between their top cells. Inverting θ gives D¹ ⊗ Dʲ⁻¹. So the mixed cell is `inv` iff the (j + 1)-cell θ* : X ⊗ Dʲ⁺¹ → Z is.
3. *Induction.* Along U ⊗ Dᵏ → X, θ* is computed from h along U ⊗ (Dᵏ ⊗ D¹) → W. That parameter is a colimit of objects U ⊗ Dⁱ, so h is `inv` along it, and so is θ*. By the claim for j + 1, θ* is `inv`.
4. By (MIX-intro), h′ extends to W × D¹. Its arrows at groupoidal points are `inv`, so it extends to W. ∎

For an unbounded Z the level rises at each step and there is no last one. This is the only obstacle to (GLT) that I see. A proof would need a coinductive form of (MIX-intro).

**Lemma B (bounded families).** Let k ≥ 1, and let L_m be the localisation at the maps A ⊗ σ_j : A ⊗ Dʲ → A ⊗ Dʲ⁻¹, for all A and all j ≥ m. Its local objects are the `grpd_m` objects. For m ≥ k + 1, base change along P → L_m P is an equivalence between cocartesian fibrations with relatively `grpd_k` fibres over L_m P and over P, with their cocartesian maps.

*Proof.* L_m P is built from P by (transfinite) pushouts along the maps A ⊗ σ_j and their codiagonals, so by descent it is enough to treat A ⊗ σ_j with j ≥ k + 1. A family over A ⊗ Dʲ consists of families E₀, E₁ over A, and a map τ : (A ⊗ Dʲ⁻¹) ×_A E₀ → E₁ over A that is compatible with the collapsed ends. Along E₀ ⊗ Dʲ⁻¹ → (A ⊗ Dʲ⁻¹) ×_A E₀, which is a localisation at mixed cells, τ is a (j − 1)-cell of E₁ over A. Since j − 1 ≥ k, it is `inv`. So τ factors through (A ⊗ Dʲ⁻²) ×_A E₀, uniquely, and the family comes from A ⊗ Dʲ⁻¹. Maps of families are treated in the same way. ∎

**Proposition 1′.** Let V → W receive every groupoid-parametrised globe of W. Let a : E → F be a map over W between cocartesian fibrations that are relatively `grpd_k` over W for some finite k. If a|_V is an equivalence, then a is an equivalence. This does not use (GLT).

*Proof.* Put P := (W ⊗ D¹) ⊔_{V ⊗ D¹} V. By Lemma A, Map(W, Z) → Map(P, Z) is an equivalence for every Z that is `grpd_m`. So L_m P ≃ L_m W for every m. Glue E and F along a over W ⊗ D¹, and then with E|_V over P, as in Proposition 1. The result has relatively `grpd_k` fibres, so for m ≥ k + 1 it is pulled back from L_m P ≃ L_m W, hence from W. Its restriction to W ⊗ D¹ is therefore the constant family, and a is an equivalence. ∎

Proposition 2 follows for such E and F in the same way.

**What this covers.**

| Use of detection | Fibres | (GLT) needed? |
|---|---|---|
| Gluing lemma of the cores line: a monic cocartesian fibration that receives the globes is an equivalence | a mono E → W is relatively `grpd_1` | no |
| Boundary test of the cores line (`-boundary` §1) | – | no: it uses that transitions are natural under base change, and the lax detection lemma, which works one cell at a time |
| Propositions 3 and 4, Corollary 5 and Theorem 6, for C `grpd_m` for some finite m | those of [D¹, C] and its cotensors, `grpd_m` | no |
| The same for C with no known bound | no bound | yes |

So as far as I can see, **the low-cut reduction of the cores line does not need (GLT)**. In the truncation line only one case does: an object C that is not known to be `grpd_m` for any m.

A rule with that bound as an extra premise would be:

    (T-hom-pt^b)   C `grpd_m` for some m,   Hom_C(x, y) `trunc (n − 1)` at generic points   ⟹   C `trunc n`

By Theorem 6 it follows from the op mirror of descent alone.

## 3. The groupoid half, for every C

**Proposition 3.** Under the hypothesis on homs and (GLT), C is `grpd_{n+1}`.

*Proof.* Let h : W ⊗ Dᵐ → C with m ≥ n + 1. Present Dᵐ as D¹ ⊗ Dᵐ⁻¹ with D¹ ⊗ ∂Dᵐ⁻¹ collapsed to ∂Dᵐ⁻¹. The collapse σ_m of the top cell is then the collapse of the factor D¹. So h is a map h′ : W ⊗ D¹ → [Dᵐ⁻¹, C], and h is `inv` iff h′ factors through W. (The conditions on the boundary agree, because Map(W, Z) → Map(W ⊗ D¹, Z) is a mono.) Restrict h along U ⊗ Dᵏ → W with U a groupoid. The parameter is now built, so the restriction is `inv` by §5.3 ("Built parameters"). By (GLT), h′ factors through W. ∎

So case 1 of the response's §6, a proper cap U → C, does not occur under (GLT). In the remaining case E ≃ B ×_P B with P = [∂Dⁿ⁺¹, C], and the obstruction is a nontrivial group object over B, trivial over all built parameters.

## 4. A groupoidal source and a generic target

**Proposition 4.** Under the same assumptions, r is an equivalence over K × C, for K = Core(C) → C in the source variable. So Hom_C(x, y) is `trunc (n − 1)` for x : U → C with U a groupoid and every y : W → C.

*Proof.* Let E_K and B_K be the pullbacks of E and B to K × C. They are the fibrewise cotensors, by ∂Dⁿ⁺¹ and Dⁿ⁻¹, of the outgoing comma K ↓ C → K × C. This is a cocartesian fibration, since K is a groupoid, and so are its fibrewise cotensors (§5.3, proof of Proposition E, step 3). Restriction to a face, r_K, is a cocartesian map. By §1 it is an equivalence over every point of K × C. Proposition 2 applies. ∎

## 5. The other variable, and the op mirror

The target projections E → C and B → C are cocartesian fibrations as well, and r is a cocartesian map between them. For this, write F := [D¹, C] → C for the target projection, the free fibration on 1_C, and A for ∂Dⁿ⁺¹ or Dⁿ⁻¹. The fibrewise cotensor of F by A over C is cocartesian. E and B are its pullbacks along Δ : C → [A, C] in the source, that is, the part where the source is constant along A. The cocartesian cells have an identity as their source component, so they restrict to this part. By Proposition 2:

**Corollary 5.** C is `trunc n` iff r_y : E_y → B_y is an equivalence for every y : U → C with U a groupoid. Here E_y and B_y have a fixed target pole and a source pole that varies over all of C.

E_y → C and B_y → C are *cartesian* fibrations in the source, and r_y is an equivalence over every point of C.

**Theorem 6.** Suppose descent holds also for cartesian fibrations, that is, 𝒦 with ⊗ and globes reversed by op satisfies descent too. Then, with (GLT) in both orders of ⊗, (T-hom-pt) holds.

*Proof.* Apply Proposition 4 in the reversed structure. The hypothesis on homs is symmetric in x and y. So r is an equivalence over C × K, which is the condition of Corollary 5. ∎

So a countermodel must violate (GLT) in one of its two orders, or treat the two variances differently. Cat_ω and Cat_ω(𝒳) do neither.

*Why the dual trick does not replace the op mirror.* Proposition D turns a cartesian fibration X → S into the cocartesian D_Z(X). It needs – ×_S X to preserve colimits. For S = C generic and X = C ↓ y this is not known: – ×_C (C ↓ y) sends q to q ↓ y, and that colimits of free fibrations are computed on underlying objects was shown only over pasting objects and images of ι. It also fails to cover the cotensors E_y for n ≥ 1, as in §5.3 ("What is missing for n ≥ 3").

## 6. The loop test

The response's §5 glues H = E ×_B E to itself along σ over the circle S and asks for a cocartesian map to S × H over S.
- Over K × C and over built parameters the family is trivial, by §§1 and 4.
- Proposition 2 shows that a *given* map of families is an equivalence once it is one at points. It does not produce a map. So detection alone cannot finish the loop test, and the missing map has to come from descent in the source variable.
- The approach through automorphisms has the same limit. A self-homotopy l of f : x ⇒ y that is trivial on built parameters acts trivially on Hom(k, –) for groupoidal k, by Proposition 4. To conclude l ≃ 1 one evaluates at k = x, which is generic.

The check states the open step as (Canc): does σ e_H ≃ e_H imply σ ≃ 1? That uses the hypothesis only on globes. Item 1 below keeps the stronger information, that σ is trivial over every groupoidal source with a generic target, and it names the axiom that is missing.

## 7. What is open

1. **Is the op mirror of descent derivable, or is descent for the source variable alone (Corollary 5) derivable?** A weaker form is enough: a map of cartesian fibrations over C that preserves cartesian cells, and is an equivalence at points, is an equivalence.
2. **(GLT) in the kernel**, that is, the test of mixed cells on groupoid-parametrised globes. By §2.1 it matters only for an object C with no known bound on the dimension of its non-invertible cells.
3. *Design.* The op mirror is sound in Cat_ω. If it is adopted as a rule (DESC^op), and (GLT) is available, (T-hom-pt) becomes a lemma at the level of models. It would exchange one truncation clause for a rule family that restores the op symmetry of chapter 9. The proof uses an infinite family of globes, so it gives no kernel term as it stands.

Owner of 1–3: this thread.
