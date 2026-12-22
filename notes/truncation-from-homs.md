# Truncation from homs at points: what the partial response adds, and what remains

2026-12-22, thread "Verify coherence for homwise Steiner diagrams". Ledger S82. By hand, in presentable models. **Checked 2026-12-22** (`reviews/truncation-from-homs-note-check-2026-12-22.md`): holds at argument level. Its repairs N1 and N2 are applied.

Question: let n ≥ 1 and let Hom_C(x, y) be `trunc (n − 1)` at all points x, y. Is C `trunc n`? This is (T-hom-pt), the one truncation rule that is still primitive (spec §9.1).

Sources: the [partial response](conjectures/answered/truncation-from-homs-at-points-analysis-2026-12-22.md) (checked: `reviews/truncation-from-homs-response-check-2026-12-22.md`, every claim holds at argument level), `truncation-of-initial-models.md` §5.3, and the detection proposition of the cores line (`reviews/invertibility-cores-r5-response-2026-12-22.md` §1).

## 0. Result

This assumes the test (GLT) of §2, and for item 3 its form in both orders of ⊗. The proofs also use §5.3 of `truncation-of-initial-models.md`: built parameters, Propositions Q and E and Lemma C, and through them (D2).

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

*An attempt to derive (GLT) from the kernel's rules [sketch].* It works when Z is `grpd_m` for some finite m, and otherwise it does not end.
- *Claim(j):* a j-cell W ⊗ Dʲ → Z that is `inv` along every U ⊗ Dᵏ → W is `inv`. For j ≥ m it holds since Z is `grpd_m`.
- *Step from j + 1 to j.* Read the cell as h′ : W ⊗ D¹ → [Dʲ⁻¹, Z]. By (MIX-intro) it extends to W × D¹ if its mixed cell is `inv` for a generic a : X ⊗ D¹ → W. That mixed cell is a (j + 1)-cell over X, relative to `inv` faces. Its restriction along U ⊗ Dᵏ → X is a restriction of h along U ⊗ (Dᵏ ⊗ D¹) → W, which is built, so it is `inv`. Claim(j + 1) applies. The extension to W × D¹ is `inv` at points, so it extends to W by the point test.
- For a general Z the level rises at each step and there is no last one. A proof would need a coinductive form of (MIX-intro).

So a countermodel to (GLT) needs an object Z with cells in infinitely many dimensions. This does not give Proposition 1 for finite levels, because its proof tests P ≃ W against every Z. It does give Proposition 3 below, without (GLT), for every C that is `grpd_m` for some m.

**Proposition 1 (detection, r5).** Let V → W receive every groupoid-parametrised globe of W. A map a : E → F over W between cocartesian fibrations is an equivalence if a|_V is.

**Proposition 2 (points suffice for cocartesian maps).** Let a : E → F be a *cocartesian* map between cocartesian fibrations over W. If a is an equivalence over every point U → W, U a groupoid, then a is an equivalence.

*Proof.* Let V := ∐_k G_k ⊗ Dᵏ → W with G_k := Core([Dᵏ, W]), by evaluation. Every map U ⊗ Dᵏ → W with U a groupoid factors through V. By Proposition 1 it is enough that a is an equivalence over each G ⊗ Dᵏ, G := G_k. For k = 0 this is the hypothesis. For k ≥ 1, present Dᵏ as Dᵏ⁻¹ ⊗ D¹ with its two ends collapsed to points. The functor G ⊗ – preserves colimits, so G ⊗ Dᵏ is the pseudo pushout of (G ⊗ Dᵏ⁻¹) ⊗ D¹ along its two ends, each collapsed to G. Descent is used twice.
- *Pushout clause:* a is an equivalence over G ⊗ Dᵏ if it is one over (G ⊗ Dᵏ⁻¹) ⊗ D¹ and over the two copies of G.
- *Lax colimit clause:* (G ⊗ Dᵏ⁻¹) ⊗ D¹ is the lax colimit of an identity over one arrow. A cocartesian map over it is an equivalence if its components over the two ends are. These are pulled back from the two copies of G.

The copies of G are groupoid-parametrised points of W. ∎

For maps that are not cocartesian the last step fails, and Proposition 1 has to be used with all globes.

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
2. **(GLT) in the kernel**, that is, the test of mixed cells on groupoid-parametrised globes.
3. *Design.* The op mirror is sound in Cat_ω. If it is adopted as a rule (DESC^op), and (GLT) is available, (T-hom-pt) becomes a lemma at the level of models. It would exchange one truncation clause for a rule family that restores the op symmetry of chapter 9. The proof uses an infinite family of globes, so it gives no kernel term as it stands.

Owner of 1–3: this thread.
