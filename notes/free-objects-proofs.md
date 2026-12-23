# Free objects: proofs and reductions for the open items of `free-objects.md`

*2026-11-18. Works the open items C3–C6, C9 and the paper side of C7 from `notes/open-issues.md` (all from `free-objects.md` §6–§7.2 and `limits-representables.md` §5.1). Each section states what is proved, under which hypotheses, and what is left. Machine-checked parts are in `archive/agda/src/CaTTExp/Free/` and are listed in §7.*

Notation is that of `free-objects.md`: the ambient judgments of §1.1, Γ-diagrams `σ : Γ ⇒ C` with (D1)–(D4) of §1.2, the LIFT schema of §1.3, A1 (§2) and A2 (§3). "Invertible" is the coinductive notion (`free-objects.md` §0.4). A cell `c` is **connected** to `c'`, written `c ~ c'`, when there is an invertible cell `c → c'`.

---

## 1. Lifts of invertible cells are invertible (C4): proved

### 1.1 Statement

**Theorem 1 (reflection).** Let `R : X → Y` satisfy the LIFT schema of `free-objects.md` §1.3 (LIFT₀ and LIFTₖ₊₁ at every dimension). If `v : u → u'` is a cell of X and `R v` is invertible, then `v` is invertible.

**Corollaries.** For A1 (R = restriction along η_Γ) and for A2 (R = restriction to `(G ∘ ι, G x)`):

1. *Lifts of invertibles are invertible.* If θ is invertible then the lift `⟨θ⟩` given by LIFTₖ₊₁ is invertible: `R⟨θ⟩ ~ θ`, so `R⟨θ⟩` is invertible (Lemma I3 below), so `⟨θ⟩` is invertible by Theorem 1.
2. *Agreement on generators.* If `F, G : ⟦Γ⟧ → C` and `α : F ∘ η_Γ → G ∘ η_Γ` is an invertible cell of `Diag(Γ, C)`, then F and G are related by an invertible cell (the lift of α).
3. *Essential uniqueness of the LIFT₀ filler.* If `F : ⟦Γ⟧ → C` comes with an invertible `β' : F ∘ η_Γ ≅ σ`, then `F ~ ⟨σ⟩`: apply 2 to `β_σ⁻¹ ∘ β'`.

### 1.2 What the proof uses

The theorem is about one restriction functor R, so the proof only needs closure properties of invertible cells, all of which are known for CaTT's models:

- **(I1)** Invertible cells are closed under composition. (Fujii–Hoshino–Maehara, *Weakly invertible cells in a weak ω-category*, arXiv 2303.14907, Thm 3.3.7, for all pastings; Benjamin–Markakis, arXiv 2406.12127, in CaTT syntax.)
- **(I2)** Whiskering an invertible cell by any cell gives an invertible cell (a special case of I1 with an identity, FHM Prop. 3.2.3–3.2.4).
- **(I3)** If `c ~ c'` and `c'` is invertible then `c` is invertible (I1: `c = c' ∘ (c'⁻¹ ∘ c)` up to an invertible cell, then invariance of invertibility under `~`, FHM §3).
- **(I4)** R preserves composition and identities up to invertible cells. Here R is precomposition with η_Γ (A1) or with `(ι, x)` (A2), that is, whiskering in the ambient; the comparison cells are CaTT coherences, which are invertible (Benjamin–Markakis 2406.12127).
- **(I5)** R preserves invertible cells (whiskering, I2).

### 1.3 Proof

By coinduction. Let `W` be the class of cells `v` of X (in any hom, at any dimension) such that `R v` is invertible. Invertibility is the greatest post-fixed point of the operator Φ that sends a class S to the cells having an inverse with both witnesses in S (FHM Remark 3.1.2). So it suffices to show `W ⊆ Φ(W)`.

Let `v : u → u'` with `R v` invertible: an inverse `w' : R u' → R u` and invertible witnesses `p' : R v ∘ w' → id`, `q' : w' ∘ R v → id`.

1. LIFTₖ₊₁ applied to `u', u` and `w'` gives `w : u' → u` and an invertible `θ : R w → w'`.
2. In Y, compose the invertible cells
   `R(v ∘ w) → R v ∘ R w` (I4), then `R v ∘ θ : R v ∘ R w → R v ∘ w'` (I2), then `p'`, then `id_{R u} → R(id_u)` (I4). By I1 this is an invertible cell `c : R(v ∘ w) → R(id_u)`. (We write composites in diagrammatic order where the side does not matter.)
3. LIFTₖ₊₂ applied to the parallel pair `v ∘ w, id` of X and `c` gives `p : v ∘ w → id` and an invertible cell `R p → c`. By I3, `R p` is invertible, so `p ∈ W`.
4. Symmetrically, `q : w ∘ v → id` with `q ∈ W`.

So v has an inverse w whose witnesses p, q lie in W, i.e. `v ∈ Φ(W)`. ∎

This is the rule-level form of FHM, *ω-weak equivalences between weak ω-categories* (arXiv 2406.13240), Prop. 3.1.7 ("ω-weak equivalences reflect invertible cells"), whose definition of ω-weak equivalence (essential surjectivity on every hom) is exactly the LIFT schema.

**Machine check (§7).** `archive/agda/src/CaTTExp/Free/Reflect.agda` proves Theorem 1 and Corollary 1 by guarded corecursion, for an abstract tower of hom-sets with composition, identities and whiskering, and with I1, I2 and I4 taken as record arguments; I3 is derived from them and I5 is not needed (no postulates). See §7.

---

## 2. Decomposition of diagrams (C3)

The statement is

```
Diag((Γ, x : A), C)  ≃  Diag(Γ, C) ×_{Diag(∂Dⁿ, C)} Diag(Dⁿ, C)        (Dec)
```

where `n = dim A + 1`, the right map is restriction to the boundary, and the left map is `τ_A^* : Diag(Γ, C) → Diag(∂Dⁿ, C)`, evaluation of the sphere `A = (a →_B b)` (D1). There are two halves: a **strict** decomposition (an isomorphism onto the strict pullback) and the comparison **strict pullback ≃ pseudo pullback**.

### 2.1 The strict decomposition holds at every dimension, given the cylinders

Take primitive elements (`free-objects.md` §1.2), so a k-cell of `Diag(Γ, C)` is a Γ ⊗ Dᵏ-family of cells of C, that is, a substitution into the context `Γ ⊗ Dᵏ`. Take `Γ ⊗ D¹ := Γ↑Var(Γ)` as built in `conjectures/naturality-arbitrary-depth.md` §3 ("Consequence (any context)"), and `Γ ⊗ Dᵏ⁺¹ := (Γ ⊗ Dᵏ)↑(cylinder variables)` (`free-objects.md` §7.1 item 2).

**Lemma 2 (cylinders commute with extension).** For every context Γ and type `Γ ⊢ A` of dimension n − 1, with `τ_A : Γ → ∂Dⁿ` the substitution classifying A,

```
(Γ, x : A)↑  =  Γ↑ , x⁻ : A⁻[τ_A↑] , x⁺ : A⁺[τ_A↑] , x↑ : (a_d → b_d)[τ_A↑, x⁻, x⁺]
```

as an equality of contexts, where `d` is the top variable of Dⁿ, `A^± = (∂Dⁿ-sphere)[in^±]`, and `τ_A↑ : Γ↑ → (∂Dⁿ)↑` is the cylinder of τ_A (`naturality-arbitrary-depth.md` Lemma 2). In words: `(Γ, x : A)↑` is the pushout of `Γ↑ ← (∂Dⁿ)↑ → (Dⁿ)↑` along `τ_A↑`, in the syntactic category.

*Proof.* By the definition of `Γ↑X` by recursion on the length of Γ, the types of x⁻, x⁺, x↑ are `A[in⁻]`, `A[in⁺]` and `a_x → b_x`. The factors of `a_x`, `b_x` are `w↑` for the iterated boundaries w of x, which are the boundary terms of A, i.e. `s[τ_A]` for the sphere variables s of ∂Dⁿ. By the definition of `γ↑` (`s↑ ↦ (s[τ_A])↑`), `(s[τ_A])↑ = s↑[τ_A↑]`; and binary composites commute with substitution. So `a_x = a_d[τ_A↑, x⁻, x⁺]` and likewise for b. Omitted factors agree because `Var(s) ∩ Y = ∅` iff `Var(s[τ_A]) ∩ Y = ∅` when Y is all variables (both are always non-empty). ∎

**Theorem 3 (strict decomposition).** For every k, substitutions `Δ ⊢ ρ : (Γ, x : A) ⊗ Dᵏ` are in bijection with pairs `(ρ_Γ, ρ_D)` of substitutions into `Γ ⊗ Dᵏ` and `Dⁿ ⊗ Dᵏ` that agree on `∂Dⁿ ⊗ Dᵏ` (ρ_D restricted to ∂Dⁿ ⊗ Dᵏ equals `(τ_A ⊗ Dᵏ) ∘ ρ_Γ`). The bijection commutes with sources and targets, so (Dec) holds as an isomorphism of globular sets onto the strict pullback.

*Proof.* Lemma 2, iterated k times (each iteration of ↑ is again the recursion of Lemma 2, applied to `Γ ⊗ Dʲ` with the cylinder variables of the new generators), shows `(Γ, x) ⊗ Dᵏ` is `Γ ⊗ Dᵏ` extended by the generators `x ⊗ e` (e ranging over the cells of Dᵏ) with types pulled back along `τ_A ⊗ Dᵏ` from those of `d ⊗ e` in `Dⁿ ⊗ Dᵏ`. A substitution into a context extension is a substitution into the base plus one term per new variable of the substituted type (inversion of the substitution rule). Sources and targets of k-cells of Diag are restrictions along the end inclusions `Γ ⊗ Dᵏ⁻¹ ⇉ Γ ⊗ Dᵏ`, which are defined by the same recursion and so commute with the decomposition. ∎

**Status of the hypothesis.** The only input is the existence of the cylinder contexts, i.e. Conjecture N (C1) for the coherences occurring in the boundary terms of Γ's types. In particular Theorem 3 is **unconditional** for:

- contexts whose variables all have variable boundaries (globular contexts, the computads of globular sets, including all pasting contexts and the loop): there a_x and b_x use only variable cylinders and binary composites, so no K is needed;
- every k ≤ 1 context whose boundary terms have depth ≤ 1 in the BMOSV sense (arXiv 2501.11620, Thm 3.1).

**Machine check (§7).** `archive/agda/src/CaTTExp/Free/Cylinder.agda` defines `Γ↑` for globular contexts as a function on syntax, checks the resulting contexts (lax square, cylinder on the 2-disc, the loop, the 2-loop, the composable pair) with the certified checker, and checks Lemma 2 on instances (the full three-variable extension) by `refl`; the general statement is the paper proof above.

**What Theorem 3 does not cover.** It is a statement about cells of Diag and their boundaries. The *composition* of Diag (vertical composition of lax transformations, and their higher analogues) is not yet defined in the notes (it belongs to D3 of `free-objects.md` §1.2). Whatever it is, if it is given by co-operations between cylinder contexts built by the same recursion (as for Mikhail's `gray` rules), it commutes with (Dec) by the same argument. This is recorded as part of C3's remaining work.

### 2.2 Strict pullback versus pseudo pullback

`free-objects.md` §3.2 states ATTACH with the pseudo pullback. The strict pullback includes into it. The inclusion is an equivalence when the boundary restriction `r : Diag(Dⁿ, C) → Diag(∂Dⁿ, C)` is an **ω-equifibration** (Fujii–Hoshino–Maehara, arXiv 2511.09849: lifting of invertible cells along r, at every level).

**Lemma 4 (transport, level 0).** Given a cell `y : a' → b'` of C and an invertible cylinder `φ : (a, b) ⇒ (a', b')` between spheres (a 1-cell of `Diag(∂Dⁿ, C)` all of whose components and naturality cells are invertible), there is `y_φ : a → b` and a cylinder relating y_φ to y over φ.

*Proof.* Induction on n. For n = 1, `y_φ := φ_a ∗₀ y ∗₀ φ_b⁻¹`, and the cylinder cell is a unitor/associator composite with the witness `φ_b⁻¹ ∗₀ φ_b → id`. For n > 1, the top components of φ are invertible n-cells with whiskered boundaries; compose `y` on both sides with them and their inverses, transported first to the correct boundary by the induction hypothesis one dimension down. ∎

So the comparison holds at level 0 of `Diag` (objects), which is all that A2's LIFT₀ uses. At higher levels it needs Lemma 4 for `Dⁿ ⊗ Dᵏ`-cylinders; this is the statement "r is an ω-equifibration", open in the weak setting (FHM 2511.09849 prove that `X → 1` is an ω-equifibration for every X, but not this case). It holds in the strict model (§4.1).

### 2.2a C3b: reduction to cylinders on Dⁿ ⊗ Dᵏ and one invertibility lemma

*Added 2026-11-20.* Throughout, Diag(X, C)'s k-cells are substitutions into X ⊗ Dᵏ. r is restriction along ∂Dⁿ ⊗ Dᵏ ⊆ Dⁿ ⊗ Dᵏ, so on cells it is literally restriction of substitutions, and strict equalities over r are syntactic.

**What has to be shown** (FHM 2511.09849, ω-equifibration, unfolded). For every k, every k-cell y of Diag(Dⁿ, C), and every invertible (k + 1)-cell φ of Diag(∂Dⁿ, C) with source r(y), there must be:
- (L) a (k + 1)-cell φ̃ of Diag(Dⁿ, C) with source y and r(φ̃) = φ;
- (I) such that φ̃ is invertible in Diag(Dⁿ, C).

The recursion into homs is the same statement one level up, so (L) and (I) for all k are all that is needed.

**Step 1 (shape).** By Lemma 2 applied to Dⁿ ⊗ Dᵏ (so Dⁿ ⊗ Dᵏ⁺¹ = (Dⁿ ⊗ Dᵏ)↑), the variables of Dⁿ ⊗ Dᵏ⁺¹ outside ∂Dⁿ ⊗ Dᵏ⁺¹ come as triples (x⁻, x⁺, x↑), one for each variable x of Dⁿ ⊗ Dᵏ over the top cell d of Dⁿ. Their types are A_x[in⁻], A_x[in⁺] and a_x → b_x. y fixes every x⁻, and φ fixes everything over ∂Dⁿ. So φ̃ amounts to choosing x⁺ and x↑ for these x, in the order of Lemma 2.

**Step 2 (one variable: Lemma T).** Fix such an x, and suppose every boundary variable w of x already has w⁺ and an invertible w↑. Then a_x is x⁻ composed with invertible cells (the factors w↑, whiskered), and b_x is invertible cells composed with x⁺. *Lemma T:* there are an x⁺ with the prescribed boundary and an invertible x↑ : a_x → b_x.
*Proof.* This is Lemma 4 with the variable-boundary sphere replaced by the composite boundary of x. Write b_x as u ∗ⱼ x⁺ ∗ⱼ v, composed in the dimensions j of x's boundary, with u and v invertible.
- Put x⁺ := u⁻¹ ∗ⱼ a_x ∗ⱼ v⁻¹. This first has to be transported to x's prescribed boundary, by Lemma T one dimension down, which is the induction of Lemma 4.
- Take x↑ to be the composite of the associators, the counits u ∗ u⁻¹ → id, the unitors, and Lemma 4's transport cylinder from that first step.
- x↑ is invertible because composites of invertible cells are invertible (Benjamin–Markakis, arXiv 2406.12127), and coherences are invertible.

Steps 1 and 2 give (L), with all the new top components invertible.

**Step 3 (I).** "φ̃ invertible in Diag(Dⁿ, C)" needs Diag's composition: an inverse ψ with ψ ∘ φ̃ and φ̃ ∘ ψ connected to identities. That is the vertical composite of lax squares and its higher analogues, which is C3a and is not yet defined (blocked on D3). So (I) **depends on C3a**, even at level 0. Only (L) is proved here. Defining invertibility componentwise would only move the question into C3a, so C3b is stated as depending on C3a instead.

*Plan for (I), once composition is fixed (PI):* a (k + 1)-cell of Diag(X, C) whose components x↑ are all invertible in C is invertible in Diag(X, C). The construction cannot invert x↑ and swap x^±. ψ's component at x has type a^ψ_x → b^ψ_x, and both of those endpoints are built from ψ's own lower components, so x↑⁻¹ has the wrong boundary. The tool is Lemma 4 with *both* endpoints prescribed:
- whisker x↑⁻¹ by the inverses of the lower cylinder cells;
- transport the result along an invertible cylinder to the required boundary.
That cylinder needs comparison cells between ψ's lower components and the naive inverses. So ψ, these comparisons, and the unit and counit, which also have fixed endpoints, must be built by **one simultaneous recursion** over the variables of X ⊗ Dᵏ, in the order of Lemma 2. The result is then a guarded coinduction, as in `Free/Reflect.agda`, for the higher levels. The independent check (2026-11-20) saw no obstruction to this restructured recursion. It is not yet written out.

**Hypotheses.** Step 1 uses the cylinders on Dⁿ ⊗ Dᵏ. For k ≥ 1 these are not globular: their boundary terms are cylinder composites, so a_x needs naturality terms of depth ≥ 2 (C1). So:
- (L) at level 0 of Diag (k = 0, objects) is **unconditional**: Dⁿ is globular, and this is Lemma 4.
- At level k ≥ 1, (L) holds **given C1** for the coherences in the boundary terms of Dⁿ ⊗ Dᵏ. Its variables have dimension ≤ n + k, so their boundary terms have dimension ≤ 2 when n + k ≤ 3, and C1 is settled for those (Theorem A of NGC). So (L) holds at argument level for n + k ≤ 3. This rests on NGC's Theorem A, which the C3b check did not re-check. In general it waits on RC(n).
- In the strict model C3b holds outright. Ara–Lucas (arXiv 1909.13564) show the folk model structure is monoidal for the Gray tensor, so restriction along the cofibration ∂Dⁿ → Dⁿ into a fibrant C is a folk fibration, which lifts invertible cells.

**Status (after independent check, 2026-11-20).** (L) is proved, given C1 on Dⁿ ⊗ Dᵏ: unconditional at level 0, at argument level for n + k ≤ 3. (I) depends on C3a (Diag's composition), and then on (PI) via the simultaneous recursion above. In the strict model C3b holds outright (Ara–Lucas; folk fibrations lift reversible cells, Lafont–Métayer–Worytkiewicz).

### 2.3 Remaining for C3

- (C3a) Composition of Diag and its compatibility with (Dec): blocked on D3 (`free-objects.md` §1.2) being fixed; adjacent work: the vertical composite of two lax squares as a substitution, for the globular case.
- (C3b) r is an ω-equifibration, syntactically. Lifting (L) is done (§2.2a): unconditional at level 0, at argument level for n + k ≤ 3, and given C1 beyond that. Invertibility of the lift (I) depends on C3a, and then on (PI) by one simultaneous recursion, which is not yet written out.
- (C3c) Higher-depth cylinders: C1.

*Superseded by §2.4 (2026-12-16); kept as the record.*

### 2.4 C3 re-scoped (2026-12-16); row closed 2026-12-22 (no consumer)

*Thread "Re-scope stale limits ledger rows", which took over C3 from LSF. It consolidates what later notes settled, proves the globular case of C3a with all higher coherences (Proposition D), and isolates the one open item.*

**Context.** Since `design-decisions.md` §7.3 (decision C2), ⟦Γ⟧ and colimits are INIT instances, and LIFT_n is sound from INIT's theorem with no use of C3. So C3 has no soundness consumer. It is kept as independent evidence and for the comparison maps it constructs (spec ch. 7, "Status").

| Part | Status | Where |
|---|---|---|
| (Dec) as an isomorphism of globular sets onto the strict pullback, every level | **proved for every finite CaTT Γ.** Theorem 3's only input is the cylinder contexts, i.e. Conjecture N, which holds at every depth (C1, settled S9). The old "unconditional for globular Γ" qualifier is no longer needed. | §2.1 |
| (L) lifting | **unconditional at every level** (Dⁿ ⊗ Dᵏ is strong Steiner, so N holds there) | `limits-free-soundness.md` §7 |
| (I) invertibility of the lift, semantic | **proved, independently checked** (lax-functor invertibility criterion; no dependence on C3a) | `limits-free-soundness.md` §11.6, §11.8 |
| (I) kernel form | **closed at argument level, conditional only on C′(b)** (the mark clauses are sound), which is owned by T1M | `limits-free-soundness.md` §11.9 (C3-IK), REV-checked |
| C3b (ω-equifibration) | **= (L) + (I)**, so closed at argument level with the same single proviso C′(b) (T1M). The (PI) simultaneous recursion of §2.2a is no longer needed: the semantic route of §11.6 plus C3-IK replaces it | this table |
| C3a, strong-Steiner Γ | **pass** (REV, `limits-free-soundness.md` §10.6): RC_id(∞) makes the spaces of lifts contractible, which supplies the higher coherences | `limits-free-soundness.md` §9.2, §10.6 |
| C3a, globular Γ (loops allowed) | **proved here, strictly, with all higher coherences** (Proposition D) | below |
| C3a, every finite CaTT Γ, each operation separately | **argued, reviewed** (Proposition R with Γ ⊗ S): strict on the Γ factor, up to invertible cells on the D factor | `limits-free-soundness.md` §12.5, §12.6 |
| **C3a-ng**: the higher coherences on the D factor, for non-globular Γ that are not strong Steiner | **closed as not needed (2026-12-22)**: nothing depends on it (C3 has no soundness consumer since decision C2, and the kernel is two-tier L); the prompt was withdrawn unsent, `archive/conjectures/retired/gray-cylinder-naturality.md` | below |
| C3a for L-contexts | not needed (no consumer); it would follow from B4-g for L (owner LFC), which does not depend on it; Proposition D needs only one-rank lifting in Dᵐ ⊗ Q, see the remark below | `limits-free-soundness.md` §12.8 |

**Diag as a model.** Write Θ_C for the CaTT coherator (Benjamin–Finster–Mimram, arXiv 2106.04475 §3: CaTT models are the presheaves on Θ_C that send globular sums to globular limits). Θ_C is built from Θ₀ (globular sums and their coface maps) by freely adjoining, stage by stage, one map c : Dⁿ → Q for each coherence, with prescribed source and target u, v : D^{n−1} → Q from the earlier stages. Call a functor F : Θ_C → Mod (CaTT models) that sends globular sums to pushouts a **co-model**. For any model C, Hom(F(−), C) is then a CaTT model. So to make Diag(Γ, C) a model, with every operation and every higher coherence at once, it is enough to give a co-model F_Γ with F_Γ(Dᵏ) = Free(Γ ⊗ Dᵏ). Because Θ_C is free over Θ₀, a co-model is exactly: its values on Θ₀, plus, for each adjoined c, a map F(c) : F(Dⁿ) → F(Q) whose restrictions along the two cofaces are F(u) and F(v). No equations between different c have to be checked.

**Proposition D (C3a for globular Γ) [argued].** Let Γ be a finite globular context (every variable's boundary consists of variables; loops allowed), with underlying globular set G. Then:
1. there is a co-model F_Γ with F_Γ(S) = Free(Γ ⊗ S) for globular sums S, built cellularly, so Diag(Γ, C) := Hom(F_Γ(−), C) is a CaTT model whose k-cells are the substitutions into Γ ⊗ Dᵏ;
2. for a globular extension (Γ, x : A), with A's boundary given by variables, F_{(Γ,x)} = F_Γ ⊔_{F_{∂Dⁿ}} F_{Dⁿ} as co-models, on the nose;
3. hence (Dec) is an **isomorphism of CaTT models** Diag((Γ, x), C) ≅ Diag(Γ, C) ×_{Diag(∂Dⁿ, C)} Diag(Dⁿ, C), with both restriction maps strict morphisms. Composition, identities and every higher operation and coherence of Diag are compatible with the decomposition on the nose, on both factors.

*Proof.* **Step 1: universal co-models on globes, natural in faces.** Let 𝔾 be the globe category (objects m ≥ 0, maps σ, τ : m − 1 → m with the globular relations). We build a functor 𝔾 × Θ_C → Mod, (m, S) ↦ Free(Dᵐ ⊗ S), preserving globular sums in S, with Dᵐ ⊗ S the Steiner tensor (cell-by-cell convention, `limits-free-soundness.md` §12.6). On 𝔾 × Θ₀ every map is a renaming of generators. Now take an adjoined c : Dⁿ → Q with faces u, v, and assume the functor is defined on all earlier stages. Define c_m : Free(Dᵐ ⊗ Dⁿ) → Free(Dᵐ ⊗ Q) by recursion on m. The subcomputad U = ∂Dᵐ ⊗ Dⁿ ∪ Dᵐ ⊗ ∂Dⁿ contains every generator of Dᵐ ⊗ Dⁿ except top_m ⊗ top_n. On U, c_m is forced: on the two copies of D^{m−1} ⊗ Dⁿ it is c_{m−1} followed by σ ⊗ Q and τ ⊗ Q, and on Dᵐ ⊗ ∂Dⁿ it is (u_m, v_m). These pieces agree on their overlaps. The overlap of the two copies of D^{m−1} ⊗ Dⁿ is handled by the relations of 𝔾 and the induction c_{m−1}|σ,τ = c_{m−2}. The overlap Dᵐ ⊗ ∂D^{n−1} is handled by u ∘ σ = v ∘ σ and u ∘ τ = v ∘ τ in Θ_C. The overlap ∂Dᵐ ⊗ ∂Dⁿ needs (σ ⊗ Q) ∘ u_{m−1} = u_m ∘ (σ ⊗ D^{n−1}), naturality of the earlier-stage map u in 𝔾, which holds by induction on stages: the whole earlier-stage functor is natural in 𝔾, and naturality is closed under composition and under the maps induced on globular sums. **Base case m = 0:** U = ∂Dⁿ and the sphere is literally (u, v); put c₀ := c itself, so F_{D⁰} = Free(−) and Diag(D⁰, C) = C. Here Dᵐ ⊗ Dᵏ is the iterated cylinder of §2.1, and for a globular sum S, Dᵐ ⊗ S is defined cell by cell as the colimit over el(S) of Dᵐ ⊗ D^{dim f}. The sphere is well formed automatically, since a substitution sends types to types. So c_m is a well-defined map on Free(U). The image of the boundary sphere of top_m ⊗ top_n under it is a sphere of Free(Dᵐ ⊗ Q). Its strict image is the boundary of ν(Dᵐ) ⊗ ν(c)(top_m ⊗ top_n), by induction (every map built so far has the strict Steiner map as its strict image). Dᵐ ⊗ Q is strong Steiner (Q is a globular sum; Ara–Maltsiniotis App. A), so one-rank lifting at prescribed faces (relative-coherence r8 Response 18, constructive by r9 Response 15) gives a term over that sphere with the right strict image. Send top_m ⊗ top_n to it. By construction c_m restricts along σ, τ to c_{m−1}, so the functor extends to the new stage. Freeness of Θ_C makes the result a functor.

**Step 2: globular Γ.** For globular Γ, Γ ⊗ S = colim_{(m, t) ∈ el(G)} Dᵐ ⊗ S as computads, on the nose. Each generator t contributes the block {e ⊗ t}, attached along the renaming χ̄_t ⊗ S. This is the cell-by-cell convention, and it agrees with the iterated cylinder of §2.1 by Lemma 2 (as in `limits-free-soundness.md` §11.13, REV's "cellular decomposition" check). Free preserves colimits, and colimits of co-models are computed pointwise and still preserve globular sums (colimits commute with pushouts). So F_Γ := colim_{el(G)} F_{D^m}, with the 𝔾-naturality of step 1 giving the diagram. Faces that χ̄_t identifies (loops) receive the same map, because el(G) records the identification and every map is pulled back from one universal map. This proves 1.

**Step 3: decomposition.** el(G + x) is el(G) with one new element x of dimension n, whose faces are elements of el(G) because A's boundary is variables. So the colimit splits as F_Γ ⊔_{F_{∂Dⁿ}} F_{Dⁿ}, with ∂Dⁿ = colim of the faces. This proves 2. Hom(−, C) sends this pushout of co-models to a pullback of presheaves, computed pointwise. At S = Dᵏ that pointwise pullback is Theorem 3, and it is a pullback of models because limits of models are computed as presheaves. The restriction maps are induced by maps of co-models, so they are strict morphisms. This proves 3. ∎

**Consequences.**
- For globular Γ, C3 is complete at argument level: (Dec) is an isomorphism of models (Proposition D), and the strict pullback is a homotopy pullback. In r5's model structure J = {j_n}, so the fibrations are J^⋔, which are the ω-equifibrations (FHM), and every object is fibrant. A strict pullback along a fibration between fibrant objects is a homotopy pullback, and Diag(Dⁿ, C) → Diag(∂Dⁿ, C) is an ω-equifibration by C3b (proviso C′(b), T1M). Here (I) is read with the co-model's composition; §11.6 does not depend on the choice of lifts, and §11.9's C5w step applies to any choice.
- The (PI) bookkeeping of §2.2a is not needed for these Γ either: Diag's composition is the co-model's, and invertibility is (I).
- **L-contexts.** Steps 1–3 use only one-rank lifting at prescribed faces in Dᵐ ⊗ Q and freeness of the coherator. Wherever L's coherator is free in the same sense and its coherence rule supplies lifts in the strong-Steiner Dᵐ ⊗ Q, Proposition D holds verbatim for L. This is recorded, not proved: the L coherator ("Gray coherator", `semantics-gaps.md`) is not yet defined.

**Why the proof stops at globular Γ (C3a-ng).** For a generator t with composite boundary, χ_t ⊗ S is not a renaming. It translates each boundary term coh_P[γ] through a naturality filler (template) over the strong-Steiner P ⊗ S. Step 2 would need the co-model maps F(c) to commute strictly with these translations, i.e. (P ⊗ c) ∘ (K ⊗ Dⁿ) = (K ⊗ Q) ∘ (Dᵐ ⊗ c) for a template K and a coherence c. Both sides are terms with the same strict image over the strong-Steiner P ⊗ Q, so RC gives an invertible cell between them, but not an equation. A strict functor in both variables would need these interchange squares to commute on the nose. That is the obstruction §12.6's reviewer recorded as "the identifications chosen cellularly from D's (not yet argued)". What C3 needs is weaker: the square of models in (Dec) should be a homotopy pullback in the model structure on CaTT models (unit-condition r5). Semantically this holds: Fun^oplax(−, C) sends cell attachments to pullbacks. The missing input is that the realization S ↦ Free_∞(Γ ⊗ S) is equivalent to Free_∞Γ ⊗ ν(−) **as an ∞-functor on Θ_C, naturally in Γ along substitutions**. Proposition R gives this one map at a time. It does not give the coherent family. Because this is a general question about rectifying a homotopy-coherent bifunctor, and an in-house attempt has not produced a clear route, it was posed in general as `archive/conjectures/retired/gray-cylinder-naturality.md`, withdrawn unsent on 2026-12-22 because nothing in the project depends on it (C3 has no soundness consumer since decision C2, and the kernel is two-tier L). The in-house steps below are not pursued. In-house next steps: (a) try the homotopical case via the strict collapse (if every Γ ⊗ S is homotopical, Free_∞(Γ ⊗ S) is the strict free ω-category, the realized diagram lands in gaunt ω-categories, and the strict collapse is strictly natural, so the comparison may be obtainable by the argument of `limits-free-soundness.md` §11.13); (b) the reduction of a general Γ to globular contexts with marked invertible collars.

| Item | Owner | Status |
|---|---|---|
| C3a-ng (higher coherences on the D factor, non-globular non-strong-Steiner CaTT Γ) | none | closed as not needed 2026-12-22 (nothing depends on it); prompt withdrawn unsent |
| C3a for L | LFC (as B4-g for L) | open |
| C′(b), the only proviso of C3b and (I) kernel form | T1M | tracked there |
| Independent check of Proposition D | this thread | **done 2026-12-16: pass with fixes** (an agent that did not write it: freeness of Θ_C, overlaps, the m = 0 base case, the identification with §2.1's cylinders, the homotopy-pullback step; all fixes adopted above) |

---

## 3. From A2's rules to A1's universal property (paper side of C7)

`free-objects.md` §3.3 derives A1's universal property by chaining equivalences. At dimension 0 the chain can be written as an explicit construction, and doing so exposes one extra ingredient.

**Construction (A1's LIFT₀ from A2).** By induction on Γ. For `Γ = ∅`, `⟦∅⟧ = 0`, and LIFT₀ for 0 gives `! : 0 → C`. For `(Γ, x : A)`, a diagram is `(σ, y)` with `σ : Γ ⇒ C` and `y : A[σ]`.

1. By induction, `F := ⟨σ⟩ : ⟦Γ⟧ → C` and an invertible `β : F ∘ η_Γ ≅ σ` in `Diag(Γ, C)`.
2. The sphere of ATTACH is `(a, b) := A[η_Γ]`, a sphere of `⟦Γ⟧`. We need `y' : F a → F b`.
3. Evaluate β on the boundary terms of A: `β_A : A[F ∘ η_Γ] ⇒ A[σ]`, an invertible cylinder between spheres. **This is the action of a 1-cell of Diag on terms, i.e. the naturality terms `t↑` of the boundary terms t of A.** For variable boundaries it is a component of β; for composite boundaries it is the naturality construction of `naturality-arbitrary-depth.md` §3.
4. Also `F a ~ a[F ∘ η_Γ]`: F is an ambient functor, so it preserves CaTT operations up to an invertible coherence (D2).
5. Transport `y` along the composite invertible cylinder `(F a, F b) ⇒ A[σ]` (Lemma 4) to get `y' : F a → F b`.
6. ATTACH's LIFT₀ gives `⟨F, y'⟩ : ⟦Γ, x : A⟧ → C`, with `β' : ⟨F, y'⟩ ∘ ι ≅ F` and `β'_x` relating `⟨F, y'⟩ x` to y'.
7. The new β is `(β ∘ (β' η_Γ), β'_x ∘ (transport cylinder of step 5))`. It is invertible by I1.

**All dimensions, as a chain of equivalences.** `archive/agda/src/CaTTExp/Free/A2toA1.agda` proves, by induction on the context, that the chain of `free-objects.md` §3.3 gives A1's LIFT schema at every dimension, from three explicit hypotheses: A2's LIFT (for 0 and for each ATTACH), the decomposition map being an equivalence (C3), and pullback stability (an equivalence `R_Γ` induces an equivalence on the pullbacks; this is where the boundary restriction must be an ω-equifibration, C3b). The content proved is that LIFT-equivalences compose (coinductively) and that the induction goes through. Pullback stability remains the open hypothesis.

**Finding.** Even dimension 0 of the derivation needs step 3, the action of β on the boundary terms of A. So "A2 gives A1's LIFT₀" depends on Conjecture N for the coherences in Γ's types, not just on (Dec) at higher dimensions as `free-objects.md` §3.3 suggests. It is unconditional for globular Γ (step 3 is then a list of components) and, at each depth, wherever N is known.

---

## 4. Weak model of ATTACH (C6): answered, with one gap recorded

### 4.1 Strict model: fully justified

- The folk model structure on strict ω-categories (Lafont–Métayer–Worytkiewicz 2010) has generating cofibrations the boundary inclusions `∂Dⁿ → Dⁿ`, and every object is fibrant.
- It is monoidal for the (lax) Gray tensor product (Ara–Lucas, *The folk model category structure on strict ω-categories is monoidal*, arXiv 1909.13564): the pushout-product of cofibrations is a cofibration, trivial if either factor is.
- By adjunction, for a cofibration `i : A → B` and any D, `[B, D]_lax → [A, D]_lax` is a fibration, trivial if i is.

So `C[x : a → b]`, the strict pushout along `∂Dⁿ → Dⁿ`, is a homotopy pushout, and `[C[x], D] → [C, D] ×_{[∂Dⁿ, D]} [Dⁿ, D]` is an *isomorphism* onto a strict pullback along a fibration, hence a homotopy pullback. This validates ATTACH's universal property in the strict model, at every dimension, under both P (cartesian homs: the folk structure is also cartesian monoidal) and L (Gray homs). It also proves §2.2's equifibration statement in the strict model.

### 4.2 (∞,ω)-categorical model: justified

In Loubaton's (∞,ω)-categories (arXiv 2307.11931, 2406.05425), a presentable ∞-category, pushouts exist and are homotopy-invariant by construction; ATTACH is the pushout along `∂Dⁿ → Dⁿ`. In a model-categorical presentation by complicial sets (Verity; Ozornova–Rovelli, arXiv 2207.08504), cofibrations are monomorphisms, so every object is cofibrant, the model structure is left proper, and the strict pushout along the boundary inclusion is already a homotopy pushout. The universal property is then the statement that `Fun(−, D)` sends pushouts to pullbacks, which holds for the Gray-enriched internal homs (Campion, arXiv 2311.00205; Loubaton) as they are right adjoints.

### 4.3 Grothendieck–Maltsiniotis / algebraic weak ω-categories: no model structure in the literature

The literature search (2026-11-18) found **no** model structure on algebraic weak ω-categories with boundary inclusions as cofibrations. The closest results are:

- Fujii–Hoshino–Maehara, arXiv 2406.13240: ω-weak equivalences between weak ω-categories, with 2-out-of-3 and 2-out-of-6; no model structure.
- Fujii–Hoshino–Maehara, arXiv 2511.09849: ω-equifibrations, characterised by a right lifting property against an explicit set J; for strict ω-categories they are the folk fibrations; every weak ω-category is fibrant. The paper describes a weak analogue of the folk model structure as future work.
- BMOSV (arXiv 2501.11620) note that a path-object construction (which Conjecture N would provide) is the long-sought missing piece of such a model structure.

What *is* available in the algebraic setting is enough for the free case: for C free on a computad, the pushout `C[x : a → b]` is the free weak ω-category on the extended computad (Dean–Finster–Markakis–Reutter–Vicary, *Computads for weak ω-categories as an inductive type*), which is what ⟦Γ⟧ uses. For non-free C, the homotopy pushout is defined by first resolving C by a computad.

**Conclusion.** ATTACH has a fully justified semantics in the strict model and in (∞,ω)-categories. In algebraic weak ω-categories it is justified on free objects; for arbitrary objects, it needs the weak folk model structure, which is open (and to which C1 contributes the path object). C6 is closed as a question ("which model structure"); the algebraic-weak gap is folded into E11 (interpreting the ambient in weak ω-categories), where it belongs.

---

## 5. Conservativity (C5): strict half proved under P and under L, full statement reduced

### 5.1 Statement

For a closed CaTT context Γ, and closed derivations (in the empty ambient context, so no hypothesis mentions cells of ⟦Γ⟧):

- **(C5-ess)** every closed k-cell e of ⟦Γ⟧ satisfies `e ~ t[η_Γ]` for some CaTT term `Γ ⊢ t`;
- **(C5-full)** for parallel CaTT terms t, u over Γ, there is a closed cell `t[η_Γ] → u[η_Γ]` iff there is a CaTT term `Γ ⊢ w : t → u` (up to `~`).

The "if" direction of C5-full is immediate: `w[η_Γ]`.

### 5.2 The weak statement reduces to two known results and E11

Suppose the ambient theory with FREE/LIFT has a sound interpretation `⟦−⟧_M` in algebraic weak ω-categories in which ⟦Γ⟧ is the free weak ω-category `F(Γ)` on the computad Γ and η_Γ the generic diagram. Then:

- cells of `F(Γ)` are exactly CaTT terms over Γ: Benjamin–Markakis–Sarti (arXiv 2405.00398) identify CaTT contexts with finite computads, and Dean–Finster–Markakis–Reutter–Vicary give the cells of the free weak ω-category on a computad as syntactic terms;
- soundness sends a closed cell `c : t[η] → u[η]` to a cell of F(Γ) from t to u, hence to a CaTT term.

This gives C5-full, and C5-ess similarly. The hypothesis is exactly **E11** (interpreting the ambient type theory in weak ω-categories) plus checking that LIFT holds there for free objects. So the weak half of C5 is blocked on E11.

### 5.3 Strict half: proved under P

Under P (pseudo ambient), interpret the ambient in the strict ω-category of strict ω-categories with **cartesian** internal homs (strict ω-Cat is cartesian closed, hence self-enriched, hence a strict (ω+1)-category). This is a model of CaTT. Interpret ⟦Γ⟧ as the free strict ω-category `F_s(Γ)` on the polygraph Γ. Under P, k-cells of `Diag(Γ, C)` are maps out of the marked cylinders `(Γ ⊗ Dᵏ)^μ`, which present `Γ × Dᵏ` (Theorem (P), `conjectures/gray-vs-cartesian.md`), so `Diag(Γ, C) ≅ [F_s(Γ), C]_cart` and LIFT holds as an isomorphism. Soundness gives:

**Proposition 5.** Under P, if a closed cell `t[η] → u[η]` is derivable, then t and u are equal in `F_s(Γ)`.

This is the non-collapse half: for instance, no closed cell relates two distinct parallel generators. It does not give C5-full (strict equality in `F_s(Γ)` is coarser than connection by CaTT cells). Under L, the corresponding strict model is Gray-enriched rather than a strict ω-category; LCORE's strict AM-model validation (E2) is the natural place to add ⟦Γ⟧.

### 5.4 Strict half under L (C5b): proved, at argument level

*Added 2026-11-20.* Under L the ambient is Gray-enriched, so the strict model is strict ω-categories with the **Gray** tensor instead of the cartesian product. The same model interprets the biclosed rules of `closed-structure.md` F.7.4, which is what D7g needs (§5.5).

**The model 𝔖.**
- **Objects.** Strict ω-categories. A data atom is valued as any strict ω-category.
- **⊗, \ and /.** ⊗ is the Gray tensor of strict ω-categories, with the Leibniz rule of `conventions.md` §2 on Steiner complexes. For loop-free unital (strong Steiner) complexes, ν(K ⊗ L) ≅ ν(K) ⊗ ν(L) (Steiner 2004; Ara–Maltsiniotis, arXiv 1607.00668, App. A). The tensor is monoidal and biclosed on all strict ω-categories (Al-Agl–Brown–Steiner 2002; Crans 1995; Ara–Maltsiniotis App. A). A\C and C/A are its closures: Hom(A ⊗ W, C) ≅ Hom(W, A\C) and Hom(W ⊗ A, C) ≅ Hom(W, C/A). *Citation level: the statements are standard, but the theorem numbers were not re-read for this note.*
- **Multimaps.** (X₁, …, Xₙ ▸ Z) is the set of strict functors X₁ ⊗ … ⊗ Xₙ → Z, using the associativity isomorphisms, with the unit 1 = ν(λD⁰) for n = 0. A time slot ⟦Dᵏ⟧ is the factor ν(λDᵏ) at its position. Faces are restriction along the source and target inclusions ν(λDᵏ⁻¹) → ν(λDᵏ).
- **Invertible.** ⊨ is interpreted as strictly invertible: the cell has a two-sided inverse in its own dimension. An invertible n-ball of operations in a gap is an n-cell of the hom ω-category of operations, obtained by currying the gap with the closures, that is strictly invertible.
- **Probes.** ⟦Θ⟧ = ν(λΘ), which is Free(Θ) (`Strict/PsGlob`). An L-core term t : A over a pasting context Θ is a cell of ν(K(Θ)) (`Strict/Soundness.sound-tm`). Hom by hom, ν(K(Θ))(aᵢ, aⱼ) = ν(λΘᵢ₊₁) ⊗ … ⊗ ν(λΘⱼ). ν(K(Θ)) is Gray-enriched. View ν(λΘ), whose homs are the products, as a Gray-category by change of base along the comparison X ⊗ Y → X × Y. That comparison is monoidal, since maps into a product are fixed by their projections. So the comparisons give a Gray-functor κ_Θ : ν(K(Θ)) → ν(λΘ), and κ_Θ(t) is a cell with the boundary A prescribes. An L substitution σ : Θ′ → Θ therefore gives a good labelling of Θ′ in ν(λΘ), hence a strict functor ⟦σ⟧ : ν(λΘ′) → ν(λΘ) (`Strict/PsGlob`, `FromGood.functor`). p_{Δ,Θ} is the isomorphism ν(λΔ) ⊗ ν(λΘ) ≅ ν(λΔ ⊗ λΘ), with ⟦Δ ⊗ Θ⟧ := ν(λΔ ⊗ λΘ), which is ordered unital by `Strict/TensorBasis`. pt is the identity on 1.
- **glue.** The collar term `glue` is interpreted as the strict composite it stands for. It exists because it is an L-core composite.

**Lemma S1 (rows are isomorphisms).** For each row ρ and each fixed placement of time slots, r : H → B is a bijection of operation sets, natural in every map of every tensor factor. Restriction along time-slot faces is one such map. Hence r is an isomorphism of the hom ω-categories of operations (curry any gap), so r and r⁻¹ preserve strict invertibility.
*Proof.* The pair and probe-pair rows are the associativity isomorphism, composed for the probe-pair row with p. The unit row is the unit isomorphism. The two evaluation rows are the two closure bijections, and (A, Φ) and (Φ, A) keep each time slot in its gap. Restriction along a slot is precomposition with a map in one tensor factor, and every one of these isomorphisms is natural in each factor. Naturality in every factor also gives the isomorphism of hom ω-categories. ∎

**Theorem S (soundness of the kernel in 𝔖).** Fix a valuation of a kernel context in 𝔖 that respects the context's types and marks. Then every derivable judgement denotes a functor or cell with the boundary its type prescribes, and every marked derivable cell denotes a strictly invertible one.
*Proof.* By induction on the derivation.
- L-core and probe judgements: by the probes item above. Marked L-cells (the rules of `Gray/Marks`) denote strictly invertible cells, rule by rule:
  - (COH-inv): coherence-case cells denote identities (`Strict/Soundness`).
  - (OP-inv): composites of invertibles are invertible.
  - (INV-fac): κ_Θ sends a Gray cell with two or more factors of positive dimension to an identity, and one with a single such factor to that factor whiskered, which is invertible when the factor is.
  - (PS-fac): it has two positive-dimensional factors, so its image is an identity.
  - (INV-obj): only objects are involved, so its image is an identity.
  - (OBJ-k): the valuation sends a grpd_k object to one whose cells above k are invertible.
  - (MARK): a marked variable is valued as a strictly invertible cell.
  - The ps rules (OP-ps, INV⇒PS, PS*) are interpreted vacuously, as true of every cell. No inv conclusion depends on them.
- The corollas m, e^ℓ, e^r, p and pt: by the definitions above.
- Planar substitution: by composition of functors.
- (GB-cut_{ρ,n}). Let b̂ = glue(a, b) be b with its collar adjoined. Its boundary is r(u). Put c := r⁻¹(b̂), which has boundary u by Lemma S1, and ε := the identity on b̂ = r(c), which is invertible. In inv mode, b̂ is invertible, being a composite of invertibles, so c is invertible because r⁻¹ is an isomorphism of hom ω-categories (Lemma S1).
- (GB-dcut_{ρ,k}). The same with d := r⁻¹(glue(a^±, b)) and the identity as its comparison.

Admissibility closed under substitution then needs nothing further, since the denotation of an instance is the denotation of the template composed with the valuation. ∎

**Proposition 5L (strict half under L).** Interpret ⟦Γ⟧ as the data object F_s(Γ), the free strict ω-category on Γ. Under L the k-cells of Diag(Γ, C) are maps out of the unmarked Γ ⊗ Dᵏ, so Diag(Γ, C) is (⟦Γ⟧, ⟦Dᵏ⟧ ▸ C), the lax hom of 𝔖. LIFT holds as an isomorphism whenever F_s(Γ) ⊗ ν(λDᵏ) is free on Γ ⊗ Dᵏ. That holds for every Γ with an ordered globular presentation, pasting contexts included, since then F_s(Γ) = ν(λΓ) and λΓ ⊗ λDᵏ is ordered unital (`Strict/GlobBasis`, `Strict/TensorBasis`, `Strict/Lift`). For such Γ, if a closed cell t[η] → u[η] of dimension k + 1 is derivable, then F_s(Γ) has a (k + 1)-cell ⟦t⟧ → ⟦u⟧.
*Proof.* This is Theorem S applied to the closed derivation, with η the generic element of F_s(Γ). ∎

**Difference from P.** Under P (Prop. 5) a closed cell denotes an identity, so ⟦t⟧ = ⟦u⟧. Under L the ambient structure cells between elements are lax naturality cells of 𝔖 and need not be identities, so only existence of a cell follows. In F_s(Γ) = ν(λΓ) a (k + 1)-cell s → u has a top chain c ≥ 0 of (k + 1)-generators with ∂c = u − s on top chains.

**Corollary (non-collapse under L).** If Γ has no generator of dimension k + 1, then a closed cell t[η] → u[η] of dimension k + 1 is derivable only if ⟦t⟧ = ⟦u⟧. In particular no closed cell relates two distinct parallel top-dimensional generators.

**What is and is not machine-checked.** The L-core inputs are in Agda:
- soundness in ν(K(Θ)) (`Strict/Soundness`);
- ν(λΘ) = Free(Θ) (`Strict/PsGlob`);
- the tensor basis (`Strict/TensorBasis`);
- freeness on atoms (`Strict/Lift`).

Not in Agda:
- the Gray tensor and closures of *arbitrary* strict ω-categories (the repository has ν(K ⊗ L) for Steiner complexes only);
- κ_Θ;
- the induction of Theorem S over the biclosed kernel (`Gray/Biclosed`) for the L-core coh terms and the marking rules, which the Agda syntax does not have.

The induction for the biclosed fragment is in Agda, for every model of `Model.agda`, in two readings of inv: flat (`Soundness.agda`) and strictly invertible as above (`Inv/Soundness.agda`, 2026-12-16, for models carrying the cell ω-category structure `Inv/CellStr`, with c = r⁻¹(b̂) and ε the identity on b̂). The strict reading needs glue's collars at the gap of the glued level, which the checker now requires. A concrete model of the strict reading with non-identity invertible cells is `DiscModel` / `Inv/DiscCells`; the cell structure on 𝔖̂ is not yet in Agda, and for arbitrary valuations of the object variables it does not exist (`Inv/DayNoCells.no-cellstr`; ledger C5b′, repaired target: nerve-valued variables). The other items are the remaining formal steps (ledger C5b).

### 5.5 No reverse cells for directed biclosed instances (D7g): proved for generic contexts, in 𝔖

**The stated form was too strong.** The ledger phrased D7g as: a directed instance's reverse is not derivable unless σ(b) is invertible. That is false in general. If σ sends u⁻ and u⁺ to the same operation, which a non-invertible σ(b) allows (for example σ(b) a non-identity loop cell at k = 1 with equal faces), the identity on σ(u⁻) has the reverse type. The correct statements are the following.

**Theorem D7g.** For every row ρ, every gap and every k ≥ 1, in the generic context of (GB-dcut_{ρ,k}) no derivable term of the kernel, of any shape, has type u⁺ ⇒ u⁻ at H on ⟦Dᵏ⟧.
*Proof.* Choose the following valuation in 𝔖.
- Every object *variable* of the row's lists, except the output, ↦ 1.
- The output (Z, or C) ↦ G := ν(λDᵏ), as a data atom. The sort discipline allows this, since the output ranges over data formulas.
- The lists may also contain fixed representables ⟦Θ⟩ anywhere (in L, R, Φ, U, V or A, by the generic formula grammar), and these cannot be valued as 1. Let F be the tensor of all non-slot input factors under this valuation (when A is representable, first move it across with the closure bijection). F has an object, since every probe is nonempty. Let π : F ⊗ ν(λDᵏ) → ν(λDᵏ) be the projection that sends F to 1 (! ⊗ id, then the unit isomorphism).
- b ↦ e ∘ π, where e is the identity of G, the generic k-cell.
- u^± ↦ r⁻¹ of the faces of e ∘ π.
- a^± ↦ identities, which are invertible, and agree on the common boundary.

The valuation respects all types and marks. By Theorem S a derivable term of type u⁺ ⇒ u⁻ would denote a functor F ⊗ ν(λDᵏ) → G whose faces are those of e ∘ π, swapped. Restricting it along a point of every factor of F gives a k-cell of ν(λDᵏ) from t(e) to s(e). Its top chain is m·e with m ≥ 0, since e is the only k-generator, and it satisfies ∂(m·e) = s(e) − t(e) = −∂e. As ∂e ≠ 0, this forces m = −1, which is impossible. ∎

**Corollary D7g (instances).** Let σ be a kernel instance into Γ. The reverse of the directed goal is not derivable over Γ whenever some valuation of Γ in 𝔖 sends σ(u⁻) and σ(u⁺) to operations with no cell σ(u⁺) ⇒ σ(u⁻). Examples are the walking square, which is the reverse interchanger (`Strict/ReverseInterchanger`), and the four-cube pair 212321 / 123212 of r3 item 41, which has no cell in either direction. This is the specialization argument of the r3 answer, with 𝔖 as its model.
*Proof.* As above, composing the valuation of Γ with σ. ∎

**Scope.** The proofs rest on Theorem S, which holds at argument level and uses the cited Gray-tensor facts. The finite chain computations are elementary. The globe case is above, and the walking square is `Strict/ReverseInterchanger` in Agda. What is not done:
- an Agda interpretation of `Gray/Biclosed` in 𝔖, which needs Gray tensors of arbitrary strict ω-categories in Agda;
- the four-cube computation in Agda.

*Update 2026-11-22.* Both are now in Agda in the Day convolution instance 𝔖̂ (`archive/gray-model-formal-plan.md`, Status), which agrees with 𝔖 on representables: `Steiner/DayModel.dayModel`, and the computations `Steiner/WalkingSquare`, `Steiner/FourCube` in 𝒮. The criterion itself is `Soundness.no-term`. u and v are checked to be 2-cells in Agda. The syntactic link from an instance σ to these maps is not formalized (ledger D7g-link).

### 5.6 Remaining for C5

- (C5a) Weak half: blocked on E11.
- (C5b) Paper side done (§5.4). Formal side: Theorem S in Agda, together with κ_Θ and the Gray closures of arbitrary strict ω-categories.

---

## 6. Density (C9): answered negatively for disks; Θ is the right index

**Question** (`limits-representables.md` §5.1, `internal-hom.md` §5.5): is a transformation `F ⇒ G : B → C` determined by its components and naturality cells at the disks `Dⁿ → B`, for arbitrary B?

**Answer.**

1. **Uniqueness holds strictly.** In the strict model, `B ⊗ D¹` is generated as an ω-category by `x ⊗ 0`, `x ⊗ 1`, `x ⊗ I` for cells x of B (Steiner / Ara–Maltsiniotis description of the Gray tensor by elementary tensors), so a lax transformation is determined by its values at disks.
2. **Existence fails: the disks are not dense.** Counterexample, already 2-categorical: B = the walking composable pair `0 →f 1 →g 2` (with its composite `gf`), C any 2-category with a non-trivial 2-cell. Disk-indexed data assigns components α₀, α₁, α₂ and naturality cells α_f, α_g, α_{gf} independently. A lax transformation also requires `α_{gf}` to equal the pasting of α_f and α_g. Choosing α_{gf} different from that pasting gives disk-indexed data that is not a transformation. So the restriction map from transformations to disk-indexed data is injective but not surjective: the disks are not dense. The missing conditions are indexed by the pasting diagram `[2]`, not a disk.
3. **Pasting diagrams are dense.** Θ (Joyal's category of pasting diagrams, i.e. the ⟦P⟧ for P a pasting context) is dense in strict ω-categories (Berger's nerve theorem), and in (∞,ω)-categories by construction (Loubaton defines them as Θ-presheaves satisfying Segal and completeness conditions; for finite n, Rezk's Θₙ-spaces).

**Consequence for the design.** The right extensionality principle is: *a transformation `B → [D¹, C]` is the same as a coherent family of transformations out of the pasting-diagram elements `⟦P⟧ → B`*, i.e. B is the colimit of its Θ-elements. For representable `B = ⟦Θ⟧` this is the cylinder rule (cyl-Λ) of `internal-hom.md` §5.5a, already in the design. For arbitrary B it is an object-indexed colimit principle, which is F5. So the question C9 is closed; the remaining work (stating the Θ-density rule) moves to F5 as a test case.

---

## 6a. The limits-notes Agda targets C8 (3), (4), (6)

**C8(3): cone contexts over pasting-scheme diagrams.** Done by B5: `archive/agda/src/CaTTExp/Cones.agda` builds the specified cone `cone Γ` as a total function for every globular Γ (pasting schemes included) and `ConesExamples.agda` certifies it on D⁰–D⁴, loops, parallel pairs, the cospan and the composable pair (`specified-cones.md` §7). Over an arrow it gives `p_f : p_y → p_x ∗ f` up to a unit, which is Mikhail's Thm 3.3 orientation (`conventions.md` §5). It agrees with the collapsed cylinder: the cylinder `Γ↑Var(Γ)` of `Free/Cylinder.agda` with every x⁻ sent to the iterated identity on c.

**C8(4): orientation of `laxcolim(const 1)`.** Settled by Loubaton, Example 4.2.3.12 (already verified, `limits-representables.md` §10.3): `laxcolim_{A♭} 1 ≃ A` with no opposite, for every (∞,ω)-category A. The strict computation agrees: with the Leibniz formula of `conventions.md` §2, a generator a ⊗ i of A ⊗ D¹ has `∂^α(a ⊗ i) = (∂^α a ⊗ i) ∪ (a ⊗ ∂^{±α} i)`; in a lax cocone over the constant diagram at 1 the cells `a ⊗ 0` go to identities, so the cocone cell of a runs from the cocone cells of `∂⁻a` to those of `∂⁺a`, in every dimension. This settles the orientation on paper (by citation and this computation).

*Agda strict-model check (META, `archive/agda/src/CaTTExp/Strict/LaxColimPoint.agda`).* For **every** globular presentation Γ (generators with a source and target one dimension down), at the level of Steiner complexes with the Leibniz signs of `conventions.md` §2:
- `lax`: the collapse q : λΓ ⊗ λD¹ → Σ_{⊥,⊤}λΓ, which sends the objects x ⊗ 0 to ⊥, the objects x ⊗ 1 to ⊤, the end cells b ⊗ 0, b ⊗ 1 of positive dimension to 0, and a ⊗ i to Σa, sends the positive and the negative boundary of every surviving basis element to those of its image, and identifies the two boundaries of every killed one. So it is a map of augmented directed complexes onto the suspension of Γ **with no dual**: the cocone cell of a runs from that of ∂⁻a to that of ∂⁺a in every dimension.
- `oplax`: the same collapse of D¹ ⊗ Γ lands in the suspension of the total dual Γ°.
- `q-onto`, `q-bot`, `q-top`, `q-kill`, `q-inj`: q kills exactly the positive-dimensional end cells, collapses each end's objects to one point, and is a bijection from the cells a ⊗ i onto the cells Σa.
- Examples by evaluation: D¹, D², the loop and the composable pair.

So lax cocones from const 1 to c are Γ-shaped families in Hom(1, c), with Γ's own orientation, i.e. laxcolim(const 1) ≅ Free(Γ), as Loubaton's Ex. 4.2.3.12 says.

What is cited rather than formalised is the passage from complexes to strict ω-categories, for loop-free Γ: ν(λΓ) ≅ Free(Γ), ν(λΓ ⊗ λD¹) ≅ ν(λΓ) ⊗ D¹ (AM §A.16), and that ν(λΓ ⊗ λD¹) is presented by its atoms (Steiner 2004, Thms 5.6, 6.1), so collapsing atoms is computed on their chains. For the loop, λΓ is not loop-free and only the chain-level statement is checked; the ω-categorical statement there rests on Loubaton.

**C8(6): cells over a graph are determined by their path.** This is F2: the canonical lift to the chain Θ_k (placing each edge occurrence at its position along the path, so repeated edges are handled) is proved on paper in `ordinary-math.md` §3 and implemented as a certified tactic in `archive/agda/src/CaTTExp/GraphFiller.agda`, with examples (loops traversed several times, cells in dimensions 2–4, a two-object graph, negative checks) in `GraphFillerExamples.agda`. An independent implementation in this thread agreed on overlapping examples (loop three times, path f·g·f) and was dropped as a duplicate. What remains is totality in Agda, which is F2a.

## 7. Machine-checked parts

Under `archive/agda/src/CaTTExp/Free/`, typechecked locally with Agda 2.6.3 (`--safe`, plus `--guardedness` for `Reflect`); no postulates. *Status:* `Reflect`, `Builders`, `Cylinder`, `LeftUnitorDepth2` reviewed and merged (PR #28). `A2toA1` and `AssociatorDepth2` submitted for review.

- `Reflect.agda` (C4): Theorem 1 (`reflect`) and Corollary 1 (`lift-inv`) of §1, by guarded corecursion, for an abstract tower of hom-sets with composition, identities and whiskering. The hypotheses I1, I2 and I4 are record arguments; I3 is derived (`conn-inv`). A terminal-tower instance shows the hypotheses are jointly satisfiable.
- `Builders.agda`: unbiased composites over Batanin trees, binary composites and whiskerings `u ∗ₖ v` of any dimensions, identities, and `certify`, which turns a successful run of the certified checker into a typing derivation at typechecking time.
- `Cylinder.agda` (C3, C7): `cyl Γ = Γ↑Var(Γ)` for globular contexts, as a function on syntax. Certified well formed for D⁰, D¹ (the lax square), D², the composable pair, the loop and a 2-loop. Lemma 2 checked by `refl` on the loop, the 2-loop and the composable pair, comparing the whole extension (x⁻, x⁺, x↑) with the disc cylinder's pulled back along τ_A↑; the general statement is proved on paper in §2.1 only.
- `LeftUnitorDepth2.agda` (C7, C1): the depth-2 naturality 3-cell of the left unitor (`naturality-arbitrary-depth.md` §6), built by the sliding argument and certified: `K-λ-wf : Sq ⊢tm K-λ ∶ L → R`. Also certified: the depth-1 naturality term `K_comp` for binary composition, and ι for identities. Negative checks show the cell has the claimed direction and is not a single coherence over the lax square.
- `A2toA1.agda` (C7): LIFT-equivalences compose (`Equiv-∘`, guarded corecursion, with "functors preserve invertibles" as a record argument); A1's LIFT for every context from A2's, by induction (`A1-lift`), under the hypotheses listed in §3.
- `AssociatorDepth2.agda` (C7, C1/C1b): the depth-2 naturality 3-cell of the associator over three arrows with every variable selected, built by the sliding argument (distribute; slide f↑, g↑, h↑ by naturality of the associator in its top argument; compare four segments along single paths of the ladder, the last being the pentagon). Every coherence it uses is certified at typecheck time in its own pasting context. The assembled cell has about 3.6·10⁵ syntax nodes, which exhausts Agda's typecheck-time normaliser, so it is certified by the compiled checker (author's run; trusts MAlonzo/GHC; not reproduced in review): the same checker run compiled (`tools/run/RunAssoc.agda`, with a negative and a consistency control). The existence of this cell is corroborated independently by the ladder construction's typecheck-time certification (`archive/agda/src/CaTTExp/Generated/AssociatorNaturality.agda`).

## References

- Ara, Lucas, *The folk model category structure on strict ω-categories is monoidal*, arXiv 1909.13564.
- Benjamin, Markakis, *Invertible cells in ω-categories*, arXiv 2406.12127.
- Benjamin, Markakis, Sarti, *CaTT contexts are finite computads*, arXiv 2405.00398.
- Benjamin, Markakis, Offord, Sarti, Vicary, *Naturality for higher-dimensional path types*, arXiv 2501.11620.
- Berger, *A cellular nerve for higher categories*, Adv. Math. 2002.
- Campion, *The Gray tensor product of (∞,n)-categories*, arXiv 2311.00205.
- Dean, Finster, Markakis, Reutter, Vicary, *Computads for weak ω-categories as an inductive type*, Adv. Math. 2024.
- Fujii, Hoshino, Maehara, *Weakly invertible cells in a weak ω-category*, arXiv 2303.14907.
- Fujii, Hoshino, Maehara, *ω-weak equivalences between weak ω-categories*, arXiv 2406.13240.
- Fujii, Hoshino, Maehara, *ω-equifibrations between strict and weak ω-categories*, arXiv 2511.09849.
- Al-Agl, Brown, Steiner, *Multiple categories: the equivalence of a globular and a cubical approach*, Adv. Math. 170 (2002).
- Ara, Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, arXiv 1607.00668.
- Crans, *On combinatorial models for higher dimensional homotopies*, PhD thesis, Utrecht, 1995.
- Lafont, Métayer, Worytkiewicz, *A folk model structure on omega-cat*, Adv. Math. 2010.
- Loubaton, arXiv 2307.11931 and 2406.05425.
- Ozornova, Rovelli, *The complicial model of (∞,ω)-categories*, arXiv 2207.08504.
- Steiner, *Omega-categories and chain complexes*, Homology Homotopy Appl. 6 (2004).
