# Independent check of spec §9.0 over uniform L, and dcoh_S at non-`ord` targets (ledger S60)

*Thread "Check the ch 9 uniform-L audit", 2026-12-16. Independent reviewer of the claims spec §9.0 marked "this audit" (PR 922), checked against the spec and the notes, not against the audit's own reasoning; plus S60(a). Spec chapters 2, 3, 5, 8, 9 as of commit 11e1292.*

## 0. Summary

| Claim (spec §9.0) | Verdict | What changes |
|---|---|---|
| Lemma 9.0 (P derivations whose heads have `ord` ∧ `grpd_2` objects translate to uniform L) | **correct for non-degenerate heads; one open step** | The translation of Theorem 3.5.2 may use heads whose substitution sends a hom-target object of the head to the source object a₀ of the enclosing head (through identity 1-cells). Such a head needs a mark on a₀, which the hypothesis does not give, and a₀ is usually the generic domain W. Filed as S60(c). The gloss "derivations landing in `trunc` ≤ 1 objects" must say *every* object a₁, …, aₙ of every head, not only the final target. |
| lax = pseudo over a groupoid base | **correct; the argument given covers only level 1** | The one-dimensional argument (naturality cell at an invertible arrow) does not reach the higher mixed cells of Dᵏ ⊗ Y. The right citation is `notes/vestigial-review.md` Proposition 9.3 (κ_{A,W} is an equivalence when A or W is an ∞-groupoid), and in the kernel the gap-mark source clause (§9.6, chapter 8 §8.1). At the level of single Gray cells the uniform rule (INV-fac_V) does not suffice (its condition (1) fails for two factors of dimension ≥ 2). |
| "This covers Lemma G0" | **conclusion correct, reason wrong** | G0 is about the cocartesian structure on an arbitrary E → B. Its cells are E's, not cells over the groupoid. G0 holds over L by explicit lax adjunction data (§2.2 below), whose counit is lax natural with the square's own cell as naturality cell. The note's sketch ("maps 1_e → τ are determined by their first component") is false for the lax cotensor; repaired in `universe-free-principles.md` §3.4. |
| T-coprod over L | **correct** | "factors through one summand" should be "splits as a coproduct of cells into A and into B". |
| EX over L | **correct, by a stronger argument** | Step 3 uses only interchange-free (H1) heads and (T-fill), so it holds over uniform L without Lemma 9.0 and its open step. |
| §9.8: dcoh_S for `ord` B | **correct** | — |
| S60(a): dcoh_S for non-`ord` B | **answered in part (§3)** | n ≤ 1: every admissible S, every B, no marks; but support no longer determines the cell. n ≥ 2: existence depends on (u, v), not only on S, already at A = [4], n = 2, S = ∅; `iord` repairs that instance, `split` does not. General necessary and sufficient conditions given; the exact criterion between them is an inhabitation question of the S11 kind. |

## 1. Lemma 9.0

**Statement checked.** A P derivation whose coherence heads have objects a₁, …, aₙ (after substitution) all `ord` and `grpd_2` is a uniform-L derivation up to invertible cells.

**What holds.** Theorem 3.5.2 translates CaTT into L⁺, two-tier L with every variable of hd ≥ 1 marked ps. `notes/invertibility-markings.md` §3.2 states L⁺ equivalently as two-tier L with "every mixed Gray cell is inv" in place of (PS-fac) and (INV-fac). So the ps marks enter only through mixed-cell invertibility; ps judgments are consumed only by (PS-fac) and (OP-ps). A mixed Gray cell g = x₁ ⊗ … ⊗ x_m has at least two factors of hd ≥ 1, so hd(g) ≥ 2, and its 0-target is the target of its last factor. If that object is `grpd_2`, (OBJ-k) makes g[γ] inv. Inverses then come from (DES). Acceptance: (COH-ord) accepts on SC_𝔉 exactly when every hom-target object of the head is `ord`, and its marks are the two-tier rules, (OBJ-k) and (DES) included (spec §3.6). Cells of hd 1 are never mixed, so their inv derivations in L⁺ do not use ps. Given SSC, the argument goes through for every head whose hom-target objects are among the P heads' a₁, …, aₙ.

**The open step (S60(c)).** The translation of a P head coh_{Δ,A}[σ] is an L⁺ term over Δ, and the r5 contractibility result (P → T a trivial fibration on every hom of every pasting context) produces joining terms from arbitrary L⁺ syntax over Δ. That syntax includes heads coh_{Δ′}[σ′] whose substitution sends an initial segment b₀, …, b_j (j ≥ 1) of Δ′'s objects to a₀, with the 1-cells between them sent to identities on a₀. Such a head is accepted in two-tier L, which reads no marks. (COH-ord) needs b₁, …, b_j marked `ord`, i.e. a₀ `ord`. (COH-ord⁺) does not help: the component {b₀, …, b_j} of the inv-edge graph contains no `ord` object. The free-model r4 remark that a component {a₀} without `ord` is harmless applies to a single object, not to b₁, …, b_j, whose homs have generators in F(Δ′). In the uses of chapter 9, a₀ is the generic domain W of a cell W ⊗ Dᵏ → C, which carries no mark. So Lemma 9.0 as stated needs one of:
1. a proof that the joining terms can be chosen without such degenerate heads (contractibility of the non-degenerate sub-syntax), or
2. a reduction lemma in uniform L: a degenerate head is connected by an invertible term to a head over the collapsed context (Δ′ with the summands in the initial segment removed), with identities in the type, using that V is strictly unital, or
3. a counterexample, in which case Lemma 9.0 holds only with a₀ also marked (which is spec §3.6's "every object variable `ord`").

With a₀ also marked `ord` ∧ `grpd_2`, Lemma 9.0 holds as argued (it is then §3.6's "`ord` everywhere is two-tier L" plus (OBJ-k)). Status: **sketch, with the open step S60(c)**.

**The gloss.** "P and uniform L agree on derivations landing in objects with `trunc n`, n ≤ 1" is too loose: every hom-target object of every head must be marked, not only the final target. A composite W → Y → C with C a set and Y arbitrary has a head with a₁ = Y. (OBJ-k) is applied to g[γ] at the 0-target of g, which can be an intermediate object.

## 2. Families over a groupoid base

### 2.1 lax = pseudo

The audit argues: a lax transformation's naturality cell at an invertible arrow g is invertible, built from its cell at g⁻¹ and the unit and composition cells. That is the standard 2-categorical fact and settles level 1. For a base Y with `Y grpd_1` (an ∞-groupoid) a lax transfor is a map Dᵏ ⊗ Y → C (or Y ⊗ Dᵏ). It also has mixed cells of Dᵏ's cells against Y's higher cells, which the level-1 argument does not reach. The general statement is `notes/vestigial-review.md` **Proposition 9.3** (proved): in Cat_ω, κ_{A,W} : A ⊗ W → A × W is an equivalence whenever A or W is an ∞-groupoid. So lax and pseudo readings of maps out of Y ⊗ Dᵏ and Dᵏ ⊗ Y coincide at every level. In the kernel this is available as the **source clause** of the gap mark (spec §9.6, chapter 8 §8.1): `Y grpd_1` gives mix(Y|W), and (×-out) identifies the multimaps with maps out of Y × W.

The cell-level mark rules do not give this by themselves over uniform L. (INV-fac_V) applies to a binary Gray cell of a Y-cell y (inv by (OBJ-k), since `grpd_1`) against a transfor cell m only when no node on the path from y to the root has two children of dimension ≥ 2. So a 2-cell of Y against a modification is not covered. This does not affect the claim. It means the reason is the source clause, not (INV-fac_V).

### 2.2 Lemma G0 over L

Lemma G0 (every map p : E → B into a groupoid is cocartesian) concerns the cells of E, which is arbitrary. The groupoid-base remark does not reach them, so G0 needs its own check.

*The note's sketch fails for the lax cotensor.* It says maps 1_e → τ in [⟦D¹⟧, E] are determined by their first component. In the lax cotensor a map 1_e → τ (τ : e′ → e″) is a triple (u : e → e′, v : e → e″, a cell between u ; τ and v). The fibre over u is a (co)slice of Hom(e, e″) at u ; τ. It has an initial (or terminal) object but is not contractible. So the hom-level bijection fails.

*G0 holds anyway, by explicit lax adjunction data.* Fix the convention that maps W → [⟦D¹⟧, E] are maps W ⊗ ⟦D¹⟧ → E (the cotensor variable last, as in the spec's W ⊗ Dᵏ). A 1-cell θ : τ → σ of the cotensor is then a map D¹ ⊗ D¹ → E with the cell direction first. Read through the interchanger χ_{α,β} : (f◁β);(α▷g′) → (α▷g);(f′◁β) of spec §2.3 example (a), its square cell is α_θ : τ ; v ⇒ u ; σ. This is the orientation for which the fibre of [⟦D¹⟧, E] → E × E over (a, b) is Hom_E(a, b) itself, as the spec's Notation paragraph says.
- ℓ(e, f) := 1_e, and r(τ) := (dom τ, pτ).
- Unit η_{(e,f)} := (1_e, f⁻¹) : (e, f) → (e, 1_{pe}) = rℓ(e, f). It is invertible since f is (B a groupoid). Its naturality cells are cells of B, which are all invertible, so either orientation exists.
- Counit ε := ev ∘ ([⟦D¹⟧, E] ⊗ m), where m : D¹_s ⊗ D¹_c → D¹ is the connection (m(0, c) = 0, m(1, c) = c). m exists in the Gray tensor because the generating square goes to an identity. So ε_τ = (1_{e′}, τ, id) : 1_{e′} → τ, and ε is a lax transfor ℓr ⇒ 1. Its naturality cell at θ = (u, v, α_θ), from ε_τ ; θ = (u, τ;v, α_θ) to ℓr(θ) ; ε_σ = (u, u;σ, id), has components (id_u, α_θ). It is the square's own cell, in the lax direction.
- Triangle identities: ε ℓ ∘ ℓ η is the identity on the nose up to the unit cells. r ε ∘ η r at τ is (1, (pτ)⁻¹ ; pτ), which is invertible because B is a groupoid.

So G0 holds over uniform L (sketch). The counit's naturality cell is α_θ, which is not invertible in general, so ε is lax and not pseudo. **Remark (argued):** under P, where cells between maps are pseudo, ε would need α_θ invertible. Read with the lax cotensor of the Notation paragraph, "cocartesian fibration" under P therefore already fails for E → ⊤ when E has non-invertible 2-cells. The definition is native to L. This does not concern the kernel, but the §9.0 row should not say G0 holds "as under P".

### 2.3 Prop. U, T-coprod

Prop. U uses DESC₀ and DESC-univ along a coproduct (discrete index): Desc^μ over a discrete Γ has no positive-dimensional variables, so its Gray cylinder is a family of object cylinders and the lax/pseudo distinction does not arise. Step 2 makes 2 := ⊤ ⊔ ⊤ a groupoid (also (O-colim) with no positive-dimensional variables), and G0 applies (§2.2). Step 3 is DESC-univ again. All of this holds over uniform L.

T-coprod: a level-k cell u : s → t into A ⊔ B, read as W ⊗ Dᵏ → A ⊔ B, does not factor through one summand. It splits. − ⊗ Dᵏ is a left adjoint (the lax cotensor is its right adjoint), so it preserves the coproduct W ≃ W_A ⊔ W_B that U-⊔ gives for s. By disjointness, the pieces of U-⊔ for u are W_A ⊗ Dᵏ → A and W_B ⊗ Dᵏ → B. For k ≥ 1, p ∘ u is a cell into the set 2, so it is invertible (T-inv), and s and t induce the same splitting up to invertible cells. Fillers for parallel cells are obtained piecewise from `A trunc n` and `B trunc n`, which are stated for exactly these lax cells, and glued. So T-coprod holds over uniform L. The only change is the wording.

### 2.4 EX

Steps 1–2 glue over the bases X × X, X × R and X × coeq(r₀, r₁). These are groupoids: (O-colim) at a pseudo coequaliser of sets. X × − preserves colimits because F8 is derived at every pair (§9.6), so X × − has the right adjoint X\ᵐ−. DESC-tr is a clause, sound in Cat_ω.

Step 3 needs no Lemma 9.0. It builds X ×_Q X → R by a cocartesian lift in P′ → X × Q along (1_x, γ). The data are an object of the comma built by pairing, and the lift is ℓ applied to it. The comparison with the canonical map uses maps over X × X between two monos. Every cell involved is a whiskering of one cell by maps, a vertical composite, or a filler from (T-fill) in the sets X × X, R and Q. Whiskerings and vertical composites are interchange-free heads (spec §5.0, H1: F_V = 𝔉 = ν on them), accepted in every core with no marks. (T-fill) is a kernel former, not a coherence head. So EX holds over uniform L (sketch), independently of S60(c).

## 3. dcoh_S at non-`ord` targets (S60(a))

**Setting.** A^lax lives in one hom 𝒦(X, B). Its n-simplices are cells of hom-dimension n there, and every interchange among them is inner (cut ≥ 1 in 𝒦). With B `ord`, (COH-ord) makes every head two-tier, which inside one hom is Finster–Mimram's rule. A^lax is strong Steiner, so RC applies and the support criterion holds verbatim. This confirms the §9.8 row.

Let B carry equational marks μ without `ord` (none, or some `split_F`), possibly `iord`.

**Proposition A (n ≤ 1, every B, no marks).** For parallel 1-terms u, v and every admissible set S of 2-simplices, dcoh_S(u, v) exists. *Proof.* S is the support of a cell of c_∞N(A) ≅ νΛ(A), and Λ(A) is loop-free Steiner, so the cell has a layering: σ₁, …, σ_m ∈ S, each whiskered by 1-cells. A whiskering of one 2-simplex by 1-cells has a single cell of dimension ≥ 2, so no interchange occurs (F_V = ν on its context). A vertical composite of 2-cells along a 1-cell is a vertical chain of globes. The boundaries u, src(layer₁), tgt(layer_i), src(layer_{i+1}), tgt(layer_m), v are 1-terms with equal flattened paths, so they are joined by RC(1) chain coherences, which need no marks. ∎

**But support no longer determines the cell.** Take A = [4], with 2-simplices 012 and 234 composable along the vertex 2, and S = {012, 234}. The two layerings λ = (012 ▷ f₂₃f₃₄) ; (f₀₂ ◁ 234) and λ′ = (f₀₁f₁₂ ◁ 234) ; (012 ▷ f₂₄) both have support S. They are distinct cells of B. They are joined by the elementary inner interchanger, which is accepted in every core (spec §2.3 example (c), placed in 𝒦(X, B)) and is invertible iff B is `iord` (by (ORD)). Without `iord` there is only a directed cell between them.

**Proposition B (n = 2: existence depends on (u, v), not only on S).** In the same A = [4], let u, u′ be the 2-terms λ, λ′ above and S = ∅ (admissible, since w₂(u) = w₂(u′) = 012 + 234). Then:
- dcoh_∅ in the direction of the elementary interchanger exists in every core;
- dcoh_∅ in the reverse direction exists iff B is `iord` (it is then χ⁻ˡ, by (ORD) and (DES)), for a generic oplax functor. `split_F` marks do not help, and (INN-fac_S) needs an inv input, which a generic functor does not supply.

*Proof of "only if".* Suppose t is a term of the reverse type with support ∅. Interpret it in the free (V + Split(μ))-algebra on A^lax suspended into the hom, a model of the marks without inverses (spec §2.3, Semantics: every admissible algebra satisfying the marks). The image is a cell between the images of the two layerings that uses no 3-generator. Every step of such a cell preserves the multiset of 2-generators, so it lies in the free algebra on the pasting diagram of 012 ∗₀ 234. There, requirement 3 forbids the reverse of an elementary interchanger, and V + Split(μ) is admissible (spec §2.3), so requirement 3 holds for it too. ∎

So the support criterion's existence clause fails at non-`ord` targets already at n = 2, and the obstruction is the direction of inner interchange.

**Proposition C (small shapes).** For A = [n] with n ≤ 3, every term over A^lax is interchange-free: two juxtaposed cells of dimension ≥ 2 along a 0-cell need a chain of four composable non-identity arrows, and O₃ has a single 3-simplex. So every admissible dcoh_S exists in every core. (Argued; [4] is the first failure, by Proposition B.)

**General conditions (n ≥ 2).**
- *Necessary:* a cell ⟦u⟧ → ⟦v⟧ in the free (V + Split(μ))-algebra on A^lax, with inverses of inner letters adjoined when B is `iord`, whose top generators are exactly S. This follows from soundness in that algebra.
- *Sufficient:* a layering σ₁, …, σ_m of S such that each connecting pair (u, src λ₁), (tgt λ_i, src λ_{i+1}), (tgt λ_m, v) is joined by one accepted head over the pasting context of its endpoints. Inside one hom an accepted head is the same as F(Δ, μ)-reachability, since an inner path projects to an identity with full support. With `iord`, the inverses of inner coherences can also be used.
- *Between them* lies the question whether every cell of the free algebra between term images is realised by a term. On pasting contexts this is the inhabitation question S11: Lemma F is false from degree 6, and inhabitation of formable types is open. On A^lax, which is not a pasting context, it is open as well.
- *`iord` without `split` is not enough in general (argued):* the inner strip (spec §2.3 example (b)), placed in A^lax (e.g. A = [5], A₁ = 012 ▷ f₂₃, A₂ = 023, B = 345) gives two 3-terms with S = ∅ that are unconnected in the ℤ-tag model of E13 even with every inner letter inverted.

**Consequence for the spec.** Over uniform L, dcoh_S must be stated as a term whose existence is decided head by head, with S part of the data and also the layering. The support criterion is the `ord` case. The decision procedure of §9.8 ("a finite 0/1 linear system decides whether dcoh_S exists") is correct only for `ord` B, and for n ≤ 1 or A = [n], n ≤ 3, at any B.

## 4. Open items left

- **S60(c)** Lemma 9.0's degenerate heads (§1). Owner: this thread, until it is handed off.
- **S60(a′)** The exact criterion for dcoh_S at non-`ord` B, between the necessary and sufficient conditions of §3. It reduces to inhabitation (S11) on A^lax.
