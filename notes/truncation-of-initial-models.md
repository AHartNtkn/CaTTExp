# Truncation of initial models, derived

*Thread "Verify coherence for homwise Steiner diagrams", 2026-12-22. Ledger S82, S74(b). By hand, argument level, except Lemma F and its use for groupoids, which are machine-checked (`archive/agda/src/CaTTExp/Descent/TInitDerived.agda`, `--safe --without-K`). Independently checked twice: CORRECT WITH ONE FIX (marked operations into capped sorts, §1), applied (`archive/reviews/truncation-of-initial-models-check-2026-12-22.md`, `archive/reviews/truncation-of-initial-models-steps-2-3-and-3-4-check-2026-12-22.md`).*

## 0. Result

(T-init) asserted that μΔ is `trunc n` when Δ meets a list of syntactic conditions. The list was wrong three times in one day (`t-init-inv-operations.md`). It is not needed as a rule.

- **(T-init) is a lemma** for the signatures of §1. They include ℕ, ℤ, lists, trees, nested types such as rose trees, coproducts, and free groups. The filler and the `grpd` datum are computed from INIT, DESC over ⊤ ⊔ ⊤, chapter 8's closure, the core (spec §6.9, derived), (GRPD-intro), Lemma V of `groupoid-core.md` §1.30 and the data of the parameters (§§2–4). *SUB is no longer a rule (spec PR 2294); the uses it had here are replaced as marked in §4(d) and §5, and nothing else in §§1–4 used it.* Parameters may be directed.
- The proof needs neither Lemma W of `trunc-definable.md` §7.2 nor any encode–decode, and it does not use that ℕ is a set. ℕ is an instance.
- The conditions of §1 are hypotheses of a lemma. An error in them can make the lemma fail to produce a term. It can no longer make the kernel accept a false mark, once the kernel checks the computed term instead of reading the conditions (§6).
- **Dropped from the rule:** `inv` operations with several inputs. The surviving cases (n = 0, or a single such operation) are true in the semantics (`t-init-inv-operations.md` §2), but I have no derivation and found no use. ℤ and free groups only need `inv` operations X → X. To get a truncated initial model for a dropped signature, declare X : ⋆^{≤n}.
- **(O-pd) is not derived.** Its condition has no exclusions and involves no user signature (§5).

## 1. The signatures

Fix n ≥ 0. Count every sort of a nested μΔ′ as a sort of Δ, so Δ has a finite list of sorts X₁, …, X_m.

    S ::= X_i  |  A  (A a parameter with trunc n)  |  ∅  |  S ⊔ S  |  ⊤  |  S × S  |  μΔ′

All sorts are unbased. Each sort X_i has one of two forms.
- **Capped:** X_i carries ⋆^{≤m} with m ≤ n. Its operations and cells are arbitrary, except that an operation marked `inv` or `grpd_k` may not mention a free sort in its source.
- **Free:** every operation into X_i is either S → X_i with S from the grammar, or X_i → X_i marked `inv` (by bi-invertibility data). These are its only marked operations, and there are no other cell variables into it. X_i may carry an object mark. If the mark is `grpd_k` with k ≤ n, or `linv_p`, then every parameter and every capped sort that X_i depends on, directly or through other sorts, carries the same mark.

Since dependence is followed through all sorts, a nested source needs no clause of its own: in Δ = (X : ⋆^{grpd_1}, x, e : List(A × X) → X) the parameter A is one that X depends on.

*Why marked operations into capped sorts are limited* (the independent check's counterexample, n = 1). Take Δ = (Q : ⋆^{≤0}, P : ⋆, i : A → P, p : P → Q marked `grpd_1`), with A a finite category whose classifying space is S². The mark on p forces P to be `grpd_1`, although P carries no mark, so P = S².

**Theorem T.** For such Δ every μΔ_i is `trunc n`, by a term computed from Δ.

## 2. Lemma F: endomorphisms of a fixed point with a height

Take first one free sort, no marks and no `inv` operations. Distributing × over ⊔ (U-⊔), write S(Y) = ∐_j A_j × Y^{k_j}, a finite coproduct of finite products.

**Lemma F.** Let a : S(L) → L be `inv`. Let ht : L → ℕ satisfy ht ∘ a ≅ max_i (1 + ht(l_i)) at each operation, where the maximum of the empty family is 0, so that a constant has height 0. Let h : L → L satisfy h ∘ a ≅ a ∘ S(h). Then h ≅ 1_L.

*Proof.* Let Y := L ⊔ ⊤ and write ⊥ for the second summand. Extend a to a_⊥ : S(Y) → Y, equal to a when all arguments lie in L and to ⊥ otherwise. This uses only (U-⊔).
1. *The step.* Φ : L\Y → L\Y is the transpose of
   L ⊗ (L\Y) ≃ ∐_j (A_j × L^{k_j}) ⊗ (L\Y) → ∐_j A_j × (L ⊗ (L\Y))^{k_j} → ∐_j A_j × Y^{k_j} → Y.
   The first map is a⁻¹ and ⊗ preserving coproducts. The second is made of projections, with (L\Y) → ⊤ at A_j. The third is evaluation. So Φ(f) = a_⊥ ∘ S(f) ∘ a⁻¹.
2. *Recursion.* INIT for ℕ gives r : ℕ → L\Y with r(0) ≅ ⊥ and r ∘ s ≅ Φ ∘ r.
3. *A second solution.* Let lt : ℕ × ℕ → ⊤ ⊔ ⊤ be the strict order, by recursion. ℕ is `grpd_1` by (O-init-g), so the canonical comparison L ⊗ ℕ → L × ℕ is an equivalence (§9.6, source clause). It is natural in L and is also an equivalence at each A_j × L^{k_j}, so the transpose of the q_h below satisfies the recursion of Φ as soon as q_h does. Split L × ℕ along lt(ht(l), m). Let q_h(l, m) be h(l) in L where the value is true, and ⊥ where it is false. Then q_h(–, 0) ≅ ⊥, since lt(–, 0) is false. And q_h(–, s m) ≅ Φ(q_h(–, m)): at l = a(x, l₁, …, l_k), lt(ht(l), s m) is the conjunction of the lt(ht(l_i), m). When it holds, both sides are a(x, h(l₁), …, h(l_k)), by the hypothesis on h. When it fails, both are ⊥. The facts about lt and max are cells between maps into ⊤ ⊔ ⊤, by uniqueness in INIT.
4. *Uniqueness.* INIT-J2 for ℕ gives r ≅ q_h. The definition of r does not mention h. The identity satisfies the same hypotheses, so q_h ≅ r ≅ q_1.
5. *Diagonal.* Restrict along (1, s ∘ ht) : L → L × ℕ. There lt(ht(l), s(ht(l))) is true, so in_L ∘ h ≅ in_L. Coproduct inclusions are full and mono (Prop. U), so h ≅ 1. ∎

For several sorts, use ∏_i L_i\Y_i in place of L\Y. Nothing else changes.

**[agda]** `LemmaF.lemma-F`, for every finitary polynomial S. There steps 2–4 are one induction on m.

## 3. The filler

Let X := μΔ, and let P(C) := P_{n+2}(C) be the limit of parallel pairs (u, v) of (n+1)-cells of C. Let h_C : P(C) → P(C) be (u, v) ↦ (u, u). It is natural in C.

1. *P(X) is a fixed point.* P preserves finite products. It preserves coproducts: a cell W ⊗ Dᵏ → A ⊔ B splits along a splitting of W (spec §9.0, row T-coprod), and u and v share their endpoints because n + 1 ≥ 1. With X ≃ S(X) (Lambek),
   P(X) ≃ S_P(P(X)),   S_P(Y) := ∐_j P(A_j) × Y^{k_j}.
2. *h_X commutes with it.* By naturality h_X acts on S_P(P(X)) as h_{A_j} on P(A_j) and h_X on the other factors. Here h_{A_j} ≅ 1, by the cell (1, fill_{A_j}) : (u, u) → (u, v). So h_X satisfies the hypothesis of Lemma F for S_P.
3. *Height.* Let ht : P(X) → X → ℕ be the 0-source of u, followed by the height of X, which is defined by INIT. It satisfies the recursion because the 0-source is natural.
4. *Conclusion.* Lemma F gives an `inv` cell h_X ≅ 1 on P(X), that is, a family of invertible cells (u, u) ≅ (u, v). Let φ be its component on the common boundary. Write φ_a and φ_b for its source and target paddings. The components at u and at v are invertible cells α : u;φ_b ⇛ φ_a;u and β : u;φ_b ⇛ φ_a;v, so α⁻¹;β : φ_a;u ⇛ φ_a;v is invertible. Conjugation by the invertible boundary family φ is fully faithful (the lid lemma, `grpd-datum.md` §4.1 (b)). So α⁻¹;β comes from an `inv` cell fill_X : u₀ → v₀.

The `grpd_{n+1}` datum is (O-init-g) at k = n + 1, with coproduct sources by S78(a4). The parameters carry `grpd_{n+1}` by their telescopes. Together these are the datum `trunc n`. ∎

**[agda]** `Null.X-null` is this argument for groupoids. P(C) is replaced by maps K → C from a pointed type, and "(u, u) ≅ (u, v)" by "every map is constant". If the parameters and the set of operations are K-null, so is the initial algebra. At K = S^{n+1} this is n-truncation. Function extensionality is a hypothesis. The directed P, several sorts, and step 4's cancellation are not encoded.

## 4. Reductions to §3

`trunc n` data transport along equivalences, since P(C) ≃ P(D) when C ≃ D. So each step only needs an equivalence.

**(a) Nested sources.** Let e : S(X, μΔ′(X)) → X. Let (X, Y) be the initial model of the context with sorts X, Y, the operations of Δ′ into Y, and e : S(X, Y) → X. Then Y ≃ μΔ′(X), and X is the initial model of Δ.
- Put M := μΔ′(X), with rec : M → Y. Then (X, M) with e ∘ S(1, rec) is a model, and (1, rec) is a model map to (X, Y). Initiality gives (f, g) : (X, Y) → (X, M) with (1, rec) ∘ (f, g) ≅ 1. So f ≅ 1 and rec ∘ g ≅ 1. After f ≅ 1, g is a map of Δ′-models over X, so g ∘ rec ≅ 1_M.
- A Δ-model Z gives the model (Z, μΔ′(Z)), so there is a Δ-map X → Z. A Δ-map X → Z induces a map on μΔ′(–), so uniqueness holds.

**(b) Capped sorts.** Let Q be the capped sorts and P the free ones. For fixed Q let G(Q) be the initial model of the free part, with Q as parameters. As in (a), using rec : G(Q) → P in the sources of the capped operations, the capped part is the initial model Q₀ of its own operations with G(Q) for the free sorts, and the free part is G(Q₀). Composing with rec keeps the marks on cells. It need not keep a mark on an operation, which is why §1 excludes marked operations with a free sort in the source. Q₀ carries its mark by (O-init), hence `trunc n` by (T-cum). So G(Q₀) has only free sorts, with Q₀ an extra parameter.

**(c) `inv` operations X → X.** Let a free sort have k operations s_1, …, s_k marked `inv`, and let S collect its other sources. Let F_k be the set of reduced words in s_i^{±1}. It is polynomial, with a sort W and, for each letter ℓ, a sort W_ℓ of words that do not begin with ℓ: the empty word goes to each sort, and for a letter m the map w ↦ m·w goes from W_{m̄} to W and to every W_ℓ with ℓ ≠ m. So F_k is `trunc 0` by §3.
- *F_k × A is the free model of the s_i on A.* The s_i act on reduced words, and s_i⁻¹ gives the inverse data on both sides. For f : A → M into a model, recursion on words into A\M extends f, letting s_i act by s_i and s_i⁻¹ by the left inverse l_i, which is also a right inverse. The extension commutes with every s_i, and is unique by INIT for F_k. Preserving the rest of the bi-invertibility data is no condition, since that data is a property.
- *So X ≃ μ(Y; F_k × S(Y) → Y).* Let R be the right-hand side. By Lambek R ≃ F_k × S(R), so R has the s_i, and it has S(R) → R at the empty word. For a Δ-model M the map S(M) → M extends to F_k × S(M) → M by the first item. Maps R → M that commute with the s_i and with S are, by the same item, the maps of models for F_k × S(–). So R is the initial Δ-model.

For ℤ this gives k = 1 and S = ⊤, so ℤ ≃ F_1. A mixed signature such as μ(X, A → X, s : X → X inv) becomes F_1 × A.

**(d) Marks on free sorts.** Let Δ° be Δ without the object marks on free sorts.
- For ⋆^{≤m} with m > n, and for `grpd_k` with k > n, μΔ° has the mark already, by §3 and (T-cum) or the entailment.
- For `grpd_k` with k ≤ n, everything the sort depends on carries `grpd_k`, so (O-init-g) gives it to μΔ°_i. For `linv_p` the datum through V_d is computed by Lemma V of `groupoid-core.md` §1.30 (argued, unchecked), by Lemma F's bounded recursion on [⟦Dᵈ⟧, μΔ°].

In each case μΔ° is a model of Δ. The mark's datum is a property, so model maps preserve it, and μΔ° is the initial model of Δ. The condition cannot be omitted: without it μΔ is a localisation (`t-init-inv-operations.md` §5).

This proves Theorem T.

## 5. The other rules that assert truncation or a groupoid mark

| Rule | Status |
|---|---|
| (T-unit), (T-lim), (T-hom), (T-hom⁻), (T-exp) | Lemmas, through (GRPD-intro) and (TRUNC-intro) (`grpd-locality.md` §9.2). |
| (T-coprod), (T-trunc), (T-graph), (T-loc) | Lemmas. (T-graph) and (T-loc) used (T-init) for their path sets, which are free-sorted, so they now use Theorem T. |
| (O-init) | The datum of the generic model. For based sorts only the relative mark. |
| (O-init-g), (O-colim) | Lemmas (spec §9.1): over an object I through the lifting rule of the k-core T_k (`groupoid-core.md` §1.31; `k-core-theorem.md`, checked), over a finite Γ by the closure theorem of `k-test-closure.md` at h := 1. They used SUB-uni before spec PR 2294. |
| **(T-init)** | **Lemma** (this note). |
| **(O-pd)** | **Lemma**, in every dimension, from (T-hom-pt) (§5.1). |
| **(T-hom-pt)** | **Lemma** since 2026-12-22, for every C (`rule-replacements.md` Part B). It replaces (O-pd), and (T-hom⁻) is its consequence for n ≥ 1. |

**(O-pd).** The method of §3 does not apply: ⟦Γ′⟧ is generated by cells, so it is not a fixed point of a polynomial. It follows instead from one general clause, a pointwise form of (T-hom⁻), in which nothing mentions pasting contexts.

### 5.1 (O-pd) from a pointwise (T-hom⁻)

    (T-hom-pt)   n ≥ 1,   Γ, x : ⊤ → C, y : ⊤ → C ⊢ Hom_C(x, y) trunc (n − 1)   ⟹   C trunc n

(T-hom⁻) has the relative premise, which speaks of homs between maps W → C for every W. (T-hom-pt) asks only for a generic pair of points. This is the kind of premise that (FULL-uni) has.

*Soundness.* A context denotes a space of tuples of points, so the premise says that every hom of C between points is (n − 1)-truncated. The space of maps ⟦Dᵏ⟧ → C is then n-truncated and cells above dimension n are invertible (`universe-free-principles.md` §6a, "From homs to the object", which uses only homs between points; checked in `reviews/t-hom-pt-soundness-and-gluing-check-2026-12-22.md` §1). So C is an n-category. That gives the datum on 𝒦(W, C) for every W, by the argument for Dʲ ⊗ (∂Dᵐ → Dᵐ) in `reviews/kernel-soundness-39-7-check-2026-12-22.md` §1. At n = 0 the clause is false (⟦D¹⟧), as (T-hom⁻) is. It also glues (same review, §2): every object of the displayed part lies over a syntactic point.

**Theorem P.** With (T-hom-pt), ⟦Γ′⟧ is `trunc n` for every pasting context Γ′ of dimension n.

*Proof [argued; checked, `archive/reviews/theorem-p-truncation-check-2026-12-22.md`, fixes J1–J4 applied].* Induction on n. At n = 0, ⟦Γ′⟧ ≃ ⊤. For n ≥ 1, S := ⟦Γ′⟧ is the free object on points x₀, …, x_k and maps e_l : C_l → Hom_S(x_{l−1}, x_l), with C_l = ⟦Γ_l⟧ a pasting object of dimension ≤ n − 1 (`trunc-definable.md` §7.1, step 1). By induction and (T-cum), C_l is `trunc (n − 1)`.

0. *Two presentations of S.* S is the initial model of the context (x_l, e_l). Let S′ := colim^μ γ, where the index has objects x_l with value ⊤ and c_l with value C_l, a marked arrow a_l : c_l → x_{l−1} and an unmarked arrow b_l : c_l → x_l. A cocone (q, with an `inv` cell at a_l and a lax cell at b_l) gives a model by e_l := the inverse of the a_l-cell followed by the b_l-cell. A model gives a cocone with q_{c_l} := x_{l−1} ∘ !, an identity at a_l and e_l at b_l. These give maps both ways between S and S′, and INIT-J2 on each side gives S ≃ S′. Descent and DJ_L are applied to S′, INIT in steps 4 and 5 to S.
1. *Orientation.* The cell at b_l is a map C_l ⊗ ⟦D¹⟧ → S, as for every cell of 𝒦 (spec §9.0), and Hom is taken in the same convention, so e_l is that cell. If ⟦Γ′⟧ is presented with the other order of ⊗, C_l is replaced by a dual, which is again a pasting object, and the induction covers it.
2. *A family for a fixed source.* Fix i. Put F_j := ∅ for j < i, F_i := ⊤ and F_j := F_{j−1} × C_j for j > i. DESC₀ glues a cocartesian fibration E_i → S from these data: the fibre F_j at x_j; over c_l the product fibration C_l × F_{l−1} → C_l, with the identity as comparison at a_l; and at b_l a map C_l × F_{l−1} → F_l, which is the symmetry if l > i and the map out of ∅ if l ≤ i. At an unmarked arrow any map is allowed. No total-space formula is used, so the gap G⁺ of `trunc-definable.md` §7.1 does not arise.
3. *Encode and decode.* x_i ↓ S is an object of Fib(S) by DJ_L.
   - *enc : x_i ↓ S → E_i* is DJ-sec_L at the point of F_i.
   - *dec : E_i → x_i ↓ S* is glued by DESC₁. At x_j its component θ_j : F_j → Hom_S(x_i, x_j) composes the e_l. At c_l it is 1 × θ_{l−1}, a map of product fibrations, so it is cocartesian at every level. The comparison at b_l is the associativity coherence of composition, which is `inv`.
   - *dec ∘ enc ≅ 1* by DJ-uni_L at the value at 1_{x_i}, which is the empty composite.
   - *enc ∘ dec ≅ 1* by DESC₂ at an `inv` morphism of descent data. Its components at the x_j are built by induction on j. At c_l the component is 1 × the one at x_{l−1}. The compatibility at b_l says that enc at x_l, after composing with e_l, is transport along e_l of enc at x_{l−1}. That is the composition of cocartesian lifts together with the comparison R_μ(gp e) ≅ e at b_l.

   So Hom_S(x_i, x_j) ≃ F_j, which is `trunc (n − 1)` by (T-lim), and for ∅ by (T-unit) and (T-cum).
4. *All targets, by FULL.* Let S_i := Full(S; y. Hom_S(x_i, y) trunc (n − 1)). Here `trunc (n − 1)` is an object atom, which FULL admits, and its premise is met by the datum (spec §6.8). By step 3 each x_j lifts to S_i: (FULL-uni) asks for the mark at w ; x_j for the generic w : ⊤ → ⊤, and it is transported there from x_j by Lemma Tr (b) (`grpd-datum.md` §4.1). The maps e_l, conjugated by the cells ε at x_{l−1} and x_l, lift by (FULL-lift) at W = C_l. So S_i is a model of the context, and ι is a model map. INIT gives s : S → S_i, with ι ∘ s ≅ 1 by INIT-J2. By (FULL-mark) the mark holds at (y ; s) ; ι for a generic point y, and Lemma Tr (b) moves it to y.
5. *All sources, by FULL.* In the context extended by y : ⊤ → S, do the same with Full(S; x. Hom_S(x, y) trunc (n − 1)). Each x_i lies in it by step 4, with the same transports. INIT applies in the extended context because S does not depend on y. So Hom_S(x, y) is `trunc (n − 1)` for generic points x and y.
6. (T-hom-pt) gives S `trunc n`. ∎

Step 5 is where FULL does what descent cannot. Hom_S(x, y) is contravariant in x, and DESC is stated only for cocartesian fibrations. The property "Hom_S(x, y) is `trunc (n − 1)`" has no variance.

*Consequences.* The same steps give T-graph and T-loc without homs over generalised points, which was their remaining gap (`universe-free-principles.md` §6a). For these, F_j is the path set, an initial model.

*Is (T-hom-pt) derivable?* Yes, for every C: `rule-replacements.md` Part B (independently checked). It uses (G-abs) and descent at both variances, which the kernel did not have when §5.3 was written.

### 5.2 Dimension 1 without DJ or FULL [sketch]

*2026-12-23: this sketch was also cited for "the ends of I are monic". That fact now has a full proof that does not use it: `collage-equivalence-new-kernel.md` §6 (checked, `reviews/ends-of-i-monic-check-2026-12-23.md`). Cite that instead. The sketch below stays only as a derivation of `trunc 1` for ⟦D¹⟧.*

(O-pd) at n = 1 also has a derivation from the present rules, without encode–decode, DJ or (T-hom⁻).
1. *A meet.* ∧ : ⟦D¹⟧ × ⟦D¹⟧ → ⟦D¹⟧ is the arrow const₀ → 1 of the marked residual ⟦D¹⟧\ᵐ⟦D¹⟧, given by recursion on ⟦D¹⟧: 1₀ at 0, e at 1, and the unitor square. In the same way there are pseudo transformations π₁ : ∧ ⇒ pr₁ and π₂ : ∧ ⇒ pr₂, and δ : 1 ⇒ ∧ ∘ (1, 1), `inv`, with δ ; π_i ≅ 1. Their higher cells are coherences.
2. *The projections agree on the diagonal.* Both π₁ and π₂, restricted along (1, 1), are inverse to δ. So they are isomorphic there.
3. *Parallel cells are equal.* Let u, v be parallel k-cells of 𝒦(W, ⟦D¹⟧), k ≥ 1. Their boundary lies on the diagonal of ⟦D¹⟧ × ⟦D¹⟧. The naturality of π₁ and π₂ at (u, v), which is `inv` because they are pseudo, relates u ∧ v to u and to v along the same boundary components. The components are invertible on the diagonal, so u ≅ v.
4. So ⟦D¹⟧ has fillers from level 1 on. Every 2-cell is then `inv` by evidence: fill its reverse, and fill the two composites against the identities. Hence ⟦D¹⟧ `trunc 1`.
5. ⟦[k]⟧ is a retract of ⟦D¹⟧ᵏ (send (s₁, …, s_k) to the number of leading 1s), and `trunc 1` passes to powers and retracts.

### 5.3 Is (T-hom-pt) derivable? Partial results from before the lemma

**Superseded for the main question 2026-12-22:** yes, `rule-replacements.md` Part B. *This section was written when SUB was a rule. Sub(L; ∅, ∅; inv) below is the 3-core, now the term T_3 (`groupoid-core.md` §1.31) with the lifting rule of `k-core-theorem.md`; the model 𝒫′ and the remark "satisfies SUB, DESC and the target clause" are about the rules of that time, and nothing on main depends on them.* What follows is about the rules without (G-abs), (INV-pt) and descent at v = −, and statements below that the general case is open refer to them.

*Status.* Argued by hand. Lemma M, Proposition Q and Proposition D were checked in `reviews/truncation-from-homs-prompt-test-2026-12-22.md`, and its corrections are applied here. Proposition Q and Proposition D are arguments in presentable models and give no kernel terms. "Model" means a presentable model of the kernel, in which contexts are read as spaces of tuples of points.

**Two models that do not separate it.**
- 𝒫, the triples (A, B, A → B) with B a space, was the first attempt at independence. It fails DESC₀ at a partial marking: over D¹, the fibres (∅ → ∅) and (∅ → ⊤) with the unmarked transport cannot be glued, because transport on B is invertible (check by "Prove the whole kernel sound", 2026-12-22).
- 𝒫′ is the same with B any (∞,ω)-category, and Sub acting on B only through its tail. It fails the target clause of the gap mark. P := (∅ → D¹) has no cells at ⊤, so SUB-uni makes it `linv_2`. With Q := ⟦D¹⟧ and any Z that is `grpd_3`, the clause (p = 2, q = 1) inverts the mixed cell of P ⊗ Q → Z. On B-parts that is the generating cell of D¹ ⊗ D¹, which need not be inverted.

So SUB's premises at ⊤, together with the target clause, forbid some hidden data. This can be made exact.

**Lemma M (points detect monos).** Let T be `grpd_1` and S → T a mono through which every point of T factors. Then S ≃ T.

*Condition.* The proof uses

    (D2)   ⟦D²⟧ is `grpd_3`.

In the kernel this now comes from (O-pd), that is from (T-hom-pt) at ⟦D²⟧. So the derivation for groupoids is independent of (T-hom-pt) only if (D2) has another proof. Proposition E below is one.

*Proof, given (D2)* (repaired in `reviews/truncation-from-homs-prompt-test-2026-12-22.md` §2; the first version read `grpd_3` for ΣP off homs at points, which is the inference in question).
1. Let P be T × ⟦D¹⟧ with the arrow inverted over S. A 1-cell of P at ⊤ lies over a point t of the groupoid T. S_t is subterminal and inhabited, so the fibre P_t is ⊤ and the cell is `inv`. So P is `linv_2`, by SUB-uni.
2. Let L be T × ⟦D²⟧ with its 2-cell inverted over S, and Z := Sub(L; ∅, ∅; inv), which is `grpd_3`. By (D2), T × ⟦D²⟧ → L and S × ⟦D¹⟧ → L factor through Z.
3. So the collapse T × (⟦D¹⟧ ⊗ ⟦D¹⟧) → T × ⟦D²⟧ → Z extends to P ⊗ ⟦D¹⟧ → Z. The target clause at (p, q) = (2, 1) inverts the mixed cell, so T × ⟦D²⟧ → L factors through T × ⟦D¹⟧.
4. T × ⟦D²⟧ → L is an epi, so L ≃ T × ⟦D¹⟧ over T. The hom from the target 1-cell to the source 1-cell is S in L and ⊤ in T × ⟦D¹⟧. Hence S ≃ T. ∎

At S = ∅ this says that a groupoid without points is ∅. The model 𝒫′ violates it.

**Proposition Q (groupoid parameters).** Let B be `grpd_1` and g : X → Y a map over B whose fibre at every point of B is an equivalence. Then g is an equivalence.

*Proof.* Pullback along a map into a groupoid preserves colimits (DESC-univ), so mapping objects over B exist. Let M → B be the object of bi-inverse data for g over B, a finite limit of mapping objects over B and their cores. Being an equivalence is a property, so M → B is a mono. Every point of B factors through it. By Lemma M, M ≃ B, and a section of M is an inverse of g. ∎

**Corollary (given (D2)).**
1. (T-hom-pt) holds for every C that is `grpd_1`. Apply Proposition Q over B = C × C to the unit from C^{⟦D¹⟧} to its fibrewise (n − 1)-truncation. The diagonal of C is then (n − 1)-truncated, so C is `trunc n`.
2. For every C, the premise of (T-hom-pt) gives the relative statement for all maps x, y : U → C with U a groupoid: Hom_C(x, y) is (n − 1)-truncated over U. Apply Proposition Q over C^≃ × C^≃.

**The step that is missing.** The datum of `trunc n` speaks of cells of 𝒦(W, C) for every W, not only for groupoids W. Going from groupoids to every W is a density statement on cells:

    (GD)   if Hom_C(x, y) is (n − 1)-truncated over U for all groupoids U and x, y : U → C,  then C is `trunc n`

- (GD) holds in Cat_ω, and in ω-categories internal to any ∞-topos, because such objects are determined by their maps out of U ⊗ Dᵏ.
- Hence **(T-hom-pt) holds in every model of the form Cat_ω(𝒳), 𝒳 an ∞-topos, that satisfies SUB, DESC and the target clause.** A countermodel must contain objects that are not determined by their cells over groupoids. This explains why the repairs above fail.
- Structures with such objects exist: ω-categories with a distinguished class of arrows. SUB's rules and the target clause appear to hold there, and DESC has not been checked (`conjectures/answered/globe-density-derivability-analysis-2026-12-22.md`). This structure does *not* refute (T-hom-pt). There the class restricts maps but not the cells between them, so fillers are those of the underlying ω-category.
- FULL does not close the gap. It lifts a map W → L by a property of points, but it does not assemble fillers chosen at points into a cell over W.

**Defining `trunc n` through homs.** Suppose "n-truncated" were defined by recursion as "the homs at generic points are (n − 1)-truncated". Every introduction rule becomes easy. The use rule (T-fill), for cells of 𝒦(W, C) with any W, is then exactly (T-hom-pt), so the question moves and does not disappear. Such a definition is also not a context entry, since it quantifies over points. The present definition is kept: its use rules are derived, and what is assumed sits in one introduction rule.

**Descent along the cells of the index [argued; checked and strengthened, `reviews/truncation-from-homs-prompt-test-2026-12-22.md` §9].** Call W *built* if it is a small colimit of objects U ⊗ K with U a groupoid and K in the image of Cat_ω. (Lax colimits of built objects are built, since (U ⊗ K) ⊗ ⟦D¹⟧ = U ⊗ (K ⊗ ⟦D¹⟧).)
1. *Built parameters.* Let C satisfy the premise. Then cells of 𝒦(W, C) above dimension n are `inv`, and parallel (n + 1)-cells are joined, for every built W.
   - The functor K ↦ U ⊗ K from Cat_ω to 𝒦 preserves colimits, so it has a right adjoint R_U. The homs of the ω-category R_U(C) are the spaces of cells of Hom_C(x, y) over U, for x, y : U → C. They are (n − 1)-truncated by item 2 of the corollary above, which uses (D2). The statement is true in Cat_ω, so R_U(C) is n-truncated.
   - Hence Map(W ⊗ Dᵐ, C) → Map(W ⊗ ∂Dᵐ, C) is an equivalence for m ≥ n + 2 and W = U ⊗ K, and so is Map(W ⊗ Dᵐ⁻¹, C) → Map(W ⊗ Dᵐ, C) for m ≥ n + 1. Both sides turn colimits in W into limits, so these are equivalences for every built W. Compatibility on overlaps is part of this.
2. *Why this is not (GD).* The datum of `trunc n` needs W := P_{n+2}(C) for the filler, and a generic X for the mark. Neither is built in general. A generic object need not be an image of its globes (`conjectures/answered/globe-density-derivability-analysis-2026-12-22.md`). So this route cannot settle a generic C. It can only settle a C whose cell objects [∂Dᵐ, C] can be shown to be built.

**Pasting objects: the source variable by duality [argued; checked].** Let S = ⟦Γ′⟧ with vertices x_i, as in Theorem P. The target variable follows from DESC₁. For the source variable, the op-dual of DESC is not a rule, but part of it follows from DESC by mapping into a generic object.

*Proposition D.* Let φ : X → Y be a map of cartesian fibrations over S that preserves cartesian arrows at every level, where X and Y are finite fibre products over S of the slices S ↓ x_j. If φ is an equivalence over every vertex x_i, then φ is an equivalence.

*Proof.*
- *Fibre products over S.* For q : Z′ → S, the object Z′ ×_S (S ↓ x_j) = (q ↓ x_j) is the fibre at x_j of the free cocartesian fibration q ↓ S on q. The free fibration preserves colimits in q. The fibre does too, because by DESC colimits in Fib(S) are computed on the pieces of S. So – ×_S (S ↓ x_j) preserves colimits, and so do its iterates.
- *The dual.* Hence for every Z there is D_Z(X) → S with maps Z′ → D_Z(X) over S equal to maps Z′ ×_S X → Z. X is contravariant over S, so D_Z(X) is covariant: it is a cocartesian fibration, with fibre Z^{X_i} at x_i. *Convention:* an arrow f → g of S ↓ x_j over a is a 2-cell f ⇒ g ∘ a, so the fibres are contravariant along arrows and covariant along 2-cells, as CF-hom asks of the dual. (CF-1) is precomposition with ((w, t), f) ↦ (w, f ∘ h(w, 0 → t)), for h : W × ⟦D¹⟧ → S. (CF-hom) and (CF-wh) are Lemma C below.
- *Conclusion.* The map φ* : D_Z(Y) → D_Z(X) is an equivalence at every vertex, hence an equivalence by DESC₁ and (LIFT-inv). Its sections over S are the maps Y → Z and X → Z. So φ induces an equivalence Map(Y, Z) ≃ Map(X, Z) for every Z, natural in Z, and φ is an equivalence. ∎

*Consequence at n = 1.* For S = ⟦[k]⟧ the fibres of S ↓ x_j are ⊤ or ∅. The diagonal S ↓ x_j → (S ↓ x_j) ×_S (S ↓ x_j) is an equivalence at each vertex, hence an equivalence. So Hom_S(x, x_j) is (−1)-truncated over a generic x. DESC₁ in the target gives the same for Hom_S(x, y) at generic x and y, and (T-hom⁻), whose premise is relative, gives S `trunc 1`. This is a second derivation of §5.2 without (T-hom-pt), provided (T-hom⁻) is taken by its own argument and not as a consequence of (T-hom-pt).

*Lemma C (the debt) [argued; checked and repaired, `reviews/truncation-from-homs-prompt-test-2026-12-22.md` §9].* Let X = X₁ ×_S … ×_S X_r, each X_m a slice S ↓ x_{j_m}. Then D_Z(X) → S satisfies (CF-hom) and (CF-wh).

*Proof.*
1. *Collage of a single slice.* Let a : W ⊗ ⟦D¹⟧ → S be a cell from s to s′, and write X_s for W ×_S X along s. Precomposition with a is a map a* : X_{s′} → X_s over W. For an object Y → W put Cyl_W(Y) := (W ⊗ ⟦D¹⟧) ×_W Y, along the collapse W ⊗ ⟦D¹⟧ → W. For a single slice, D_Z(X) is the DESC₀ gluing of the Z^{F_{ij}}, so it is a cocartesian fibration. A 1-cell over a from φ to φ′ factors through the lift of a, so it is a cell φ ∘ a* ⇒ φ′ that is vertical over s′, that is a map Cyl_W(X_{s′}) → Z. (This is the mixed collage of spec §9.0, row G⁺.) As this holds for every Z,

       (W ⊗ ⟦D¹⟧) ×_S X  ≃  X_s ⊔_{X_{s′}} Cyl_W(X_{s′}),   glued along a* at the end 0.        (1)

   The cylinder is Gray along W and cartesian along the fibres. With X_{s′} ⊗ ⟦D¹⟧ in its place, (1) is false: at W = ⊤ and X_{s′} = ⟦D¹⟧ the two sides differ by the square ⟦D¹⟧ × ⟦D¹⟧ against ⟦D¹⟧ ⊗ ⟦D¹⟧.
2. *Products.* Suppose (1) holds for X and X′. The functor – ×_S X′ preserves colimits, so it can be applied to (1) for X. The first piece gives X_s ×_W X′_s. The second gives Cyl_W(X_{s′}) ×_S X′ = ((W ⊗ ⟦D¹⟧) ×_S X′) ×_W X_{s′}. The functor – ×_W X_{s′} is – ×_S X along s′, so it preserves colimits too, and (1) for X′ gives (X_{s′} ×_W X′_s) ⊔ Cyl_W(X_{s′} ×_W X′_{s′}), glued along X_{s′} ×_W a*. Pasting the two pushouts gives (1) for X ×_S X′, with a* × a*. By induction (1) holds for every X of the lemma.
3. *The homs.* Let M → W be the object over W whose maps from V → W are the maps V ×_W X_{s′} → Z. By (1), Hom_{D_Z(X)}(φ, φ′) → Hom_S(s, s′) is the pullback, along a ↦ φ ∘ a*, of the fibrewise lax slice M ↓ φ′ → M. This is the projection of a slice to its source. It is the coop-dual of x ↓ S → S, and coop keeps the order of ⊗, so it has the dual of DJ-cocart_L's structure at every level: cartesian lifts of 1-cells, and homs {θ ⇒ θ′ ∘ c} covariant in c. That is a cartesian fibration in the sense of (CF-hom), and base change keeps it.
4. *Whiskering.* The distinguished cells of a lax slice are those with `inv` filler (DJ-cocart_L^d). Whiskering a distinguished cell on either side whiskers its filler, which stays `inv`. That is (CF-wh). ∎

**Dimension 2, and (D2), by gluing a meet [argued; checked, `reviews/truncation-from-homs-prompt-test-2026-12-22.md` §7, given Lemma C].** Proposition D detects equivalences. The same duality also glues *maps*.

*Proposition D′.* Let X and Y be as in Proposition D, or such an X times a fixed object. Suppose maps φ_i : X_i → Y_i at the vertices are compatible, up to `inv` cells, with the actions along the C_l. Then they come from a map X → Y over S that preserves cartesian arrows.

*Proof.* For every Z, the maps φ_i* : Z^{Y_i} → Z^{X_i} are compatible with the covariant actions of D_Z(Y) and D_Z(X). DESC₁ glues them to a cocartesian map D_Z(Y) → D_Z(X), naturally in Z. *Naturality is coherent:* natural transformations D_–(Y) → D_–(X) are an end over Z, DESC₁ identifies each term with a finite limit of spaces of maps on the pieces, and ends commute with limits. (If size matters, let Z range over κ-compact objects for a large κ.) On sections this is a map Map(Y, Z) → Map(X, Z) natural in Z, so by Yoneda it is given by a map X → Y. To see that it is over S, take Z := S and the structure map of Y. Its section is not cocartesian, so DESC₁ does not apply to it. It is a map out of S, and is compared on the pieces of S directly. ∎

*Proposition E.* Every pasting object S of dimension 2 is `trunc 2`, without (T-hom-pt). In particular (D2) holds.

*Proof.* The C_l are objects ⟦[k]⟧, which have binary meets with pseudo projections π₁, π₂ and an `inv` cell δ : 1 ⇒ ∧ ∘ (1, 1) with δ ; π_i ≅ 1 (§5.2; the general k is a retract of a power of ⟦D¹⟧, or take the minimum directly). So do the finite products F_{ij} = C_{i+1} × … × C_j, and ⊤. ∅ has them trivially.
1. *A meet on the slice.* Let X := S ↓ x_j, with fibres F_{ij}. The action along C_i sends (c, f) to (c, f) ∈ C_i × F_{ij} = F_{i−1,j}. The meets on the fibres are compatible with it: ((c, f), (c, f′)) goes to (c ∧ c, f ∧ f′), and δ gives c ≅ c ∧ c. By Proposition D′ they glue to ∧ : X ×_S X → X over S. The cells π₁ and π₂ are maps X ×_S X × ⟦D¹⟧ → X, and glue in the same way, since δ ; π_i ≅ 1. So does δ. The cells δ ; π_i ≅ 1, which step 2 uses, glue as well: their compatibility along C_i is an equality of parallel 2-cells in F_{i−1,j}, which is `trunc 1` by §5.2.
2. *Truncation over a generic source.* Steps 2–4 of §5.2 use only ∧, π₁, π₂ and δ, and apply to cells over S. Two parallel k-cells u, v of maps W → X over S, k ≥ 1, are isomorphic, because the naturality of π₁ and π₂ at (u, v) compares u ∧ v with both along the same `inv` components. So Hom_S(x, x_j) is `trunc 1` over a generic x.
3. *A generic target.* [⟦D¹⟧, S] → S × S is a cocartesian fibration in the target variable, and so are its objects of cells and of parallel pairs. (For x : W → S, a lift of h : W′ × ⟦D¹⟧ → S in the fibrewise cotensor of x ↓ S by K = Dᵏ or ∂Dᵏ is the lift for W′ ⊗ K, precomposed with (W′ × ⟦D¹⟧) ⊗ K → (W′ ⊗ K) × ⟦D¹⟧. Higher levels are the same.) Being 1-truncated says that a cocartesian map between these is an equivalence. By DESC₁ it is enough to check it at the vertices x_j, which is step 2.
4. So [⟦D¹⟧, S] → S × S is relatively `trunc 1`, and (T-hom⁻) gives S `trunc 2`. This use is not circular. With `trunc` as a datum, (T-hom⁻) has a direct proof, because its premise is relative: a k-cell W ⊗ Dᵏ → C, k ≥ 1, is a (k − 1)-cell of [⟦D¹⟧, C] over its pair of ends W → C × C, so for n ≥ 1 its fillers and inverses are those of the relative datum. ∎

Like Proposition D, this is an argument in presentable models. It uses Lemma C for X = (S ↓ x_j) ×_S (S ↓ x_j). For a single slice there is nothing to check: D_Z(S ↓ x_j) is the DESC₀ gluing of the Z^{F_{ij}} (review §7). Given Lemma C, Lemma M and the corollary on groupoids hold without a condition, in that reading.

*A meet on the C_l does not exist from dimension 2 on.* For n = 3 one could look for a map m : C × C → C on C = ⟦D²⟧, with projections m ⇒ pr₁ and m ⇒ pr₂, possibly lax, that are `inv` on the diagonal. There is none, already in Cat_ω. The projections force m(0, 1) = m(1, 0) = 0, since there is no arrow 1 → 0, and the diagonal gives m(0, 0) = 0 and m(1, 1) = 1. For arrows u, v : 0 → 1, the arrow (u, v) factors as (u, 1) followed by (1, v), and as (1, v) followed by (u, 1). The first steps go to 1₀, so m(u, v) = m(1₁, v) does not depend on u, and m(u, v) = m(u, 1₁) does not depend on v. Then m(f, f) = m(g, g), although m(u, u) ≅ u and f ≇ g. So the truncation of ⟦D²⟧ has to be glued through its homs.

*What is missing for n ≥ 3.* For n = 3 the C_l are 2-dimensional, and their truncation is witnessed by meets on their homs, not on the C_l. To glue these, the same argument needs D_Z for the objects of k-cells of the homs, that is for [Dᵏ⁺¹, S] over x_j, and not only for fibre products of slices. The proofs extend to every cartesian fibration X → S with X built: X is a retract over S of the free one, S ↓ p, and – ×_S (S ↓ p) = (– ↓ p) preserves colimits by DESC-univ over the pieces of X. So for (O-pd) the open step is concrete:

    (BC)   for a pasting object S and k ≥ 1, the object [Dᵏ⁺¹, S] ×_S {x_j} is built

If (BC) is derivable, (O-pd) needs no assumption. Dimension 2 is Proposition E, which does not use (BC). (T-hom-pt) for a generic C stays open either way.

*Reduction to suspensions [argued, not checked].* It is enough to treat pasting objects with one generating hom.

*Proposition F.* Let n ≥ 1. If ΣC is `trunc n` for every pasting object C of dimension ≤ n − 1, then every pasting object S of dimension ≤ n is `trunc n`. No op-dual of descent and no (T-hom-pt) is used.

*Proof.* Let S have vertices x₀, …, x_k and generating homs C₁, …, C_k. Induction on k. For k ≤ 1, S is ⊤ or ΣC₁. For k ≥ 2, let A be the pasting object on x₀, …, x_{k−1}, so that S = A ⊔_{x_{k−1}} ΣC_k, with x_{k−1} glued to 0.
1. *S is a cocartesian fibration over A.* DESC₀ glues over A the fibres ⊤ at x₀, …, x_{k−2} and ΣC_k at x_{k−1}, with the only maps C_l × ⊤ → ⊤ for l < k − 1, and C_{k−1} × ⊤ → ΣC_k constant at 0. Its total space is the lax colimit of the fibres with product collages (spec §9.4, Theorem G, G-fibre). All fibres but the last are ⊤, so the collages give A, with ΣC_k glued on at x_{k−1}. That is S, and the projection sends ΣC_k to x_{k−1}.
2. *Relative truncation.* The fibrewise cotensors of S → A by Dᵐ and ∂Dᵐ are cocartesian over A (proof of Proposition E, step 3), and "relatively `trunc n`" says that maps between them are equivalences. By DESC₁ this can be checked at the vertices, where the fibres are ⊤ and ΣC_k. Both are `trunc n`, by (T-unit) and by the hypothesis.
3. *Composition.* A is `trunc n` by induction, and S → A is relatively `trunc n`. These are locality conditions for the same maps, so S is `trunc n`. ∎

So (BC), and any other route to (O-pd), is needed only for S = ΣC, with vertices 0 and 1, where the fibres of S ↓ 1 are C and ⊤. This is not yet a reduction to globes: C can be any pasting object of dimension n − 1. For n = 2 the suspensions are Σ[m].

*Truncation passes to subobjects.* If M → T is a mono and T is `trunc n`, so is M: the maps that `trunc n` asks to be equivalences are equivalences for T, and an extension in T of data in M lies in M, because a map W ⊗ Dᵐ → T that is determined by its restriction factors through M when the restriction does. For the collapses Dᵐ → Dᵐ⁻¹, m ≥ n + 1, restrict along a face of Dᵐ, which gives the map from Dᵐ⁻¹ directly. For ∂Dᵐ → Dᵐ, m ≥ n + 2, the filler is `inv`, so it is degenerate over a face, and that face lies in M. So it would also be enough to embed ΣC in a product of suspensions of globes. The candidate is ΣC → ΣA × ΣB for C = A ∨ B. That it is a mono is clear in Cat_ω and open in a general model.

*A contravariant collage as a limit [argued, not checked].* This is a partial step towards dimension 3. Let u : M₁ → M₀ be a map, read as a contravariant family over ⟦D¹⟧. The point 1 : ⊤ → ⟦D¹⟧ is a cocartesian fibration, since no arrow leaves 1. So pullback along it preserves colimits and has a right adjoint Π₁: maps V → Π₁(M) over ⟦D¹⟧ are the maps V ×_{⟦D¹⟧} {1} → M. Put

    M^lim := Π₁(M₁) ×_{Π₁(M₀)} (M₀ × ⟦D¹⟧).

Its fibres over 0 and 1 are M₀ and M₁. It is built from limits and right adjoints, so it commutes with fibrewise cotensors, and it is relatively `trunc m` when M₀ and M₁ are. The collage M^col := M₀ ⊔_{M₁} (M₁ × ⟦D¹⟧) maps to it. In Cat_ω this map is an equivalence. If it is one in every model,

    (OG)   M^col ≃ M^lim,

then the collage formula (1) of Lemma C passes from a slice X to its objects of cells and of parallel pairs. Two things are then still missing for n = 3. First, a derivation of (OG): descent gives the covariant case only. Second, exponentiability over S of those objects, for parameters that are not built.

*(BC) at a suspension, and (OG) [argued 2026-12-22, "Derive groupoid marks from the core"; check requested].* Take S = ΣC, C a pasting object of dimension n − 1, vertices 0, 1, and Hom(0, 1) = C. Nothing below uses (T-hom-pt) or "Dᵐ is `trunc m`" for m ≥ 3.

1. *The coslice version is covariant and is built.* X⁰_k := [Dᵏ⁺¹, ΣC] ×_{ΣC} {0} is the object of (k+1)-cells with 0-source 0. Its target projection X⁰_k → ΣC is a cocartesian fibration (postcomposition; the lax-slice case of DJ_L, with DJ-cocart_L read through the cotensor). Its fibres are ⊤ over 0, since Hom(0, 0) = ⊤, and Cₖ(C) := [Dᵏ, C] over 1. Identifying the fibre over 1 with Cₖ(C) is the suspension decomposition (K2) in fibred form: (k+1)-cells of ΣC from 0 to 1 are k-cells of the hom. It is argued in `grpd-datum.md` §7.1.4 (K2′) (generator-wise lid transport, Lemma F), check requested. The transport along c ∈ C is ⊤ → Cₖ(C), * ↦ 1ᵏ_c. By Theorem G (G-fibre), X⁰_k is the lax colimit of these fibres with product collages. *Dependency:* the spec states G-fibre over graph shapes only, and ΣC is not one when dim C ≥ 1. So this step needs G-fibre over pasting shapes, and so does Proposition F step 1 (`reviews/proposition-f-step1-read-2026-12-22.md`). So X⁰_k is built if Cₖ(C) and C × Cₖ(C) × ⟦D¹⟧ are.
   - *Cₖ(C) is built,* by induction on dimension. Cₖ(C) → C, by the target, is cocartesian, with fibres Cₖ(C) ×_C {y}, built by (BC) for C one dimension lower. The coslice form at the first vertex of C suffices, by the same G-fibre formula over C.
   - *Products.* A × – has a right adjoint, the marked residual A\ᵐ–, by the marked evaluation row and (×-out). So it preserves colimits, and (U ⊗ K) × B is a colimit of the (U ⊗ K) × (U′ ⊗ K′). By C1′ each of these is the localisation of U ⊗ K ⊗ U′ ⊗ K′ at its mixed cells, which is a pushout along images of maps between objects ⊤ ⊗ K″. So it is built, with groupoid part U × U′.
2. *The slice version is contravariant, and that is (OG).* X¹_k := [Dᵏ⁺¹, ΣC] ×_{ΣC} {1}, the object of cells with 0-target 1, projects by its source to ΣC with fibres Cₖ(C) over 0 and ⊤ over 1. It is a *cartesian* fibration: precomposition, with transport ⊤ → Cₖ(C) along c running from 1 back to 0. Writing it as a colimit is the contravariant collage over ΣC. Over ⟦D¹⟧ that is exactly (OG). So (BC) at the vertex 1 is (OG) (parametrised by C) plus step 1's builtness of the fibres.
3. *(OG) is the op-dual of DESC₀, and the rules do not give it.*
   - Under op, which reverses 1-cells, a contravariant collage M₀ ⊔_{M₁} (M₁ × ⟦D¹⟧) over ⟦D¹⟧ is the op of a covariant collage over ⟦D¹⟧^op ≅ ⟦D¹⟧. M^lim goes to the covariant limit form, which DESC₀ with G-fibre identifies with the covariant collage. So (OG) is DESC's op mirror at ⟦D¹⟧. op is a symmetry of L and the biclosed rules (spec §8.7), but DESC is stated for cocartesian fibrations only, so its mirror is not a rule.
   - The routes I tried all stop at the same place. The D_Z dual of Proposition D needs M^lim → ⟦D¹⟧ to be exponentiable. M^lim is built from Π₁(M), and Π₁(M) is itself the contravariant collage of M → ⊤ (it is the cone ⊤ ⋆ M over ⟦D¹⟧), so this is (OG) at u = (M → ⊤) again. DESC-univ applies only along cocartesian fibrations, and 0 : ⊤ → ⟦D¹⟧ is not one, so the fibre of M^col at 0 is not computed. Fibres also do not detect equivalences between objects over ⟦D¹⟧ that are not cocartesian.
   - The minimal addition is (OG₀): Π₁(M) ≃ ⊤ ⊔_M (M × ⟦D¹⟧) for every M. With universality of colimits along M₀ × ⟦D¹⟧ → Π₁(M₀), this gives (OG). Alternatively one could add DESC's op mirror (DESC^op, gluing along cartesian fibrations). It is sound, since op is an automorphism of Cat_ω and Gepner–Heine state both variances, and it makes op a symmetry of chapter 9 as well.
4. *What this means for dimension 3.* There are two ways forward. (a) Restate the uses of (BC) so that only coslices x_j ↓ S occur, which needs the source-variable step of Proposition D in covariant form. Step 1 then settles (BC), given (K2′). (b) Adopt (OG₀) or DESC^op. I recommend trying (a) first, because it adds no rule. Whether (a) is possible depends on Proposition D's use of slices, which is the source variable's op-dual step. If DESC^op is adopted, that step becomes direct as well.

**Cells of generated objects, with coslices only [argued; checked and repaired, repair read by this thread].** This follows route (a) of item 4. It gives the `grpd` half of `trunc n` for all pasting objects, in every dimension, without (OG), (BC) or (T-hom-pt). The filler half stays open.

Write ι : Cat_ω → 𝒦 for the colimit-preserving monoidal functor of the model, so that ⟦Dᵏ⟧ = ι(Dᵏ) and pasting objects are images of pasting diagrams.

*Proposition H.* For every K in Cat_ω and every m ≥ 0, the comparison ι[Dᵐ, K] → [Dᵐ, ιK] of lax cotensors is an equivalence. [Checked and repaired, `reviews/truncation-from-homs-prompt-test-2026-12-22.md` §10.]

*Proof.* Steps 1–5 use that ι preserves finite products of the objects that occur. Lemma P below proves this, and says why there is no circle.
1. *ι preserves cocartesian fibrations.* Let E → K be one in Cat_ω. K is a colimit of pasting objects θ, and E is the colimit of its restrictions E_θ. Over θ, with vertices x_l and pieces C_l ⊗ ⟦D¹⟧, E_θ is glued from its fibres F_l and actions C_l × F_{l−1} → F_l, and its total space is the colimit of the F_l and the cylinders (C_l ⊗ ⟦D¹⟧) × F_{l−1} (the mixed collage, G⁺). DESC₀ in 𝒦, applied to the images of the fibres and actions, glues a cocartesian fibration over ιK whose total space is given by the same formula. ι preserves these colimits, ⊗ and the products, so the total space is ιE.
2. *Coslices at a vertex.* Let x be an object of K. By step 1, ι(x ↓ K) → ιK is a cocartesian fibration with fibres ι Hom_K(x, y), and it has a point over x. It is the free one: by DESC₁, cocartesian maps from it to E′ are compatible families ι Hom_K(x, y) → E′_y, and these correspond to points of E′_x by the Yoneda lemma for K. (A cocartesian fibration over ιK is a K-module in 𝒦: objects E′_y with actions ι Hom_K(y, y′) × E′_y → E′_{y′}. This uses that ι preserves products.) So ι(x ↓ K) ≃ x ↓ ιK.
3. *Coslices at a map.* For q : Q → K in Cat_ω, compare ι(q ↓ K) with ιq ↓ ιK. Both preserve colimits in q, because q ↦ q ↓ K is a left adjoint into fibrations, and colimits of fibrations over ιK are computed on the pieces. So it is enough to take Q = Dʲ, and j ≥ 1 by step 2. Write Dʲ = ΣC with C = Dʲ⁻¹, the pushout of ⊤ ← C → C ⊗ ⟦D¹⟧ ← C → ⊤. Formula (1) of Lemma C, for the cell C ⊗ ⟦D¹⟧ → K, whose ends are constant at the vertices q₀ and q₁, gives

       q ↓ K  ≃  (q₀ ↓ K) ⊔_{C × (q₁ ↓ K)} (C ⊗ ⟦D¹⟧) × (q₁ ↓ K) ⊔_{C × (q₁ ↓ K)} (q₁ ↓ K),        (2)

   in Cat_ω and in 𝒦. Only coslices at vertices and products occur, so step 2 finishes it. (Formula (1) holds over every K, not only over pasting objects: D_Z(K ↓ y) is the fibration with fibres Z^{Hom_K(x, y)}, and its universal property is the Yoneda lemma of step 2. With the other presentation of Dʲ, as a cell from a (j−1)-cell to a (j−1)-cell, the cylinder is a fibre product over Dʲ⁻¹, which ι is not known to preserve.)
4. *Arrows.* For q = 1_K, q ↓ K is [D¹, K]. So ι[D¹, K] ≃ [D¹, ιK]. This holds for every K in Cat_ω, so it can be iterated: ι[(D¹)^{⊗m}, K] ≃ [(D¹)^{⊗m}, ιK].
5. *Globes.* Dᵐ is a retract of the cube (D¹)^{⊗m}. So the comparison for Dᵐ is a retract of the one for the cube, hence an equivalence. ∎

*Lemma P.* ι(P × Q) ≃ ιP × ιQ for all P, Q in Cat_ω.

*Proof.* Products preserve colimits in each variable, in Cat_ω and in 𝒦 (DESC-univ over ⊤). By C1′, ιP × ιQ is ι(P ⊗ Q) localised at all mixed cells, with parameters in 𝒦. So the claim for (P, Q) says that ιP ⊗ ιQ → ι(P × Q) inverts u ⊗ v for generic u : X ⊗ ⟦D¹⟧ → ιP and v : ⟦D¹⟧ ⊗ Y → ιQ ((MIX-intro): dimension (1, 1) suffices).
1. *Posets.* If K is a poset, the products in steps 1–5 have a factor ⊤ or ∅ and are preserved trivially. So Proposition H and its corollary hold for K, and ιK is `grpd_2`.
2. *D¹ × D¹.* By 1, ι(D¹ × D¹) is `grpd_2`. The target clause at (1, 1) says that D¹ ⊗ D¹ → ι(D¹ × D¹) inverts all mixed cells. So the claim holds for (D¹, D¹).
3. *From D¹ to a suspension.* Suppose the claim holds for (D¹, Q). Then it holds for (ΣC, Q), for every C. For S = ΣC the fibres of 0 ↓ S are ⊤ and C, and 1 ↓ S = ⊤. So steps 1–4 for [D¹, ΣC] use only products with ⊤, and [D¹, ιΣC] = ιA with A = [D¹, ΣC]. A generic u is therefore the composite of X → ιA with the evaluation ιA ⊗ D¹ → ιΣC. In Cat_ω the map A ⊗ D¹ ⊗ Q → ΣC × Q factors through A ⊗ (D¹ × Q). Apply ι, and use ι(D¹ × Q) ≃ D¹ × ιQ: every u ⊗ v is inverted.
4. *Conclusion.* By 2 and 3 the claim holds for (Dʲ, D¹), so for (D¹, Dʲ) since × is symmetric, and by colimits for (D¹, Q) for every Q. By 3 it holds for (Dʲ, Q), and by colimits for every (P, Q). ∎

*Corollary.* If K is an n-category in Cat_ω (cells above dimension n invertible), then ιK is `grpd_{n+1}`. In particular every pasting object of dimension n is `grpd_{n+1}`, and ⟦D²⟧ is `grpd_3`.

*Proof.* For m ≥ n + 1 the map [Dᵐ⁻¹, K] → [Dᵐ, K] induced by the collapse is an equivalence in Cat_ω. By Proposition H so is [Dᵐ⁻¹, ιK] → [Dᵐ, ιK]. This says that for every W, every m-cell of 𝒦(W, ιK) factors through the collapse, that is, it is `inv`. ∎

*Points to check.*
- The place where this could go wrong is step 2, that the free fibration in 𝒦 sees no more than the one in Cat_ω. The ω-categories with a distinguished class of arrows violate Proposition H: in [D¹, ⟦D²⟧] the 2-cell gives an arrow whose components are identities, so it is distinguished, but it is not in the image of ι. They also violate descent. Glue ⊤ and ⟦D¹⟧ over ⟦D²⟧ = Σ⟦D¹⟧, with the identity as the action, to a fibration E. Let W be ⟦D¹⟧ with its arrow distinguished. The generating 2-cell gives a map a : W ⊗ ⟦D¹⟧ → ⟦D²⟧, which preserves the class, because the pure arrows of W go to identities. By descent over the lax colimit W ⊗ ⟦D¹⟧, the restriction a*E has a transport W → W × ⟦D¹⟧ over W. Its underlying map is (1, 1), and its second component W → ⟦D¹⟧ does not preserve the class. (The lift here is along a Gray cell W ⊗ ⟦D¹⟧, not along a map from W × ⟦D¹⟧, which would invert the 2-cell.) So that structure is not a model of the kernel's rules with descent, and this is the rule that Proposition H uses.
- Steps 1 and 2 use DESC along presentations of ιK by possibly infinite colimits, because [D¹, S] need not be a pasting object. So this is an argument in presentable models.

*The filler half.* For S of dimension n it remains to show that [Dⁿ⁺¹, S] → [∂Dⁿ⁺², S] is an equivalence. Given the corollary, this says that [Dⁿ, S] → [∂Dⁿ⁺¹, S] is a mono. It would follow if Proposition H held for ∂Dᵐ in place of Dᵐ. That does not come from the proof above: ∂Dᵐ is not a retract of a cube, and ι is not known to preserve the pullback [Dᵐ⁻¹, K] ×_{[∂Dᵐ⁻¹, K]} [Dᵐ⁻¹, K]. For m = 2 it does [argued, not checked]. [∂D², K] = [D¹, K] ×_{K × K} [D¹, K] is cocartesian over K by the common target, so by step 1 it is enough to compare the fibres at an object y. Let p : K ↓ y → K be the source projection. K ↓ y is the fibre at y of 1_K ↓ K, and (K ↓ y) ×_K (K ↓ y) is the fibre at y of p ↓ K. Both are preserved by ι, by step 3. So the first open case is m = 3. (The outbox prompt makes the weaker statement that m ≥ 2 is not known.)

*Two details of the proof that a reader of the prompt asked for.* The step from vertices to maps Dʲ → K is formula (2). Mixed cells with an arbitrary parameter X in 𝒦 are covered in Lemma P: in step 2 because the target clause has no condition on X, and in step 3 because a generic u factors through the evaluation on ι[D¹, ΣC].

*The filler half by (K2′) [argued 2026-12-22, "Derive groupoid marks from the core"; checked with a repair by "Check the DJ over L derivation", `reviews/filler-half-k2-prime-check-2026-12-22.md` (PR 1885); the repair read by this thread]. The first version below curried the wrong way and found a cartesian leg; the repair after it removes that leg, and the filler half then needs neither (OG) nor (T-hom-pt).* Write ∂Dᵐ = ΣA with A = ∂Dᵐ⁻¹ (m ≥ 2; ∂D¹ = ⊤ ⊔ ⊤ = Σ∅). Generator-wise lid transport (`grpd-datum.md` §7.1.4, (K2′), with (INV-fac)) applies to the computad pushout ΣA = (⊤ ⊔ ⊤) ⊔_{∂D¹ ⊗ A} (D¹ ⊗ A), and gives, in 𝒦 and in Cat_ω,

    [ΣA, K]  ≃  [A, [D¹, K]]  ×_{[A, K] × [A, K]}  (K × K),        (3)

along [A, s] × [A, t] and the constant maps Δ × Δ. Induct on m, for all K at once. By the hypothesis for A and Proposition H, ι takes [A, [D¹, K]], [A, K] and K to their 𝒦 counterparts, so the filler half is exactly: *ι preserves the pullback (3).* Take it in two steps.
1. *The t-leg is a coslice step.* t : [D¹, K] → K is a cocartesian fibration, and so is [A, t] in Cat_ω. Pulling a cocartesian fibration back along any map commutes with ι: a fibration over ιB is a B-module in 𝒦 (Proposition H, step 2), and base change is restriction of the module. So ι preserves the pullback along Δ in the t-coordinate. The result is Q = ∐_k [A, K ↓ k] glued over K, with Q → [A, K] induced by the slice projections.
2. *The s-leg is a slice step.* What remains is the pullback of Q → [A, K] along Δ, which is [A, K(x, y)] fibrewise. But s is a *cartesian* fibration, and so is Q → [A, K]. The order does not help: taking s first meets the cartesian leg at once. At K = ΣC the same shows up directly. ev₁ : [ΣA, ΣC] → ΣC is cocartesian, with fibre ⊤ over 0 and an F over 1, and the action is c ↦ const_c. But F → ΣC by ev₀ is cartesian, the contravariant collage of Δ : C → [A, C]. Its restriction over one arrow c is [A, C] ⊔_S (S ⋆ ⊤) with S the slice [A, C] ↓ const_c.

So the fibred (K2′) route reduces the filler half to one statement: *ι preserves pullbacks of cartesian fibrations of the form [A, s]*, or equivalently the gluing of contravariant collages in 𝒦. That is the slice half of (BC) above, i.e. (OG), or DESC₀'s op mirror. Coslice steps are free. Slices at points are free too, because K ↓ y is the fibre of the cocartesian t over y, so ι(K ↓ y) ≃ ιK ↓ y. What fails is the pullback along s parametrised by [A, –], where the fibre is taken over a constant diagram and not over a point.

A retract argument through the coslice does not close it either. E_b is a retract of E ×_B (b ↓ B) by pulling back to the initial object 1_b, and the coslice side is preserved. Identifying the 𝒦-fibre with ι(E_b) then needs the unit of that retraction to be `inv` at a generic W over 1_b, which is the mark-reflection question again. **Status:** along this route, the filler half for m ≥ 3 follows from (OG) for the fibrations [A, s], and needs nothing else. The converse is not shown. Two inputs are argued, not checked: that [A, t] is cocartesian in Cat_ω, with pointwise cocartesian lifts, and that base change commutes with ι. (OG) stays the single open step of §5.3, and its outbox prompt is `truncation-from-homs-at-points-request.md`.

*Repair: curry the other way, and the s-leg is a comma.* Since W ⊗ (D¹ ⊗ A) = (W ⊗ D¹) ⊗ A, the cotensor convention (parameter first) gives [D¹ ⊗ A, K] = [D¹, L] with L := [A, K]. (K2′) applies to ΣA presented from D¹ ⊗ A as well. For A = ∂Dᵐ⁻¹ both orientations give ∂Dᵐ, since globe boundaries are self-dual. So

    [ΣA, K]  ≃  [D¹, L]  ×_{L × L}  (K × K),        (3′)

along the ends s, t of the arrow object of L and Δ × Δ, with Δ : K → L constant.
1. *s first.* [D¹, L] ×_{L, s} K is the lax comma Δ ↓ L, that is q ↓ L for q = Δ. Proposition H step 3 shows ι(q ↓ L) ≃ ιq ↓ ιL for every q : Q → L in Cat_ω. Its reduction to Q = Dʲ is by colimits in q, so any Q and L are allowed. This is the same side of the comma: step 4 there reads q ↓ K as [D¹, K] ×_{K, s} Q.
2. *t next.* q ↓ L → L by the target is a cocartesian fibration (step 3 there), and pulling it back along Δ : K → L is base change, which commutes with ι (point 1 above).
3. *Induction.* ιL ≃ [ιA, ιK] by the hypothesis for A = ∂Dᵐ⁻¹, for every K. The base is A = ∂D¹ = ⊤ ⊔ ⊤, with L = K × K, using Lemma P.

**So ι[∂Dᵐ, K] ≃ [∂Dᵐ, ιK] for every m and every K in Cat_ω.** With Proposition H: for S a pasting object of dimension n, [Dⁿ⁺¹, S] → [∂Dⁿ⁺², S] is ι of an isomorphism in Cat_ω, composed with the two comparisons, so it is an equivalence. That is the filler half of (O-pd). Together with the corollary, **every pasting object of dimension n satisfies `trunc n` without (T-hom-pt), (OG) or (BC)** [argued; it rests on Proposition H and Lemma P, which have been checked and repaired, and on (K2′) with (INV-fac)]. (OG), (OG₀) and (EXT) below are no longer needed for the filler. Their other uses should be re-audited: slices at points are also free, being fibres of the cocartesian t.

*This thread's reading of the repair.* It is correct. (3′) needs no lid transport beyond the fact that a lax cotensor sends the pushout ΣA to a pullback. In step 1, L = [A, K] is an object of Cat_ω, and Proposition H step 3 is stated for every map q : Q → K in Cat_ω, so it applies to Δ : K → L. The argument uses nothing about pasting objects: **if K in Cat_ω is an (n, n)-category, ιK is `trunc n`.** So objects ιK of this kind give no countermodel to (T-hom-pt). (This does not cover an ιK whose homs are truncated in 𝒦 while K is not an (n, n)-category, since ι need not be conservative.) (BC) and (OG) have no other use in this note: they were introduced only for pasting objects of dimension ≥ 3. They do not give (GD), which concerns a generic C.

*A form of (OG₀): extension by an initial object [argued; checked with two readings made explicit, `reviews/ext-implies-og0-check-2026-12-22.md`; no longer needed].* Write M^c := ⊤ ⊔_M (M × ⟦D¹⟧), with M × {0} collapsed to the point 0, so that (OG₀) says M^c ≃ Π₁(M). For φ : W → ⟦D¹⟧ let W₀, W₁ be its fibres. Consider:

    (EXT)   for every φ : W → ⟦D¹⟧ and every P with an initial object 0, restriction to W₁ is an equivalence
            {g : W → P with g|W₀ constant at 0}  ≃  𝒦(W₁, P), for core cells.

Here "g|W₀ constant at 0" is the homotopy fibre of restriction to W₀ over the constant map: a map g with an invertible cell from g|W₀ to it.

*(EXT) implies (OG₀).*
1. 0 is initial in M^c. The meet ⟦D¹⟧ × ⟦D¹⟧ → ⟦D¹⟧ induces a map M^c × ⟦D¹⟧ → M^c from the constant map 0 to the identity, and its component at 0 is an identity. This uses only that – × ⟦D¹⟧ preserves the pushout.
2. Apply (EXT) to Π₁(M) → ⟦D¹⟧, whose fibre over 1 is M, and to the inclusion M → M^c. The fibre over 0 is ⊤, because the points 0 and 1 of ⟦D¹⟧ are disjoint. This gives r : Π₁(M) → M^c. Let j : M^c → Π₁(M) be the comparison.
3. j ∘ r is the identity, because a map into Π₁(M) over ⟦D¹⟧ is determined on the fibre over 1. (r is over ⟦D¹⟧, by uniqueness in (EXT) for P = ⟦D¹⟧.)
4. r ∘ j is the identity, because M^c is a pushout. At the point both maps are 0. On M × ⟦D¹⟧ both restrict to the inclusion over 1 and to 0 over 0, so they agree by uniqueness in (EXT) for W = M × ⟦D¹⟧. The fibre of M^c over 0, which is not known, is not used.

*(OG₀) implies the existence part of (EXT).* W maps to Π₁(W₁) ≃ (W₁)^c by the identity of W₁. The arrows 0 → f(w) of the initial object give (W₁)^c → P. Uniqueness is not shown.

So what is missing is left Kan extension along the inclusion of a cosieve, where the value outside the cosieve is an initial object. The obvious construction is circular. The module Hom(f, –) extends from W₁ to W by Π along W₁ → W, but a representing section of the extension is the map W → P that is wanted. The form (EXT) mentions no collage and no cartesian fibration, so it may be the easier one to look for a countermodel to.

(T-hom-pt) for a generic C is written up as `conjectures/answered/truncation-from-homs-at-points-request.md`.

## 6. What changes

- **Spec §9.1, kernel summary.** (T-init) is stated for the signatures of §1 and listed as a lemma. `trinit_Δ` names the computed term. As for the other lemmas, the checkers keep the clause as a decidable shortcut until the elaborator produces the term.
- **(O-pd)** becomes a lemma and (T-hom-pt) a clause (since then a lemma too) of spec §9.1 and the kernel summary, with the operation symbol `trhom` in place of `trpd_Γ′`.
- **kcheck.** `inv` operations must have source X. Vignette 30 is updated.
- **Kernel soundness §39.7.** For a lemma there is no separate obligation (c′): the datum is a term, so the gluing of INIT, DESC, SUB and chapter 8 covers it. The Proposition there stays as an independent argument, and its cases 1 and 2 with several inputs are no longer used. Case 1's first step, which the review found missing, has since been written out and read (`t-init-inv-operations.md` §2), but nothing depends on it now.
- **Lemma W** is not needed for (T-init).

## 7. Open

1. The term `trinit_Δ` built by the native checker for ℕ, lists and trees, so that the shortcut can be compared with it. Owner: this thread; "Build one integrated Agda kernel" for Agda. **Needs Prop. U in the checker.** Lemma F uses ordinary recursion, recursion into residuals (both exist: `05-nat`, K14) and splittings of a generic W over ⊤ ⊔ ⊤. The checker's descent is DESC₀ over groupoid pieces (K15), so even P(ℕ) ≃ ⊤ ⊔ P(ℕ) is out of reach today. *Plan.* One mark clause is enough: for f : W → A ⊔ B, the canonical comparison (W ×_{A⊔B} A) ⊔ (W ×_{A⊔B} B) → W is `inv`, spec §9.2's (U-⊔), recognised as a term in the way K15 recognises `gcmp`. The pieces need not be groupoids, and no cocartesian structure is written, because the clause is a consequence of DESC-univ along a map to ⊤ ⊔ ⊤. Uniqueness of maps out of W then comes from BREP's uniqueness for the coproduct. Disjointness comes from gluing ⊤ and ∅ over ⊤ ⊔ ⊤, whose pieces are groupoids, and the same clause. **Owner since 2026-12-23: "Build a runnable kernel checker and dogfood proofs"** (handed over). (U-⊔) is not added as a clause: it is derived from (DESC₀), (DESC-univ), (DESC₁), (DESC₂) and `cocart` evidence for f, which needs the scheme and evidence layer (`t-init-terms-plan.md`).
2. ~~(GD) of §5.3, the one step left to derive (T-hom-pt) for a generic C~~ Done: (T-hom-pt) is a lemma (`rule-replacements.md` Part B). (GD), (BC), (OG) and (EXT) have no use left.
3. (T-hom-pt) in the checkers. Neither has it, nor (O-pd); `Uniform/ObjectMarks.agda` has (O-pd) as a clause of its mark model. Owner: this thread for the native checker, "Build one integrated Agda kernel" for Agda.
