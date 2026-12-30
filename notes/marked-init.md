# Lax model morphisms for INIT (marked INIT, ledger S44)

> **This note is about an earlier kernel**, whose binding former was BREP. The present kernel has one rule for first and last structures (`spec/kernel-summary.md` §6). The results here are kept for the proofs that cite them.

*Design notes, 2026-12-14. Owner: thread "Finish the universe-free ordinary-math rules" (UFREE). Question from the design-preference audit (`archive/design-preference-audit.md` §2.7): spec §9.3 makes INIT's model morphisms strong, and the recorded reason (pointed objects have no initial model under fully lax morphisms) covers only the all-lax case. What happens when morphisms are lax on unmarked variables and strong on marked ones, as for partially lax limits in chapter 6?*

*Markers as in the other notes: **[proved here]** a proof written out here; **[sketch]** the steps are given but not every coherence is written; **[agda]** machine-checked; **[conj]** unproved.*

---

## 0. Answer

1. **The lax universal property is a theorem of strong INIT, so marked INIT needs no new rule.** With morphisms lax on the unmarked variables (all in one orientation) and strong on the marked ones, the strong initial model μΔ is **lax-initial**: for every model M, the strong morphism rec is an **initial object** of the ω-category Hom_lax(μΔ, M) of marked-lax morphisms (Theorem L, §3). For the opposite orientation (oplax), rec is a **terminal** object. The proof uses only INIT-J1/J2, comma objects (chapter 6) and the pointwise model on a lax cotensor, which spec §9.3's higher clause already uses. So the most general (lax) version is available as a derived rule, (INIT-lax), and standard 4 is met without changing INIT.
2. **"Initial among lax morphisms" in the strict sense (a contractible Hom_lax) is the wrong target.** It fails for every context with non-empty μΔ and no cells between bare projections when all variables are lax (Prop. F, §4), which generalises the recorded counterexample. With partial marking it fails in every example tried (a lax point, a lax 1-cell constructor, a lax successor). By Theorem L it holds exactly when every lax morphism out of μΔ is strong (Cor. L2). The right reading of "lax initial" is the one Theorem L gives, in the same way that a lax colimit is not an initial lax cocone in the strict sense but the representing object of lax cocones.
3. **Mixed orientations have no universal object** in general (§5): with one lax and one oplax point, Hom(μΔ, M) is a product of a coslice and a slice, which has neither an initial nor a terminal object.

So the spec's choice (strong morphisms in the rule) stands, now for a concrete reason: the strong rule is the one with a contractible universal property, and it already implies the lax one. Spec §9.3 gets the derived rule (INIT-lax).

---

## 1. Marked lax morphisms

Let Δ be positive in X (spec §9.3), with some of its variables **marked** (strong) and the rest unmarked (lax). Write a variable as w : S_w(X) → T_w(X) (an operation; a point is the case S_w = ⊤; a k-cell variable is treated as an operation out of S_w ⊗ ⟦Dᵏ⟧ restricted on the boundary, as in §9.3).

Let M, N be models with carriers A, B and h : A → B. The two composites `w_N ∘ S_w(h)` and `h_* ∘ w_M := T_w(h) ∘ w_M` are maps S_w(A) → T_w(B).

**Definition (comparison).** A *lax comparison* for w along h is a map

  c_w : S_w(A) → T_w([⟦D¹⟧, B])   lying over   (w_N ∘ S_w(h),  T_w(h) ∘ w_M)

under the boundary map `T_w([⟦D¹⟧, B]) → T_w(B) × T_w(B)`, where [⟦D¹⟧, B] is the lax cotensor of chapter 6. For marked w it is required to factor through the invertible arrows (chapter 3's `inv`, as a marked cone leg in chapter 6). An *oplax comparison* lies over the pair in the other order.

This definition is the only uniform one. T_w preserves limits, so `T_w([⟦D¹⟧, B])` is the object of "T_w-shaped arrows" of B, and the orientation of every higher cell in the comparison is fixed by the lax cotensor's Gray orientation (chapter 5), not chosen per variable. For a point x : ⊤ → X it is a cell `x_N → h(x_M)`; for an operation into X it is a natural family of arrows `w_N(S h(s)) → h(w_M(s))`; for an operation into Hom_X(x, y) or a lax cotensor [A, X] it is a lax square whose 2-cell orientation is the one of the comma object of chapter 6 (§6.4: arrows of the comma are all cells, with the square oriented by the marked leg).

A **marked-lax morphism** M ⇝ N is h with a comparison c_w for each variable, lax for unmarked w and invertible for marked w, compatible with the cells of Δ. **Cells** between marked-lax morphisms (h, c) ⇒ (h', c') are cells θ : h ⇒ h' with the usual modification condition (c' composed with w_N(S θ) equals θ_* w_M composed with c), and so on at every level. This gives an ω-category Hom_lax(M, N). Strong morphisms are the marked-lax morphisms with every comparison invertible.

**Example.** For ℕ = μ(X, z : ⊤ → X, s : X → X) with z marked and s lax, a marked-lax morphism ℕ ⇝ (B, y, t) is a sequence (h_n) with `h_0 ≅ y` and arrows `t(h_n) → h_{n+1}`. With s marked it is the strong morphism (tⁿ y)_n, up to an invertible cell.

---

## 2. The comma model

Fix a model N on B and a marked-lax morphism (h, c) : μΔ ⇝ N, with η the generic model on μΔ. Let

  Q := B ↓ h = [⟦D¹⟧, B] ×_B μΔ    (pullback of the target map along h),

with projections src : Q → B and π : Q → μΔ. An object of Q is (b, m, γ : b → h m).

**Lemma 2.1 (the comma is a model) [proved here, sketch; needs (PW) of Theorem L, 2026-12-22, repaired the same day (S82 D2)].** Q carries a model of Δ for which src and π are strong (indeed strict) model morphisms.

*Construction.* For w : S_w(X) → T_w(X), define w_Q on S_w(Q) by its three components in

  T_w(Q) ≅ T_w([⟦D¹⟧, B]) ×_{T_w(B)} T_w(μΔ)       (T_w preserves pullbacks).

The μΔ-component is `w_η ∘ S_w(π)`. The arrow component is the composite, in `T_w([⟦D¹⟧, B])`, of
- `w_{[D¹,B]} ∘ S_w(Q → [⟦D¹⟧, B])`, where `[⟦D¹⟧, B]` carries the **pointwise model** (spec §9.3, the higher clause: cotensors of models are models). It lies over `(w_N ∘ S_w(src), w_N ∘ S_w(h π))`;
- the comparison `c_w ∘ S_w(π)`, which lies over `(w_N ∘ S_w(h π), T_w(h) ∘ w_η ∘ S_w(π))`.

Composition of T_w-shaped arrows is T_w applied to the composition map of the lax cotensor, `[⟦D¹⟧, B] ×_B [⟦D¹⟧, B] ≅ [⟦D¹ ∨ D¹⟧, B] → [⟦D¹⟧, B]`, using again that T_w preserves pullbacks. The result lies over `(w_N ∘ S_w(src), T_w(h) ∘ w_η ∘ S_w(π))`, so the three components agree on T_w(B) and define w_Q. A cell variable of Δ is handled the same way, as an operation out of S ⊗ ⟦Dᵏ⟧ restricted on the boundary, with its comparison (k+1)-cell in place of c_w. The cells and compatibilities that Δ requires hold in Q because they hold in N, in the pointwise model and in η, and the comparisons are compatible with them by definition.

*Strictness of the projections.* The first component of w_Q is w_N ∘ S_w(src) and its last is w_η ∘ S_w(π), so src and π commute with every w on the nose (up to the canonical cells of the pullback). ∎

*Where the orientation enters.* The arrow component composes "pointwise image of γ" with c_w. This needs c_w to start where `w_{[D¹,B]}(S γ)` ends, i.e. at `w_N ∘ S_w(h)`. That is the lax orientation of §1. For the oplax orientation, use `Q' := h ↓ B` instead.

---

## 3. Theorem L (lax recursion)

**Theorem L [proved here, sketch; side condition (PW) added 2026-12-22].** Let Δ be positive with any marking, all comparisons lax, and satisfying (PW): every operation whose source mentions X has a right-strong source (X, X-free, ×, F ⊗ X, pseudo limits, colimits) and a right-strong target (X, ⊤, pseudo limits), or is an `inv` cell between right-strong objects (its boundary maps passing only through right-strong objects), or has only `grpd_1` sorts, or is an entry that `grpd_k` or `trunc n` on a sort unfolds to (spec §9.3; repaired 2026-12-22, `reviews/spec-collapse-audit-2026-12-22.md` §2). The earlier escape "is `inv`" without the right-strong condition is false: an `inv` cell out of X/K (maps W ⊗ K → X) need not be natural along the squares a pointwise model needs (counterexample with K = BN in the audit, D2). Lemma 2.1's pointwise model on the lax cotensor does not exist without (PW) (`reviews/init-lax-level-second-reading-2026-12-22.md`). For every model N, rec_N : μΔ → N (INIT-J1) is an initial object of Hom_lax(μΔ, N): for each marked-lax (h, c) the ω-category Hom_lax(rec_N, (h, c)) is contractible. Dually, with all comparisons oplax, rec_N is terminal.

*Proof.* A cell rec_N ⇒ h in Hom_lax is a cell θ : rec_N ⇒ h with the modification condition. Cells between maps into B are maps into the lax cotensor, so θ is a map μΔ → [⟦D¹⟧, B] with source rec_N and target h, i.e. a map s : μΔ → Q with π ∘ s = 1 and src ∘ s = rec_N. Unwinding the model structure of Lemma 2.1, the modification condition for θ says exactly that s commutes with every w up to an invertible cell, i.e. that **s is a strong model morphism** μΔ → Q. So

  Hom_lax(rec_N, (h, c))  ≃  fibre over (1_{μΔ}, rec_N) of  Hom_str(μΔ, Q) → Hom_str(μΔ, μΔ) × Hom_str(μΔ, B),

the map being composition with the strong morphisms π and src. By INIT-J1/J2 and the higher clause, Hom_str(μΔ, P) is contractible for every model P (μΔ is initial among strong morphisms). The source and both factors of the target are contractible, so the fibre is contractible. Existence (a point of the fibre) is rec_Q, corrected by the invertible cells π ∘ rec_Q ≅ 1 and src ∘ rec_Q ≅ rec_N from INIT-J2. ∎

**What is used.** INIT-J1, INIT-J2 and the higher clause; comma objects and the lax cotensor with its composition (chapter 6); the pointwise model on [⟦D¹⟧, B] (already in §9.3's higher clause); limit preservation of targets (positivity). Every step is a construction in the system, so Theorem L is a **derived rule**:

```
(INIT-lax)   N a model,  (h, c) : μΔ ⇝ N  marked-lax
             ⟹  a cell  θ : rec_N ⇒ h  of marked-lax morphisms,
                 unique up to an invertible cell at every level
```

**Corollary L1 (positive data point, §7.4).** For a context whose sources do not mention X (a cellular context, `higher-inductive.md` Thm A), INIT is representability: Hom(μΔ, B) ≃ Mod(B) (Lemma 0 there). That statement does not involve model morphisms at all, so it is the same under every marking. The "lax colimit of the point" of spec §7.4 is of this kind: its laxness lives in the cocones, i.e. in Mod(B), not in the morphisms between models. It is consistent with Theorem L but is not an instance of lax model morphisms.

**Corollary L2 (when lax-initial is initial).** μΔ is initial in the strict sense among marked-lax morphisms (every Hom_lax(μΔ, N) contractible) iff every marked-lax morphism out of μΔ admits an invertible cell from rec, i.e. iff every marked-lax morphism out of μΔ is strong up to an invertible cell. *Proof:* an ω-category with an initial object is contractible iff every object is equivalent to the initial one. ∎

**Examples.**
- Pointed objects (X, x : ⊤ → X), x lax: Hom_lax(⊤, (B, y)) = the coslice y ↓ B (objects b with y → b), whose initial object is (y, 1_y) = rec. In the oplax orientation it is the slice B ↓ y with terminal object (y, 1_y). For B = [1] and y = 1 the slice has the two objects 0 and 1: these are the two inequivalent maps of spec §9.3's counterexample.
- ℕ with z marked and s lax (§1): Hom_lax(ℕ, (B, y, t)) is the category of sequences (h_n, h_0 ≅ y, t h_n → h_{n+1}). Its initial object is (tⁿ y); the cell into (h_n) is defined by θ_0 = the given isomorphism and θ_{n+1} = (t h_n → h_{n+1}) ∘ t(θ_n), which is forced. **[agda]**, 1-truncated: `CaTTExp.HIT.LaxRec`.
- Monoids, (X, i : ⊤ → X, m : X × X → X) with associativity and unit cells, i and m lax: a marked-lax morphism from the initial model (the point with its unique monoid structure) to a monoidal category B is a monoid in B, and Theorem L says the unit monoid is initial in Mon(B), the classical fact.

---

## 4. Strict initiality among lax morphisms fails when everything is lax

**Prop. F [proved here].** Let Δ have no cell variables, or only cell variables whose source and target are composites ending in an operation of Δ (not a bare projection such as π₁ : X × X → X). If every variable of Δ is lax and μΔ has a point ⊤ → μΔ, then Hom_lax(μΔ, N) is not contractible for some model N. So a non-empty μΔ of this kind is never initial among fully lax morphisms.

*Proof.* Let L be the model with carrier μΔ × [1] in which every operation and cell acts as in η on the first factor and lands in level 0 on the second (T_w(μΔ × [1]) ≅ T_w(μΔ) × T_w([1]) since T_w preserves products, and T_w(⊤) ≅ ⊤ gives the constant point "0" of T_w([1])). Every cell of Δ goes between two composites that both land in level 0, so it is the identity on the second factor and L is a model. The maps h₀ = (1, const 0) and h₁ = (1, const 1) : μΔ → μΔ × [1] are both marked-lax: h₀ is strict, and for h₁ the comparison for w is the arrow from `w_L ∘ S_w(h₁)` (at level 0) to `T_w(h₁) ∘ w_η` (at level 1) given by 0 → 1 in [1] (all squares in the poset [1] commute, so the comparisons are compatible with the cells). h₀ and h₁ differ on the point of μΔ, and no invertible cell connects them ([1] has no invertible arrow 0 → 1). ∎

*The excluded cells.* For a cell between bare projections, such as the directed squash sq : π₁ ⇒ π₂, L is not a model (it would need an arrow 1 → 0). Such contexts constrain their models strongly (Prop C′ and Theorem S of `higher-inductive.md` §4.2), and Prop. F says nothing about them.

The proof uses a lax comparison on **every** variable, which is why it says nothing about partial markings. With a marking, the comparison for a marked w has to be invertible, so h₁ is excluded as soon as some marked variable's target mentions X. What happens then depends on the context:
- a lax point next to strong structure (Δ = (X, x : ⊤ → X marked, y : ⊤ → X unmarked)): Hom_lax(⊤ ⊔ ⊤, (B, a, b)) is the coslice b ↓ B, not contractible;
- a lax 1-cell constructor (Δ = (X, x, y : ⊤ → X marked, f : x → y unmarked)): Hom_lax(⟦D¹⟧, (B, a, b, φ)) is the coslice φ ↓ Hom_B(a, b), not contractible;
- a lax successor (ℕ above): the category of lax sequences, not contractible.

**[conj] (S44(b)).** Strict initiality among marked-lax morphisms holds iff every unmarked variable has target ⊤ (a trivial comparison), unless μΔ is initial in the ambient. Not needed for the design: by Theorem L the lax-initial reading is the one that always holds, and Cor. L2 gives the exact semantic condition.

---

## 5. Mixed orientations

If some unmarked variables are lax and others oplax, neither comma works. Example: Δ = (X, x : ⊤ → X lax, y : ⊤ → X oplax), μΔ = ⊤ ⊔ ⊤. Then Hom(μΔ, (B, a, b)) = (a ↓ B) × (B ↓ b), whose objects are pairs (p with a → p, q with q → b). It has an initial object only if B ↓ b does, and a terminal object only if a ↓ B does, which fails for B = [1], a = 1, b = 0 in the respective factor. So a marking is "lax-admissible" iff its unmarked variables share one orientation, and then Theorem L applies. This matches chapter 6, where a partially lax limit has one orientation per dimension fixed by the Gray convention, not a per-variable choice.

---

## 6. Consequences for the spec and ledger

- Spec §9.3: the "Why morphisms are strong" bullet now states the reason (strong is the only reading with a contractible universal property among non-trivial contexts, Prop. F) and adds (INIT-lax) as a derived rule, with Theorem L. No new rule, no change to INIT.
- Ledger S44: closed by Theorem L, Prop. F and §5, with S44(b) (the syntactic criterion of §4) left as a conjecture. S44(b) does not affect the design and is recorded as an open sub-item owned by UFREE.
- Related: `parametricity.md` §5.4 (ledger S46(c)) obtains a one-orientation comparison cell along a lax model morphism by INIT-J1 into a comma, at level 1. Theorem L is the same comma move, with the comparisons as data of the morphism and the conclusion stated as initiality in the lax hom. Since 2026-12-14 the exact form of that comma lemma is settled (`conjectures/answered/diagram-parametricity-r2-2026-12-14.md` §IV.5): the comparison r_B ⇒ h r_A exists exactly when (id_B ↓ h) lifts to a model with strong projections, and fails without that hypothesis (the six-vertex counterexample of r1). This agrees with Lemma 2.1 here, whose comma model Q = B ↓ h carries strong projections by construction because the comparisons c_w are part of the marked-lax morphism's data.
- Agda shadow (standard 9): `CaTTExp.HIT.LaxRec` checks Theorem L for ℕ with z marked and s lax, in 1-categories (existence and uniqueness of the cell from rec into any lax sequence), and Prop. F's two non-isomorphic fully lax morphisms ℕ ⇝ ([1], 0, id).
