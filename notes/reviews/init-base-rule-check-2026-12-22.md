# Check of (BASE): initial models with sorts over bases

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger E11. Subject: `semistrict-surface-r4-check-2026-12-22.md` §2 (Lemma 2.1, Theorem 2.2), rule (BASE) in spec §9.3, and the displayed operations in `kernel-soundness.md` §34.10. Argument level. Nothing was run: neither checker has based sorts with these features.*

## 0. Verdict

**The method is right, and the theorem holds after one hypothesis is strengthened. As stated, Theorem 2.2 is false, and spec §9.3 still admits two families of contexts that collapse. Both are repaired in the spec with this review (§4).**

| Point | Verdict |
|---|---|
| Lemma 2.1 | **Holds**, including homs, lax cotensors and marked limits |
| Sorts, unmarked operations and cells, any accessible base | **Holds** |
| Marked cell, marked operation, bases fixed | **Holds** |
| The same, when a base depends on earlier sorts | **Gap.** The condition on bases is asked of too few sorts. Counterexamples in §2 |
| Marks other than `inv` | **Gap.** (BASE) tests `inv` only, but Δ may also carry gap marks and `ps`. Counterexamples in §3 |
| `grpd_k` relative to the base, as orthogonality | **Holds** |
| Corollaries 2.3 and 2.4 | 2.3 holds. 2.4 holds with the repaired hypothesis |
| §34.10, displayed operations | **Holds** for fixed bases and for bases that satisfy the repaired condition (§5) |

## 1. What holds

**Lemma 2.1.** (a) D^▷ has a terminal object, so it is weakly contractible, and constants are good. (b) Each listed former is a limit, or a cotensor by a fixed object. Both commute with limits. A partially lax or marked limit is an ordinary limit of cotensors and of their subobjects of invertible cells, and "invertible" is detected componentwise in a limit. Hom_F(x, y) is the fibre of [⟦D¹⟧, F] over (x, y). For it the points must be natural in the model, which holds since they are terms and morphisms are strong. (c) The limit of pairs (M_a, X_a → B(M_a)) has X = B(lim M_a) ×_{lim B(M_a)} lim X_a, for any functor B. Correct, also for the empty diagram, where X = B(t).

**Operations.** A lift of s_M through T(M) → T♭(M) is a compatible family of lifts through T(M_a) → T♭(M_a), because the square defining relative goodness is a pullback. The assignment is unique, so mapping spaces into the limit are the limits of mapping spaces. At t the map T(t) → T♭(t) is an identity, so the structure on t is unique and t stays terminal. Cells: the same with S ⊗ Dᵏ and a fixed boundary.

**Relative object marks.** In 𝒱 an invertible m-cell is the same as a degenerate one, up to contractible choice, since 𝒱's objects are complete. So "u is `inv` when u ▹ p is", for every u of level ≥ k, is orthogonality to Dᵐ → Dᵐ⁻¹ for m ≥ k. Right orthogonal maps are closed under limits of arrows and under base change along *any* map. So this step needs no condition on the base. The absolute mark follows when B has it.

## 2. Gap 1: bases that depend on earlier sorts

The proof of the marked operation says "S and T are good". By Lemma 2.1(c), a sort in S is good only if its base is. The theorem asks this only for sorts that *receive* a marked entry. The spec asks it of the same sorts, by a syntactic test that does not look at the bases of the sorts occurring in the base.

**Counterexample (source).** Fix an object K. For an object Z let J(Z) be the pushout of Z ← Z × K → K. Then J(⊤) ≃ ⊤ and J(∅) ≃ K. Let

  Δ = ( Z,  X over J(Z),  Y,  d : X → Y `inv`,  y : ⊤ → Y ).

- *It is admitted.* Y has no base, so neither d nor y needs a companion, and the marked entry goes into Y. The source of d is the sort X. At t_Δ, d is J(⊤) → ⊤, which is `inv`. All hypotheses of Theorem 2.2 hold.
- *There is no initial model.* A model is an object Z with a map X → J(Z) and a point of X. Let σ_k be the model Z = ∅, X = Y = K, y = k, for a point k of K. An initial model μ maps to σ_k, so Z_μ → ∅ and hence Z_μ ≃ ∅. Then y_μ gives one point of J(∅) ≃ K, and strictness of the morphisms up to `inv` cells makes it equivalent to k, for every k.
- *So the rules collapse K.* The argument uses only INIT-J1 and strict initiality of ∅. It joins any two points of any object K by an invertible cell.

*Where the proof breaks.* X(lim M_a) is not lim X(M_a), since J does not preserve limits, so lim d_{M_a} is not d_M.

**Counterexample (target).** A sort can have a base that passes the target test and still not be good: X₂ over X₁, with X₁ over J(Z). Take K = ⟦D¹⟧ with its generic cell γ : k₀ → k₁, points of X₁ over k₀ and k₁, an unmarked cell b of X₁ over γ, points of X₂ over those, and r : x₂ ⇒ y₂ `inv` over b. At t_Δ everything lies in J(⊤) ≃ ⊤, so β is `inv` and (BASE) holds. In a model b, and hence γ in J(Z), is invertible.
- Z = ⊤ and Z = ⊤ ⊔ ⊤ carry models, with X₁ = J(Z) and X₂ = X₁. Z = ∅ does not, since J(∅) = ⟦D¹⟧.
- An initial model μ would have Z_μ nonempty. The model on ⊤ ⊔ ⊤ has the swap as an automorphism: the cells k₀, k₁ and γ come from K, which the swap fixes.
- So rec and rec ; swap are both model morphisms from μ and must agree. Then each point of Z_μ goes to a component of ⊤ ⊔ ⊤ fixed by the swap, and there is none. So there is no initial model.

**Repair.** Define a sort X_i to be **tame** if B_i is built from fixed objects and tame sorts by the target formers: homs, cotensors and lax cotensors by fixed objects, and finite limits. An unbased sort and a sort over a fixed base are tame. Then:
- every sort in the target of a marked entry must be tame;
- every sort in the source of a marked *operation* must be tame.

By Lemma 2.1 and induction, tame sorts are good, so S, T and T♭ are good, and the proof of Theorem 2.2 is right as written. The sources of marked *cells* need nothing. The condition is decided by a walk on the context and is stable under substitution. All uses found in the notes satisfy it (R over X × X, Im_B, R-U over Θ₀, the span bases).

## 3. Gap 2: marks other than `inv`

(BASE) asks that t_Δ satisfies "every `inv` mark". Δ may carry two other marks on entries: gap marks on multimap entries (spec §9.3, (E2)) and `ps` on cells (chapter 3, §3.2). Each is preserved by composing with p, so the same collapse occurs.

- **Gap mark.** Δ = (X over B, m : (A, W ▸ X) mix(A|W)) with companion s : (A, W ▸ B). In a model, m ; p ≅ s, so s inverts all mixed cells. For s = m_{A,W} with B = A ⊗ W there is no model at all. The generic model's m carries the mark, so the rules give s the mark, by (MIX-intro) or by whiskering its square with p. At A = W = ⟦D¹⟧ this **makes the Gray interchanger invertible**.
- **`ps`.** Δ = (X over B, u, v : S → X, r : u ⇒ v `ps`) over a cell β of B that is not pseudo. For an earlier cell y, the Gray cell y ⊗ r is invertible, and so is its image y ⊗ β.

**Repair.** (BASE) must test **every** mark on an operation, cell or multimap entry. The theorem extends. Both marks say that a specified family of cells of T(M) is invertible, and the family over M maps to the families over the M_a. T and T♭ are good by tameness, so the marked-cell step applies. The sources of such entries need no condition: a cell of S(M) that becomes degenerate in S(M_a) still has an invertible image. Without a base T♭ is ⊤ and the test is vacuous, so Corollary 2.3 extends too.

## 4. The rule after the repair

Spec §9.3 now says:
1. t_Δ satisfies every mark of Δ on operations, cells and multimap entries (`inv`, gap marks, `ps`);
2. every sort in the target of a marked entry, and in the source of a marked operation, is tame.

With these two changes I found no context that meets the syntactic rule and not the hypotheses. The places I looked:
- *Points that are composites.* In Hom_X(x, y), T♭ uses x ; p and y ; p, evaluated at the model and not at t. The proof uses them that way.
- *Fixed objects* in a marked source: good, so only (BASE) restricts them.
- *Untame bases without marks:* sound, since the sort and operation steps use any accessible base.
- *Contravariant bases:* excluded by the general clause that no sort occurs contravariantly. The spec now says so for bases explicitly.
- *`⋆^{≤n}` over a base:* its filler is an unmarked cell entry in the slice, with an accessible source.
- *Cone targets:* evaluation at the initial model, so nothing is needed.

## 5. The displayed operations (`kernel-soundness.md` §34.10)

**The step holds for fixed bases, and for tame ones.** I re-derived it.
- *Carrier.* U = GM ×_{GB} P_B is terminal among displayed carriers over M whose structure map lies over the displayed base.
- *T′(U) ≃ G(T M) ×_{G(T♭)} T♭′(P_B).* True at a sort, and preserved by each target former of Gl, since these are limits and relative cotensors. For fixed bases T♭(M) ≃ T♭(t_Δ). For the points in Hom_X(x, y), this uses the structure cells of ! : M → t_Δ.
- *The two components of d_U* agree in G(T♭) by the over-base cell of d **and** naturality of s along !. The second is a structure cell of !, so it is available. The text names only the first.
- *Marked d.* S′(U) and T′(U) are pullbacks, and d_U is the map induced by three equivalences: G(d_M), G(s) at t_Δ and the displayed s at t_Δ. The last is an equivalence because (BASE) is a derivation or evidence, which the gluing interprets.

*Limit.* If B_i depends on earlier sorts and is not tame, U_i is not GM_i ×_{G(B_i t)} P. The terminal carrier must be defined by recursion, U_i := GM_i ×_{G(B_i M)} B_i′(U_{<i}). Then T′(U) ≃ G(T M) ×_{G(T♭ M)} T♭′(U), and d_U has the displayed s at U as second component. Such sorts take no part in marked entries, so the marked step is not affected. The change-of-base step of §34.7 needs the same recursion. I added this to §34.10.

*Not checked here:* the claim in the r4 check §4 that (PW) is unchanged. Its cotensor [Dᵏ, A] ×_{[Dᵏ, B]} B is for a fixed B. For a base that depends on earlier sorts it needs an argument.

## 6. Open items

| Item | Owner |
|---|---|
| Read the repaired rule (§4) against the theorem; restate Theorem 2.2 with tame sorts and all marks | "Check the strict inner interchange proof" |
| (PW) for a base that depends on earlier sorts (§5) | same |
| Encode (BASE) with tameness and all marks, in place of the `inv`-only form | "Build one integrated Agda kernel" |
