# Check: the descent proof with Fib(X) by lifts

*2026-12-23, "Find what was smuggled into the kernel", at the coordinator's request. Objects: `fibrations-by-lifts-sheet-text.md` §§2, 3 (PR 3298), against `descent-comparison-form.md` and Proposition B of `lost-results-still-wanted.md` §2. Argument level; **§§2 and 3 are new proofs, read and right** (`descent-proof-with-lifts-reading-2026-12-23.md`, three precisions). f ; g is f first. Fib(X) = (E, p, α, o, ℓ, c, j : Inv(P)). I = ⟦D¹⟧.*

> **Two versions.** The first proposal of PR 3298 fails (§1). PR 3302 added a second route, found independently of §3 below, and it is the same proof: write down the inverse of P from α and the unit, and test the invertibility of α · ρ on the pieces. Its lemma needs one more hypothesis and one more step (§1a). With them it is right.

## Verdict

1. **Proposition B holds for the new Fib(X)** (§3).
2. **The lemma "Inv(P) iff Inv(α · ρ)" is false as stated,** "given o, ℓ, c". It holds given also the unit a, with t (§1a). So a and t have to be glued too, and they can be.
3. **Both tests pass** with a and t given: 1_X with directed 2-cells, and the endo-cell over ⊤ (§1a).
4. **T P is the pushout of the pieces.** It is a case of the rule (universal)⁻ at ≡ (§1b).
5. **Every other step of the descent proof carries over** (§4). Two of them, Lemma 1 of `lost-results-still-wanted.md`, and the rule (universal) itself use a fact that was built into the old form and now has to be proved: the naturality squares of ℓ are invertible at arrows of T E with an invertible filler. This is Lemma N (§2).
6. **What it rests on:** (lift) at an arrow, for arrows into T E. It is on the sheet, and the free fibration needs it anyway. No u, and no triangle.

## 1. Step 3 of the first proposal

*The step.* For t in T E_v and a general e : W → P, "write e as glued from W ×_P E_w over the pieces. Then the cells α t → e factor through the gluing."

*It is false.* An arrow in a colimit between points of two pieces need not lie in a piece. Take G := I and H := I over I ⊔_⊤ I, glued at a point. The composite of the two arrows starts in G and ends in H, and is an arrow of neither. So j_P does not reduce to the j_v along the variable e. *Step 2* (the colimit along t) is right, and is not needed.

## 1a. The lemma of the second route

ρ_t := (ℓ_t, |o|⁻¹) : t → η(α t), with filler c. θ_t := α(ρ_t) ; a_{α(t)}.

**Without the unit it is false.** Take X = ⊤, so T E = E. Let α : E → E be a reflection onto a full subobject, for example the free groupoid on a category, and ℓ : 1 → α its unit. o and c are trivial. Then ρ = ℓ, and α · ℓ is invertible, since a reflection is idempotent. But P sends v : α(x) → y to ℓ_x ; v : x → y, and this is an equivalence only if y is in the subobject. So Inv(α · ρ) holds and j fails. The proof in the note uses "a_e" in (⇐), so it assumes the unit silently.

**With a and t it is true.** (⇐) is Lemma R in §3. (⇒) is Lemma T (ii) in §2. The step "P(α · ρ followed by a) is the point y" is ℓ_t ; α(ρ_t) ; a ≡ ℓ_t. It needs that the naturality square of ℓ at the arrow ρ_t is invertible. ℓ is a lax cell, so that is not automatic. It is Lemma N. In (⇐), "by the naturality of ρ" has the same gap, and there Lemma N is not available, since j is not known. Lemma R gets around it with the map α alone.

**The two tests.**

| | α · ρ | j | |
|---|---|---|---|
| 1_X, X with directed 2-cells | α = cod, ℓ = uni. ρ at f : x → y is the arrow (f, 1_y) : (x, f) → (y, 1_y), and cod sends it to 1_y, naturally. So α · ρ ≡ 1, although the naturality cells of ℓ may be directed | holds | agree |
| endo-cell γ over ⊤, components 1, naturality cells γ_w | T E = E, α = 1, so α · ρ = ℓ, as a cell between maps. a ≡ 1. ℓ has an inverse only if every γ_w has one | fails if some γ_w has none, (b) of `fibrations-by-lifts.md` §3 | agree |

In the second row Inv has to be read for the cell between maps T E → E. At points α · ρ is the identity, so the test at points would accept it.

## 1b. T P is the pushout

Let P := G ⊔_D H at ≡, over X. The source projection [I, X] → X is a cartesian fibration. Its base change F := P ×_X [I, X] → P is one too, and F is T P. Now (universal)⁻ at T = ≡, for S := P and this F, says that F is the pushout of its restrictions to G and H over that to D. The restriction to G is G ×_P (P ×_X [I, X]) ≃ G ×_X [I, X] = T G, because G → P → X is ≡ p_G, and the same holds for H and D. ∎ So this is an instance of the rule and not a further argument. It uses neither (DESC-maps) nor Proposition B. For a finite diagram, iterate.

## 2. Two lemmas for any fibration

Let F : Fib(X). An arrow of T E from t₀ = (e₀, f₀) to t₁ = (e₁, f₁) is a pair a : e₀ → e₁, k : cod t₀ → cod t₁ with a filler between a ▹ p ; f₁ and f₀ ; k, by (lift) at an arrow. Call it **strong** if the filler is of type ≡.

> **Lemma N.** At a strong arrow φ = (a, k), the naturality cell of ℓ, between a ; ℓ_{t₁} and ℓ_{t₀} ; α(φ), is invertible. The same holds in families.

*Proof.* The cell a ; ℓ_{t₁} lies over a ▹ p ; f₁ ≡ f₀ ; k, so it is a point of Q at t₀. By j there is w₀ : α(t₀) → α(t₁) over k with ℓ_{t₀} ; w₀ ≡ a ; ℓ_{t₁}. Apply j to arrows of L and Q along φ that start at the point 1 of α(t₀) and end at the point 1 of α(t₁) followed by a variable w. It says that pasting with the naturality cell n_φ is an equivalence from the cells between α(φ) and w to the cells over the base between a ; ℓ_{t₁} and ℓ_{t₀} ; w. By j at t₀ the second are the cells between w₀ and w. Both equivalences are natural in w. So α(φ) ≃ w₀, by an invertible cell under ℓ_{t₀}, and n_φ is that cell. ∎ The argument is the same for either direction of n_φ.

Let a_e : α(e, 1) ≡ e be the unit, from §2 of the sheet text (that derivation is right).

> **Lemma T.** (i) ℓ_{(e, f)} ≡ a_e⁻¹ ; α(1_e, f), where (1_e, f) : (e, 1) → (e, f). (ii) The cell θ_t := α(ℓ_t, |o|⁻¹) ; a_{α(t)} : α(t) → α(t) is ≡ 1.

*Proof.* (i) is Lemma N at (1_e, f), with ℓ_{(e,1)} ≡ a_e⁻¹. (ii) The arrow (ℓ_t, |o|⁻¹) : t → (α(t), 1) is strong, by c. By Lemma N, ℓ_t ; θ_t ≡ ℓ_t ; ℓ_{(α(t),1)} ; a ≡ ℓ_t. Its base component is an identity. So P(θ_t) ≡ P(1), and θ_t ≡ 1 by j. ∎

## 3. Proposition B

> **Lemma R (recognition).** Let p : E → X have α, o, ℓ, c, and a : α(e, 1) ≡ e, with t : a lies over the identity. If θ is invertible, then Inv(P).

*Proof.* Define S : Q → L. A point (a′, k, r) of Q at (t, e), with t = (e₀, f), is a strong arrow (a′, k) : t → (e, 1) of T E. Put

    S(a′, k, r) := α(a′, k) ; a_e.

S is a map of whole objects, because (a′, k) is an arrow between maps Q → T E, by (lift) at an arrow. Let m_t := a_{e₀}⁻¹ ; α(1_{e₀}, f) : e₀ → α(t).
1. *m_t ; S(a′, k, r) ≡ a′.* The left side is a⁻¹ ; α((1, f) ; (a′, k)) ; a_e. By r, (1, f) ; (a′, k) is the arrow (a′, a′ ▹ p) : (e₀, 1) → (e, 1), which is η applied to a′. By naturality of a, which has type ≡, the result is a′.
2. *ℓ_t ≡ m_t ; θ_t.* This is 1 at the point (ℓ_t, |o|⁻¹, r_c), where S is θ_t.
3. *S(P(v)) ≡ θ_t ; v.* As an arrow of T E, P(v) is ρ_t : t → (α(t), 1) followed by η(v). So S(P(v)) ≡ α(ρ_t) ; α(η v) ; a_e ≡ α(ρ_t) ; a_{α(t)} ; v.
4. *P(θ_t⁻¹ ; S(q)) ≡ q.* The first component is ℓ_t ; θ_t⁻¹ ; S(q) ≡ m_t ; S(q) ≡ a′, by 2 and 1. The base component is k, by naturality of o and by t, as θ lies over an identity. The component at uni is r, moved along these cells.
5. By 3 and 4, q ↦ θ_t⁻¹ ; S(q) is inverse to P on both sides. ∎

No arrow of E had to be decomposed, and naturality of ℓ is not used.

> **Proposition B, part 1.** Let P be the colimit of fibrations E_v over X along maps of fibrations q, with every index cell labelled. Then P → X is a fibration, the maps E_v → P are maps of fibrations, and a map P → F over X is one iff its restrictions are.

*Proof.*
1. T P is the colimit of the T E_v, by (universal)⁻, as before. The maps α_v ; q_v agree along the diagram, by the invertible cells c_q. So they give α_P, and in the same way o_P.
2. The units a_v agree along the maps q. The unit is determined by j, and a map of fibrations carries lifts to lifts. So they glue to a_P, with t_P.
3. ℓ_v followed by q_v agree along the maps q, since these carry lifts to lifts. So ℓ_P and c_P are glued. θ_P is a term in these data, so it restricts on T E_v to the image of θ_v, which is ≡ 1 by Lemma T.
4. A cell between maps out of a pseudo colimit is invertible iff its restrictions are (C-3 of `colimits-fibre-by-fibre-check-2026-12-23.md`). So θ_P is invertible, and Lemma R gives Inv(P_P).
5. By 3, ℓ_v followed by q_v is the restriction of ℓ_P, so E_v → P is a map of fibrations. For a map h : P → F, c_h is a cell between maps out of T P, so it is invertible iff its restrictions are. ∎

*This is the old proof.* θ is the old cell α · ρ, up to the unit. What is new is Lemma R, which says that the old condition gives j, and Lemma T, which says the converse. So **given a and t, and with (lift) at an arrow, the old and the new Fib(X) are the same notion.** The new form keeps its advantage: its statement needs no connection.

*Part 2* and Proposition B′ hold with this part 1. In B′ the cells a, o, t descend to L because maps and cells out of a localisation are those of E that invert the family, and θ_L is invertible because its restriction to T E is.

## 4. The other steps

| Place | Uses | Verdict |
|---|---|---|
| `descent-comparison-form.md` §1: the canonical map L(t) → E | the squares of the lifts e → t(e) at vertical arrows are invertible | **Lemma N.** The arrow (e, c) → (e′, c) has an invertible filler, since the arrow e → e′ is vertical. The sheet text does not list this. As a term: `descent-comparison-form.md` §1a |
| §2 Lemma 1 | equivalences over the base are maps of fibrations | ✓, §2 of the sheet text |
| §2 Lemma 2 | an arrow that starts in a monic fibration stays in it | ✓. ℓ is an arrow of E over the given arrow |
| §2 Lemma 3 | Proposition B, part 1 | ✓, §3 above |
| §3, the parameter W | the vertical cotensor of E′ by W is a fibration | ✓. A cell between maps U → V_W is a cell with inputs (W, U, I), so j for E′ at (W, U) gives j for the cotensor. The base component is constant in W on both sides of P, so P restricts |
| §3.1 | a transport-preserving n sends the lift of e to the lift of h₀(e) followed by its comparison | ✓. This is now the definition of c_h |
| §3.2, ĥ | α₁ is a map of fibrations T E₁ → E₁; ĥ ∘ η ≡ h | ✓, by associativity and the unit, §2 of the sheet text. T E₀ is a fibration by (DJ-cocart_L) |
| §3.2 Lemma 4 | composites with the monic fibration ι₁; Lemma 3 | ✓. Composites need no square |
| §3.2 Lemma 5 | (x, 0) ↓ S is a fibration, and the transport of 1_x along w is w | ✓, with S₁ |
| §3.3 step 1 | α at the arrows (ℓ_c, 1) : (e, w ∘ c) → (t e, w) and (1, c) : (e, w) → (e, c ∘ w) | ✓. The first is the cell of (tr-comp), by Lemma N as in Lemma T (ii). The second is a lift up to (tr-comp), by Lemma N as in Lemma T (i) |
| §3.3 steps 2, 3 | (tr-comp) | ✓ |
| `what-could-still-go.md` §2, the case ≡ | Cyl(m) is a fibration | ✓, by Proposition B and (effective) |

So no step used u or its triangles. The places that used the old ρ without saying so are the first row and §3.3 step 1, and Lemma N covers both.

## 5. Corrections to `fibrations-by-lifts-sheet-text.md`

1. §3: drop the first proposal. In the second route, add a and t to the hypotheses of the lemma and to the data that are glued, and use Lemma R for (⇐) and Lemma N for (⇒).
2. §3, the row of Lemma 1: "R ζ is the cell α(η ◃ ℓ) at u_! e, which the unit a inverts" is not the right cell. R ζ is α(ℓ_u, 1), which is θ followed by the inverse of the unit. It is invertible by Lemma T (ii), so by j and Lemma N, and not by the unit alone.
3. §0: "has no direct translation" can go. The old line "Inv(α_P · ρ_P) holds on P" becomes "θ_P is invertible", and Lemma R turns it into j.
4. Add Lemma N to §2. It is used in the canonical map of (universal), so by the rule itself.
5. §0, on the order: (lift) at an arrow is now needed for Proposition B too, and it is on the sheet.

## 6. Items

| Item | Owner |
|---|---|
| A reading of §§2, 3 | done, "Settle the kernel mark judgment" |
| The corrections of §5 | "Settle the kernel mark judgment", or whoever makes the sheet edit |
| Soundness of the new Fib(X) | "Prove the whole kernel sound" |
