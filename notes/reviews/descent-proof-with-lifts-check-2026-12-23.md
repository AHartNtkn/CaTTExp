# Check: the descent proof with Fib(X) by lifts

*2026-12-23, "Find what was smuggled into the kernel", at the coordinator's request. Objects: `fibrations-by-lifts-sheet-text.md` §§2, 3 (PR 3298), against `descent-comparison-form.md` and Proposition B of `lost-results-still-wanted.md` §2. Argument level; **§§2 and 3 are new proofs and unread.** f ; g is f first. Fib(X) = (E, p, α, o, ℓ, c, j : Inv(P)). I = ⟦D¹⟧.*

## Verdict

1. **The proposed proof of Proposition B fails at step 3.** Steps 1 and 2 are right.
2. **Proposition B holds for the new Fib(X),** by another proof (§3). It writes down an inverse of P, from α and the unit. So nothing has to be known about arrows into a colimit.
3. **Every other step of the descent proof carries over** (§4). Two of them, and Lemma 1 of `lost-results-still-wanted.md`, use a fact that was built into the old form and now has to be proved: the naturality squares of ℓ are invertible at arrows of T E with an invertible filler. This is Lemma N (§2).
4. **What it rests on:** (lift) at an arrow, for arrows into T E. It is on the sheet, and the free fibration needs it anyway. No u, and no triangle.

## 1. Step 3 of the proposal

*The step.* For t in T E_v and a general e : W → P, "write e as glued from W ×_P E_w over the pieces. Then the cells α t → e factor through the gluing."

*It is false.* An arrow in a colimit between points of two pieces need not lie in a piece. Take G := I and H := I over I ⊔_⊤ I, glued at a point. The composite of the two arrows starts in G and ends in H, and is an arrow of neither. In general the arrows from E_v to P with a varying end are an object over P, and pulling it back to the pieces E_w gives the objects of arrows q_v ↓ q_w, computed in P. That says nothing about how they arise from arrows of the pieces. So j_P does not reduce to the j_v along the variable e.

*Step 2* (the colimit along t) is right, and the proof below does not need it.

## 2. Two lemmas for any fibration

Let F : Fib(X). An arrow of T E from t₀ = (e₀, f₀) to t₁ = (e₁, f₁) is a pair a : e₀ → e₁, k : cod t₀ → cod t₁ with a filler between a ▹ p ; f₁ and f₀ ; k, by (lift) at an arrow. Call it **strong** if the filler is of type ≡.

> **Lemma N.** At a strong arrow φ = (a, k), the naturality cell of ℓ, between a ; ℓ_{t₁} and ℓ_{t₀} ; α(φ), is invertible. The same holds in families.

*Proof.* The cell a ; ℓ_{t₁} lies over a ▹ p ; f₁ ≡ f₀ ; k, so it is a point of Q at t₀. By j there is w₀ : α(t₀) → α(t₁) over k with ℓ_{t₀} ; w₀ ≡ a ; ℓ_{t₁}. Apply j to arrows of L and Q along φ that start at the point 1 of α(t₀) and end at the point 1 of α(t₁) followed by a variable w. It says that pasting with the naturality cell n_φ is an equivalence from the cells between α(φ) and w to the cells over the base between a ; ℓ_{t₁} and ℓ_{t₀} ; w. By j at t₀ the second are the cells between w₀ and w. Both equivalences are natural in w. So α(φ) ≃ w₀, by an invertible cell under ℓ_{t₀}, and n_φ is that cell. ∎ The argument is the same for either direction of n_φ.

Let a_e : α(e, 1) ≡ e be the unit, from §2 of the sheet text (that derivation is right).

> **Lemma T.** (i) ℓ_{(e, f)} ≡ a_e⁻¹ ; α(1_e, f), where (1_e, f) : (e, 1) → (e, f). (ii) The cell θ_t := α(ℓ_t, |o|⁻¹) ; a_{α(t)} : α(t) → α(t) is ≡ 1.

*Proof.* (i) is Lemma N at (1_e, f), with ℓ_{(e,1)} ≡ a_e⁻¹. (ii) The arrow (ℓ_t, |o|⁻¹) : t → (α(t), 1) is strong, by c. By Lemma N, ℓ_t ; θ_t ≡ ℓ_t ; ℓ_{(α(t),1)} ; a ≡ ℓ_t. Its base component is an identity. So P(θ_t) ≡ P(1), and θ_t ≡ 1 by j. ∎

## 3. Proposition B

> **Lemma R (recognition).** Let p : E → X have α, o, a : α(e, 1) ≡ e, and t : a lies over the identity. Put ℓ_{(e, f)} := a_e⁻¹ ; α(1_e, f), with c from o and t. If θ, defined as in Lemma T, is invertible, then (α, o, ℓ, c) is a fibration, that is, Inv(P).

*Proof.* Define S : Q → L. A point (a, k, r) of Q at (t, e), with t = (e₀, f), is a strong arrow (a, k) : t → (e, 1) of T E. Put

    S(a, k, r) := α(a, k) ; a_e.

S is a map of whole objects, because (a, k) is an arrow between maps Q → T E, by (lift) at an arrow.
- *S then P is the identity.* The first component is ℓ_t ; α(a, k) ; a_e ≡ a_{e₀}⁻¹ ; α((1, f) ; (a, k)) ; a_e. By r, (1, f) ; (a, k) ≡ (a, a ▹ p) as arrows (e₀, 1) → (e, 1). This is η applied to a. By naturality of a, which has type ≡, the result is a. The base component is k, by naturality of o and by t. The component at uni is r moved along these cells, because c is made from the same o and t.
- *P then S is θ_t ; –.* For v : α(t) → e, P(v) is (ℓ_t ; v, |o|⁻¹ ; v ▹ p). As an arrow of T E it is (ℓ_t, |o|⁻¹) : t → (α(t), 1) followed by η(v). So S(P(v)) ≡ α(ℓ_t, |o|⁻¹) ; α(η v) ; a_e ≡ θ_t ; v.
- θ_t is invertible, so P has inverses on both sides. ∎

Note that no arrow of E had to be decomposed. Naturality of ℓ at strong arrows is not an assumption here either: ℓ is made from α, and α is a map.

> **Proposition B, part 1.** Let P be the colimit of fibrations E_v over X along maps of fibrations q, with every index cell labelled. Then P → X is a fibration, the maps E_v → P are maps of fibrations, and a map P → F over X is one iff its restrictions are.

*Proof.*
1. T P is the colimit of the T E_v, by (universal)⁻, as before. The maps α_v ; q_v agree along the diagram, by the invertible cells c_q. So they give α_P, and in the same way o_P.
2. The units a_v agree along the maps q. The unit is determined by j, and a map of fibrations carries lifts to lifts. So they glue to a_P, with t_P.
3. Define ℓ_P, c_P and θ_P by the formulas of Lemma R. By Lemma T (i), ℓ_P restricts on T E_v to the image of ℓ_v. So θ_P restricts to the image of θ_v, which is ≡ 1.
4. A cell between maps out of a pseudo colimit is invertible iff its restrictions are (C-3 of `colimits-fibre-by-fibre-check-2026-12-23.md`). So θ_P is invertible, and Lemma R gives Inv(P_P).
5. By 3, ℓ_v followed by q_v is the restriction of ℓ_P, so E_v → P is a map of fibrations. For a map h : P → F, c_h is a cell between maps out of T P, so it is invertible iff its restrictions are. ∎

*This is the old proof.* θ is the old cell α · ρ, up to the unit. What is new is Lemma R, which says that the old condition gives j, and Lemma T, which says the converse. So **with (lift) at an arrow, the old and the new Fib(X) are the same notion.** The new form keeps its advantage: its statement needs no connection.

*Part 2* and Proposition B′ hold with this part 1. In B′ the cells a, o, t descend to L because maps and cells out of a localisation are those of E that invert the family, and θ_L is invertible because its restriction to T E is.

## 4. The other steps

| Place | Uses | Verdict |
|---|---|---|
| `descent-comparison-form.md` §1: the canonical map L(t) → E | the squares of the lifts e → t(e) at vertical arrows are invertible | **Lemma N.** The arrow (e, c) → (e′, c) has an invertible filler, since the arrow e → e′ is vertical. The sheet text does not list this |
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

1. §3, "Proposition B with lifts": replace steps 2 and 3 by §3 above.
2. §3, the row of Lemma 1: "R ζ is the cell α(η ◃ ℓ) at u_! e, which the unit a inverts" is not the right cell. R ζ is α(ℓ_u, 1), which is θ followed by the inverse of the unit. It is invertible by Lemma T (ii), so by j and Lemma N, and not by the unit alone.
3. §0: "has no direct translation" can go. The old line "Inv(α_P · ρ_P) holds on P" becomes "θ_P is invertible", and Lemma R turns it into j.
4. Add Lemma N to §2. It is used in the canonical map of (universal), so by the rule itself.
5. §0, on the order: (lift) at an arrow is now needed for Proposition B too, and it is on the sheet.

## 6. Items

| Item | Owner |
|---|---|
| A reading of §§2, 3 | requested from the coordinator ("Extend classifiers and fibration colimits" read the old Proposition B) |
| The corrections of §5 | "Settle the kernel mark judgment", or whoever makes the sheet edit |
| Soundness of the new Fib(X) | "Prove the whole kernel sound" |
