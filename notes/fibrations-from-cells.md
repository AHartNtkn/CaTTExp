# Commas, free fibrations, cocone families and Yoneda, from (lift) at cells

*2026-12-23, ledger S113, S114. By "Find unbiased rules for the kernel", at the coordinator's request. Argument level, **read twice, correct** (`reviews/fibrations-from-cells-check-2026-12-23.md`, F-1 to F-4 written in; `reviews/fibrations-from-cells-second-check-2026-12-23.md`, S-1 to S-3 written in: the 2-cells in Lemma 1 were turned round). It assumes (lift) and (unit) at arrows into a limit (sheet §6, `cells-of-structures.md` §5). I = ⟦D¹⟧. In diagrammatic order f ; g is f first. A cell of the cone (a, b, r : a → b) from f to f′ is (k_a, k_b, φ : f ; k_b → k_a ; f′).*

## 0. Outcome

1. **Every arrow built here is of one of the two kinds that the rule allows** (§1): a filled square at a cell entry with source X, or a map out of (W, I). An earlier text of the rule was unsound at sources N ×_P X. That is corrected.
2. With Fib(X) in the ℓ-form, these are fibrations, with ℓ and c as terms: 1_X, the free fibration T Y, comma projections of both variances, base changes, composites, and the family of cocones M of `pointwise-kan-extension.md` (§§3, 4).
3. **Yoneda** follows, for every parameter (§5).
4. So no row of `wanted-results.md` §3.2a waits for item 1 there. Item 2 is §5.4 of `cells-of-structures.md` (§6).

## 1. Which arrows the rule gives

Let U be the limit of a cone. An arrow between two maps W → U can be given in two ways.
- **(M), a map out of (W, I).** It is a cone with apex (W, I) and the given ends. This is (lift) for maps with (shape), and it holds for every kind of entry. At an entry with source S(X) the value is a term with source S(W ⊗ I).
- **(A), the new clause.** At a last entry r that is a cell with source X, it is an arrow κ of the limit without r, and a cell that fills the square of κ and r.

| Arrow below | Entries | Kind |
|---|---|---|
| lifts of T Y and commas, and the inverse of P (§3) | y, x operations; f : q y → x a cell with source X | (M) at y and x, (A) at f |
| base change (§3) | x, e operations; i of type ≡ with source X | (M), and (A) at i |
| the squares (1, g), (g, 1), (1, g, 1) in C (§4) | [I, C] and its version for [2]: a, b operations, r a cell with source X | (A) |
| arrows of M (§4) | b, c operations; m a **directed** cell with source E ×_B X, and Inv entries with source Q ×_B X | **(M) only**: m̂ is a term with source E ×_B (W ⊗ I) |
| transport R_v, τ (§4) | terms of the fibration E, along the squares above | – |

So no arrow here uses (A) at an entry with source N ×_P X.

*Why it must not.* Take A\ᵐC = ∀(e : A × W → C). An arrow between two points of it is a map A × I → C, a transformation with invertible squares. If every cell between the values f, g : A → C gave an arrow, every lax transformation would be pseudo.

**Directed cell entries with such a source cannot be curried.** `cells-of-structures.md` §5.2 says that a cell r : u → v between maps A × X → T is a cell with source X into the function object. For type ≡ this is right. For type → it is not: r is a map (A × X) ⊗ I → T, lax along A, and a cell between maps X → A\ᵐT is a map A × (X ⊗ I) → T, pseudo along A. The entry m of M is of this kind, since it is lax along the fibres of E. The same holds for a cell in the last gap of (X, E ▸ T), whose curried form stands in the gap between X and E.
- *What to do instead:* r is an **operation** S(X) → [⟦Dʲ⟧, T], with its ends given by entries of type ≡. Those can be curried. So such an entry needs only (M), and nothing is lost.

*Two facts used below.* (i) A cell of cones is composed component by component, and υ carries composites to composites up to coherence. (ii) Two cells W → U with components joined by ≡, moved along the earlier ones, are joined: contract the components, and use (unit).

## 2. The ℓ-form

```
Fib(X):   E,  p : E → X,  α : T E → E,  o : p ∘ α ≡ cod,
          ℓ : pr_E → α   (a cell between maps T E → E),    c : (ℓ ▹ p) ; |o| ≡ uni,
          Inv(P),    P(v : α t → e″) := (ℓ_t ; v,  p v,  c)
```
P goes from α ↓ E to the object of (t = (e, f), e″, h : e → e″, b : cod f → p e″, θ : p h ≡ f ; b). Here uni : dom → cod is the universal arrow. All of this is for a generic parameter W, so t, v and h are cells between maps out of W. The cartesian form Fib⁻ has T⁻E = {(e, f : x → p e)}, ℓ : α → pr_E, and P(v : e″ → α t) := v ; ℓ_t.

**Lemma 1 (naturality).** Let w : t → t′ be an arrow of T E whose 2-cell is invertible. Then the interchange cell σ_w of w with ℓ, from ℓ_t ; α(w) to w_E ; ℓ_{t′}, is invertible.
*Proof.*
1. By Inv(P) at ⊤ (with a parameter) there is v : α t → α t′ with ℓ_t ; v ≡ w_E ; ℓ_{t′}, over cod w. This uses that the 2-cell of w is invertible. Read σ_w as a 2-cell ℓ_t ; α(w) → ℓ_t ; v. P is an equivalence on 2-cells, so σ_w ≡ ℓ_t ▹ τ for a unique τ : α(w) → v.
2. Inv(P) at the parameter I, at the point w : I → T E and at v : I → E. The target of P is a pseudo pullback, so the X-part has to be joined to the 2-cell of w by a cell of type ≡. This is where that 2-cell has to be invertible. So the square from w_E to v with sides ℓ_t, ℓ_{t′} and filler ≡ has a unique factor through ℓ_w. The factor is a square from α(w) to v with sides ≡ 1, that is, a cell τ′ : v → α(w) with (ℓ_t ▹ τ′) ; σ_w ≡ 1.
3. So ℓ_t ▹ (τ′ ; τ) ≡ 1, and τ′ ; τ ≡ 1. The square on α(w) with sides 1 and filler τ ; τ′ is sent by ℓ_w to (ℓ_t ▹ τ) ; (ℓ_t ▹ τ′) ; σ_w ≡ σ_w, and so is the identity. By uniqueness at the parameter I, τ ; τ′ ≡ 1. The joins of the sides are trivial here, since they are the unique ones over an identity of Q. ∎

**Lemma 2 (composition).** ℓ_{(e,f)} ; ℓ_{(f_!e, g)} has the property P over f ; g. So g_! f_! e ≅ (f ; g)_! e. *Proof.* P for the composite is the composite of the two P's, by associativity. ∎

## 3. Free fibrations and commas

Let q : Y → X. T Y is the limit with entries y : W → Y, x : W → X, f : q y → x. Its projection to X is p := x.

> **Proposition 1.** T Y → X is a cocartesian fibration, with
> ```
> α ((y, f), g)  :=  (y, f ; g)                                       o : the cell υ_x
> ℓ_{((y,f),g)}  :=  [ k_y := 1_y,   k_x := g,   k_f := 1 : f ; g → 1 ; (f ; g) ]
> c              :=  the component x of  υ ∘ [k] ≡ k
> ```

*Proof.* The type of k_f is f ; k_x → (q k_y) ; f′, with f′ = f ; g. So the unit coherence has the right type, and ℓ is an arrow (y, f) → (y, f ; g). It remains to invert P. Use the generic parameter.
- By (lift) and (unit), a cell v : (y, f ; g) → (y″, f″) is (w : y → y″, b : x′ → x″, ψ : (f ; g) ; b → q w ; f″).
- A cell h : (y, f) → (y″, f″) with b and θ : h_x ≡ g ; b is (w, h_x, ψ₀ : f ; h_x → q w ; f″), b and θ. Contract θ. What is left is (w, b, ψ₀ : f ; (g ; b) → q w ; f″).
- P sends (w, b, ψ) to (1 ; w, b, the composite of k_f with ψ), by fact (i). This is (w, b, assoc ; ψ), and assoc is invertible. So ψ₀ ↦ assoc⁻¹ ; ψ₀ gives a map back, and the two composites are joined to 1 by fact (ii). ∎

- **1_X** is a fibration with α = cod and ℓ = uni. P sends v to (uni ; v, v, 1), and its target is the same data after θ is contracted. No square is built.
- **A comma projection s ↓ X → X** is T Y for q := s. Dually X ↓ s → X is a cartesian fibration, with α(g, (y, f)) := (y, g ; f) and ℓ : (y, g ; f) → (y, f) with components 1_y, g and 1 : (g ; f) ; 1 → g ; f, up to units.

> **Proposition 2 (base change).** For b : X′ → X and E over X, b*E → X′ is a fibration, with
> α(x, e, i ; g) := (cod g, α(e, i⁻¹ ; b g)) for i : b x ≡ p e, and ℓ := [g, ℓ_E, the cell given by c].

*Proof.* The pullback has the entries x, e and i. A cell of it is a cell of X′ and a cell of E with a cell of type ≡ over X, by (lift). P for b*E is P for E, together with the component in X′ on both sides. ∎

So s ↓ t → B, for t : B → C, is a cocartesian fibration over B, as the base change of s ↓ C along t. Its lifts have a constant component in A. Dually it is cartesian over A.

> **Proposition 3 (composites).** For fibrations E → Y → X, put α(e, g) := α_E(e, ℓ^Y_{(pe, g)}) and ℓ := ℓ^E at the same point. P is the composite of P_E and P_Y. ∎

## 4. The family of cocones

Notation of `pointwise-kan-extension.md` §1: E = f ↓ B, and M = ∀(b, c, m : pr ; d → pr_W ; c on E ×_B W, Inv of the square of m at ρ). The entries m and Inv have source N ×_P W. So an arrow of M over (w : b → b″, k : c → c″) is, by §1, a cell

    m̂ : pr ; d → pr ; k̂     between maps Y_w → C,     Y_w := E ×_B (W ⊗ I) along ŵ : W ⊗ I → B,

with ends m and m″, and with invertible square at ρ. Hats are the multimaps (W, I ▸ –). For a path (w, v) of two arrows let Y_{w,v} := E ×_B (W ⊗ [2]). Since E → B is a fibration, it is the pushout of Y_w and Y_v along the middle fibre: ⟦[2]⟧ = I ⊔_⊤ I, W ⊗ – preserves this pushout, and so does pulling back along the fibration E → B ((U1) of `universality-new-kernel.md` at ≡). The composite of two arrows of M is the restriction to the long edge.

**Squares used.** By (lift) at cells, for paths in an object C the arrows between two paths are given by components and 2-cells. I write (k₀, k₁) for the square with components k₀, k₁ and an identity or a composition as 2-cell, and (k₀, k₁, k₂) for a path of length 2. Two such with the same components are joined, by (unit). Two cells on Y_{w,v} are compared on the two pieces. In each case below the joins on the middle fibre are coherences over the same cells, so they agree.

> **Proposition 4.** M → C is a cocartesian fibration, with lifts constant in B:
> α((b, c, m), g) := (b, c′, m ; (pr ; g)), and ℓ has the components 1_b, g and m̂ := (m ∘ π) ; (pr ; (1, g)), where π : Y_1 → E ×_B W forgets I, and (1, g) : c ∘ pr → ĝ.

*Proof.* The ends of m̂ are m and m ; g. ρ is constant in W and I, so its square is the one of m, moved along a cell that does not depend on ρ. So the Inv entries hold. For P let V₀ be an arrow from (b, c, m) to (b″, c″, m″) over (w, g ; k). Define

    R(V₀) := V₀ ; (pr ; (g, 1)),        (g, 1) : (g ; k)^ → k̂.

It goes from m ; g to m″ over (w, k).
- *P(R V₀) ≡ V₀.* On Y_{1,w}, let q collapse the first edge. The cell q*V₀ ; (1, g, 1) is m ; (1, g) on the first edge and V₀ ; (g, 1) on the second. So it is the pair (ℓ, R V₀). On the long edge (1, g, 1) is the identity. So the composite is V₀.
- *R(P V) ≡ V.* Let n be the pair (ℓ, V) on Y_{1,w}. The cell n ; (g, 1, 1), into the path (1, k), is m ; (1, g) ; (g, 1) ≡ m ; g, constant, on the first edge, and V on the second. So it is q*V. On the long edge it is P(V) ; (g, 1) = R(P V), and q*V is V there. ∎

> **Proposition 5.** M → B is a cartesian fibration, with lifts constant in C: for v : b′ → b,
> α(v, (b, c, m)) := (b′, c, v_* ; m), and ℓ has the components v, 1_c and m̂ := R_v ; m, where R_v : Y_v → E ×_B W is transport of E along the cell (v, 1) : v̂ → b ∘ pr.

*Proof.* Transport in E = f ↓ B does not change the projection to A, so R_v ; m is a cell pr ; d → pr ; c. Its ends are v_* ; m and m. R_v maps ρ to ρ, so the Inv entries hold. For P, let V₀ be an arrow from (b″, c″, m″) to (b, c, m) over (w ; v, k). Put R(V₀) := τ ; V₀, where τ : Y_w → Y_{w;v} is transport along (1, v). Its ends are m″ and v_* ; m.
- *P(R V₀) ≡ V₀.* Transport along (1, v, 1) from the path (w, v) to the path (w ; v, 1) is a map Y_{w,v} → Y_{w;v,1}. Compose it with V₀ pulled back along the collapse of the second edge. On the first edge this is τ ; V₀, and on the second R_v ; m. So it is the pair (R V₀, ℓ). On the long edge the transport is along an identity. So the composite is V₀.
- *R(P V) ≡ V.* Let n be the pair (V, ℓ) on Y_{w,v}. Transport along (1, 1, v) goes from Y_{w,1} to Y_{w,v}. After it, n is V on the first edge. On the second it is R_v after the transport along (1, v), which is v_* after forgetting I, by Lemma 2, so it is v_* ; m, constant. So this is V pulled back along the collapse. On the long edge it says τ ; P(V) ≡ V. ∎

The lifts over C have b constant and those over B have c constant, and g ∘ (v_* ; m) ≡ v_* ; (m ; g). So M is a two-sided family over B × C. This was the open input of `pointwise-kan-extension.md` §5.

## 5. Yoneda

> **Theorem.** Let q : Y → X, and let E be a cocartesian fibration over X. Restriction along s : y ↦ (y, 1) is an equivalence from the maps of fibrations T Y → E over X to the maps Y → E over X. It is one of objects: it holds with a parameter W, on the left, for the objects Fib(T Y, E) and Map_X(Y, E).

*Proof.*
1. *The extension.* For g : Y → E over X put ĝ(y, f) := α(g y, f). It is over X by o.
2. *It is a map of fibrations.* That is, ĝ(ℓ_{((y,f),f′)}) has the property P. The arrow w := (1, f′) : (g y, f) → (g y, f ; f′) of T E has a coherence as 2-cell. So by Lemma 1, ℓ_{(gy, f)} ; α(w) ≡ ℓ_{(gy, f;f′)}. By Lemma 2 and uniqueness, α(w) is the lift of f′ at α(g y, f), up to an invertible cell.
3. *ĝ ∘ s ≅ g.* α(e, 1) ≅ e by ℓ_{(e,1)}, which is invertible: 1_e also has the property P over an identity.
4. *Uniqueness.* Let h be a map of fibrations T Y → E. The arrow ℓ_{((y,1),f)} : (y, 1) → (y, f) of T Y is sent by h to an arrow h(s y) → h(y, f) over f with the property P. This is one cell between maps out of T Y. By P at the parameter T Y it factors through ℓ_{(h s y, f)} by a cell α(h s y, f) → h(y, f) over X, and this cell is invertible, since both have the property. So h ≡ (h ∘ s)^.
5. *Parameters.* With W on the left the same terms are used at W ⊗ T Y, with the projection to T Y. The property P is stated for every parameter. So the two maps of objects are inverse to each other. ∎

*For Y = ⊤ and q = a:* maps of fibrations a ↓ X → E are the points of E over a. For E = b ↓ X they are the arrows b → a.

*The false statement stays false.* For all maps T Y → E over X, or for lax cells that need not preserve lifts, the theorem fails. Point 4 uses that h preserves lifts, at every parameter.

## 6. What this frees

*Where "a fibration over an object that is not a groupoid" was needed,* the instances in `wanted-results.md` §3.2a are 1_X, comma projections, the free fibration and base changes. All are in §3. So item 1 there is settled, given the rule. Item 2 (disks, homs) is `cells-of-structures.md` §5.4: its entries have source X, so the new clause applies to it.

| Freed by | Rows |
|---|---|
| §§3, 5 (item 1) | Yoneda; Kan extension of families; colimits of families in the fibres; the total object as a lax colimit; an adjoint from universal arrows; the category of the fibres of a family; monads; limits, colimits and Kan extensions in an object; the opposite category; BM |
| §§3, 5 with item 2 | an object is an n-category if its homs are; pasting diagrams are n-categories; families over a truncation; the 7 rows marked in part |
| §4 | the general pointwise Kan extension, S114 |

I looked for what each row waited for, as listed in §3.2a. I did not read the proofs of the rows again. **All of this is conditional on the rule being adopted,** and on its canonicity and naturality.

## 7. Status

Read on 2026-12-23 (the review named at the top): §1 in its earlier form, Lemma 1, Propositions 1, 4, 5 and §5. In Proposition 5 not every edge was redone. **Unread:** the table of §1 and its paragraph on currying.
