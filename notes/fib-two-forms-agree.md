# The two definitions of a fibration agree

*2026-12-23, "Make the kernel uniform in CaTT style", ledger S113. Argument level, **read, correct** (`reviews/fib-two-forms-agree-check-2026-12-23.md`, F-1 to F-4 written in). It uses (lift) and (unit) at an arrow into a limit (sheet §6). f ; g is f first.*

**Why this matters.** The sheet now defines Fib(X) by its lifts. The proofs about descent and transport were written and read for the older definition, by an algebra. If the two agree, all these proofs carry over, Proposition B included, and none has to be done again.

- **By lifts** (`fibrations-by-lifts.md`): α, o, ℓ : pr → α, c, and Inv(P), for the whole map of objects P.
- **By an algebra** (`descent-from-algebras.md` §1): α, o, a : α ∘ η ≡ 1, t, and i : Inv(α · ρ).

In the second, κ is the cell from (e, 1) to (e, f) with the components 1_e, f and an identity 2-cell (a connection square), ℓ° := a⁻¹ ; α(κ) : e → α(e, f), and ρ is the cell from (e, f) to (α(e, f), 1) with the components ℓ°, 1 and the 2-cell from t. All are cells between maps T E → E or T E → T E. κ and ρ are terms by (lift) at an arrow.

> **Proposition.** Let p : E → X, and let α and o be given. The data (ℓ, c, Inv(P)) and the data (a, t, i) determine each other, up to ≡. A map h over b is a map of fibrations in one sense iff it is in the other.

Both, together with α and o, are properties of (E, p). So it is enough to give a map each way over the same α and o. (For fixed α and o alone they are not properties: over ⊤, a : α ≡ 1 can be changed by an automorphism of 1_E. The two maps below are inverse to each other also directly, `reviews/fib-two-forms-agree-check-2026-12-23.md` §4.)

**The unit a and its cell t are needed.** α, o and i alone do not give lifts. Let X = ⊤, so T E = E, and let α be the free groupoid on E, seen as a map E → E, with its unit as the cell ρ. Then α · ρ is invertible, but P sends v : α(x) → y to a composite x → y, and that is an equivalence only if y lies in the subobject. Here α ∘ η = α is not 1, so there is no a (example of `reviews/descent-proof-with-lifts-check-2026-12-23.md` §1a). In 1 below, a is used to define ℓ° and the map back, and t is used for the component over X.

**1. From the algebra to lifts.** Put ℓ := ℓ°. Its image under p is f, by t, and this is c. It remains to invert P. Let W, t : W → T E and e : W → E be generic, with t = (e₀, f).
- *The map back.* A point (a₀, k, r) of Q, with a₀ : e₀ → e, k : cod t → p e and r : a₀ ▹ p ≡ f ; k, is a cell w from t to η(e) of T E, with 2-cell r. Put v := α(w) ; a_e : α t → e.
- *P(v) is the given point.* ℓ° ; α(w) is a⁻¹ ; α(κ ; w), and κ ; w and η(a₀) have joined components, so they are joined by (unit). Hence ℓ° ; v ≡ a₀. The other components are o, and what t says. For the cell at uni, the join of κ ; w and η(a₀) has r as its base part, so P(v) has r there.
- *The other composite.* For v : α t → e, the cell w made from P(v) is ρ_t ; η(v), again by components. So α(w) ; a_e ≡ α(ρ_t) ; α(η(v)) ; a_e ≡ (α(ρ_t) ; a) ; v. The cell α(ρ_t) ; a is invertible, by i. So the map back after P is composition with an invertible cell, and P has a left inverse. By the line before it also has a right inverse. So P is invertible. ∎

These are the statements (tr-lift), existence and uniqueness, of `descent-from-algebras.md` §2.2, which were read twice. Only one level is needed, since W is generic: Inv(P) is about maps out of L and Q.

**2. From lifts to the algebra.**
- *a and t.* `fibrations-by-lifts-sheet-text.md` §2: ℓ at (e, 1) is invertible, and a is its inverse. t is its component over X.
- *ℓ° ≡ ℓ.* κ is an arrow of T E with an invertible 2-cell. By Lemma 1 of `fibrations-from-cells.md` (read) ℓ_{(e,1)} ; α(κ) ≡ 1 ; ℓ_{(e,f)}. So ℓ° = a⁻¹ ; α(κ) ≡ ℓ.
- *i.* ρ is then the arrow (ℓ, 1, c) from (e, f) to (α(e, f), 1), with an invertible 2-cell. By the same lemma ℓ_{(e,f)} ; α(ρ) ≡ ℓ_{(e,f)} ; ℓ_{(α(e,f),1)}. Both α(ρ) and ℓ_{(α(e,f),1)} have the same image under P. So α(ρ) ≡ ℓ_{(α(e,f),1)}, and this is invertible, by the first point. ∎

**3. Maps of fibrations.** The older comparison is α′(T h(ρ)) ; a′, from α′ ∘ T h to h ∘ α. T h(ρ) has the components h ▹ ℓ and 1 and an invertible 2-cell. By Lemma 1 for E′, ℓ′ ; α′(T h(ρ)) ≡ (h ▹ ℓ) ; ℓ′_{(h α, 1)}, so ℓ′ ; α′(T h(ρ)) ; a′ ≡ h ▹ ℓ. That is the property that defines c_h. So the two comparisons are joined, and one is invertible iff the other is. The same holds for maps m : W ⊗ E → E′ with a parameter, as in Fib(G, G′), since Lemma 1 holds for every parameter. ∎

The cartesian case is the mirror image.

*A second argument.* `reviews/descent-proof-with-lifts-check-2026-12-23.md` §§1a–3 was written independently and has the same map back (its Lemma R is 1, its Lemma T is the middle point of 2). It then proves Proposition B directly for lifts. So descent on the sheet does not depend on this note alone.

## What carries over

Every statement proved from the algebra form that speaks of fibrations, transport and maps of fibrations:
- transport, base change, composites, the free fibration and DJ-* (`descent-from-algebras.md` §2);
- **Proposition B** of `lost-results-still-wanted.md` §2.2. So step 3 of the proposal in `fibrations-by-lifts-sheet-text.md` §3 is not needed: a piece is a fibration by an algebra, by 2. The glued object is one by the old proof, and so it has lifts, by 1;
- (universal), (effective), (DESC), (DESC-maps), and soundness of the definition in Cat_ω.

The definition by lifts stays the better one for the sheet. It needs no connection in its statement, and 1_X, base change and composites follow without a square.

| Open | Owner |
|---|---|
| A reading | done, `reviews/fib-two-forms-agree-check-2026-12-23.md` |

The intermediate form with a unit u (`descent-from-algebras.md` §1) is not covered here. No statement in use is known to rest on it alone.
