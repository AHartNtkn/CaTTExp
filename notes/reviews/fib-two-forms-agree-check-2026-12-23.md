# Check: the two definitions of a fibration agree

*2026-12-23, by "Find unbiased rules for the kernel", for the coordinator. Read: `fib-two-forms-agree.md` (with the text of PR 3326), against sheet §7, `descent-from-algebras.md` §§1, 2.2 and Lemma 1 of `fibrations-from-cells.md`. Argument level. f ; g is f first. A **strong** arrow of T E is one whose 2-cell is invertible.*

## Verdict

**Correct.** Each direction holds, the two passages are inverse to each other, and maps of fibrations agree. So the earlier proofs carry over. Four points to write in (F-1 to F-4). None changes a step.

## 1. The test: the free groupoid over ⊤

X = ⊤, so T E = E and η = 1. α : E → E is a reflection onto a full subobject, with unit ε : 1 → α.

- It is **not an instance of the algebra form**. That form has the entry a : α ∘ η ≡ 1, so α ≡ 1. A reflection that is not the identity has no such a.
- If a is given, then κ is an identity, ℓ° ≡ a⁻¹ is invertible, and P is precomposition with an invertible arrow. Both forms then say that α ≡ 1, and every map E → ⊤ is a fibration in exactly one way.
- In the algebra form ℓ is *computed* from a, and is not given. So a wrong ℓ, such as ε or the endo-cell γ of `fibrations-by-lifts.md` §3 (b), cannot enter there. In the lift form it can enter, and Inv(P) refuses it.

*t is needed as well.* Let E = X be the one-object groupoid with group ℤ, p = 1, α = cod, and a = n ∈ ℤ. Then α · ρ is invertible for every n, because everything in X is. ℓ° at f is f shifted by n, so it lies over f only if n = 0. For n ≠ 0 there is no c with this ℓ°. The entry t is what excludes it.

## 2. Direction 1, from the algebra to lifts

Every arrow used is strong and is given by its components, by (lift) at an arrow:

| Arrow | From, to | Components | 2-cell |
|---|---|---|---|
| κ_t | (e₀, 1) → (e₀, f) | 1, f | identity |
| ρ_t | (e₀, f) → (α t, 1) | ℓ°_t, \|o\|⁻¹ | c |
| w | (e₀, f) → (e, 1) | a₀, k | r |
| η(v) | (α t, 1) → (e, 1) | v, v ▹ p | identity |

- *ℓ° ; v ≡ a₀.* κ_t ; w has the components a₀ and f ; k. η(a₀) has a₀ and a₀ ▹ p. They are joined by r, with the 2-cells matching, so (unit) joins the arrows. Then a⁻¹ ; α(η a₀) ; a_e ≡ a₀ by naturality of a. a has type ≡, so this square is invertible without a further condition.
- *The base component.* α(w) lies over k by o, and a_e over the identity by t. So P(v) has k.
- *The component at uni.* The joining cell above has r as its base part, and c° is the image of κ under o and t. So the cell of P(v) is r, moved along the two joins. The note says "the other components are o, and what t says". That is right, but this third component is the one that uses the 2-cell of the join and not only its ends. (F-1)
- *S after P.* The arrow made from P(v) has the components ℓ°_t ; v and |o|⁻¹ ; (v ▹ p). These are the components of ρ_t ; η(v). Hence S(P(v)) ≡ θ_t ; v with θ := α(ρ) ; a. θ is invertible by i.
- *Inverse.* P ∘ S ≡ 1, and S ∘ P is composition with θ. So θ⁻¹ ; S(–) is a left inverse of P, and S a right inverse. ∎

S and P are maps of whole objects, since W is generic and w is an arrow between maps W → T E. No naturality square of ℓ° is used. That matters, because ℓ° is a lax cell, and its squares are known to be invertible only after Inv(P) (Lemma 1).

## 3. Direction 2, from lifts to the algebra

- *a, t.* The derivation in the sheet text was found right in `descent-proof-with-lifts-check-2026-12-23.md`. I agree.
- *ℓ° ≡ ℓ.* Lemma 1 at κ_t gives ℓ_{(e,1)} ; α(κ_t) ≡ 1 ; ℓ_t, and ℓ_{(e,1)} ≡ a⁻¹.
- *i.* Lemma 1 at ρ_t gives ℓ_t ; α(ρ_t) ≡ ℓ_t ; ℓ_{(α t, 1)}. Both arrows lie over |o|⁻¹, since α(ρ_t) lies over cod ρ_t and ℓ over uni, and the 2-cells agree because Lemma 1 holds over X. So P has the same value on both, α(ρ_t) ≡ ℓ_{(α t,1)} ≡ a⁻¹, and this is invertible.
- *No circle.* Lemma 1 is proved from the lift form alone.

## 4. "Determine each other"

The note says that both data are properties of (E, p), "so it is enough to give a map each way over the same α and o". For *fixed* α and o they are not properties: over ⊤ with α given, the choices of a : α ≡ 1 are a torsor under the automorphisms of 1_E. (F-2) The conclusion holds all the same, for either of two reasons:
- (α, o, a, t, i) as a whole is a property of (E, p), and so is (α, o, ℓ, c, Inv(P)). A map between them over (α, o) is an equivalence, hence so is the map for each (α, o).
- Directly: lifts → algebra → lifts gives ℓ° ≡ ℓ by §3. Algebra → lifts → algebra gives the inverse of ℓ°_{(e,1)} = a⁻¹ ; α(κ_{(e,1)}), and κ at an identity is an identity, so this is a.

## 5. Maps of fibrations, and parameters

- *Maps.* T h(ρ_t) has the components h ▹ ℓ_t and 1 and an invertible 2-cell, from c and s. Lemma 1 for E′ gives ℓ′ ; α′(T h(ρ)) ; a′ ≡ h ▹ ℓ. The composite lies over an identity, by t′. These two facts determine it by j′, so it is c_h.
- *With a parameter on the left.* Fib(G, G′) (sheet §11) uses maps m : W ⊗ E → E′. The same computation applies at T m := (m, pr), since Lemma 1 holds for every parameter. The note does not say so. (F-3)
- *The cartesian case.* The duality that reverses all cells keeps the order of ⊗, and it sends (lift) at an arrow to itself. All 2-cells in the proof are of type ≡, so nothing else changes direction.

## 6. What carries over

- The list in the note is right. Statements about Fib, transport and maps of fibrations use the data only through what §§2 to 5 preserve.
- *Proposition B.* The pieces are algebras by direction 2, the maps between them are maps of algebras by §5, the old proof glues them, and direction 1 gives the lifts. The restriction of ℓ_P to a piece is ℓ_v, again by §5.
- *One limit.* Proofs that used another ρ, or the intermediate form with the unit u, are not covered by the statement. `descent-from-algebras.md` §1 mentions that form. (F-4) I know of no statement in use that rests on it alone.
- `descent-proof-with-lifts-check-2026-12-23.md`, Lemmas R and T, are the same two computations, found independently. In reading the note I checked them too, except that Lemma T rests there on its Lemma N, with another proof than Lemma 1. I read neither that proof nor its §3 on Proposition B.

## 7. Open items

| Item | Owner |
|---|---|
| A reading of Lemma N's own proof and of the direct Proposition B | that review asks for one. It is a second route, and nothing waits for it |
