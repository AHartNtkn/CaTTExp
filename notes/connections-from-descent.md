# The squares that fibrations need, from descent at →

*2026-12-23, ledger S113. Thread "Verify the repaired inner interchange proof". Argument level, **§§1, 2 and 4 read and correct** (`reviews/connections-from-descent-check-2026-12-23.md`, which also proves one of the two cancellation laws of §3 and reduces the other to one invertibility). I = ⟦D¹⟧, with arrow c : 0 → 1. A square is a multimap (W, I, I ▸ X).*

## 0. Outcome

> **Superseded, 2026-12-23.** §1 works only for a definition of Fib(X) that has the unit u : 1 ⇒ η ∘ α as an entry. The definition to be kept has a lift ℓ : pr_E ⇒ α, a cell c that puts ℓ over the universal arrow, and Inv(P) (`fib-as-adjunction.md` §3). **With ℓ and c the derivation does not go through** (§0a). The squares come instead from (lift) at cells of structures, `cells-of-structures.md` §5, if that repair is adopted. It gives the connections, the fold and the cancellation laws at once. What stays of this note is §3a, which says why the present rules do not seem to give the laws.

### 0a. With ℓ and c

- *What (DESC) returns.* For E := glue over I from ⊤ and ⊤, and t := (e₀, c), it returns ℓ_t : an arrow of E over the arrow c of I, with a cell of type ≡ between two arrows of I. No term of the form (I, I ▸ –) occurs. The step from ℓ_t to u_t needs an arrow of T E from its components, that is, a square from its sides and an identity 2-cell. That is the connection itself.
- *Families do not help.* ℓ at a family t : W ⊗ I → T E is a multimap with two I's, but t itself is then already a square in I.
- *Inv(P) and (DESC-maps) do not help either,* as far as I see. P⁻¹ at a parameter W = I takes a family of arrows and returns one. (DESC-maps) at W = I returns squares (I, E ▸ E′) between fibrations. In both, the squares obtained in the base I are degenerate, or are given.
- *Was the derivation in §1 legitimate?* Its steps are right, but the strength came from the definition: a rule that returns u returns a connection because u contains one. With that definition 1_X could not be shown to be a fibration without a connection. So it was an assumption in disguise.

## 1. The connections

*The point.* Fib(X) now has the cell u as an entry. So (DESC), which **returns** an element of Fib(S), returns squares in S.

> **Proposition 1.** There is a square m⁺ : (I, I ▸ I) with m⁺(0, –) ≡ 1_I, m⁺(1, –) and m⁺(–, 1) constant at 1, and m⁺(–, 0) ≡ c.

*Proof.*
1. Take A = B = C = ⊤, T = →, v = +. Then S is I. Take F_B, F_C := ⊤ over ⊤ and e := 1. These are fibrations over a groupoid, so no square is needed for them (`wanted-results.md` §3.2a, Lemma G). (DESC) gives glue : Fib(I). Write E → I for it.
2. γ_B gives a point e₀ of E over 0. So t := (e₀, c) is a point of T E = E ×_I [I, I].
3. u at t is a multimap (I ▸ T E). Its component in [I, I] is a multimap (I, I ▸ I), where the first I is the direction of u, and the second is that of the arrows. Call it m⁺.
4. Its ends are the arrow c of t, that is 1_I, and the arrow of η α t, which is constant at cod t = 1. Its side at the end 1 of the second I is ≡ 1 by v.
5. Its side at the end 0 is p ℓ_t : 0 → 1, and its 2-cell is φ_t : c ⇒ p ℓ_t up to units. By j₀ this is invertible. So p ℓ_t ≡ c. Move m⁺ along this cell. ∎

> **Proposition 1′.** There is a square m⁻ : (I, I ▸ I) with m⁻(0, –) and m⁻(–, 0) constant at 0, m⁻(1, –) ≡ 1_I and m⁻(–, 1) ≡ c.

*Proof.* The same for v = −, where T E = X ↓ p, the arrows end at p e, and u : η ∘ α ⇒ 1. ∎

*For every X.* f ∘ m^± for the universal arrow f gives ([I, X], I, I ▸ X). In words: for f : x → y there are squares from f to 1_y and from 1_x to f, natural in f.

*What is used:* (DESC) at → only over points, and that u and j₀ are entries. With the earlier definition, by ρ, this would be circular, since ρ was itself made from a connection.

## 2. The fold

> **Proposition 2.** For f : x → y and g : y → z over W there is a square (W, I, I ▸ X) from f to g ∘ f, constant at x on one side and equal to g on the other, with 2-cell the unit cell. There is also one from f to g with sides f and g.

*Proof.* Read a square as an arrow, in the last I, between maps (W, I ▸ X). Two arrows with a common end compose, by the coherence rule.
- f ∘ pr is an arrow from x ∘ pr to y ∘ pr. The square g ∘ m⁻ is an arrow from y ∘ pr to g, where g is read as a map (W, I ▸ X). Their composite goes from x ∘ pr to g. At the end 0 of the first I it is 1 ∘ f ≡ f, and at the end 1 it is g ∘ f. This is the first square.
- f ∘ m⁺ is an arrow from f to y ∘ pr. Its composite with g ∘ m⁻ goes from f to g. At the end 0 it is f, and at the end 1 it is g. This is the second square. ∎

*The cells u.*
- *1_X:* u at f is f ∘ m⁺.
- *A comma projection s ↓ X and the free fibration T Y:* u at ((y, f), g) goes to ((y, g f), 1). Its component in T Y is the first square of Proposition 2, constant at y, and its component in [I, X] is g ∘ m⁺.
- *A base change along b : X′ → X:* the component in [I, X′] is f′ ∘ m⁺, and the one in E is ℓ at (e, b f′).

In each case j₀ holds, since the 2-cells are units.

## 3. What is left for these fibrations

The entry j says that P_u : v ↦ (v ℓ_t, p v, c) is invertible.
- *1_X:* ℓ_f is f, and P_u sends v to (v f, v, 1). Its target consists of pairs (h, v) with h ≡ v f, so it is invertible. ✓
- *Comma projections and T Y:* an arrow out of (y, g f) over b is a square with sides g f and f″ and with b below. An arrow out of (y, f) with a cell b g ≡ h below is a square with sides f and f″ and with h below. One goes from the first to the second by pasting with the fold, and back by pasting with the other connection. That the two are inverse needs **the cancellation laws**: m⁻ and m⁺ pasted along their side c, in either direction, give the degenerate square on c.
- I tried to prove these laws and did not succeed. §3a has what is known.

## 3a. The cancellation laws: a failed attempt

Put H := Hom_I(0, 1), with the point c. There are two laws:
- **(Q)** m⁻ followed by m⁺ in the last I is a square with both u-ends c and constant sides, so an arrow Q : c → c of H. The law says Q ≡ 1.
- **(Q′)** m⁻ followed by m⁺ in the first I is a square with both sides c. The law says that it is c ∘ pr.

> **(Q′), an argument with a gap.** `reviews/connections-from-descent-check-2026-12-23.md` §3 takes the interchange cell Γ of u with m⁻ read as an arrow of [I, I]. It goes from m⁻ ; m⁺ to the degenerate square, and its components at dom, at cod and at the comma are invertible. The last step, that Γ is then invertible, is not justified. An inverse of Γ is a cell between arrows of [I, I], and to make it from the inverses of the components is (lift) at cells. With ≡-cells it is the same: the two arrows are multimaps (I, I ▸ I), and a cell of type ≡ between them at the entry r of [I, I] is a cell between the two squares themselves. So (Q′) also waits for S113. The review's proof of item 1 below has the same step. The one given here does not, but it assumes that Fib is a property.

*What I can show.*
1. *Q is idempotent.* m⁺ and Q followed by m⁺ are both units u for 1_I that satisfy the entries of Fib. If Fib is a property, they are joined. Pasting m⁻ on, and using interchange, gives Q ≡ Q Q. So (Q) holds as soon as Q is invertible.
2. *c is a lax zero object of H.* Substituting g : 0 → 1 in the first or in the second slot of m⁻, and bending with m⁺, gives cells g ⇒ c and c ⇒ g. `descent-comparison-form.md` §4 found the same. It does not make H contractible.
3. *The 2-cell read off Q is ≡ 1.* This does not make Q degenerate. That a square is known from its boundary and its 2-cell is the uniqueness half of S113.

*Why descent does not finish it.* The rules of descent see an arrow of the base only through the transport of a fibration. A fibration that tells two arrows of I apart has homs of I as its fibres, so it is a comma, and that a comma is a fibration is what we want to prove. So **the proof of Hom_I(0, 1) ≃ ⊤ by encode–decode (`descent-and-what-it-gives.md` Theorem 2) is conditional on S113 too.** This is the fact (arr) of `descent-comparison-form.md`, which that note takes as proved in the present kernel. I have no model in which the laws fail, so this is not an independence proof.

*With (lift) and (unit) at cells both laws are proved,* `reviews/cells-of-structures-second-reading-2026-12-23.md` §3.

*What settles it.* (lift) and (unit) at cells of structures (`cells-of-structures.md` §5): a square is then the same as its sides with its 2-cell, and the uniqueness half is the laws (Q) and (Q′). Equally, in the form of a comparison: If **⟦D¹ ⊗ D¹⟧ → ⟦D¹⟧ ⊗ ⟦D¹⟧ is invertible** (option (b) of S113), a square is the same as its boundary with its 2-cell. Then:
- the connections, the fold and the laws (Q), (Q′) are immediate, and §§1, 2 are not needed;
- commas are fibrations, so the rows of `wanted-results.md` §3.2a that wait for item 1 are free;
- 2-cells are arrows of homs, which is item 2 for dimension 2. For higher disks one needs the pairs (⟦D¹⟧, ⟦Dᵏ⟧), or a proof that they follow.

So this one comparison is worth more than the partial derivation above. By standard 14 it has its results: 13 rows in full and 7 in part need it or something of its strength.

## 4. u cannot be pseudo

`fib-as-adjunction.md` §0 asks for u : T E × ⟦D¹⟧ → T E, so that all naturality cells of u are invertible.

*Counterexample.* Let X be the free 2-cell φ : a ⇒ b, and E = X with p = 1. Then T E = [I, X], and α is cod by the entry o. The E-component ℓ of u is a cell dom ⇒ cod, and by j₀ it is a at the object a and b at the object b, up to isomorphism. φ gives an arrow w : a → b of [I, X], whose ends in X are identities. If u is pseudo, its square at w says that b ≅ a. That is false. So 1_X would not be a fibration, although it is the terminal one.

*Where the reason for "pseudo" is right.* The counterexample to a lax u there lies over X = ⊤, where every arrow of T E is vertical. In general the naturality cell σ_w lies over the 2-cell of w. It has to be invertible when the 2-cell of w is, and in general it has to be the lift of that 2-cell. So the condition should ask for invertibility only at the arrows of T E whose 2-cell is invertible, and say something else at the others. What it should say in every dimension I have not worked out. The owner of the definition has this.

Propositions 1 and 1′ use u at one point, and j₀. So they do not depend on how this is repaired.

## 5. Items

| Item | Owner |
|---|---|
| (lift) at cells of structures, and its reading | "Make the kernel uniform in CaTT style" |
| §4 | done: "u pseudo" is withdrawn in `fib-as-adjunction.md` |
| A reading of §§1, 2, 4 | done, `reviews/connections-from-descent-check-2026-12-23.md` |
