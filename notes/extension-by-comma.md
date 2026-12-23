# The extended carrier X.N without fibrations, and exponentiable functors

*2026-12-23, ledger S126. By "Make the kernel uniform in CaTT style", after `wanted-results-literature-compared.md` §2.3 (row B30). Argument level. **§§1 and 2 are read and hold** (`reviews/extension-by-comma-check-2026-12-23.md`), and the clause of §1 is on the sheet, §6, with §2 as (ext) in §11. In what follows "now" and "the present clause" mean the sheet before that change. §3 is read and holds given the lemma on initial functors. That lemma is Theorem 7 of `literature-rows-written-out.md`, read and right (`reviews/initial-functors-and-quillen-check-2026-12-23.md`). f ; g is f first.*

## 0. Result

1. **The condition "N → P is a fibration" can go.** Let the extended carrier be the lax pullback N ↓_P X, or X ↓_P N, for *any* map N → P over Γ (§1). The clause then has no side condition and displays no fibration data. The present clause follows from it, for both variances (§2). The two are equally strong, because the new source is the present one at a free fibration.
2. **Exponentiable functors need no clause.** For (∞,1)-categories the right adjoint to base change along a functor with Conduché's condition is a full image that the present rules can form (§3). The condition is Inv of one map.
3. For ω-categories with directed 2-cells in the base, §3 is open (§4).

So the answer to the question "can the condition on X.N be stated more generally, so that fibrations are a case, without a longer list" is yes. The more general statement has no condition. What it does not cover, 2 derives.

## 1. The clause

Now: X.N := N ×_P X, for a **fibration** n : N → P of either variance and an earlier entry x : X → P. The source displays the data of the fibration.

Proposed: for **any** map n : N → P over Γ and an earlier entry x : X → P,
```
N ↓ X   :=   ∀(W ; a : W → N,  b : W → X,  r : a ; n → b ; x)
X ↓ N   :=   ∀(W ; b : W → X,  a : W → N,  r : b ; x → a ; n)
last entry      (K⃗, Y, K⃗′ ▸ F)        Y one of  X,  N ↓ X,  X ↓ N
```
In words: *an entry may start from a point of the carrier, together with a point of a fixed object N and an arrow between their images in a fixed object P.*

*Special cases.* For P = ⊤ this is N × X, since [⟦D¹⟧, ⊤] is ⊤. For P a groupoid it is N ×_P X, since then P → [⟦D¹⟧, P] is an equivalence. An entry can be moved along an equivalence of sources that is natural in X.

*Sound.* N ↓ X is (N ↓ P) ×_P X, and N ↓ P → P is the free cocartesian fibration on n. So this is the present clause at a free fibration, and base change along it preserves colimits. No new theorem is needed. The same for X ↓ N with the free cartesian fibration.

*Why there is no condition on n.* A pullback along n need not preserve colimits, because an arrow of P can fail to lift. In N ↓ X the arrow of P is part of the point, so nothing has to be lifted.

## 2. It gives the present clause

Let n : N → P be a cocartesian fibration with data α, o, ℓ, c, j. For x : X → P put
```
η : N ×_P X → N ↓ X      (a, b) ↦ (a, b, 1)
t : N ↓ X → N ×_P X      (a, b, r) ↦ (r_!(a), b)          transport
u : 1 → t ; η            at (a, b, r):  ℓ : a → r_!(a)  and 1_b,  with a square that c fills
```
t is a limit of terms in α. η ; t ≡ 1, since the lift of an identity is invertible. u is the unit of `fib-as-adjunction.md` §2, pulled back along x. It is a term made from ℓ and c with (lift→), which rests on (arrow), and it uses no entry with an extended source.

**Lemma.** u ▹ t and η ◃ u are invertible.

*Proof.* η ◃ u is the lift of an identity. u ▹ t at (a, b, r) is the vertical arrow r_!(a) → 1_!(r_!(a)) which, after the lift of r, is the lift of r followed by the lift of 1. By j there is one such arrow, and it is the lift of 1. ∎

> **Theorem.** For every T, precomposition with t is an equivalence from maps e₀ : N ×_P X → T to maps e : N ↓ X → T with the datum Inv(u ▹ e). The same holds with fixed inputs K⃗, K⃗′ beside the source.

In other words, t is left adjoint to η with unit u, and η ; t ≡ 1. So N ×_P X is a reflective part of N ↓ X, and this is the universal property of a reflection.

*Proof.* For e := t ; e₀ the cell u ▹ e is (u ▹ t) ▹ e₀, which is invertible by the lemma. In the other direction send e to η ; e.
- From e₀: η ; t ; e₀ ≡ e₀.
- From e: u ▹ e is a cell e → t ; η ; e, and it is invertible, so e ≡ t ; (η ; e).

Inv(u ▹ e) is a property, so nothing more has to be compared. With other inputs, whisker everything with them. ∎

**So an operation entry with source N ×_P X is two kinds of entries with source N ↓ X:** the operation e, and the inverse data of u ▹ e. These are cells between multimaps (K⃗, N ↓ X, K⃗′ ▸ T), as in the last entry of Core. Their ends are terms over the earlier entries. The equivalence is natural in X, so the two signatures have the same last structure.

**A cell entry** r₀ : u₀ → v₀ of dimension j between such multimaps becomes r : t ; u₀ → t ; v₀, *and the inverse data of the interchange cell of u and r*. This second part is needed. A cell r whose ends factor through t can have a naturality cell at u that is not invertible, and then it does not come from r₀. *Proof:* a j-cell is a multimap with one more input ⟦Dʲ⟧, by (shape). Apply the theorem with this input. That u ▹ r is inverted says this at every cell of Dʲ. At the cells below the top one it is the datum for the ends, which they have by the lemma. For r₀ : u₀ ≡ v₀ nothing has to be added, since that interchange cell is of type ≡.

*Cartesian fibrations.* The same with X ↓ N, cells reversed: t : X ↓ N → X ×_P N, and u : t ; η → 1.

### The rows for Theorem R, canonicity and decidability

No new row is needed. Let Δ be a last signature with sources N ↓ X, and let Δ° have (N ↓ P) ×_P X in place of each. N ↓ P is ∀(W ; a, f, r : a ; n → f), and the pairing N ↓ X → (N ↓ P) ×_P X is an equivalence, natural in X, by the universal properties of limits. So structures of Δ and Δ° agree with their morphisms, and Δ° was allowed before, at the free fibration cod : N ↓ P → P.
- *Soundness, Theorem R, canonicity:* the last structure of Δ is that of Δ°, with entries composed with the pairing. In each of the three models the pairing is an equivalence, since the models interpret limits as limits. The row for X.N is used at one fibration only, the free one, whose data are fixed terms. (Its argument used data that a user displays. That part is no longer needed.)
- *Decidability:* the source is three displayed terms n, P, x. Nothing is searched for or checked besides their types, so item P7 of `decidability-new-kernel.md` goes.
- *The evaluation of S⃗(h)* at such a source, which `canonicity-algorithm.md` writes as a clause: tmap(N ↓ X, h) is the lift with components a, b ; h_X, and r followed by the cell of h at x. It is a map into a limit, like every clause for a limit.

### What uses the present clause

I went through the notes that name a source N ×_P X. (*Added later on 2026-12-23.*)

| Use | Entries with the extended source | Over which P | With the clause derived |
|---|---|---|---|
| (universal) at ≡, by Π_Z (`universality-from-last-structures.md`) | one operation e : E ×_S X → Z | the glued base S, any object | the theorem gives maps X → Π_Z as pairs (q, e). The proof uses nothing else |
| (universal) at → (`descent-is-effectivity.md` §§1 to 3) | the same Π_Z | S | the same. That Π_Z → S is a fibration of the other variance is proved from its maps |
| Kan extension and colimits of families, Cl of `directed-classifier.md` | operations, and Inv of cells between them | any object | the same, with the interchange cells of u for the cells |
| Marked cocones M in `pointwise-kan-extension.md` | m : E ×_B W → C and Inv of its square at ρ | any B | a cell entry of type →, whose interchange cell with u has to be inverted too. This is the one place where the second part of the theorem is used in earnest |
| Algebras of a monad, M-sets, M-actions | A × X | ⊤ | nothing changes: N ↓ X is A × X |
| Cell(X) in (cells), the core and full images | D ×_ℕ W | ℕ, or another groupoid | N ↓ X ≃ N ×_P X, with the datum that P is a groupoid. Today the clause uses the same datum, to say that D → ℕ is a fibration |
| Function objects over a groupoid base | E ×_G X | a groupoid | the same |
| Π in §3 | U ↓ X | any B | it is the clause itself |

So no proof has to be done again. Where a proof says "the last structure with source N ×_P X", read: the one that the theorem gives. An arrow into such an object is described in the same way as before (`fibrations-from-cells.md` §1: a value at the apex (W, ⟦D¹⟧)), since that description uses only its maps.

*There is no circle.* The theorem uses (arrow), limits, and the data of the fibration. It does not use (universal), (effective), (cells) or (img). Fib(X) itself is defined with sources W only.

## 3. Exponentiable functors, from the present rules

Let p : U → B be a functor of (∞,1)-categories and C an (∞,1)-category. Wanted: Z → B with

  maps W → Z over B  ≃  maps W ×_B U → C, for every W → B.

**Conduché's condition as one datum.** Let G be the groupoid of all (f : p(u) → b, g : b → b′, a : u → u′ over f ; g). Over G there is the family Fact of the factorisations a ≡ a₁ ; a₂ with a₁ over f and a₂ over g. The condition is Inv(‖Fact‖ → G), where ‖Fact‖ is Fact with all its arrows inverted. This is a first structure. For (∞,1)-categories this is condition (6) of Ayala and Francis, *Fibrations of ∞-categories*, arXiv:1702.02681, Lemma 1.11, where it is equivalent to exponentiability.

**The idea.** Pull back to U ↓ B, which is a fibration over B, and extend functors from U to it by limits. Fibre by fibre this can always be done. Conduché's condition says that the fibrewise extension is compatible with the arrows of B.

*Construction.*
1. **The points.** Let K₀ be the groupoid of pairs (b, φ : U_b → C). It is the core of a last structure over Core(B). The sources allowed over a groupoid are enough.
2. **The extension at a point.** For (b, φ) in K₀, a point (u, f : p(u) → b) of U ↓ b and c in C, put
   ```
   F_φ(u, f)(c)  :=  lim C(c, φ(u′))   over  a : u → u′ over f, u′ in U_b.
   ```
   This is a limit, and contravariant in c.
3. **An object of values.** Let S be the object of the fibres of the family of all F_φ(u, f)(c), over the groupoid of the (b, φ, u, f, c) (`directed-classifier.md`), and P := Fun(Cᵒᵖ, S). Then C → P by c ↦ C(–, c) is fully faithful, after the values C(c, c′) are added to the family (`wanted-rows-second-batch.md` §4). Each F_φ is a functor U ↓ b → P.
4. **The large object.** Let Π → B be the object with maps W → Π over B ≃ maps (U ↓ W) → P. It is a last structure with source U ↓ X. This is the clause of §1, or the present one at the free fibration.
5. **Z is the full image** of K₀ → Core(Π), (b, φ) ↦ (b, F_φ).

> **Theorem.** If p satisfies the condition, Z has the wanted property.

*Proof.* Let W → B, and let j : W ×_B U → U ↓ W be the inclusion of the points with f = 1.
1. *From G : W ×_B U → C to a map W → Z.* For a point (w, u, f : p(u) → b_w) let N(w, u, f) be the category of (g : w → w′, u′, a : u → u′ over f ; b(g)). It is contravariant in (w, u, f), by composition. So F_G(w, u, f)(c) := lim_N C(c, G(w′, u′)) is a functor U ↓ W → P, once its values are known to be in the family.
2. *Its fibre at w is F_φ for φ = G_w.* The points of N with g = 1 are the index of F_φ. Their inclusion into N is initial iff, for every (g, u′, a) in N, the factorisations of a through a point over b_w form a weakly contractible category. This is Fact at (f, b(g), a), so it holds. Hence the values are in the family, and F_G is a map W → Z.
3. *From a map W → Z to G.* A map F : U ↓ W → P has fibres F_φ at each w. At f = 1 the index of F_φ has the initial point a = 1, so F_φ(u, 1) = C(–, φ(u)). So j ; F has its values in C ⊂ P, and it is a functor W ×_B U → C.
4. *The two are inverse.* From G: at f = 1 and g, a = 1 the index N has an initial point, so j ; F_G ≡ G. From F: with G := j ; F there is a map F → F_G, by the universal property of the limit. On the fibre at each w it is the identity of F_φ, by 2. A map of functors that is invertible at each point is invertible. ∎

*What it uses.* The classifier and the opposite category, so cells, img, D≡, D→, C1′ and tensor, and the next lemma, which steps 2 to 4 use for i : A → N the inclusion of the points with g = 1, or of an initial point.

> **Lemma (initial functors).** If every comma i ↓ n becomes ⊤ when its arrows are inverted, then restriction along i is an equivalence on the sections of a family of groupoids over N.

*Proof.* This is Theorem 7 of `literature-rows-written-out.md` §5, with a parameter that is a groupoid: each use here is at a point (w, u, f), and step 4 compares at points (W-2 of `reviews/initial-functors-and-quillen-check-2026-12-23.md`, which reads it: holds). (I had written the same proof here. That note has it as a result of its own, so there is one proof, and it is to be read there.) ∎

*Where it applies.* The limit over N of the groupoids C(c, G(w′, u′)) is the object of sections of the family over N with these fibres. C is an (∞,1)-category, so they are groupoids. A map of functors is tested at the points of Core. The lemma uses Proposition B′, so descent at →, which the classifier uses already.

*Example.* Every p : U → ⟦D¹⟧ satisfies the condition, since one of f, g is an identity in each composable pair. Z has the functors U₀ → C and U₁ → C as objects, and an arrow φ → ψ is an extension to U.

*The counterexample.* Let U = {0 < 2} → [2]. Take f : 0 → 1, g : 1 → 2 and a : 0 → 2 in U. No object of U lies over 1, so Fact is empty and the condition fails, as it should.

## 4. What is open

1. **ω-categories.** If B has directed 2-cells, exponentiability is a condition in every dimension: base change has to preserve the composition of n-cells along k-cells for all k < n. It can still be one Inv, over the groupoid of all such pairs with n and k in ℕ, as in (cells). Whether the construction of §3 works then, with lax extensions along U ↓ B, I have not worked out. For a fibration there is nothing to do, by §2.
2. **Which form is the right one to state?** By standard 14 no clause for exponentiable maps should be added while B30 is the only use and §3 derives it for (∞,1)-categories.

## 5. Judgment

The present clause looked as if it needed fibrations. The reason was that it insisted on an ordinary pullback. The lax pullback is the notion that fits a directed kernel, as in the definition of T E, and with it the condition disappears. No strength is added or lost, one condition and the display of the fibration data go, and the variance is visible in the source and not in a mark.
