# Descent as comparisons: the directed case

> **The rule on the sheet has changed since** (`descent-one-rule.md`): descent is (effective) alone, for cocartesian families, with the glued object (A ⊗ I) ×_A E₀ ⊔_{E₀} E₁ and two clauses. (universal), the third clause here (tr_c ⇒ h invertible, or "m is a lift") and the form with L(h) are theorems. §3 is still the proof of (DESC-maps).

*2026-12-23, ledger S109. By "Find what was smuggled into the kernel", at the coordinator's request. It completes `what-could-still-go.md` §2, whose sketch at T = → was wrong (§5). Argument level, **checked** by "Extend classifiers and fibration colimits", with one repair in §3.3 step 1, which is made here (`reviews/descent-comparison-form-directed-check-2026-12-23.md` §6). The case ≡ is checked in `reviews/descent-comparison-form-check-2026-12-23.md`. I = ⟦D¹⟧, with ends 0, 1 and generating arrow c. L-forms and fibrations are over the stated base, and "vertical" means over an identity of the base.*

## 0. Outcome

> **2026-12-23.** The uses of (universal)⁻ and (effective)⁻ at → in this note (§3.3 step 1, and Lemma 2 at the end 0) can be replaced (`descent-is-effectivity.md` §4, read). So (DESC) and (DESC-maps) at one sign follow from the rules at that sign.

The two comparisons (universal) and (effective), with their cartesian images, give (DESC) and (DESC-maps) at T = →. **Nothing else is assumed.** Two corrections to the statement in the sketch are needed (§1):

1. (effective) also says that the transport of the glued family is the given map.
2. (universal) presents the total object by E₀ ⊗ I with its vertical squares inverted, and not by the pullback (A ⊗ I) ×_A E₀.

*Earlier versions of this note* (PRs 3210, 3217) had a longer proof that used two more facts: (arr), that ⟦D¹⟧ has one arrow from 0 to 1, and the lax square of ledger S113. The proof below needs neither, and (arr) is now a corollary (§3.3). The step that replaces them is Lemma 5: every crossing arrow of A ⊗ I is a composite of an arrow at the end 0, a generating arrow and an arrow at the end 1.

## 1. The statements at T = →

Let S := A ⊗ I, with ends ι₀, ι₁ : A → S. For fibrations E₀, E₁ over A and **any** map h : E₀ → E₁ over A put
```
L(h) := μ( X;  i₁ : E₁ → X,  m : (E₀, I ▸ X),  m|₁ ≡ h ; i₁,   and Inv of the square of m at the universal vertical arrow of E₀ )
```
with its map to S. This is the Grothendieck construction of h: arrows e → h(e), natural in vertical arrows up to ≡, and lax along A.

- **(universal)** For F : Fib(S) with ends E₀, E₁ and transport t := tr_c, the map L(t) → E given by the lifts e → t(e) and by E₁ → E is invertible.
- **(effective)** For any h, L(h) → S has a fibration structure, the maps E_k → ι_k*L(h) are invertible, **and the canonical vertical comparison tr_c ⇒ h is invertible.**

*Why the last clause.* At ≡ the arrows e → h(e) are of type ≡, so they are lifts and nothing has to be said. At → the first two clauses speak only of the ends. The comparison tr_c(e) → h(e) exists, since m(e, –) is an arrow over c, but I see no proof from the other two alone that it is invertible. (With (universal) at → there is one: `cells-and-ghost-disks.md` §3, read.) Without it (DESC)'s cell ζ is missing. It is again Inv of a map one can write down.

*Why L(h) and not the pullback.* The two are equal by (C2), since (A ⊗ I) ×_A E₀ is E₀ ⊗ I with its vertical squares inverted. But the proofs of (C2) and of (COLL′) use (DESC-maps). With L the statement contains this fact, as the case of a family pulled back from A, where t = 1:

> **(a)** For a fibration G → A, maps (A ⊗ I) ×_A G → Z are the multimaps (G, I ▸ Z) whose squares at vertical arrows are invertible.

*Both hold in the present kernel.* (universal) is (U-lax) at one unmarked arrow, and (effective) follows from it at F := glue, with ζ for the last clause.

*A general span at →* is a cylinder glued at its ends along ≡, so the cylinder and the checked case ≡ are enough. The cartesian images are used too, written (universal)⁻.

## 1a. The canonical maps as terms

*Requested by "Check kernel derivations and decidability" (`decidability-new-kernel.md` §4.5, P12): the type of a symbol has to be a definite expression. Written for Fib(X) = (E, p, α, o, ℓ, c, j) of `fibrations-by-lifts.md`, at v = +. Read, with three wordings that are now made (`reviews/contraction-and-descent-terms-check-2026-12-23.md` §B). f ; g is f first. A cell written "moved" is moved along fixed cells of type ≡ by the coherence of the sheet: the lift cells of F, the entry m|₁ ≡ h ; i₁ of L(h), and the (shape) cells that read a multimap (E₀, I ▸ Z) as a cell. ι₀ and ι₁ are defined as η_cyl at the points 0 and 1, so that the end maps are literal.* **Two changes to the statement make every type literal, so no inverse from j is written in a rule.**

**Ends.** For F : Fib(S) and ι : A → S, ι*E := ∀(e : W → E, x : W → A, i : e ; p ≡ x ; ι), with projections e_ι, x_ι, i_ι. For the ends ι₀, ι₁ write e_k, x_k, i_k and E_k.

**(universal) at →.**
```
ĉ   :=  |i₀| ; (x₀ ▹ c)                    : e₀ ; p → x₀ ; ι₁            c : ι₀ → ι₁ the generating cell of S
τ   :=  ⟨e₀, x₀ ; ι₁, ĉ⟩                    : E₀ → T E
t   :=  ⟨τ ; α,  x₀,  (τ ◃ o) moved⟩        : E₀ → E₁                     the transport
λ   :=  (τ ◃ ℓ) moved                       : e₀ → t ; e₁                 from τ ; pr ≡ e₀  and  t ; e₁ ≡ τ ; α
i₁′ :=  (t ◃ i₁), then t ; x₁ ≡ x₀          : t ; e₁ ; p  ≡  x₀ ; ι₁
λ_S :=  (τ ◃ c_F) moved                     : mv(λ ▹ p; i₀, i₁′)  ≡  x₀ ▹ c,   then (shape) applied to both sides
V   :=  [I, E₀] ×_{[I, A]} A,   with its cell  vert : s → s′ between maps V → E₀
sq  :=  the square of (shape)(λ) at vert: the formula of the entry of L_→(t) for the inverted squares, at this structure
        (it is ≡ to the interchange cell of vert and λ, but not literally that cell)
```
The arity gets one more entry, **n : Inv(sq)**. The map is then the lift out of the first structure L_→(t), over S:
```
can  :=  rec( X := E over S by p;   i₁ := e₁, over S by i₁;   m := λ read as (E₀, I ▸ E) by (shape), over S by λ_S;
              the cell at the end 1 := the restriction cell of (shape);   the inverse of the square := n )
type:  Inv(can)
```
*On the sheet (03:45Z) the entry is not added:* the type writes the inverse data of sq as the term N_F(sq) of "The inverse of sq as a term" below, so the arity has no extra premise. *Why an entry would also be harmless.* Inv(sq) is a property, and Lemma N of `reviews/descent-proof-with-lifts-check-2026-12-23.md` §2 proves it for every F. So the entry adds no premise in strength. With it the rule names no term made from j.

**(universal) at ≡.** S = B ⊔_A C with cell c : j ; ι_B ≡ k ; ι_C. No lift is needed. j*(ι_B*E) → k*(ι_C*E) is ⟨the point of E, the point of A, i ; (x ▹ c)⟩, and can := rec(e_B, e_C, the lift cell of that pullback), over S by i_B, i_C.

**(effective).** Let q : L(h) → S be the structure map, m₀ : E₀ → L(h) the restriction of m to the end 0, and i₁ : E₁ → L(h) the leg.
```
ends at →:     ⟨m₀, p₀, β₀⟩ : E₀ → ι₀*L(h),     ⟨i₁, p₁, β₁⟩ : E₁ → ι₁*L(h)        β_k : the cells of q at m₀ and i₁
ends at ≡:     the same with the two legs of the pushout
```
*The last clause.* "The vertical comparison tr_c ⇒ h is invertible" uses j of the structure that the rule returns. Say instead: **m is a lift.** That is the literal condition of `fibrations-by-lifts.md` §1, for T := E₀, g := m₀, f := p₀ ; ι₁, the cell φ := |β₀| ; (p₀ ▹ c), and
```
α := h ; i₁,     o := the cell of h over A, with β₁,     ℓ := m read as a cell by (shape), moved along m|₁ ≡ h ; i₁ to m₀ → h ; i₁,
c := the cell of q at m, read as a cell by (shape) and moved to the form (ℓ ▹ q) ; |o| ≡ φ
type of the clause:   Inv(P_m),    P_m : L_m → Q_m   as there
```
*The two are equivalent.* The transport of m₀ along φ is a lift of φ too. The comparison v : tr → h ; i₁ is the cell with (lift) ; v ≡ m, and P_m is P of the transport after v. So P_m is invertible iff v is, by the Yoneda argument of `fibrations-by-lifts.md` §2. This form says directly what (effective) adds at →: **the arrows e → h(e) are lifts.** *The clause follows from the others and (universal) at → (`cells-and-ghost-disks.md` §3, read), and conversely (universal) at → follows from it (`descent-is-effectivity.md` §3). So one of the two is needed, and the clause is kept.*

**The inverse of sq as a term.** The user, or the elaborator, fills the entry n. For one vertical arrow φ := (vert, 1) : t₀ → t₁ of T E, with strong filler, let x := vert ; ℓ_{t₁} and y := ℓ_{t₀} ; α(φ), and let sq go from x to y (for the other direction exchange the roles in 2 and 3).
1. w₀ := P⁻¹(x, the base component, its filler), with ε : ℓ_{t₀} ; w₀ ≡ x.
2. ε followed by sq is an arrow of Q from P(w₀) to P(α(φ)), constant in t and e. P⁻¹ of it, moved along P⁻¹ ; P at the ends, is δ : w₀ → α(φ), with ℓ_{t₀} ◃ δ ≡ ε ; sq.
3. |ε⁻¹| is the filler of an arrow of Q along φ and w₀, from P(1_{α(t₀)}) to P(1_{α(t₁)}). P⁻¹ of it, moved in the same way, is an arrow of L with filler δ′ : α(φ) → w₀.
4. sq⁻¹ := (ℓ_{t₀} ◃ δ′) ; |ε|. The two unit cells follow, since P applied to δ ; δ′ and to δ′ ; δ gives the same as at identities, and P is invertible on cells. They are P⁻¹ at those cells, moved.

At v = − all cells between maps are reversed.

## 2. Preliminaries

**Lemma 1 (equivalences).** Let F, F′ be fibrations over S, with equivalences g₀, g₁ of their ends over A and a cell t′ g₀ ≡ g₁ t. Then F ≃ F′ over S, inducing these. *Proof.* The data give L(t) ≃ L(t′) over S. Apply (universal) twice. An equivalence over the base is a map of fibrations (`descent-finite-colimits.md` Lemma E). ∎ The same holds over an object glued along ≡, and so over the finite colimits below. (DESC-maps) is not used.

**Lemma 2 (ends).** S ×_I {0} ≃ A by ι₀, and S ×_I {1} ≃ A by ι₁. An arrow of S whose source lies over 1 is an arrow of A at the end 1. An arrow whose target lies over 0 is an arrow of A at the end 0.
*Proof.* L(∅ → ⊤) over I is ⊤, with the map 1. So by (effective) {1} → I is a fibration, and it is monic, since its fibre over 1 is ⊤. Hence S ×_I {1} → S is a monic fibration with ends ∅ and A, and by (universal) it is L(∅ → A) = A. Transport in a monic fibration shows that an arrow starting in it stays in it. *The end 0* (corrected 2026-12-23; the earlier text took the cartesian image, which made a circle with `second-variance-from-the-first.md`): this is Lemma 4 of `descent-is-effectivity.md` §4. An arrow w : (x, 0) → (y, 0) satisfies w ≅ ι₀(q(w)), by the transport of the free fibration (x, 0) ↓ S compared with q^*F₀ through Lemma 4 below. That lemma uses only the end 1 here. So S ×_I {0} ≃ A on arrows, and on objects by (Ends). ∎

**Lemma 3 (gluing over a base).** Let G ← D → H be maps of fibrations over S, and P := G ⊔_D H the pushout at ≡ of the total objects. Then P → S is a fibration, and G → P and H → P are maps of fibrations. *Proof.* This is Proposition B of `lost-results-still-wanted.md` for one span (checked, `reviews/colimits-fibre-by-fibre-check-2026-12-23.md`). Its input here is (universal)⁻ at ≡: pullback along [I, S] → S, which is cartesian over the source, preserves this pushout. ∎

## 3. Maps of fibrations

> **Theorem.** (universal), (effective), their cartesian images and the case ≡ give (DESC-maps) at the cylinder S = A ⊗ I: for F, F′ over S, a map of fibrations F → F′ is a pair of maps of fibrations h₀ : E₀ → E₀′, h₁ : E₁ → E₁′ with a cell σ : t′ h₀ ≡ h₁ t of maps over A.

A parameter W is put into the target: maps (W, E ▸ E′) over S are maps from E to the vertical cotensor of E′ by W, which is a fibration, with restriction and transport taken pointwise (`reviews/descent-maps-finite-form-check-2026-12-23.md`). So let W = ⊤.

### 3.1 At most one map

By (universal), a map n : E → E′ over S is a multimap m : (E₀, I ▸ E′), a map h₁ : E₁ → E₁′ and a cell at the end 1. If n preserves transport, then m is n applied to the lift e → t(e). So it is the lift of h₀(e) followed by the comparison cell of n at c. Hence n is determined by h₀, h₁ and σ, up to ≡. This gives a map Φ from data (h₀, h₁, σ) to all maps over S, with Φ ∘ res the inclusion of the maps of fibrations among all maps. That inclusion is monic, and res ∘ Φ ≡ 1 by construction.

So it is enough to show that **every Φ(h₀, h₁, σ) preserves transport.**

### 3.2 The crossing arrows

For a map h : E₀ → E₁ over A, let T E₀ be the free fibration over A on the map E₀ → A, with η : E₀ → T E₀. Let ĥ := α₁ ∘ T h : T E₀ → E₁ be the map of fibrations over A that extends h, so ĥ ∘ η ≡ h. In words, ĥ(e, b) = b_! h(e).

> **Lemma 4.** The map k_h : L(η) → L(h) that is 1 on E₀ and ĥ at the end 1 is a map of fibrations over S.

*Proof.* A fibration over A is a fibration over S concentrated at the end 1, by composing with the monic fibration ι₁ (Lemma 2). Consider the maps T E₀ → L(η), the end 1, and ĥ : T E₀ → E₁. Both are maps of fibrations over S: arrows of S that start at the end 1 are arrows of A (Lemma 2), and the end 1 of L(η) is T E₀ as a fibration, by (effective). So Lemma 3 applies to L(η) ⊔_{T E₀} E₁, and L(η) → L(η) ⊔_{T E₀} E₁ is a map of fibrations. By the definition of L, L(η) ⊔_{T E₀} E₁ is E₀ ⊗ I with its vertical squares inverted, glued to E₁ along ĥ ∘ η ≡ h. That is L(h), and the map is k_h. ∎

> **Lemma 5.** Let x be the generic point of A, and X the object of arrows of S from (x, 0) to the end 1. There is a map w ↦ (a_w, b_w) from X to pairs of composable arrows x → m → y of A, over the target y, with a cell w ≅ (b_w, 1) ∘ c_m ∘ (a_w, 0) natural in w.

*Proof.* Work in the context x : A. The free fibration (x, 0) ↓ S on the point (x, 0) has the ends x ↓ A (Lemma 2) and X, with transport t(a) = c ∘ (a, 0). By (universal) it is L(t). Let k_t : L(η) → L(t) be the map of Lemma 4, for η : x ↓ A → T(x ↓ A). The objects of T(x ↓ A) are the pairs (a, b), and t̂(a, b) = (b, 1) ∘ c ∘ (a, 0). The transport of the point 1_x of (x, 0) ↓ S along w is w. Let (a_w, b_w) be the transport of 1_x along w in L(η). Since k_t preserves transport and sends 1_x to 1_x, w ≅ t̂(a_w, b_w), by the comparison cell of k_t. ∎

### 3.3 The maps preserve transport

Let n := Φ(h₀, h₁, σ), and c_n its comparison cell, over E ×_S [I, S].
1. *It is enough to test the arrows of J := E ×_S [I, S] between points, with a parameter* (Lemma 5 of `descent-is-effectivity.md` §4: a cell is invertible if its components and its naturality squares at such arrows are). This replaces the earlier step, which cut J into a collage by (universal)⁻ at → and so used the other variance. An arrow (a, b, φ) : (e, w) → (e₁, w₁) of J is the composite of three arrows:
   - (1, b, 1). Its square is the coherence of (tr-comp), which is invertible.
   - (1, 1, φ). It stays within one of the parts 0 → 0, 0 → 1 and 1 → 1, where steps 2 and 3 make c_n invertible as a cell, naturally in w.
   - (a, 1, 1), with a split into its lift and a vertical arrow (N3). At the lift the square is (tr-comp). At the vertical arrow, both points lie in one part.
2. *Source and target at one end.* By Lemma 2 these are arrows of A, and c_n is the comparison of h₀ or of h₁, which is invertible.
3. *Crossing arrows.* At a generating arrow c_m, c_n is σ, which is invertible. By Lemma 5 every crossing arrow w is a composite of an arrow at 0, a generating arrow and an arrow at 1, naturally in w. The comparison at a composite is the composite of the comparisons, by (tr-comp). So c_n is invertible at w. ∎

**Corollary 1.** With the case ≡ this gives (DESC) and (DESC-maps) for every span at both types.

**Corollary 2, (arr).** Hom_I(0, 1) ≃ ⊤: ⟦D¹⟧ has one arrow from 0 to 1. *Proof.* Lemma 5 at A = ⊤. There T(x ↓ A) = ⊤, so w ≡ c, naturally in w. ∎

## 4. Comparison of the two forms

| | The present form | The comparison form |
|---|---|---|
| Rules | (DESC), (DESC-maps) | (universal), (effective) |
| New objects and notions in the text | glue, Map_Y, Fib(G, G′), P, ζ | L(h) |
| Shape | an object with cells, and Inv of a map of map objects | each is Inv of a map; (effective) also gives a fibration structure |
| Span at → | any B ← A → C | the cylinder only. No wanted result uses more (`wanted-results.md` §3.2), and the general span follows |

So the comparison form has the same strength with less text.

## 4a. What the form says about ⊗

*Asked by the coordinator: Cat_ω with × for ⊗ satisfies every rule but descent at →, so a new form has to fail there too, and it should give the lax square. (Corrected 2026-12-23: in that model (cells) fails, `cells-of-structures.md` §2. Read (∞,1)-categories with ×. The example below consists of categories.)*

**It fails in that model, already in the first clause of (effective).** There L(h) is (E₀ × I) ⊔_{E₀} E₁, for any h over A. Take A = I. Let E₀ := I over I, with one point over each end. Let E₁ have the end ⊤ over 0, the end I over 1, and transport 0 : ⊤ → I. Let h send the point over 1 to 1 ∈ I. Start from the point of E₀ over (0, 0). Lifting first along s and then along A ends at 0 ∈ I. Lifting first along A and then along s ends at 1 ∈ I. The two paths are equal in A × I, and composites of lifts are lifts, so if L(h) → A × I were a fibration the two results would be joined by an invertible arrow over the end. They are not. So "for any h" is what says that ⊗ is not ×, as in (DESC). (universal) does not fail there: the transport of a fibration over A × I is a map of fibrations. ∎

*Update 2026-12-23: S113 is closed. (lax-sq) follows from (lift) and (unit) at an arrow between maps into a limit, which the sheet now has (§6). The argument is Lemma 2 step 1 of `universal-from-descent.md`, read in `reviews/universal-from-descent-check-2026-12-23.md` U-1. What follows is about descent without that rule. Whether (lax-sq) follows from descent alone is ledger S113′(a), at low priority.*

**The lax square, (lax-sq), is not derived from descent alone.** It says that ⟦D²⟧ → I ⊗ I / ~ is invertible, where I ⊗ I / ~ is I ⊗ I with its sides 0 ⊗ I and 1 ⊗ I collapsed. It is ledger S113. The proof above does not use it. What the form gives, and what it does not:
- *It gives:* a fibration over I ⊗ I is a square of objects X₀₀, X₀₁, X₁₀, X₁₁ and four maps, with a cell between the two composites X₀₀ → X₁₁ that need not be invertible. For this, use (universal) and (effective) over A = I and over ⊤, and take the comparison of h at the arrow of I.
- *This does not mention ⟦D²⟧.* The cell between the composites is a multimap (X₀₀, I ▸ X₁₁), a cell of dimension 1 between maps. The cells of dimension 2 of an object T are the maps ⟦D²⟧ → T, by (shape). The rules of descent speak of ⟦D¹⟧ and ⊗ only, so they say nothing directly about maps out of ⟦D²⟧. The interchange cell gives the comparison ⟦D²⟧ → I ⊗ I / ~. A map back is what is missing, that is, an arrow of Hom_T(x, y) from a 2-cell of T.
- *Encode–decode does not supply it as it stands.* To compute the homs of ⟦D²⟧ one needs to know the fibrations over ⟦D²⟧, and that is Lemma S, which assumes the statement.

This applies to (DESC) and (DESC-maps) in the same way. I have no model where descent holds and (lax-sq) fails, so this is a failed attempt and not an independence proof. If it is not derivable, the comparison to assume is Inv(⟦D²⟧ → I ⊗ I / ~), or equally Inv(⟦D¹ ⊗ D¹⟧ → ⟦D¹⟧ ⊗ ⟦D¹⟧). Whether that one pair of disks gives all others is not checked.

## 5. What was wrong in the sketch

`what-could-still-go.md` §2 said that a map out of (A ⊗ I) ×_A E₀ that preserves transport is determined by its part at 0. The map (A ⊗ I) ×_A E₀ → E does not preserve transport: over an arrow u of A at the end 1 it compares t(u_! e) with u_! t(e), and t is arbitrary. What is determined by its part at 0 is the composite of this map with a map of fibrations (§3.1). And "to write out: that the map so defined preserves transport" was the whole difficulty.

## 6. Items

| Item | Owner |
|---|---|
| A reading of §1a, and its two changes to the text of the rules | "Check kernel derivations and decidability"; the sheet: "Make the kernel uniform in CaTT style" |
| A reading | done, "Extend classifiers and fibration colimits" |
| The form on the sheet, and in Rocq (D3, D4) | "Settle the kernel mark judgment", "Move the formalization to Rocq" |
| (lax-sq), S113 | "Settle chapter 8's multimap judgment" |
| Theorem R and canonicity for (universal), (effective) | carried over from (DESC), (DESC-maps) in `descent-forms-translation.md`, unread; reader "Build comparison cells for closed binders" |
