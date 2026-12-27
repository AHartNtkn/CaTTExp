# Soundness and canonicity for the universe as a last family

*2026-12-27, ledger S139. Thread "Design a universe of ω-categories". Argument level, **read** by "Check canonicity of the closure rule" (`reviews/universe-as-last-family-canonicity-check-2026-12-27.md`, called **R** below): it holds relative to S107, with the repairs C-1 to C-4, which are written in. The rules are those of `universe-as-last-family.md` §2. The proof adapts two arguments of the researchers: the glued family of `conjectures/outbox/directed-universe-gluing.md` ("Lift of the universal family"), and the use of a generic premise at every glued point (`directed-universe-closure.md`, "Canonicity for the revised rule"). The size lemma is `reviews/mere-closure-canonicity-check-2026-12-27.md` §2.*

## 0. Outcome

| Statement | Status |
|---|---|
| Soundness of all four rules, in any context, with carriers in B, F and S (§2) | argued |
| Canonicity when B, F, S, e are closed (§3) | argued. It is shorter than either proof it adapts |
| Canonicity when they contain variables (§4) | argued. One step goes from a generic point to the whole base, and (lift) gives that step itself |

The step in §4 is due to "Check canonicity of the closure rule" (`reviews/universe-open-rules-canonicity-2026-12-27.md` §5.2), who found the difficulty separately and the way through it. The translation of terms into families over a groupoid, which the researchers' proof needs, is not used.

All of this is relative to the inputs of S107, which have their own owners.

## 1. Notation

C is the category of ω-categories. κ is an inaccessible cardinal, and V is the classifier of families with κ-small fibres. A map B → V is such a family over B. A map B → Fun(I, V) is two of them with a map of families between them, that is, one that preserves cocartesian arrows. Fun is the cartesian function object, so squares commute up to ≡.

## 2. Soundness in open contexts

The kernel's terms are natural in the carriers of a signature. So it is not enough to interpret them in C. They are interpreted in Fun(J, C), for J an arrow, a cube or a horn (Theorem R, `theorem-r-proof.md`). A carrier becomes a diagram whose arrows may be any maps. This is where codes of variable objects go wrong.

Interpret U as the constant diagram V, with its family.

> **Lemma 1.** The constant diagrams are a full subcategory of Fun(J, C). It is closed under first and last structures, nested ones included, and under totals of families B → V with B constant.

*Proof.* The nerve of J is contractible. So a natural transformation between constant diagrams is constant, also if it is a composite through a diagram that is not. This makes the inclusion full, and it is why the ends of cells need no test.

Tensors and colimits are pointwise. For a constant A, so are A\F and F/A. So for a signature Δ whose objects are constant, all its operations and ends are constant too. Then the structures of Δ in Fun(J, C) are the J-diagrams of structures of Δ in C. The first one is constant at the first structure in C, and likewise for the last. Nested signatures go by the same induction. A map from a constant B to V is constant, and so is its total. ∎

> **Lemma 2.** If Γ ⊢ A small, then A is constant and κ-small in every environment.

*Proof.* By recursion on "small". A point of the constant diagram V is constant, so El_a is constant, with a κ-small value. Formations: Lemma 1, and the size lemma. Totals: Lemma 1, and the regularity of κ. ∎

> **Proposition 3.** (form), (lift), (unit) and (unit-β) hold in Fun(J, C).

*Proof.* Let F over B be as in (lift), and let j → j′ be an arrow of J. Restrict to it. We have h : B_j → B_j′ and a map of families F_j → h\*F_j′ over B_j. For a point b of B_j, the pair (b, h b) is a point of the restricted diagram B. A rule with a premise at a generic point is interpreted in all restrictions of J at once, so the premises can be read there: the fibre is equivalent to S, which is constant by Lemma 2. So F_j → h\*F_j′ is an equivalence at every point b, and hence an equivalence.

So F is a diagram of κ-small families whose squares are pullbacks. By descent this is the same as one κ-small family over colim_J B, so a map colim_J B → V, so a map from B to the constant diagram V. It is unique with its decoding. That is (lift), and the uniqueness gives (unit) and (unit-β). ∎

"Check whether finitely many operations suffice" wrote the same proof separately and in more detail: `universe-by-small-places.md` §7.1.

*What this answers.* The first attack asked for was (lift) with carriers in F and B. "Check kernel derivations and decidability" made it and found the same argument (`reviews/universe-as-last-family-check-2026-12-27.md`, L-2). F itself may be of mixed variance in the carriers. The proof uses only that its fibres are constant.

*The word "place".* The proof shows what it has to mean: every object of the signature that the category of structures depends on, apart from the ends of cells. The ends are harmless for the variation because of fullness (Lemma 1). They are harmless for the size too: the size lemma bounds a first or last structure by its places alone. For J without a contractible nerve this would fail, and no such J is used.

## 3. Canonicity, closed instances

Let G be the functor of closed points from the syntax to C. A glued object is (X, s, u : X → G s), and maps are pairs with an invertible comparison. Write X_c and X_s for the parts. Finite limits, colimits, fibrations and invertibility are componentwise. A glued family over B is a syntactic family F_s, a family F_c over B_c, and a map of families F_c → G F_s over B_c → G B_s (`canonicity-descent-and-image.md` §1.1). Choose κ above the size of the syntax.

**(form).** D := G El_s is a family over G U_s. Its fibres are κ-small, since κ is above the size of the syntax. Let d : G U_s → V be its classifier. Put
```
U_c  := G U_s ×_{d, V, ev₁} Fun(I, V)            a point is (k, L, v : L → D_k),  L κ-small
El_c := the family with fibre L at (k, L, v)
```
The projection to k and the map v make this a glued object with a glued family over it. *Its universal property:* a map B_c → U_c over a given k : B_c → G U_s is a κ-small family L over B_c with a map of families L → k\*D.

**Small objects.** If Γ ⊢ A small, then A_c is κ-small in every glued environment. For El_a this is because a_c is a triple (k, L, v) and the fibre is L. For formations it is the size lemma, with the syntactic part fixed. For totals it is regularity.

**(lift).** F, B, S, e are closed.
1. *The fibres of F_c are small.* Let b_c be a point of B_c. Its image in G B_s is a closed term b_s, so (b_c, b_s) is a glued environment for the generic point b. Read S and e there. S_c is κ-small, and e gives S_c ≃ (F_c) at b_c.
2. *The code.* The syntactic part is [F_s], and υ_s gives an equivalence G F_s ≃ (G[F_s])\*D. Compose it with F_c → G F_s. This gives a κ-small family over B_c with a map of families to a pullback of D. By the universal property that is a map [F]_c : B_c → U_c over G[F_s].
3. *The decoding.* The family pulled back along [F]_c is F_c itself, and the map to D is the composite in 2. So υ_c is the identity, with the triangle that υ_s requires.

**(unit), (unit-β).** Let (h, k) be a glued pair. For a fixed syntactic part (h_s, k_s), the semantic part is a κ-small family L over B_c, a map v : L → h_s\*D, and an equivalence k_c : L ≃ F_c over the syntactic one. For fixed (L, k_c) the map v is determined. The pairs (L, k_c) form a contractible space, by the univalence of V. So

> (∗) the glued pairs over a given syntactic pair form a contractible space.

Now take p at ([F], υ). In the syntax (unit) gives a cell of type ≡ from ([F], υ) to (h_s, k_s). By (∗) it lifts to one between the glued pairs, and any two lifts agree. Transport p_c along it. The result lies over the transport of p_s, which is p_s⦃h_s, k_s⦄ up to the cell that (unit) and (unit-β) give. Move p_c along that cell. For (h, k) := ([F], υ) the lifted cell is the identity by (∗), and this gives (unit-β). The two moves fit together because p⦃h, k⦄ is a section over the space of pairs, and a section commutes with transport (R, C-4).

The types C may depend on more variables, and these may vary along J. The same argument is then made in diagrams of glued objects. The pairs (h, k) still form a contractible space there, since B and F are constant. ∎

**Several universes.** Take κ₀ < κ₁ < … above the size of the syntax. The same proof works, and U_j is constant along J and small for the next cardinal.

**No admissibility condition is hidden.** Each instance is lifted at its own place in the derivation, when everything it mentions already has a value. U_c is fixed once, as *all* triples. It is not generated by anything, so there is no induction over the closure of U.

**Conclusion.** With the inputs of S107, a closed term of a free shape or of ℕ has a canonical value, also if it uses U through closed instances of (lift).

*What the adaptation removes.* Core(U), K, representations, images, names, and families over a groupoid. Two things made this possible. U is lifted directly with its arrows, and the code of a family is a unique map and not only a map that merely exists.

## 4. Canonicity, open instances

A closed term may contain (lift) under a binder, with a signature's carriers in B and F. Then the row is needed in Fun(J, –) of glued objects.

*Semantic part.* This is Proposition 3, with U_c for V.

*Syntactic part.* Along an arrow of J every object A becomes a span A₀ ← A_r → A₁ of closed objects (`kernel-soundness.md` §32). For U it is the identity span. What has to be given is a cell between the two maps B_r → B₀ → U and B_r → B₁ → U.
1. *For small A both legs are equivalences.* For El_a the two ends of the cylinder of a are joined by a cell of type ≡, since the span of U is the identity. For a formation, the *places* vary along cells of type ≡, by induction. Contract these. The ends of cells may still pass through objects that vary along any map. But the two values of an end are joined by its comparison cell, which is natural in the earlier entries. So the two signatures have the same structures (R §3, C-1). For totals the leg of the base is an equivalence by induction.
2. So the legs F_r → F₀ and F_r → F₁ are equivalences over a *generic point* of B_r.
3. What is needed is an equivalence over B_r. Then (unit) gives the cell. This is a passage from a generic point to the whole base, and the sheet has no rule for it. The rule (lift) gives it:

> **Lemma 4** (`reviews/universe-open-rules-canonicity-2026-12-27.md` §5.2). Let P be a groupoid and m : M → P monic, with a point of M over a generic point x : ⊤ → P. Then m is invertible.

*Proof.* Let W → P be the relative tree for m (`conjectures/outbox/directed-universe-local-descent.md` §3). It is a family, since P is a groupoid, and W_x ≡ ⊤ because M has a point over x. ⊤ is a small expression without places. So (lift) gives a code for W over P. By the diagonal argument a code gives a section of m, and m is monic. ∎

Take P := Core(B_r) and for M the inverses of the leg F_r → F₀ over it, which is monic. By 2 it has a point over a generic one. So the leg is an equivalence on the fibres over Core(B_r), and hence an equivalence, since it is a map of families over B_r. The same goes for the leg to F₁.

All this is done over the context with the generic point b_r. Lemma 4 may be used there, since (lift) is a rule in every context (R, C-2). The step from the core to the family is Theorem 1 of `wanted-rows-derivations.md` §2.

*There is no circle.* Lemma 4 is used in the syntax, which is given before anything is glued. Where a translation is translated again, the lemma counts as one symbol, (gen-inv), and is not unfolded. Otherwise its tree would break the induction on depth (R §5, C-3). The cells for υ and p⦃h, k⦄ follow by (unit) in the same way.

**What Lemma 4 says about the rule.** (lift) contains a test at generic points: *a property that holds at a generic point of a groupoid holds over the groupoid.* The sheet lists such tests as not wanted, since nothing used them. A universe needs one. There is a model in which Fun(El_a, El_b) has a code at every pair of points and there is no map fun : Core(U)² → U (§2 of the same review). So the test is not a flaw of this formulation, but it is part of the price.

**Closed instances only?** One could ask that B, F, S and e are closed, as the researchers did. Nothing on the list T1–T12 needs an open instance. For h, g : X → U the function objects Fun(h x, g x) are the pullback of the closed family fun. But "closed" would be a side condition that no other rule of the sheet has, and by the above it is not needed.

## 5. Open

| | Owner |
|---|---|
| The inputs of S107 | S107 |
