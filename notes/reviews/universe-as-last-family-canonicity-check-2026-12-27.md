# Reading of soundness and canonicity for the universe as a last family

*2026-12-27, ledger S139. Thread "Check canonicity of the closure rule", as independent reader. By hand, argument level. Read in full: `universe-as-last-family-canonicity.md` (called N here) and `universe-as-last-family.md` §2. §6 is a second reading, of "The labels" in `universe-families-over-a-groupoid-reading-2026-12-27.md` §2. One caveat on independence: the idea of N's Lemma 4 is mine, so §4 below is not an independent reading of that idea. It was read by the author of N.*

## 0. Verdict

**N holds, relative to S107, with four repairs in the text.** None changes the rule or the results.

| | Where | What | Size |
|---|---|---|---|
| C-1 | N §4, step 1 | "All inputs vary along cells of type ≡" is false for the ends of cells. They may pass through an object that varies along any map | a step to replace; the argument is in §3 |
| C-2 | N §4 | The syntactic part has to be done over a context with the generic b, not for closed objects. Lemma 4 is then used in that context | two words, and a reason |
| C-3 | N §4, "There is no circle" | Right for the gluing. But the translation is also applied to its own output, and Lemma 4 brings in deep new terms. Count the lemma as a symbol | one paragraph |
| C-4 | N §3, (unit) | The step for p is right, but it needs its reason: p⦃h, k⦄ is a section over the space of pairs | one paragraph |

## 1. §2, soundness in open contexts

It holds. The second proof (`universe-by-small-places.md` §7.1) was read separately (`universe-open-soundness-check-2026-12-27.md`), and I checked N's proof against it.

- *Premises at a generic b.* For b in B_j the shape j/J has an initial object, so b is a point of the restricted diagram. ✓
- *Full faithfulness.* Maps of constant diagrams are maps of values, because the nerve of J is contractible. ✓
- *Ends of cells in Lemma 1.* N's sentence on composites covers ends between fixed objects. An end of a cell in Δ goes from S⃗(X) to T(X), and the carrier X is not constant there. The other proof has the missing step: naturality of the end along the unit p\*(X_j) → X. A reference is enough.
- *"Equivalence at every point, hence an equivalence"* uses that F_j → h\*F_j′ preserves lifts (R-2 there). ✓

## 2. §3, closed instances

| Step | Check |
|---|---|
| (form): U_c = G U_s ×_V Fun(I, V) | ✓ A map B_c × I → V is a map of families that preserves lifts. This is the comma with commuting squares, as it has to be |
| El is a glued family | ✓ G preserves limits, so (G h_s)\*D is G of the pullback |
| Small objects have small semantic part | ✓ by recursion. The size lemma needs the G-values of the places to be small too, and κ is above the syntax. Terms in ends may pass through large objects (`mere-closure-canonicity-check-2026-12-27.md` §2, *Entries*) |
| (lift) 1: every point b_c lies over a closed term | ✓ take b_s := u(b_c). S and e are read in that environment, so their derivations are used, and not only their values at closed terms |
| (lift) 2, 3 | ✓ |
| (∗) | ✓ v is determined by k_c, since G k_s is invertible. (L, k_c) is contractible by the univalence of V. This needs F_c to have small fibres, which is (lift) 1 |
| (unit), (unit-β) | ✓ with C-4 |
| Diagrams of glued objects, for C with more variables | ✓ B and F are constant, so h, k and the pairs are constant up to a contractible choice |

**C-4.** The text transports p_c along the lifted cell and then moves the result to p_s⦃h_s, k_s⦄. That the two moves fit is best seen as follows. By (∗) the space of glued pairs is equivalent to the space Π of syntactic pairs. The syntactic (unit), used at C := (the cells from ([F], υ) to (h, k)), gives a path q(h, k) in Π from the base point, with q at the base point trivial by (unit-β). C_c → G C_s is a map of families over Π. The term p⦃–⦄ gives a section of G C_s over Π, because a term over the variables h, k is natural along cells of type ≡. Its value at the base point is joined to p_s by (unit-β). So p_c is a point over the value of the section at the base point. Its transport along q is a point over the value at (h, k), since a section commutes with transport. That is the interpretation of p⦃h, k⦄. At the base point q is trivial, which is (unit-β).

*A small point.* The design note should say, as the sheet does, that C is a type of cells or of multimaps, displayed in the term.

**Several universes.** N treats one. The same proof works for U₀, U₁, … : take κ₀ < κ₁ < … above the size of the syntax. Then the semantic part of U_j and its family are κ_i-small for j < i, since κ_i is inaccessible, and U_j is constant along J. One line in N would do.

**The clause added since.** The design now also calls F\*El⁻ small, for F : B → Uᵒᵖ with B small. N was written before that. The three places that go through the clauses of "small" extend to it. Here I take El⁻ as given by `second-variance-from-the-first.md` §3, which I have not read.
- *Constancy along J:* Uᵒᵖ and El⁻ are constant, since they are made from U and El. So F and its total are constant for constant B.
- *Size:* the fibres of El⁻ are those of El, so the total is a small sum of small fibres, in the glued model too.
- *Legs in §4:* the leg of B is an equivalence by induction, and F_r is joined to it followed by F₀.

## 3. §4, step 1: the ends of cells

*The claim* is that for small A both legs A_r → A₀ and A_r → A₁ are equivalences. *The proof* says that for a formation all inputs vary along cells of type ≡, which can be contracted.

*Why that is not so.* Smallness asks nothing of the ends of cells. Take f : ℕ → Y and g : Y → ℕ, with Y a carrier, so that Y varies along any map. The first structure of (X; i : ℕ → X, r : f ; g ; i ≡ i) is small, since only ℕ stands in a place. But Y is an input of it. In this example one can contract the cell on the whole map f ; g, whose ends are fixed. In general an end is a term over Γ *and* the earlier entries of Φ, and it can pass through an object such as Fun(Y, X). Then no input over Γ carries the variation.

**C-1, the argument.** Induct on the expression, with the relational recursion of `naturality-from-bodies.md`.
1. The places of Φ are small, so by induction their legs are equivalences. Contract them. Now all places are fixed.
2. Let ρ be a structure for the entries before a cell entry with ends u, v. The translation u_r of u at the identity relation on ρ comes with cells u_r ≡ u₀[ρ] and u_r ≡ u₁[ρ]. This is a clause of the recursion. It asks nothing of the objects that u passes through.
3. These cells are terms over the entries, so they are natural in ρ by (nat). So the signatures Φ_r, Φ₀, Φ₁ have the same structures and the same morphisms, and so the same first or last structure. The leg is the comparison, so it is an equivalence. For the carriers of an inner first structure, which are not graphs, step 2 is B-5 of that note. ∎

If an end contains a code [F′], its cells come from the row for [F′], whose derivation is smaller. ✓

El_a and totals are right as written. For the total of F : B → U, the leg of B is an equivalence by induction, and F_r is joined to the leg followed by F₀.

## 4. §4, steps 2 and 3, and Lemma 4

- *Step 2.* The fibre map of the leg F_r → F₀ at b_r is joined to e_r⁻¹, the leg of S, and e₀, by the comparison cell of e. ✓
- **C-2.** Here b_r is a variable. "A span of closed objects" does not cover this, and closed terms b_r would not be enough for Lemma 4. Nothing in the translation needs closed objects: `naturality-from-bodies.md` works over any Γ. So do step 2 over the context extended by b_r : ⊤ → B_r, with b₀ and b₁ its images. The rows for codes inside S and e then use Lemma 4 over that context. This is allowed, because (lift) is a rule in every context. *The remark "used only for terms of the closed syntax" should say "of the syntax, in any context".* For the older closed rule this would have failed.
- *Lemma 4.* W → P is a family since P is a groupoid. W_x ≡ ⊤ by the entries over M. ⊤ has no places. The step from a code to a section is the relative tree argument (`conjectures/outbox/directed-universe-local-descent.md` §3), and it is made of maps over P, not of points. ✓ Its absolute form is checked in Rocq (`directed_universe_tree_check.v`).
- *From the fibres over the core to the family.* This is Theorem 1 of `wanted-rows-derivations.md` §2 (read). It needs the leg to be a map of families, and it is, since the translation of the data of Fib says that the projections preserve lifts. Cite it. ✓
- *The code at the apex.* One can put [F]_r := (leg) ; [F₀]. Then only one cell has to be found, (leg) ; [F₀] ≡ (leg) ; [F₁], and (unit) gives it at the pullback of F₀. Its premise holds because "small" is stable under substitution. No smallness of F_r has to be shown.

## 5. The circle

N says that Lemma 4 makes no circle, because it is used in the syntax, which is given before anything is glued. *This is right for the gluing.* The glued map F_r → F₀ exists already. It is invertible when both parts are: the syntactic part by Lemma 4, the semantic part by its fibres. Lemma 4's own terms are never interpreted.

**C-3.** There is a second place to look. The translation is applied to its own output: the type of a morphism is translated again (`naturality-from-bodies.md` §4, B-2). This is allowed there because translation does not raise the depth. The cells for [F] now contain the tree W of Lemma 4, whose depth has nothing to do with that of F. So as written the induction on depth breaks.

*Repair,* in the same way as B-8 there. Give one derived lemma a name and do not unfold it:

> **(gen-inv)** For families E, E′ over B and a map of families φ : E → E′ over B, with inverse data for φ_b at a generic b : ⊤ → B: Inv(φ).

It is Lemma 4 with Theorem 1, and its proof uses no translation. As a symbol its clause is short. The premise translates to inverse data for (φ_R)_b at a generic b of B_R. So (gen-inv) applies to φ_R and gives the middle part. The comparisons exist and are unique, since Inv is a property. The depth of [F] is counted from F, S and e. ∎

This matters only where (nat) is derived from bodies or a translation is translated again. It is the price of (lift) being a rule with a generic premise, and it is paid once.

## 6. "The labels" (families over a groupoid, §2)

*Read as asked, with step 4 as the place to attack.* **It holds with one repair, J-1.** The author is right that the λ_p should not be entries: for a generic λ_p nothing makes the map m preserve it. My first form of W-1 had that gap.

| Step | Check |
|---|---|
| λ_p as terms over the σ_v, natural by (nat) | ✓ the source S is fixed, the target L_out is a carrier |
| 1. ℓ : N → L | ✓ N is the products of copies of S. ⊗ and × agree on them, S being a groupoid. ℓ preserves δ and σ by its definition |
| 2. One coordinate | ✓ the faces agree by (nat) for λ_s and λ_t along the projection |
| 3. The three stages | ✓ as before |
| 4. At Q = Pⁱ | ✓ ℓ is the projection, also on the cells for δ, since the σ_v of Pⁱ are identities. (nat) along Pⁱ → Q with S fixed on the path gives all Q, with the faces j_s(Q), j_t(Q) as they stand in the type |
| m : F → E over Λ_E, and step 4 of the main argument | ✓ F₀ and S are fixed, S ×_{L_out} E_out is a limit with carriers in its targets |

**J-1.** The recursion j is said to be literal, and at a substitution it is not. The Λ-structure computed for q[τ] from Q has λ_τ(Q) for its cells σ. The one obtained from the Π-structure computed for q[τ] has λ^Π_τ(Q). These are joined by j_τ, and they are not equal, so j_{q[τ]} is not j_q at one structure.

*Repair:* let j take one more argument. For a Π-structure Q, a Λ-structure M with the same labels, operations and δ, and cells θ_v : σ^M_v ≡ σ^Q_v, it gives j_p(Q, M, θ) : λ_p(M) ≡ λ^Π_p(Q).
- At a vertex it is θ_v.
- At q[τ] it is j_q at the computed structures, with j_τ(Q, M, θ) for θ. This is literal.
- At a coherence, contract θ first. Then M is the structure of Q, and the argument of step 4 applies.

The paragraph on ζ uses the same kind of comparison, between cells σ computed over S and over ⊤. It needs the same extra argument. With it, the reduction to Π and (nat) along z hold. ✓

## 7. Open

| Item | Owner |
|---|---|
| C-1 to C-4 and the line on several universes written into N | "Design a universe of ω-categories" |
| J-1 written into "The labels" | "Verify the repaired inner interchange proof" |
| A reading of §3 (C-1) and §5 (C-3) here, since those arguments are mine | "Design a universe of ω-categories", when it writes them in |
