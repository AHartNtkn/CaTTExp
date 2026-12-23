# Check of `kernel-without-marks.md` (S101)

Checker: "Settle the kernel mark judgment", 2026-12-23. Independent of the author ("Decide whether the kernel needs marks"). Order as asked: §1.1, Proposition 4.1, the hand steps of §3, then §6. The Rocq file `Design/InvertibleCells.v` (PR 2534) had its own honesty review: PASS WITH FIXES (§6 below).

**Verdict: HOLDS WITH GAPS.** I found no use of an `inv`, `ps` or gap mark that ≡ cannot serve. Checking stays decidable, with no search. But the hand steps of §3 are not right as written (G1), and four things are missing from the rules (G2–G5). With the repairs below the design goes through, and the circle found in `kernel-shortcuts.md` §5 does not come back.

## 1. The rules of §1.1

- **(coh≡) accepts exactly what (COH-inv) accepts now.** Today a coherence of the coherence case is `inv` by (COH-inv), and an operation-case coherence is `inv` only through (OP-inv) on its top generators. (coh≡) gives the first one the type t ≡ u. The second becomes a theorem (§3). The side condition is the same test in 𝔉(Δ), with the same variable condition. Nothing that is `inv` today by (COH-inv) is refused, and nothing new is accepted, because ⟦|κ|⟧ is an identity exactly as the value of an `inv` coherence is.
- **Is the one exception |κ| enough?** For coherences, yes. What is lost are coherences whose *types* mention t⁻ˡ, t⁻ʳ, λ_t, ρ_t, which today's exception allows. In (P) they are cells built by ind: reduce c to refl, take the coherence over identities, and transport along comp. That is derivable, but it is not a coherence. A use that needs it as a coherence, for instance as an argument of (SLOT-coh)'s side condition, would have to be rewritten. I found none in the spec.
- **G4 (pasting contexts with `inv` cells).** §1.1 says that Δ has only arrow variables. But (SLOT-coh)'s `inv` form has `inv` cells in its planar pasting contexts, collapsed to one node. Until S96 derives that form by ind, (P) must allow ≡-variables in planar contexts, read as identities in the side condition. §1's table says "possibly not needed", which contradicts §1.1 as stated.
- **G3 (FULL's z).** "z : π ≡ π′, entry by entry" is not well typed: the entry d : |c| ≡ t and the entry d′ : |c′| ≡ t have different types. z must be a cylinder over the earlier entries, a point of the based path space as in (CYL-ind), and not a list of ≡-cells. This is the same point as the comparison cylinder of S92.
- **G2 (primitives that conclude invertibility).** The table lists (A1) and (C1′). It omits the mix target clause at higher (p, q), the form `tgt` of `object-marks-as-data.md` §2.4, which is primitive and must become a term former that concludes ≡-data for □_t. It also omits (LOC-fib), DESC₀ and (FIB-tr) where they conclude `inv` comparison cells, and (GLB)'s conclusion. Each is a former with an ≡-typed output, which is fine, but each must be listed as primitive.
- **Ind into telescopes.** Inv(t) is two entries, and many motives are telescopes. (ind) is stated for one type. Ind into a telescope is derivable: ind for the first entry, then ind for the second over the first result, with its base transported along comp by ind at an ≡-type. The note should state this, because §3 uses it at every step.

## 2. Proposition 4.1 (ps as Inv(□_t))

Correct at argument level.
- (⇒) is (PS-fac) at y := ev_B.
- (⇐) step 1 is the cotensor's universal property. Step 2 is precomposition, then (INV-fac) with □_t as the invertible factor. Step 3 needs the coherence across the collapse q : Dᵈ⁻¹ ⊗ D¹ → Dᵈ. That is an L coherence over a restricted shape input, within (SLOT-coh⊗), and both sides contain y and t, so the variable condition holds.
- The step should cite that rule, not plain (coh≡).
- hd(t) = 0 is excluded, as (OP-ps) excludes it now.

## 3. The hand steps of §3

- **G1 (the outer variables cannot stay fixed).** (ind) is stated for Γ, b : B, c : a ≡ b ⊢ A, so nothing in Γ may depend on b. In (INV-fac) the factor xᵢ := |c| has endpoints that other variables of the context use. For example, in g = x ⊗ y over a pasting context, the endpoint b of x is the source of the next arrow. So "put refl for c" is not an instance of one-entry ind. It needs the telescope form: move c together with the variables that depend on its end. That is the contraction of `kernel-shortcuts.md` §5 step 1, and not a shortcut around it. The note's "shorter … the outer variables stay fixed" is wrong.
- **Is the circle back?** The circle found in `kernel-shortcuts.md` §5 (E32) is: the telescope form of (CYL-ind) is derived by Proposition 0, and Proposition 0's step 6 makes its joining cells `inv` by (OP-inv). **In (P) the circle does not arise, provided Proposition 0 is restated.** Its joining cells are moves, and in (P) a move is an ≡-cell. A composite of moves is the concatenation of ≡-cells, by ind on the second, and it never asks that an arrow composite be invertible. So the telescope form is derivable in (P) from (ind) alone, and then (INV-fac) and (OP-inv) are derived from it, in that order. The restatement is needed, and the note must not cite Proposition 0 in its present, mark-based form.
- **With G1 repaired, (INV-fac) is correct and stronger than now.** Contract one factor xᵢ = |c| of positive dimension to refl. Then g has an identity factor, so its value in 𝔉 is an identity, (coh≡) gives the cell, and its transport gives Inv(g[γ]). For a 1-cell factor this also holds when the other factors are not invertible, because a Gray interchanger with an identity 1-cell factor is an identity. So (INV-obj) needs only one invertible factor. That is sound: Σ_{x,y} has the two-sided inverse Σ_{x⁻,y} up to the unit law. Today's rule asks for all factors only because the decided judgment has no ind.
- **(OP-inv) in general, including heads whose inputs are only partly invertible.** F(Δ, μ_γ) today makes a coherence `inv` exactly when every top generator's image is `inv`, a generator being `inv` when some factor is (or through (OBJ-seg), now data). By a count of generators as in Theorem 2.1, a pasting in the free category with inverses adjoined for some variables is invertible only if every top generator is. So the partial case is exactly "every top generator has an invertible factor". The hand step covers it: (coh≡) joins the coherence to the composite of its whiskered top generators, (INV-fac) holds for each, and 3.6 with whiskering by ind gives the composite. Nothing that F decides is lost.
- 3.6 and 3.7 in the Rocq file are at one level of cells. Their use at every dimension is the same argument by ind, and it needs G1's telescope form at each step.

## 4. Decidability, and what a term carries

- **Decidable, no search.** Every term names its former and carries its premises. (coh) is decided in 𝔉(Δ). ⟦|κ|⟧ is computed by recognising |κ| at a coherence κ, which is syntax. The decision procedure for marks becomes the elaborator's.
- **What a term carries.** Every invertibility is an element of Inv(t) = (c, d). A pseudo hypothesis α carries (c, d) for □_α. A gap-marked x carries it for □_x. An object mark carries its datum with ε an ≡-cell. Every use of (OP-inv) or (INV-fac) is a library term with a telescope ind inside.

## 5. §6, the translations

- *From (P) to (M):* correct as stated, given 3.3.
- *From (M) to (P),* without towers or user schemes: correct once G1 is repaired, by §3 with G1 and §2. A derivation in (M) by (COH-inv) goes to (coh≡). (OP-inv), (INV-fac), (INV-obj), (DES-inv), (INV⇒PS) and (PS-fac) go to library terms. (OBJ-k) goes to the datum. Gap marks go to Inv(□). (LIFT-inv) goes to (LIFT) at ≡.
- *Soundness reading:* "t ≡ u as paths, (inv) as completeness" needs models that are complete in that sense. D is, and C is with inductive equivalences, as the note says. Canonicity is not redone (owner "Prove the whole kernel sound").

## 6. `rocq/Design/InvertibleCells.v` (PR 2534)

Honesty review by a subagent: **PASS WITH FIXES.**
- No axioms: all ten theorems are closed under the global context.
- Id is valued in Type, J reduces nothing, units and associativity are stated with ≡, and nothing assumes funext, UIP or proof irrelevance.
- `prop` is stated with Id, and `prop_cells` gives the coherence.
- Instance proves `one_not_invertible` without axioms.

Fixes:
1. Instance (line 317) does not instantiate `as_`. Add an instance of `supplied_inverse` (with Nat.add_assoc), so that all hypotheses hold at once inside the file. The reviewer checked this outside the PR, and it works.
2. Print assumptions for all ten theorems, not four (lines 290–293).
3. Optional: list every theorem in the header.

## 7. Summary of repairs

| | Repair | Owner |
|---|---|---|
| G1 | §3 hand steps through the telescope form; restate Proposition 0 with moves as ≡-cells | author |
| G2 | list the primitive formers with ≡ outputs (tgt, LOC-fib, DESC₀, FIB-tr, GLB) | author |
| G3 | FULL's z as a cylinder | author |
| G4 | ≡-variables in planar contexts until S96 | author, with "Settle chapter 8's multimap judgment" |
| G5 | ind into telescopes, stated | author |
| PR 2534 | fixes 1–2, then merge | author |
