# Reading: `localisation-of-families.md` (S115), localising a family at arrows indexed by any V

*2026-12-23, thread "Settle what the surface may identify", at the coordinator's request. Read: the note (PR 3390), against `spec/kernel-summary.md` §7 as it now stands (one rule, (effective)⁺, with the cartesian forms derived), and the two proofs it cites. I checked three things: that the cited proofs give (C2)⁻ in the generality used, that no contravariant rule is used as primitive, and that the base can be arbitrary. Argument level.*

## Verdict

**The result holds, for every V and every base C, from (effective)⁺ alone, with two corrections.**
- **L-1.** Only the first of the two cited routes to (C2)⁻ is valid. The second is circular.
- **L-2.** (K2) as worded, "the localisation at the arrows (p, 0) → (p, 1)", is false when V has arrows that are not invertible. It is true, and it is what B′ uses, when the localisation inverts the I-direction with P as a parameter, so that the squares at every arrow of P are inverted too. Step 2 must invert those squares, not only the vertical ones.

With these two changes, §1 of the note is right.

| Question | Answer |
|---|---|
| Do the cited proofs give (C2)⁻ for P → V with V any object? | **The first does.** Corollary 3 of `second-variance-from-the-first.md` is stated for any cartesian G → A. Its Proposition 2 and Lemma 1 make no assumption on A, and Q = (V ⊗ I) ×_V P is its case A = V, G = P. **The second does not** (L-1) |
| Is a contravariant rule used as primitive? | **No**, on the first route. That Theorem uses D⁺, (DESC-maps)⁺ at → and the rules of §6 with (prod). (universal)⁺ is now a theorem from (effective)⁺ (`descent-is-effectivity.md` §3, Corollary 3). (DESC-maps)⁺ at → comes from D⁺ alone by §4 there, and that is the proof with which the circle of §8 of `second-variance-from-the-first.md` is gone. The two uses of D⁻ recorded in that §8 are replaced there by Lemmas 4 and 5. (universal)⁻ at ≡ comes from last structures. Test (T) is a statement about equivalences, with no variance |
| Can the base be arbitrary? | **Yes.** C enters only through P := V ×_C (C ↓ c), which is a cartesian fibration over V by base change. C ↓ c → C is a fibration by (lift) at an arrow (`fibrations-from-cells.md` §3), so no descent and no condition on C is used. V is arbitrary by the first row |

## L-1. The second route to (C2)⁻ is circular

The note cites, as an alternative, "the dual of Corollary 3 of `descent-is-effectivity.md` §3 with (effective)⁻ from its §5".
- The proof of that Corollary 3 starts "by (effective), L(t) → S is a fibration". So its dual needs (effective)⁻ **with L⁻(t)**, the glued object with inverted squares.
- §5 there gives (effective)⁻ with P⁻(h) only. Corollary 8 there says that the form with L⁻(h) holds "by (C2)⁻".
- So the dual of Corollary 3, fed by §5, assumes what it proves. With P⁻ in place of L⁻, the same argument gives only P⁻(1) ≃ (A ⊗ I) ×_A G, which is not (C2)⁻: (C2)⁻ is exactly the statement L⁻(1) ≃ P⁻(1).

**Fix:** cite Corollary 3 of `second-variance-from-the-first.md` only. That proof is read twice, and it is not circular when it is read with §4 of `descent-is-effectivity.md` (its own §8).

## L-2. What (K2) must invert

**Counterexample to the wording.** Take C = ⊤, so P = V, and V = I.
- No arrow of P over V is vertical except identities, so (C2)⁻ gives Q = I ⊗ I, the lax square.
- Invert only the two arrows (p, 0) → (p, 1). A map out of the result is a square in Z with two invertible sides and a 2-cell that need not be invertible. For Z with two arrows f, g : 0 → 1 and a non-invertible 2-cell f ⇒ g, send both ends to f and g with identity sides.
- This inverts the arrows but does not factor through P = I. So Q → P is not the localisation at those arrows.

**What is true, and what B′ needs.** L := E[w⁻¹] is the pushout along V ⊗ I → V. That map inverts the I-direction **with V as a parameter**: in Gray terms, every cell x ⊗ c for x a cell of V, so the arrows v ⊗ c and also the squares u ⊗ c at the arrows u of V, and so on up. (V ⊗ I → V is V ⊗ (I → ⟦J¹⟧), and V ⊗ – is a left adjoint.) The matching statement for Q is:

> **(K2′)** Q → P is the localisation at the cells y ⊗ c, for y a cell of P of any dimension.

*Proof.* Step 1 of the note stands: by (C2)⁻, Q is P ⊗ I with its vertical squares inverted. Step 2 must read: a map P ⊗ I → Z that inverts every y ⊗ c is a map I → P\Z whose arrow is invertible in P\Z. That arrow is a lax transformation, and its components and naturality cells of every dimension are invertible. So it factors through ⟦J¹⟧ ≃ ⊤, uniquely, since P ⊗ – preserves the equivalence. The vertical squares are among the y ⊗ c, so Q's own inverted squares change nothing. ∎

The note's step 2 inverts "every arrow (p, 0) → (p, 1) and the vertical squares". That is right only when every arrow of P is vertical, that is, when V is a groupoid, which is the case the note sets out to leave. (K2′) is what the review of `yoneda-kan` (its K2) uses when it says "the localisation at the arrows in the I-direction, … for the localisation V ⊗ I → V". So the rest of B′ goes through as the note says.

## §2 of the note

Not asked. Its claims are about what can be counted without descent at →. With L-2 in mind: in ω-categories with × for ⊗, (V × I) ×_V P = P × I, and (K2′) holds there, so the remark that this model does not separate (K2) is right.

## Owners

| Item | Owner |
|---|---|
| L-1 and L-2 written into the note | "Settle the kernel mark judgment" (it can't receive messages from other threads until 12:56 UTC; the coordinator has the verdict) |
| The same wording in `reviews/yoneda-kan-check-2026-12-23.md` K2 ("the localisation at the arrows in the I-direction") should say "with P as a parameter" | that review's thread, through the coordinator |
