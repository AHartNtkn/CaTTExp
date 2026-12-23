# Second reading of `shape-unifier-reduction-check-2026-12-22.md` (PR 2315)

*2026-12-22, ledger S66(c). By "Review the conservativity reduction proof", at the coordinator's request. By hand, argument level.*

*Read with:*
- `conservativity-reduction.md` §11, step 7 (PR 2303);
- `r222-full-kernel.md`, the paragraphs on ℓ and on clause (ii);
- follow-up §3.1;
- my earlier note `computed-shape-case-split-second-reading-2026-12-22.md` (PR 2318), which this one corrects in one place (§2 below).*

## Verdict

| Part of the check | Verdict |
|---|---|
| §1, compatible steps (three corrections) | **Right**, all three |
| §2, one incompatible step: interchangers never disappear; one π up to ≈ | **Right** for the usual choices of Π, given the reading of clause (ii) below. "One π" is argued, as the check says |
| §3, the chain counterexample (five steps, with no compatible single step) | **Right.** I recomputed the interchanger counts (§3) |
| §3, the non-pasting quotient | **Right.** I checked the typing, the ≈ and the collapse condition (§3). (Cut) is plausible and unproved |
| §3, chains with no common scheme | **Right**, and this is the decisive gap for a scheme-based route |
| §4, marks: no new unifiers | **Right** |
| §4, the restated (HSS^μ) | **Not safe as worded.** As stated it allows destructors in the comparisons and tests them against the *strict* localisation. Strict localisation can identify Eckmann–Hilton braidings that are not trivial in the weak theory. Two repairs are given in §4. Either one works for (G) |

**The consequence for Desc^μ.** Everything still open in check §5 (items 1–4) is open for routes that go through pasting schemes and HSS for Desc^μ shapes.
- My earlier note's §4 route does not go through schemes. It moves the whole loop, by (CYL-ind) along DESC₀'s comparison, to R_μ(F). There every entry is a transport. It then reads the loop as the transport of a loop in Cocone(Γ; S)[γ] = O(Cone(OΓ; S))[γ], where G1 dualized contracts every invertible loop at a cocone value over a finite unmarked index. G1 uses no schemes, so the chains of check §3, the non-pasting quotients and the scalar case are all covered there.
- That route needs no HSS for Desc^μ shapes, so it also bypasses item 1.
- Its inputs are (TR-coh), the transport choice for Desc^μ's actions, and O-symmetry of ≈ (earlier note, §4 table). I recommend it as the main line for Desc^μ, and the scheme route as a second proof where it applies.

## 1. Compatible steps (check §1)

All three corrections are right.
1. **(R, b, c) is not pasting.** c has a composite source, so this is true. It does no harm, since the family needs only P and the base case.
2. **r(κ) ≅ q uses HSS, not follow-up §3.1 alone.** §3.1 joins comparisons that come *with* a path to the identity in V_∞.
   - r(κ) is the shape's computed comparison, not the elaboration of a ≈-step. So it has no such path for free, and ℓ shows that two pure comparisons with the same ends need not be joined.
   - *A distinction worth keeping:* a chain of ≈-steps *does* come with the path. Each step's elaborated cell is a coherence whose ends are ≈ over the step's own scheme, so it is ≈ 1 by clause (ii). That is why two index chains with the same ends are joined by §3.1, which my earlier note's §1 point 4 uses. That point stands. Only r(κ) needs HSS.
3. **"Covers all three formers" is too strong.** Right, for the reason in my earlier note's (D1).

## 2. One incompatible step (check §2)

**Interchangers never disappear.**
- This rests on reading clause (ii) at the coherence's own scheme. coh_{Q,B}[σ] ≈ 1 when B's two ends are ≈ over Q, not when they become ≈ after σ. That is the reading in `r222-full-kernel.md`, the ℓ paragraph: "the ends become ≈-equal only after substitution, so the clause does not apply".
- With it, I(p_f, θ)[θ ↦ 1] is not ≈ 1. Interchanger heads are separators that substitution neither adds nor removes. Substituting into an argument of I keeps one head per I.
- So the (D₀) values are never ≈. The (A) step f ◃ (α ▹ k) against (f ◃ α) ▹ k is the genuine collapsing case, at k a unit word. **Right.**

**Correction to my earlier note.** My (D2) used the (D₀) step at z := y, g, g′, g″ := 1_y as a candidate non-pasting unifier, and my test 2 asked whether it collapses. By the separator count it does not, so test 2 is answered: no. (D2)'s conclusion, that R/π need not be pasting, still holds, by the check's §3 example. The earlier note is amended to say so.

**One π, up to ≈.** The block-by-block comparison of normal forms with separators is the length count of Proposition U1 read modulo ≈. It is convincing for the usual choices of Π. The check says itself that arbitrary admissible Π and index dimension ≥ 3 are not covered. Agreed.

## 3. Chains (check §3)

**The five-step chain.** Write #I for the number of interchanger heads I(p_f, –):

| Word | #I |
|---|---|
| f ◃ ((α ∗ β) ∗ γ) | 1 |
| (f ◃ (α ∗ β)) ∗ (f ◃ γ) | 2 |
| ((f ◃ α) ∗ (f ◃ β)) ∗ (f ◃ γ) | 3 |
| (f ◃ α) ∗ ((f ◃ β) ∗ (f ◃ γ)) | 3 |
| (f ◃ α) ∗ (f ◃ (β ∗ γ)) | 2 |
| f ◃ (α ∗ (β ∗ γ)) | 1 |

- Only the third step keeps #I.
- The two ends have one head each, I(p_f, (α ∗ β) ∗ γ) and I(p_f, α ∗ (β ∗ γ)). These are ≈ by (A) inside the argument, and P((α ∗ β) ∗ γ) ≈ P(α ∗ (β ∗ γ)) is the compatible associativity of vertical composites.
- No intermediate value is ≈ to an end under any substitution, so the mixed loop cannot be cut into single-step loops.
- **The counterexample is right**, and so is the repair: state the reduction for pairs w ≈ w′ over a common scheme, with the composite of the actions compared with q by HSS over Shape(R).

**The non-pasting quotient.** Take α : g ⇒ g′ and β : g′ ⇒ g″ from y to z, k, k′ : z → t and δ : k ⇒ k′.
- *Typing.* The left side, (f ◃ (α ▹ k)) ∗ (f ◃ ((β ▹ k) ∗ (g″ ◃ δ))), and the right side, ((f ◃ (α ∗ β)) ▹ k) ∗ (f ◃ (g″ ◃ δ)), both go from f;g;k to f;g″;k′.
- *They are ≈.* Apply D₀ to the second factor on the left. Then reassociate, use whisker associativity on (f ◃ α) ▹ k and (f ◃ β) ▹ k, and apply D₀ twice in reverse.
- *The values.* Both sides have #I = 2.
  - The left side has I(p_f, α ▹ k) and I(p_f, (β ▹ k) ∗ (g″ ◃ δ)).
  - The right side has I(p_f, α ∗ β) ▹ k and I(p_f, g″ ◃ δ).
- *The collapse condition.*
  - Matching I(p_f, α ▹ k) with I(p_f, α ∗ β) ▹ k needs k ≈ 1 (the third case of §2) and β ≈ 1.
  - Matching the second pair needs β ▹ k ≈ 1 and g″ = g′.
  - So both β and k must go to units, as the check says. After that, δ : 1_z ⇒ k′ with k′ : z → z, which is a loop. **Right.**
- (Cut) holds in this example, as the check shows. I have neither a proof nor a counterexample in general.

**No common scheme.** Right. (α ▹ 1_f) ∗ (1_f ◃ β) against α ∗ β over α, β : 1_f ⇒ 1_f is where ℓ lives. Its steps type-check only by conversion, so no R carries the chain. A scheme-based route cannot reach it.

## 4. Marks (check §4)

**No new unifiers.** Right: no clause of ≈ reads a mark, and destructors are atoms.

**b_v is marked in every Desc^μ shape, and E_{∂v} uses some b's inverted.** Right. This agrees with my earlier note's (D1).

**The restated (HSS^μ) is not safe as worded.** As stated, the comparisons may use destructors, and the test is equality in the strict category localised at the marked cells.
- The trouble is that strict localisation is not homotopy localisation. Suppose the localised shape has two parallel marked 1-cells f, g and two parallel 2-cells θ, φ : f ⇒ g. Then A := (θ ∗ φ⁻ˡ) ▹ f⁻ˡ is an invertible endo-2-cell of 1_x. Two such cells A and B commute *strictly* by Eckmann–Hilton, so the braiding comparison A ∗ B ⇛ B ∗ A has identity image.
- In the weak theory that braiding is the ℓ-type cell, which is not joined to the identity. The Gray-groupoid evidence of `r222-full-kernel.md` is about exactly this.
- So (HSS^μ), with destructors allowed, would assert a false join whenever Shape(R′) contains this configuration. I did not check whether some Desc^μ(R′) with R′ pasting does. That is a finite search over small R′ with μ marking two parallel 1-cells.

**Two repairs. Either one is enough for (G).**
- (a) *Destructor-free comparisons.* (G) only asks about the loops that elaboration produces. By Lemma M of my earlier note, these use no destructors of shape marks for Cone, Tr_n and Cocone. With that restriction, (HSS^μ) is HSS for the unmarked shape, because forgetting marks is a substitution. For Desc^μ this needs the check's own simplification first: remove the b_v by passing to the equivalent shape with boundaries exactly E_{∂v}. Then the κ_v marks are the only ones left, and Lemma M disposes of them.
- (b) *Homotopy localisation.* Keep the destructors, and test against the (∞,ω)-localisation at the marked cells, not the strict one. This is the "localized 𝔉" of `conservativity-reduction.md` §9. It needs the fact, not yet checked, that localising a free computad at generators presents the free (∞,ω)-category on the marked computad.

I recommend (a). It is what the proof uses, and it needs nothing new.

## 5. Summary for the owners

| Item | Owner |
|---|---|
| The text of §11: pairs over a common scheme, not single steps; scalar chains and (Cut) for the scheme route; adopt the R_μ / cocone route as the main line for Desc^μ, with its inputs (TR-coh), transport choice, O-symmetry | "Settle what the surface may identify" (S66(c)) |
| The statement of HSS for marked shapes: use repair (a), or repair (b) if destructors must be allowed. The Eckmann–Hilton search over small Desc^μ(R′) | "Verify coherence for homwise Steiner diagrams" |
| A reading of §4 of `computed-shape-case-split-second-reading-2026-12-22.md` (the R_μ route) | to be assigned by the coordinator. It is now the route that the open cases rest on |
