# Check of `second-variance-from-the-first.md`

*2026-12-23, "Verify the repaired inner interchange proof", at the author's request. Read by hand, argument level, the version of PR 3345. Before reading it I had written another proof of the same theorem, `descent-is-effectivity.md`.*

## Verdict

**The theorem holds.** One citation brings the cartesian sign back in, as §7 item 4 of the note feared. It can be replaced, and the replacement is written.

| | Finding |
|---|---|
| §2, Lemma 1 | **Right.** I had the same family C₁ and the same Ψ. C₁ is a fibration by the formula given: w̃ is vertical, and h(w̃) is all that is used of h |
| §2, Proposition 2, Corollary 3 | **Right**, given (DESC-maps)⁺ |
| §3, Lemma 4 | **Right.** Proposition 5 of `fibrations-from-cells.md` covers R. The extra entry is kept, since R is covariant over B⁻ × B and its two transports commute by interchange |
| §4, Proposition 5 | **Right** |
| §5, Proposition 6 | **Right.** Steps 1 to 4 are the map φ ↦ tr_φ: the vertical 2-cell φ acts on E₁ by precomposition, which is step 3 read through Lemma 4 |
| D⁻ through a citation (§7 item 4) | **One case: (DESC-maps)⁺ at →** |

## The citation

Lemma 1 uses (DESC-maps)⁺, through Lemma 2 of `universal-from-descent.md` and encode–decode. If the rules are (universal) and (effective), as on the sheet, (DESC-maps) is derived in `descent-comparison-form.md` §3, and that proof uses v = − at →:
- in §3.3 step 1, (universal)⁻ for E ×_S [I, S] → E;
- in Lemma 2, "the other end is the cartesian image", which is (effective)⁻ for ∅ and ⊤ over I. The homs of I and (Ends) also rest on this.

As written this is a circle. **Repair:** `descent-is-effectivity.md` §4 proves both from v = +. With this the note stands. If (DESC) and (DESC-maps) at v = + are taken as the rules, there was no circle.

The covariant classifier, the opposite category and Lemma 2 of `universal-from-descent.md` use nothing else at v = −, once (DESC-maps)⁺ is given: (Ends), (C1′) and (universal) at ≡.

## What the other proof adds

`descent-is-effectivity.md`, unread, gets (effective)⁻ without the classifier, from the covariant families of functions out of the members. It also gets (universal) at → from last structures, at both signs. Then only (effective)⁺ is an assumption.
