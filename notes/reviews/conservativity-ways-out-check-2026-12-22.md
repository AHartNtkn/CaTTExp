# Check of `conservativity-reduction.md` §7: the collapse, and the two ways out

*Thread "Check the strict inner interchange proof", 2026-12-22, at SID's suggestion (PR 1845). Proposition 7.1 by hand. The claims about the filler were tested with `kcheck`, in `checker/vignettes/33-elab-congruence.ktt` (11 checks, all as stated here).*

## 0. Verdict

| Item | Verdict |
|---|---|
| Proposition 7.1 (the collapse) | **Holds** for words. The argument is the one of `conservativity-restricted-relation-check-2026-12-22.md` §1 |
| Way E makes conservativity trivial | **Yes**: each accepted term is re-checked by the kernel |
| "The elaborator refuses exactly the scalar case" | **False.** It also refuses holes next to μ, δ and η in contexts with no scalar (§1) |
| (I3), "the report is never spurious" | **False as claimed**, by the same examples |
| (I2), stability under rewrites | **False for the current filler** (§2). It needs one more filler step (§3) |
| The preference for Way E | **Stands**, with that step added |

## 1. Refusals without scalars

Over x, t : x → x, a, b : t ⇒ t, the hole

  whiskR(a ; b, t) ⇒ whiskR(a, t) ; whiskR(b, t)

is filled. Next to a generator whose boundary is a composite or an identity, the same rewrite is refused:

| Hole | Result | With the whiskering written by hand |
|---|---|---|
| … ; μ, for μ : t ; t ⇒ t | refused | filled by `whiskR3(?, mu)` |
| δ ; …, for δ : s ⇒ t ; t | refused | filled by `whiskL3(d, ?)` |
| (η ▹ t) ; …, for η : 1_x ⇒ t | refused | filled by `whiskL3(whiskR(eta, t), ?)` |

The message is the one that the scalar case gets: "a boundary in its support is a composite, so the support is not a pasting context". But these holes are not choices. The cell is the distribution coherence, whiskered. Rewriting next to μ is what a proof about a monad consists of, so a user would meet this early.

This is V3 of the previous check seen in the elaborator: the whole word has no pasting context, while the factor that changes has one.

In the other direction, some holes among scalars *are* filled: associativity of α, β, γ : 1_f ⇛ 1_f, and distribution of a whisker over α ; β. So "a generator with an identity or composite boundary in the support" is not the criterion for a refusal in either direction.

## 2. (I2) fails for the current filler

Put X := (whiskR(a ; b, t)) ; μ and X′ := (whiskR(a, t) ; whiskR(b, t)) ; μ, and let m : X → X be a variable. The term 1_X ; ? ; m is accepted, with an identity in the hole. Rewrite the occurrence inside 1_X by the distribution step. The new term is 1_{X′} ; ? ; m, its hole is X′ → X, and it is refused.

The proposed proof of (I2) says that each inserted coherence lies over the generalisation of the hole's ends, and takes a common refinement. It assumes that the hole of t′ has a generalisation. Here it has none.

## 3. Repair: a congruence step in the filler

Add a step after the one-head step fails. If both ends are the same composition head and differ in one argument, and the two values are parallel, fill the hole between the values and whisker the result. Repeat downwards.
- *It is sound*, because the whiskered cell is a kernel term and is re-checked.
- *It covers §1 and §2.* The three "written by hand" items are its output.
- *It does not fill the scalar holes of vignette 32.* There the arguments that differ are α ▹ 1_f and α, whose boundaries differ, so they are not parallel.
- *Several differing arguments, each parallel to its counterpart:* one after the other. The order does not matter up to the interchange of the two fillers, which is a coherence over D(m, n; k).
- *Regrouping across the generator*, such as (x ; y) ; μ against x ; (y ; μ) with a change inside x, needs an associator first. The filler should treat the changing factors as opaque in the one-head step, and then use the congruence step.

**(I2) should then be stated for steps between parallel words**, at any position. The proof uses Lemma CR at the changing factor and naturality at the nodes above it. No common pasting context for the whole word is needed. Steps that move a boundary, such as α ▹ 1_f against α, need the neighbours to move. They should be a separate statement with its own refusals.

**(I3) should be measured, not claimed**: run `--hole-sweep` on proofs with μ, δ and η in context, before and after the new step.

## 4. Way X

With conversion collapsing ≈ᵣ to ≈, Way X is a restriction of contexts, as I proposed, and it loses every unit. I agree with §7.4 that Way E is better: it loses nothing that is provable, and it needs no open conjecture.

## 5. Owners

- The text of §7.3 ((I2), (I3), the refusal claim): SID, ledger S66. A note is in §7.3.
- The congruence step in `fill.rs`: "Build a runnable kernel checker and dogfood proofs", ledger S66 and S73.
