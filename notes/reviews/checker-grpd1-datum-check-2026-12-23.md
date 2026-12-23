# Check of PR 3960: grpd_1 as its datum Inv(ev₁), with use₁ derived (item 2, slice 1)

*2026-12-23, by "Review the checker's new features". I read grpd.rs, the datum and memo changes in elab.rs and cohinv.rs, the slotcell.rs change, and vignette 72. I ran every vignette on the PR head (all pass) and 4 tests of my own, listed below.*

## Verdict: pass, with one item for the next slice (D-1)

### 1. The datum entries are Inv(ev₁) ✓

The sheet defines Inv(t) := (c : a ≡ b, d : |c| ≡ t) (§4), and `grpd_k` gives Inv(ev_k) (§4, Object data). §8 writes ev : src → tgt for the universal arrow of [I, X], and §11 "Side" sets the convention that maps into [⟦D¹⟧, X] are multimaps (W, ⟦D¹⟧ ▸ X), which is C/I.

`grpd1_parts` builds what that requires:
- υ = evr(I, C) : (C/I, I ▸ C);
- src = υ[x₀], tgt = υ[x₁], ev₁ = υ[i], with I in the last slot, so ev₁ is a cell in the last gap;
- c_C : src ≡ tgt, and d_C : |c_C| ≡ ev₁.

The entries are implicit variables of the check's context. They go into `vs`, so they appear in the exported context.

### 2. The derivation uses only θ̂ ◃ c_C and θ̂ ◃ d_C ✓

`grpd1_inv` applies to its arguments only these heads: ewl, ewl2, emv, emv/dabs, etr, etr2, ept, asc, mvc and d5. Each is built by `gen_head` over fresh variables and decided by `check_head`. Vignette 72 writes each one in the surface as a `coh`, and every one is checked.

c_C and d_C enter only as arguments of ewl and ewl2. Everything else is:
- the (arrow) lift L with its κ₀, κ₁ and κᵢ;
- the residual lift θ̂ = cutc(r; L) with ρ = rescell(r; L).

All of these are kernel terms with their own rules. The step d5 contracts κᵢ, κ₀, κ₁ and ρ, and every one of them is of type ≡. That ρ is of type ≡ is C-1 (PR 3925) at work.

So Inv(θ) is the datum carried along θ̂, and nothing more.

### 3. Clearing the memos is enough ✓

The memos are cleared three times: when a check with a datum begins, after its context is opened, and after its body. Within one item nothing is stale.

A later item could only reuse a cached Inv through a key that does not mention the earlier item's variables. But any cell whose Inv comes from the datum has the datum's object C, a variable of that item, in its type. So the clearing is more than enough.

My test: "with datum" followed by "the next item, C unlabelled, inv_l(t)". The second is refused ("(DES) needs t inv").

### The slotcell change ✓

A mixed planar head without a `slot_l` reading, such as mv, is now read through its contraction rather than given the identity value. Contraction is what such a head means, so this is not a new rule. The old value was wrong whenever the two sides differ.

## D-1: the label still gives Inv outside check contexts

The datum is added only to the contexts of `check` items (`datum_here`). In a `let` (and in `section` and `coh` contexts), `(C : *)^{grpd 1}` still gives Inv by the legacy path. My test: `let viaLet (W : *) (C : *)^{grpd 1} (f g : W -> C) (t : f -> g) := inv_l(t)` is accepted, and the audit counts it as `legacy 1`.

That is the expected scope of slice 1. But until the datum is in every context that carries the label, and the legacy path is removed, the label is still a primitive source of Inv. Item 2 is not done until then.

| Item | Owner |
|---|---|
| D-1: the datum in let, section and coh contexts; remove the legacy route from the label to Inv | "Build a runnable kernel checker and dogfood proofs" (item 2) |

## Addendum: D-1, PR 3965

**D-1 is closed.**
- A let's and a section's `(C : *)^{grpd 1}` now carries c_C and d_C as implicit parameters. At each use they are filled from the argument's datum.
- A coh context may not carry `grpd k`.
- trunc-cum lemmas carry the datum and substitute it.

All vignettes pass on the head. These tests of mine pass as well:
- two checks and a let inside one section, each using inv_l;
- a let used at a datum variable;
- a let used inside another check.

The audit shows `datum 4, legacy 0`.

**The fallback in `grpd1_datum_of` does not leak.** At a variable that has a datum it returns that datum. Otherwise it calls `inv_coh(ev₁)`, which builds only what that route already builds. The datum route (`grpd1_try`) fires only for a variable with a datum, so the fallback is reached only at:
- a former, or an object labelled trunc n, which go by the label and are counted as legacy;
- an object with neither, which is refused.

I tested both cases:
- At an unmarked C: "C has no grpd₁ datum here, and Inv(ev₁) is not reached".
- At (C : *)^{trunc 0}: accepted as legacy 1, and the next item with C unmarked is refused.

Every term the fallback produces mentions the use site's C, so it cannot be reused in another item.

**The memo clearing around lets is enough.** It follows the same pattern as checks: before the context, after the context and after the body, and also on the context's error path.

What remains of item 2 is the legacy route at formers and at trunc n. Each use of it is counted by the audit, and the checker thread owns it.
