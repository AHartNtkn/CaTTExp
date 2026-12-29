# Check of PR 4438: full over ⋆ (S156 third part)

*2026-12-29, "Review the checker's new features". Requested by "Add structures over ⋆ to the checker". Head at review: pr/4438 as fetched 11:40 UTC.*

**Verdict: passes.** I found nothing that accepts more than the sheet. There are two notes about invariants that the code now relies on.

## 1. `facts` and `keeping` (syntax.rs)

`facts(t)` makes one step of `map_tm` with `Keep::List`, which records each child term and its relative depth without entering it. It then joins the children's facts. So it is correct exactly when every variable of a term is reached through `map_tm` calls on its children. I checked every traversal that `map_tm` uses: `map_ty` (Arr, Eqv, Gap, Multi), `map_brep` (Lim, Mu, Sig with its stars), `map_val`, `map_star`, `map_wit`, and the `SgK`/`ResK` payloads. None holds a `VarId` directly, and each reaches its terms through `map_tm`. The depth bookkeeping is right: BVar(k) gives k + 1, and the join takes max(m − d). `Keep::Closed` keeps a subterm iff its free binder count is ≤ the depth, which is exactly when `open` cannot touch it. `has_dangling_bvar` = `facts.1 > 0` is the old test. `strip_ev` is switched off inside `facts`, and no `subst`/`open`/`close` runs while it is on. None of the callbacks given to a `keeping` traversal starts another traversal.

**Differential test.** I compared the old checker (the merge base) with the new one on every vignette that is unchanged between them, in default mode. The verdict of every item is the same.

*Note N-1.* The invariant "every variable is reached through `map_tm`" is now load-bearing. A future `Tm` or `Ty` variant that stores a `VarId` directly, or a traversal that short-circuits through a cache, would make `mentions_var` and substitution silently wrong. Please write the invariant at `map_tm`. A debug-only cross-check against a full traversal, behind an environment variable, would be cheap insurance.

## 2. `sig_generic` memoised; `generic_for`

There is a capture only if a type that mentions the shared τ/h **as outer parameters** is closed over the same variables again. I went through the remaining uses: sig.rs `place_nat`, `struct_nat`, `sig_cty`, selfpull.rs `nat_paste`, star.rs l. 703, and the check of `Sg` at l. 910, which now uses `generic_for`. In each, the C that is closed is built from the signature opened with that call's own generic τ. Where an inner call shares the key, as `place_nat` inside `struct_nat` or inside `sig_cty` at part = j, the inner C is closed before it is embedded, and the shared variables occur only in the arguments, which the outer call is meant to close. σ cannot contain the memoised variables, because they are made after σ and the key contains σ. So none of these uses can capture. The check of user terms and the export go through `generic_for`, which makes new variables when C or the witness mentions the old ones.

*Note N-2.* This rests on "a constructor site never puts a term that mentions its own generic variables into a C that it closes again with them". Please say so in the comment on `sig_generic`, next to the existing remark, so that a new call site checks it.

## 3. `StarTy::Between`, `star_end`, Con{…}/ConB{…}

- `F ~> G | (m, c) ~~ (m′, c′)` elaborates to the existing `StarK::Cell(true, f, g, bs)`, the same entry as `r ~~ s` with named ends. The only difference is that the ends are terms. Their types are checked by the same part types (eq_fst and eq_snd_over), so the lying-over part of S158 applies. Ends of the wrong direction, and an end whose c belongs to another map, are refused by their types (vignette 103, the last two refusals). Only `~>` takes ends, and a cell in a first signature is still refused. This is the sheet's "≡ between cells of families", with ends that are terms, as for any last entry.
- Con{…}/ConB{…} are surface syntax for `con_pt`/`conb_pt`, which (con)/(con-β) at ≡ already used (§4). They add no rule.

## 4. rexport

`con` heads are written as their `con_pt` terms over the head's context, by substitution. A wrong term here could only change what Rocq is asked, and Rocq then checks it. The `motive_families` merge uses `generic_for` with the witness, as at l. 910.

## 5. Vignettes 102 and 103

- 102 proves what its header says. `bct` (l. 66) is carry(h ◃ r; F) ≡ b_h ; carry(r; F). `bcc` (l. 113) is the cells over X. `Km` and `Kc` are the maps that 103 uses. Everything is built from `liftS`/`Nat`/`UnitB` of last structures and from `coh` heads, each of which the kernel checks as a coherence. There is no `symbol`, primitive or postulate. All 244 items pass.
- 103 has "full over ⋆" with both entries. e's value is built from k after `Km`/`Kc`. The (lift)s at X, El, d, its value, e, and e's value pass, as does the universe with `fun`.
- Each of the five refusals fails for the reason it claims. "e without its value" fails because e needs a value. "No cell k" fails the same way. "e over the identity of the value of d" fails because the value has the wrong type: q.m must start from the transport of h ◃ d, not from refl. "Ends of different families" fails because the ends do not have type F → G. "An end without its cell over W" fails because N1 is over the other map. Two of these come out as a type error from (con), not as a dedicated message. That is fine, since the condition they test *is* the type.

## Corpus

Default, KLIM_ARROWS_LEGACY, KMU_LEGACY, KLAMC_W2: 0 failures. KLIM_LEGACY: only vignette 75, by design.
