# Review of PR 4314: vignette 82 (Refused.v) and the Kθ probe

I reviewed the PR head against origin/main (three-dot diff) and built it. I compared each item of vignette 82 with rocq/Tests/Refused.v. Refused.v names its context entries by level (`lower_ty`), so `two2` is A, B, C, f, f′, α, g, g′, β. I also checked the gating of the probe code and ran the corpus in four modes.

**Verdict: passes.** There is one finding, R-1: Refused.v has rows the native checker could already express that the vignette leaves out.

## The corpus in four modes

| Mode | Result |
|---|---|
| default | passes |
| `KLIM_ARROWS_LEGACY=1` | passes |
| `KMU_LEGACY=1` | passes |
| `KLIM_LEGACY=1` | only 75 fails, as before |

## Does each test mean what its Rocq counterpart means?

| Vignette 82 | Refused.v | Same meaning? |
|---|---|---|
| `ich_l1_l2` (accepted) | accepted, `sc two2 (cell To 1 HH l1 l2)`, with l1 = (f ▹ β) ; (α ◃ g′) | yes |
| `ich_l2_l1` | `cell To 1 HH l2 l1` | yes |
| `two_composites` | `sc two2 HH` | yes. The refusal shows the two cells. |
| `a_map` | `sc two2 (maps [v 0] (v 2))` | yes. Two cells, f⊗g and f⊗g′. |
| `back` | `[*; *; m1] ⊢ B → A` | yes |
| `eq_any` | `[*; *; m1; m1] ⊢ f ≡ f′` | yes. Both contexts fail to be pasting contexts. |
| `cell_back` / `cell_fwd` | `cell To 1 m1 (v 3) (v 2)` | yes |
| `other_gap` | `cell To 0 m1 (v 2) (v 3)` | yes. Rocq's gap 1 is the last gap of a one-input map, which the checker writes as `->`. |
| `a_multimap` | `[*; *; *] ⊢ (A, B ▸ C)` | yes. Here the refusal comes through the (SLOT-coh) route, which is fine. |
| `diagonal` | `[*; *; (A, A ▸ B)] ⊢ A → B` | yes |
| `beside_a_loop` | `[*; *; m1; A → A] ⊢ A → B` | yes. Not a pasting context in either. |
| gap 2 / gap 1 of a one-input map | `s_gap To 2 (maps [v 0] (v 1))` | yes |
| "no value over a base" | `sig_ First 1 [carrier; proj (v 0); op_ (maps [v 0] (v 1))]` | the same rule. Rocq's operation is A → X and the vignette's is X → X. Both are operations ending in a carrier over a base with no cell o. |

The note about Refused.v's "no base in a last signature" is right. There is a related case: Refused.v's `sig_ First 1 [carrier; op_ (X → A)]` has no counterpart either, because in native syntax an entry X → A right after X in a first signature *is* the base, p. I checked that `First{(X : *) (s : X -> A)}` is accepted as a carrier over A. Add a line saying so beside the existing note.

## R-1: rows that the native checker has and the vignette leaves out

I ran each of these as a probe. Each behaves like its Refused.v row:

| Refused.v row | Probe | Result |
|---|---|---|
| `sc [*; *] (eqT star (v 0) (v 1))` | `fail coh eq_objs (A B : *) : A == B` | refused: "x ≡ y with x and y different objects". The partner `A == A` is accepted. |
| `sig_ Last 1 [carrier; op_ (maps [v 1; v 1] (v 0))]` (X twice) | `Last{ (X : *) (s : (X, X \|> A)) }` | refused: "2 carrier inputs". The partner `X -> A` is accepted. |
| `sig_ Last 1 [carrier; op_ (maps [v 0] (v 0))]` | `Last{ (X : *) (s : A -> A) }` | refused: "0 carrier inputs" |
| `s_gap To 1 (cell Eq 1 …)` and `s_gap To 0 (cell To 1 …)` | `a b : f == f` with `m : a ->[1] b`, and `a b : f -> f` with `m : a ->[0] b` | both refused: "a gap is named only at a cell between maps or multimaps" |

Add these four rows to vignette 82. If the checker has function objects in signatures, also add the variance rows ("X contravariant in a source of a first signature, and in a target of a last one"). Otherwise list them with S156.

## (2) and (3): the Kθ probe and the GEN retry

**Gating.** `rt_kt_mid`, `rt_kt_target` and `rt_gen_auto` are reached only under `KBCA_KT`, `KBCA_KTL` and `KGEN_AUTO`/`KGEN_AUTO0` (acbca.rs 1091–1141), inside the probe. `KGEN_DEBUG` only prints or adds to messages.

**The GEN retry.** When a head is refused, `rt_gen_k` calls the same `rt_gen_k_in` once more with the atoms in the order of their abstracted types. That path still goes through `mk_head` and then `check_head`, and the instance is still typed by `coh_at`. So a retry can only find a head that the kernel accepts. The function stays on the probe path only.

**check.rs and acone.rs.** The only changes are visibility (`abs_arg`) and the `pp_into_pub` helper.
