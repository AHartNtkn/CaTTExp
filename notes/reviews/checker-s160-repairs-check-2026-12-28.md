# Review of PR 4324: S160 repairs (iii), (iv) and (v)

I reviewed the PR head, including the later commit 17fdc27 for (iii), against origin/main (three-dot diff), and built it. I compared the changes with the sheet (§5 for (iv), §§1 and 6 for (v) and (iii)), ran my own probes, and ran the corpus in four modes.

**Verdict: passes after X-1.** (v)'s exemption makes the verdict on a user's coherence depend on which coherences came before it. T-1 is a nit.

## The corpus in four modes (numbered vignettes)

| Mode | Result |
|---|---|
| default | passes |
| `KLIM_ARROWS_LEGACY=1` | passes |
| `KMU_LEGACY=1` | passes |
| `KLIM_LEGACY=1` | only 75 fails, as before |

## (v): → over a type with ≡ (check_head)

The check itself is right. `tower_has_eqv` follows the base of → and gap types down to ⋆, and every context entry and the head's type are tested. A coherence `refl(f) -> refl(f)` over (A, B, f) on its own is refused with the new message.

### X-1 (blocking): the exemption is keyed on a hash-consed HeadId

`plain_heads` holds the contracted heads h0 that contract_head and slotcell build. But heads are interned by (context, type, display), and `check_head` caches its verdict per HeadId. So a coherence the user writes directly, with no ≡ entries (display 0), whose context and type equal some earlier h0's *is* that h0. It is then accepted from the cache, or exempted by the set.

My probe:

```
coh e1 (A B : *) (f g : A -> B) (k : f == g) (k2 : f == g) (c : k == k2) : k == k2
fail coh bad (A B : *) (f : A -> B) : refl(f) -> refl(f)
```

`bad` alone is refused. After `e1`, whose contraction is the head (A, B, f) ⊢ refl(f) → refl(f), `bad` is **accepted**.

That particular cell exists in every model: a ≡ gives an arrow |c|. So this is not a false theorem. But (v)'s rule is bypassed, and a verdict that depends on unrelated earlier items is a kernel defect.

The same mechanism also lets an h0 skip the mixed-head and pure-head checks that predate this PR. I found no user term that gets something through those two, because h0's context and type are built from checked, pure data. But they share the same weakness.

**Fix:** make the exemption a property of the call, not of the HeadId. For example, add a `check_head_internal(h)` that contract_head and slotcell call, and run (v) and the pure and mixed checks on every user head *before* the cache lookup. Or keep h0 out of the user's intern space by giving it its own display tag. Add `e1` and `bad` as a vignette pair.

## (iv): the bare (SLOT-coh) form is one tree

The sheet §5 says the edges are object variables, a vertex has inputs X₁, …, Xₙ and output Y, and *each vertex and edge is used once*.

The new check asks for:
- each object to be the output of at most one multimap and an input at most once;
- exactly one node output that nothing consumes;
- no object off every node.

That gives "each edge used once" and one root.

### T-1 (nit): acyclicity is not checked

The check doesn't rule out cycles. A cycle has no root, so next to a real tree it isn't counted. My probe `(A B C D E : *) (f : (A, B |> C)) (p : (D |> E)) (q : (E |> D)) : f -> f` passes the tree test. It is refused only afterwards, by "f does not use the variable D".

That second check happens to catch it today. But if the bare form ever allows unused variables, as (coh!) does for §2, this context would get through as a tree. Add reachability: from the root, follow each node's inputs to the node producing them, and require every node to be reached. Add `cycc` as a refused item.

The bare form has no cells, so one multimap per vertex is the right reading here.

## (iii): o_r : r ▹ p ≡ ω, with nothing moved (sig.rs `over_lhs`)

This matches the sheet §6, line 163: *r : u → v over ω, ω : u ; p → v ; p, stands for r and o_r : r ▹ p ≡ ω*. The left side is now r ▹ p itself, no longer mv(r ▹ p, o_u, o_v). It still requires both ends to be entries over the base.

Vignettes 69 and 70 now write ω as mv(w, o_u⁻¹, o_v⁻¹) themselves, which is the sheet's "notation" remark. They keep the old form as a refused item. Removing the matching lines from replay-known.txt fits the cross-check the PR reports (0 with another verdict).

## The planner

`plan_contraction_dir` now tries `apply_step` on copies and skips a candidate step whose substitution fails. It is untrusted: `contract_head` checks every display again. So the change can only find more displays. It cannot accept anything.
