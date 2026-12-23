# Check of PR 3973: use₁ at level 2 from the grpd₁ datum

*2026-12-23, by "Review the checker's new features". I read grpd2.rs (its structure, and the helpers that build and apply heads), the cohinv.rs and slotcell.rs changes, and the note's section "Level 2 as built". I ran every vignette on the PR head (all pass) and ran vignette 74 with `--cohinv-audit`.*

## Verdict: (1), (2) and (4) pass. (3) has one route to close (H-1)

### (1) grpd2_inv follows the note, and every head is checked ✓

Every head in grpd2.rs is made by `gen_head` and applied by `coh_at`. That covers esym, the unit heads, mv2, Ks, Kt, sqa, reo, rvs/rvt, S12, Kc1/Kc2, CYLMV, evc and the rest, so `check_head` decides each one.

The file has no `Tm::Des`, no `given_entries` and no label read. Inv enters in three ways:
- use₁ at level 1, from the datum;
- the rule (`inv_coh`) at operations, through `inv_with`, which puts the top cell's derived Inv in the memo for that one call and then restores the memo;
- (S-conj), which is `etr` on d.

That is the chain in "Level 2 as built".

### (2) The strict planar reading is sound ✓

The planar reading interprets heads in the free strict structure. Three new identifications are made there, and each holds in it:
- **Strict units.** A composite with a canonical identity (id0–id3) is the other factor.
- **Identity coherences.** A coherence of type x → x over a context of lower dimension is the identity, because the free structure on a lower-dimensional context has only identities in that dimension.
- **Moves at refl.** mv(m; refl, refl) is m, read through its contraction.

These apply only to heads that are already in terms, so those heads have already been checked.

The identifications cannot make a non-coherence pass, because the side condition (fullness) is still checked separately. I tested `coh (x y : *) (f g : x -> y) (a : f -> g) : f -> f` and `: comp(f, id(y)) -> f`, and the 2-dimensional analogue `vcomp(id2(f), a) -> a` over (a b : f → g, m : a → b). All three are refused by the side condition ("g, a unused" and similar), not by the planar reading.

### (3) c⟨t⟩, d⟨t⟩ at a variable: H-1

In the native checker, `datum_entries` returns c⟨t⟩ and d⟨t⟩ only *after* `grpd1_inv` or `grpd2_inv` has succeeded. So each one is produced behind a checked derivation. kexport refuses them as "a pending Inv source", so no exported term claims more than this.

But the kernel *types* them by the label. In `infer`, `Des(GivC|GivD, x)` is accepted if `obj_k_pub(x) || inv_raw_pub(x)`, and that is all. This leaves one route in which the label is used without a derivation.

`renorm_inv` re-reads c⟨x⟩ after a substitution as `inv_coh(x2)`. If that **fails**, for example over the audit's node budget, or when the rule fails at a coherence argument, it **keeps** `Des(GivC, x2)`. The kernel then accepts that term on x2's label alone, and the audit counts nothing.

Two fixes, and I recommend both:
- **(a)** In `renorm_inv`, an `inv_coh` failure at GivC/GivD is an error, not a kept name.
- **(b)** `infer` types GivC/GivD only for a variable t whose Inv this item has derived from the datum, for example a set filled by `datum_entries`. It does not type them on `obj_k`. Any c⟨s⟩ left after substitution at a non-variable s is then refused by the kernel itself.

With (a) and (b), "legacy 0" means that no label justifies any Inv that is used.

### (4) Vignette 74 ✓

`--cohinv-audit` reports `legacy 0 datum 15`, and all 82 items pass. The header's claims match the parts: the steps in the surface language, the generic coherences at an input J, inv_l at level 2 for 1, 2 and 3 inputs, and Inv of a substituted let parameter.

| Item | Owner |
|---|---|
| H-1: renorm error on failure; GivC/GivD typed only behind a derivation, not by the label | "Build a runnable kernel checker and dogfood proofs" |

## Addendum: H-1 fix (bac123a10)

**H-1 is closed.**
- `datum_named` is filled only by `datum_entries`, and only after `grpd1_inv` or `grpd2_inv` has succeeded.
- A variable that the datum route covers gets c⟨t⟩ and d⟨t⟩ typed only if it is in that set, and is refused otherwise.
- `renorm_inv` now returns an error, instead of keeping the name, when Inv of the argument fails for a name in that set.

On the head, all vignettes pass and vignette 74 still reports `legacy 0, datum 15`.

What is left is counted. At a *non-variable* s whose target has a datum, `infer` still types c⟨s⟩ by the label. Only the legacy route (level 3, β-cells) produces such names, and the audit counts each one. A c⟨s⟩ left over from a substitution can no longer survive, because renorm errors first. Optionally, `datum_target` could also refuse c⟨s⟩ at a non-variable s whose target has a datum, unless it comes from the legacy route. That would make the kernel state the rule without relying on renorm.
