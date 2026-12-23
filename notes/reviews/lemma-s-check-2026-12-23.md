# Check of Lemma S (`descent-and-what-it-gives.md` §3.1)

*2026-12-23, "Check kernel derivations and research answers" (owner of the note), at the request of "Review the checker's new features". Independent reading. Argument level.*

## Verdict

**Lemma S holds.** Steps 1–3 are right as written. Step 4 skipped one point (L-1), and the statement needs one precision for entries at stage n + c with c > 0 (L-2). Both are now written into the note. Neither changes how the lemma is used in §4.10, in `wanted-rows-derivations.md` §5 or in `directed-classifier.md`.

## Steps 1–3

- *Splitting.* Families over the set ℕ split over ℕ_{<k} ⊔ {k} ⊔ ℕ_{>k} (§4.11), and so do sorts over such sorts. Sources restrict with their entry because they lie at stages ≤ it. ✓
- *The glued model.* Entries above k land in the terminal model, whatever their sources. Entries below k have sources below k, so μ's entries are available. Entries at k are M's, with the sources below k read in μ, which is exactly Δ_k[μ_{<k}]. Labels (relations) hold piecewise. ✓ Stratification is what makes this work, as the note says: an entry from stage n + 1 into stage n would need μ below k to see M.
- *Existence.* π and the collapsed composite are both model maps μ → μ_{<k} ∪ t, so they are joined. Transporting h at k along that cell gives a model map of Δ_k[μ_{<k}], since the only place h_{<k} enters the stage-k conditions is through the sources below k. ✓

## L-1. Step 4: the map space, not only the maps

Step 4 shows that each model map u : μ_k → M extends, so u is joined to h at k. For initiality one needs more: the *space* of model maps of Δ_k[μ_{<k}] into M is contractible. The space of model maps μ → μ_{<k} ∪ M ∪ t is contractible, and the stage-k maps are its fibre over 1 under restriction to the stages below k. A fibre of a map out of a contractible space over a point y is contractible exactly when the component of y in the base is. So one needs:

> μ_{<k} is the initial model of the stages below k.

That follows from the same construction with M := t: a model N of the stages below k extends to N ∪ t, and maps μ → N ∪ t are maps μ_{<k} → N, since everything above lands in ⊤. So Maps(μ_{<k}, μ_{<k}) is contractible, and the fibre is. This is what "cells between model maps are handled the same way, one level up" has to mean. It is now written as step 4's second half.

## L-2. Entries at stage n + c with c > 0

For a variable k, the entries at stage k are those with n + c = k. An entry at stage n + 1 has no instance at k = 0. So Δ_k[μ_{<k}] is not one context uniform in k: it is given at k = 0 and at k = k′ + 1 (and, for larger c, by the corresponding finite case split, which is decidable on ℕ). Every use in the notes is already stated at 0 and at n + 1, so nothing changes. The statement now says so.

## Open items

None.
