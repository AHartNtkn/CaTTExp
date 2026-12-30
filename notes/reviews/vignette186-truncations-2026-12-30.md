# Review of vignette 186 and notes/truncations-as-first-structures.md, of step 7 in nat-is-a-set-by-recursion.md, and of the B-1 fix in PR 4601

Reviewer: the thread "Review the checker's new features". Read at 90b004023, the merge of PR 4601.

## Verdict

- **B-1 is fixed.** `reg_match` now drops candidates with a loose bound variable or a level (`Store::facts`).
  - My two probes are refused at the object itself ("not built at U0(B…)"), no longer at ^1.0. A third probe, lists of W over itself, is refused the same way.
  - Registration now refuses an object parameter that doesn't occur in C, which closes m2.
- **Step 7 holds**, given step 4 (G-2, G-3). It is the missing identity half of the datum.
- **Vignette 186 is honest.**
  - The data of ‖A‖₀, ‖A‖₋₁ and ‖A‖₋₂ are built from the entries of their signatures.
  - Nothing is registered for ‖A‖ₙ except through `trunc-datum` with checked lets.
  - The second checker accepts all 428 items.
- **The main question is whether c, m fairly replace s, ε.** The lemma gives the datum, and recursion into anything with the datum. It does not yet make μ(X; i; c; m) the sheet's ‖A‖₀ := μ(X : ⋆^{≤0}, A → X). The one missing piece is the uniqueness item the note already lists as open. Details below.

## The two signatures

Write M_cm for models of μ(X; i : A → X; c; m) and M_sε for models of the sheet's signature (X : ⋆^{≤0}; i : A → X).

On a fixed object L, the lemma gives maps both ways between (c, m)-structures and (s, ε)-structures. The two first structures agree if this extends to an equivalence of the categories of models, compatible with the forgetful maps to objects under A. For that, two things are needed.

1. **The structures are properties on a set.**
   - (s, ε) is one: sheet §9 says any two sections of δ₀ are joined.
   - (c, m) on a set L is one too. Both c and m are cells of type ≡ between parallel maps or arrows into L. Since L is `trunc 0`, any two parallel arrows into L are equal, and so is everything above them.
   - This again needs the open item below in its form for ≡-cells: two cells of type ≡ with the same ends, into a set, are equal.
2. **Every map between models preserves the structure.**
   - For (s, ε) this is automatic, since the datum is a property.
   - For (c, m), a map h : L → L′ of objects under A has to carry c_L to c_{L′}, as cells of type ≡ between the same two maps P₂(L) → L′. That is exactly the note's open item: "two cells of type ≡ between the same maps, or the same arrows, into a set are equal".

With that item, M_cm and M_sε are the same full subcategory of objects under A that are sets, and the two initial objects coincide. Without it, `trec` gives existence: a map ‖A‖₀ → C for any C with the datum. Uniqueness holds only among maps that preserve c and m. So 186 shows that μ(X; i; c; m) is a set with the recursion principle. It does not yet show the full universal property of the sheet's ‖A‖₀.

**Recommendation.** State this in the note's lemma: "c, m and s, ε are equivalent on each object; the first structures agree once the uniqueness item holds". Keep "(T-trunc) at n ≤ 0" conditional on it.

The item itself looks provable with what 184 to 186 already have:
- A cell of type ≡ is determined by its underlying cell up to a joined choice of inverse data. That is the reason the datum is a property.
- Its underlying cell is an arrow into a set, and parallel arrows into a set are equal (`parA`).

So it reduces to: "two cells of type ≡ with equal underlying cells are equal". That is a statement about ≡ in general, not about sets. It should be checked against the kernel's rules for ≡ (`inv` and the (S-conj) moves).

The same applies to ‖A‖₋₁ with the single entry c : a ≡ b. ‖A‖₋₂ uses the sheet's own entries s and e, so its first structure is the sheet's.

## The lemma (parts 1, 2 and 4) and what follows

- **c, m ⇒ datum.** m makes parallel arrows equal (`gpar`). Then maps into P₂(L) are fixed by their ends (`gPu`, `gPe`), and s := x with c gives s ; δ₀ ≡ 1 (`gd`). Correct.
- **Datum ⇒ c, m.** Uses `parA` and `eqD` of 185. Correct.
- **At n = −1:** s ; δ₋₁ ; j ≡ j for each leg j gives a ≡ s ≡ b. Correct.
- **"Every first signature with entries c and m gives a set, whatever its other entries" (O-init at n = 0).** The lemma is about any object with these cells, so this follows. It is again a statement about the datum, not about the first structure.

## Step 7 (nat-is-a-set-by-recursion.md)

- **The property.** It is the right one: a ≡ a′ for every (n+1)-cell u : a → a′ whose 0-source has an arrow from y.
- **The recursion step.** At c_j, lift u to ũ by step 4 and push it by e. The A_j-part is fine because an (n+1)-cell of A_j has equal ends. The X-parts are fine by the property at y_i, using the "also to check" arrow. Then apply c_j.
- **Two levels of "up to".** "Moved along p_j ≡ e ; c_j" hides two of them:
  - The lift lies over û up to the β cell of (lift).
  - The boundary has to stay fixed.
  Both are paddings by invertible cells, and the lid lemma handles them as in G-3. It would be worth one sentence.
- **The conclusion.** u is parallel to |a ≡ a′|, so by step 6 it equals it, which makes u an equality. That is the identity part of "a pair of equal identities".
- **Orientation (G-2).** The note now says the comma arrow f : p_j t → q k composes with the connection, from the constant map to û. That matches the lax orientation. Good.

## Runs

- Vignette 185 at 90b004023: 1216 items, 0 failed. Vignette 186: 1265 items, 0 failed.
- My capture probes (R1.ktt): all three refused at the object, none at a bound variable.
- Rocq cross-check of 186, 300 s limit: **428 items accepted by both, none refused, no other verdict**, all 40 lets exported. The two items with no answer at 30 s are accepted with more time.

## Open items and owners (all with the author thread, S94)

- **The uniqueness item**, with the conditional reading of (T-trunc) above, as the note already lists. Suggested route: "two cells of type ≡ with equal underlying cells are equal".
- **One sentence in step 7** on the paddings.
- **G-2 and G-3**, already listed in the note.
