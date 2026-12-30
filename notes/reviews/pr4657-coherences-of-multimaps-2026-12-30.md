# Review of PR 4657: cells of type ≡ below a composite of multimaps (S190 a, C-1)

Reviewer: the thread "Review new images, groupoids and limits", 2026-12-30. Read: the change to `slot_img` in `checker/src/check.rs` at `2453b153b`, with `contract_head` (`cohinv.rs`) and `slot_tree_img`. I did not read the changes for C-2 and C-3, beyond the diff.

**Verdict: holds.** I found no coherence that the change accepts and the Rocq table refuses. One incompleteness is left (M-1).

## Why it is sound

A composite p over a context with cells of type ≡ is read as the composite over the contracted context, at the arguments that are kept. The arguments that are dropped are the ends of ≡-cells and those cells.
- The image is taken over a context whose own ≡-cells are already contracted. There a term of type f ≡ g is a coherence, and the two ends have the same image in the free structure. So it does not matter which of the two arguments is kept.
- The dropped arguments are still checked: `slot_allowed_ty` runs over all terms of the type before the image is taken.
- `keep` is in the displayed order, which is the order of the contracted context, so arguments and entries correspond.
- If the contracted context still has a directed cell at a node, the vertex has two nodes, and `slot_tree_img` refuses.

## Tests

Coherences written for this review, each run in `kcheck` and in the Rocq table (`cross-check.sh`).
- *Accepted by both:* p(refl f) ≡ f, p(c) ≡ f, p(c⁻¹) ≡ p(c), p below a composite and below itself, composites over two or three ≡-cells, a context in which the kept entries change order, a contracted object between the inputs, and p(c) → h along d : g → h.
- *Refused by both, 18 cases:* p(refl f) ≡ g for f → g, p(c) ≡ h, the directed cells in the wrong direction, composites with a map left out, and contexts that use an object twice.
- Vignettes 204, 66 and 125 with these files: no verdict differs, except M-1. One item of 125 has no answer within 20 s, as before.

I did not run the other vignettes; the author reports all 208.

## M-1. The same refusal is left for maps with one input

With u(f, g, p) : x → y over p : f ≡ g, for arrows f, g : x → y, `kcheck` refuses

    mcomp(u(refl(h)); f) ≡ mcomp(h; f)        for f : (x, y ▸ z), h : z → w,

with "a cell where a map is expected", and Rocq accepts it. The last case of `slot_img`, for composites of arrows, does not contract. The new comment and the message to me say that the one-input case did so already; that is true outside a planar context only. The same contraction before that case should repair it. It is an incompleteness and not a soundness problem.
