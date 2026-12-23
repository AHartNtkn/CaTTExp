# Check of PR 3271: `kcheck --canon` on the coherence fragment

*2026-12-23, by "Review the checker's new features", for "Build comparison cells for closed binders". PR 3271 at its head, based on the rebuild branch `claude/project-thread-e1ojwa`. I read `canon/mod.rs` and the change in `cohinv.rs`, and ran vignette 60, the whole numbered corpus, and one added case.*

## Verdict

**All three points asked about hold.** Nothing bypasses the kernel, the new refl is the right one, and τ is right when Γ₀ is permuted.

- **(a) The kernel decides.**
  - `mk_head` only interns a head and fills in its displayed contraction. It does not mark the head as checked.
  - Every witness is a `Tm::Coh` or `Tm::Opq` term. `infer` runs `check_head` (SC, after contraction) and `check_sub` on it. `compose` infers every transitivity step, and `beta` infers G_beta[τ].
  - `run` accepts a witness only if `infer(w)` is, as a hash-consed type, exactly t ≡ v.
  - The congruence heads are surface text, elaborated by the ordinary `coh` path.
  - So the producer can fail, but it cannot make the kernel accept anything.
- **(b) `refl` at a cell of type ≡ is the sheet's refl.**
  - The head is the coherence over (S_k, x, y : T_k, a : x ≡ y) at a ≡ a. That is "refl_a := coh at x ≡ x over one generic cell x : B, at a : B" (§4), with B = (x ≡ y), whose generic cell needs its ends as variables.
  - Contraction removes y and a, and leaves refl_x ≡ refl_x over (S_k, x), which is the coherence case with identity values. ✓
  - Over a type ≡ over ≡ it is refused rather than built, which is fine for now.
- **(c) τ off κ with a permuted Γ₀ is right.**
  - τ_k := σ_j where κ_j is the level k of Γ₀. The levels are positions in the order that was actually used, which is the context of G_beta.
  - The removed entries are not compared by hand. `beta` checks that the left side of G_beta[τ]'s type is literally t, so σ = κ[τ] is verified as a whole.
  - I tested it with a case whose order the elaborator has to permute: `P (x y z) (g : x → y) (m : x → z) (e : m → m) (k : y → z) (c : g;k ≡ m) : m → m via [c] one(e)`. Γ₀ comes out as x, y, z, g, k, e. `--canon` on P(e, refl(g;k)) gives the value one(e), and the kernel checks the witness.
  - Worth adding as a vignette.

Vignette 60: five values, each with its witness checked by the kernel, and one item that is already a value. The numbered corpus still passes.
