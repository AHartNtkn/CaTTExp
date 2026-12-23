# β's boundary corrections, generated

An untrusted generator for the data that β (and Λ on cells) take in their index at a
pasting Θ of dimension ≥ 2: the components q_t of the precomposite cone over PC(Θ)
at the entries of dimension ≥ 2 (rocq/Kernel/BrepPhi.v, `hi_ok`, `pc_premise`).

**Construction**, for each entry t of dimension k ≥ 2, in order:
- W_t := L ∗₀ p_t, whiskered by the corrections of its target chain:
  Wh(e, s) = e at an object s, and cc_{dim s}(Wh(e, τs), X_s) otherwise, with X_s the
  associator at an arrow. W_t := Wh(L ∗₀ p_t, τt). Its source is q_{τt}.
- X_t := RC(tgt W_t, RHS_t(q)), from `tools/rc_oracle.py`. RHS_t(q) is p_t's type in
  Cone(Θ; c) along (Θ, c ↦ c′, p_s ↦ q_s).
- q_t := cc_k(W_t, X_t).

Every answer is re-checked by `tools/catt.py`'s `infer`, and the kernel checks the result.

**Results (2026-12-23):**
- At the 2-cell diagram, the old Rocq kernel accepts the output: `hi_ok` holds, and β types
  at all five components with dimensions [2; 2; 3; 3; 4], in about 6 min.
- At D³ (γ : α ⇛ α′), the oracle answers all three corrections, the 4-cell X_γ included
  (268 s). The output is 2.6 MB of Rocq. Checking it in the old kernel ran out of memory
  in this container, so the kernel has not yet checked β at D³.

The kernel without marks (rocq/Core/) keeps these data, since they are pure coherence terms.
