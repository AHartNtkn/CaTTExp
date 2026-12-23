# Review of PR 4078: initial-model formers on first structures (slice 5, step 1)

I reviewed the PR head against origin/main (three-dot diff) and built it in a worktree.

**Verdict: passes, with no findings.** There is one nit about the eligibility test, and it does not affect soundness.

## What was run

- **Default mode:** the whole corpus passes.
- **`KMU_SHEET=1`:** exactly the five vignettes listed as step 2 fail (16, 17, 21, 24, 45).
- **Vignette 76 with `--cohinv-audit`:** 0 reads of any kind.

## 1. Every cell is a rule or a coherence

The cells in mufirst.rs come from the following, and nothing else:

- (lift);
- (unit), in `mf_unit` at C := ([τ]_X ≡ k_X) with p := `refl_any`;
- (nat), through `cone_det_at`;
- the generated heads `mf_as`, `mf_wl`, `mf_wr` and `mf_ru`;
- `cone_lueq`, `esym1` and `etr_any`.

The four heads are pure CaTT coherences with ≡ types. `mf_as` is the associator and `mf_ru` the right unitor, both over a disc, and both go through `cone_gen_head`, which checks them as heads. `mf_wl` and `mf_wr` have one ≡ entry (e : u ≡ v), which contraction removes.

mufirst.rs reads no marks. The one place it uses Inv is the cone's structure cells, through `inv_coh(c_j)`. That is the cell's own Inv, a datum on an entry or a built Inv, and never a label.

Each nat is checked against its stated type by `mf_expect`, and each cone cell against `sig_mor_ty`. A wrong chain is refused rather than accepted.

## 2. The KMU_SHEET eligibility test

`mu_on_sheet` accepts only Δ = (X : *) followed by unmarked binders of type S → X, where S is X or does not mention X. It refuses:

- marked entries, such as `^inv` operations and `grpd k` carriers (any binder marks);
- cell entries (base ≠ *);
- multimap entries (not `Ty::Arr`);
- sources built from X, such as X × X or D ⊗ X.

It also leaves alone any `Mu` nested in an old `Mu`'s entries. An elaboration error inside the test falls back to the old former.

This matches the class that mf_nat and mf_cone can build.

**Nit.** "Fixed" is tested only against X, not against the earlier operations. An object source that mentions an operation would pass the test and then be refused later by mf_nat or mf_cone ("neither X nor fixed"), so it is refused, not mis-built. Testing it against every earlier binder would send such a Δ to the old former instead.

## 3. Types against the old formers

| Former | Old | New | Probe |
|---|---|---|---|
| β(N; σ; W; c) | Λ(W; c) ; rec(N; σ) → c[σ] | \|nat_c(σ)\| : c[υ] ; [σ]_X → c[σ] | add_s in vignette 76 is comp(succ, add(m)) → comp(add(m), succ), as in vignette 5. |
| β′ | the inverse of β | the same, reversed | My probes of β and β′ at comp(z, s) give opposite directions, and the wrong direction is refused. inv_l(β) checks. |
| η(N; f) | Λ(W; comp(f, rec(N; X, …))) → f | f ; [υ]_X → f | checks |
| cone(N; σ; τ; h; c⃗) | rec(N; σ) ; h → rec(N; τ) | \|U⁻¹\| with U : [τ] ≡ [σ] ; h | cone′ gives \|U\| in the other direction, and both check between arbitrary models (A, a, t) and (B, b, u). |
| LamC | Λ(c) → Λ(c′) | γ at υ | trivially the same |

Old and new also behave the same on non-invertible cone cells. A cone cell that is not inv is refused by both the old former ("strong model morphism") and the new one.

The deviation from the plan (rec under the binder as [gens]_X, with G : [υ]_X ≡ 1_N by (unit) at 1_υ) is sound. nat at the projection is (G ▹ [σ]) ; λ, with the type [υ] ; [σ] ≡ [σ]. Any other lift under the binder is refused with a reason, which I checked with rec(N; X, z, comp(s, s)). That matches the PR's "no fallback label".

The grammar covers composites of any depth through X: β at comp(comp(π, s), s) and at comp(z, s) both check.
