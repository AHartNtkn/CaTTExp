# Review of PR 4081: initial models on the sheet by default (slice 5, step 2)

I reviewed the PR head against origin/main (three-dot diff), built it in a worktree, and ran the whole corpus under all four flag combinations.

**Verdict: passes, with one minor finding (W-1).**

## What was run

| Flags | Result |
|---|---|
| none | passes |
| `KMU_LEGACY` | passes |
| `KLIM_LEGACY` | only 75 fails, and that is its designed (T-lim) check |
| both | only 75 fails, and that is its designed (T-lim) check |

## LamC hole shortcut: honest, with W-1

Over a first structure, LamC(N; W; γ) is γ at υ, and nothing that comes after it uses γ's polymorphic form. betaC over a first structure is not built yet. So a hole for γ can be filled at the expected type itself. That type is γ's type at υ, and the filler is a fill (coherences and rewrites), which is re-checked by the kernel. This is honest.

When betaC lands, it will need γ under the binder. A hole filled at υ won't give it that, so this shortcut will have to change then.

**W-1.** On a first structure, `LamC` ignores its apex W, both in the hole shortcut (`self.expr(&g[1][0])?` and then drop it) and in the body path from PR 4078 (`_w`). All three of these probes check with expected type succ → succ:

- `LamC(N; N; ?)`
- `LamC(N; top; ?)`
- `LamC(N; top; id2(…))`

The cell built is correct, so this is not unsound. But the surface accepts a term whose apex is wrong, and the old former refused it.

Fix: check that W is the source of the body's ends, or of the expected type's ends for a hole.

## rw inside a model: honest

`rec_step_first` builds a morphism (1_A, c⃗) : σ → τ:

- c_k is the rewrite of σ_k ; 1 → 1 ; τ_k (or σ_k ; 1 → τ_k) by the step;
- every other c_j is a fill, which is a coherence;
- the whole is passed to `mf_cone` at h := 1.

`mf_cone` takes each c_j's ≡ through `inv_coh`, so a lax step is refused. This is "invertible steps only", as with the old `rec_step`. The result is fill([σ] → [σ] ; 1) ; cone : [σ] → [τ]. Every piece is a rule or a coherence.

`rec_step`'s `known_src` direction only matters when cell variables touch entry k. The sheet's class has no cell variables, so dropping it is correct.

## src_action_first against src_action_mu: they match

The two are the same line by line under the slice 5 translation:

| src_action_mu | src_action_first |
|---|---|
| `Pi(lbb, gtb, 0)` under the binder | `Lift(0, lbb, gtb)` |
| `Lam(lbb, w, body)` | `mf_inst(lbb, body, υ)` |
| the outer `Pi(lba, model, 0)` | `mf_rec(lba, model)` |

The model is the same: S_j(h, M(B)) ; o_j at a source that mentions X, and o_j otherwise. The final type check against M(A) → M(B) is kept.

The `positive_src` branch for a first structure is the old Mu branch, reading the operations at the generic variables. It drops the explicit `es[0].ty == *` test, but `mf_gens_tm` only succeeds on a first signature, whose first entry is the carrier.

## DESC₀ on a first structure: right

The old leg ι_j is Λ(i_j) : A_j → S, the generic operation, read as `BVar(0, j+1)`. Under the translation, Λ at υ of the body i_j is exactly υ_{j+1}, so `desc_leg` returning `Up(j+1)` is the same leg with the same indexing. The datum and its checks are unchanged:

- unmarked sort;
- fixed A_j;
- unmarked operations;
- grpd 1 pieces.

They run over `mf_gens` for a first structure. The restriction to fixed sources is enforced in the datum check.

## Other pieces

- **`mf_etatri`.** One coherence head over (W, N, f, u, G : u ≡ 1_N, A, L). Contraction removes G, and both sides are ≡-abstractions over a disc. Its right side is exactly the term that `mf_nat_comp` builds for β at the body comp(f, π), where f is a parameter and the middle object is N:

  as(f, [υ], L) ; f ◃ ((G ▹ L) ; λ)

  So etaTri : η(f) ▹ [σ] → β(N; σ; W; f ; π) has the old type. I checked it in a probe.
- **β on paths (`mf_path_redex`).** It uses the built β at an entry and (G ▹ [σ]) ; λ at the projection. These are built cells, not reads.
- **`match` as rec.** `match` becomes rec at the model of its clauses, which is `mf_rec`.

The audit shows no new label read on any of these paths.
