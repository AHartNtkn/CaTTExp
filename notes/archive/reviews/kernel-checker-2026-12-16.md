# Independent honesty review of the native kernel checker (PR 964)

*Thread "Review the native kernel checker", 2026-12-16. Independent reviewer under project standard 8. Reviewed: `checker/src/{gray,check,agda,pasting,syntax}.rs`, `checker/cross-check.sh`, `checker/README.md`, `notes/kernel-checker.md` §4, against spec ch. 2 (§2.2), ch. 3 (§3.2–3.3), ch. 9 (§9.1, §9.3) and the Agda modules `Gray/Support.agda`, `Gray/CohCaseVar.agda`, `Gray/SupportG.agda`, `Gray/CohCaseVarSound.agda`, `CheckWith.agda`. Everything below marked "run" was run locally (Rust stable, Agda 2.6.3, the version the PR used).*

## 0. Verdict

| Question | Verdict |
|---|---|
| Does `gray.rs` implement the two-tier 𝔉 side condition in the variable form? | **Yes**, and in the form the spec states: a nested coherence-case coherence has identity image (empty support). Line-by-line agreement with `Gray/Support.agda` for the tables of T, `down`, `sameDown`, `sameDownClosure`, `cohCaseV`/`varFull`, `opCase`. |
| Is it the function the cross-check tests it against? | **No (defect K-R1).** The cross-check's reference `graySideV` computes supports with `graySide`'s *full-support* coherence clause, not the variable one (as `Gray/CohCaseVar.agda`'s own header says). The two disagree on heads whose type nests a coherence that only the variable form accepts. Counterexample below, run: the native checker accepts it, `graySideV` rejects it. The cross-check passes today only because no exported head nests such a coherence. |
| Does the cross-check weaken the claims? | **No.** Every claim is the native verdict, true or false, proved by `refl`; no postulates, pragmas or omitted heads (220 of 220 interned heads exported, none skipped; 430 `≡ true`, 10 `≡ false`). Reproduced: `./cross-check.sh` exits 0 (run, ≈ 2 min). A flipped verdict is caught (run, §2). Coverage is what the notes say: pure heads only; marks, (DES) and BREP are not exported. |
| Do the §3.3 mark clauses match the spec? | **Yes**, clause by clause (§3). |
| Do the BREP formers match spec §9.3 in the stated slice? | **Yes** (§4), as a sound sub-slice (positivity is stricter than §9.3's). |
| Head-in-coherence-type unsoundness (the `cattSide` defect, S67's thread "Forbid heads in coherence types")? | **Not present** (§5). The Rust side condition rejects every coherence whose context or type mentions a BREP term, a destructor or a free/bound variable; eight probes, run. The guarantee rests on an argument about which positions `top_s` visits, not on an explicit check (recommendation K-R2). |

Net: the Rust checker is an honest implementation of the rules it claims. The Agda cross-check is honest about what it proves but proves it against the wrong reference function; retargeting it is a two-line change, already checked to pass (§2.3).

## 1. The 𝔉 side condition (`gray.rs`)

Compared definition by definition with `Gray/Support.agda` and `Gray/CohCaseVar.agda`:

- `info`: `objs`, `cells` (`mkEl`, with `elBdry`'s `(0,0)` default), `homs` (indices 1 … n−1 for n objects, as `drop1 (upto n)`), `dimK`, `topT`, `fullT`, `bdryT ±`: identical.
- `piece`, `chain_t` (sign flip at odd i), `lower_t`: identical.
- `leq_l`/`leq_t`/`covers`/`same_down` (generator form) and `down`/`same_down_closure` (closure form, early exit at the fixpoint, same result as `closeN dimK`): identical.
- `var_full`: every non-object level in some tuple of `down S`: identical to `varFull`.
- `coh_case_v`: `endsOK ∧ sameDownClosure ∧ varFull ∧ varFull`, false at ⋆: identical to `cohCaseV`.
- `op_case`: generator-form `sameDown` against `bdryT ±`, with the ⋆ clause: identical to `opCase` (graySide's form).
- `top_s`: **differs from `Gray/Support.topS` in one place, on purpose.** For a nested `coh Θ (arr A t u) ρ` the native code dispatches on `coh_case_v` (variable form); `Support.topS` dispatches on `cohCase` (full-support form). The native choice is the spec's: §2.2 "Interpretation" makes every coherence-case coherence an identity, so its top support is empty. The Agda function that dispatches the same way is `Gray/SupportG ∅ ccV`'s `topS`, whose `sideG` has the strict-model soundness proof `CohCaseVarSound.soundV`. `sideG`'s operation case uses the closure form; the native one uses the generator form (see K-R1 (ii)).

So the native function is **`SupportG ∅ ccV`'s side condition with `graySide`'s generator-form operation case.** It is neither `graySideV` (support dispatch differs) nor exactly `SV.sideG` (operation-case comparison form differs).

Pasting check (`pasting.rs`): Finster–Mimram's judgment, left to right; no defects found.

## 2. The Agda export and cross-check

### 2.1 Honesty

`agda.rs` emits, for every interned head (nested heads by name), its context and type in de Bruijn levels and two claims, each `refl`: `graySideV Θ A t u ≡ side` and `is-just (V.infer Θ (coh Θ (arr A t u) id)) ≡ side ∧ ps ∧ wf` with `V = CheckWith ∅ graySideV`. Checked: no postulate, no pragma, no hand-edited claim; the main loop exports `0 … heads.len()`; an export error would be printed and was not (run: "220 heads, 215 accepted", no "not exported" lines). True verdicts give certified derivations; false verdicts are proved false. Nothing is weaker than the notes claim.

### 2.2 Defect K-R1: the reference function is not the one implemented

Probe (run): add to a file the vignette-2 heads `pad`, `unpad` and

```
coh padunpad (x y : *) (f f' : x -> y) (a : f -> f') (z : *) (g g' : y -> z) (b : g -> g')
  : vcomp2(pad(a, b), unpad(a, b)) -> id3(beta_first(a, b))
```

(the composite of the padding coherence and its reverse is the identity: a coherence-case 4-cell). Results:

- `kcheck`: **accepted** (coherence case). Correct by the spec: `pad` and `unpad` have identity image, both sides have the same closed support, every variable is used.
- `kcheck --agda` + Agda at `graySideV`: **`false != true`** at the `padunpad` side claim. `Support.topS` gives `pad` (rejected by the full-support clause) the total-cell image, which contains α ⊗ β, and the right side does not, so `cohCaseV` fails.
- The same module at `SupportG ∅ ccV`'s `sideG` and `CheckWith ∅ SV.sideG`: **all 50 claims hold**.

So on inputs that nest a variable-only coherence, the cross-check would report a disagreement where the native checker is right and the reference is wrong. Conversely, the cross-check passing today says nothing about such inputs. The S62(b) claim "cross-checked against the certified checker `CheckWith ∅ graySideV`" is true as stated, but `graySideV` is not a certified checker for the spec's rule: `CohCaseVar.agda` itself says its soundness needs `topS` redefined, which is `SupportG`.

(ii) A smaller mismatch remains after retargeting: the native operation case compares by generators (`sameDown`), `SV.sideG` by closures (`sameDownClosure`). They agree on all 245 heads tried (run), and `Gray/DownAgree` + `Gray/Graded` prove agreement for `graySide`'s comparisons, but not for `SupportG`'s (stated in `CohCaseVarSound.agda`).

### 2.3 Fix (checked)

1. In `agda.rs` `module()`: import `CaTTExp.Gray.CohCaseVarSound using (ccV)` and `CaTTExp.Gray.SupportG ∅ ccV as SV`, claim `SV.sideG …`, and instantiate `CheckWith ∅ SV.sideG`. Run with the existing 220 heads: all 440 claims hold (≈ 55 s).
2. Add `padunpad` (with `pad`, `unpad`) to the cross-check inputs as a regression head.
3. Either switch the native `op_case` to `same_down_closure` (then the native function *is* `SV.sideG`), or prove generator/closure agreement for `SupportG`'s supports. The first is one line.
4. Correct `checker/README.md` ("port of `graySideV`") and `kernel-checker.md` §4 to name `SupportG ∅ ccV`.

## 3. Mark clauses (spec §3.2–3.3)

| Clause | Native | Agrees? |
|---|---|---|
| (mark) | `Var` reads its declared `inv`/`ps` | yes |
| (COH-inv) | coherence case ⇒ inv | yes |
| (OP-inv) | every top generator (`ci.top`) has `gray_inv` | yes |
| (OP-ps) | every top g: `gray_inv`, or a factor with d ≥ 1 is ps | yes |
| (INV-fac), (INV-obj), (PS-fac) | in `gray_inv`, with the "earlier factor with d ≥ 1" condition for (PS-fac) | yes; (INV-obj) is vacuously true on the empty generator (identities on objects), as the rule reads |
| (OBJ-k) | 0-target's `grpd k`, hd ≥ k | yes |
| (OBJ-seg) | only p = 0 is tried | yes: d ≥ 0, so a block (p, m] reaches k iff (0, m] does; target object `objs[m+1]` is a_m |
| (INV⇒PS) | inv and hd ≥ 1 ⇒ ps | yes |
| (DES), (DES-inv) | types λ_t : t⁻ˡ ; t → id_v, ρ_t : t ; t⁻ʳ → id_u; all four inv | yes |
| Object marks | entailments in `close_obj`; (T-lim) as a meet over vertices with `linv` read through `grpd_1`; (O-init) without `linv`; (T-init) only when Δ has no cell variables, n ≥ 0, sources' `trunc` | yes |
| Substitution | `check_sub(…, true)` checks every declared mark, object marks by entailment | yes |

(LAM-inv) is behind `--lam-inv` and off by default, as stated. Nit: the comment on `gray_inv` points to a restriction "described in checker/README.md" that the README does not describe.

## 4. BREP formers (spec §9.3)

π (Lim legs at objects and arrows, Mu legs at a model), Λ (cone check per diagram entry; Mu body under the binder at type W → X; "W over Γ alone" by `has_dangling_bvar`), β (objects, arrows, Mu), β on cells, η (both cases), cone (strong morphisms: every structure cell must be inv), Λ on cells: each typed as in §9.3 and chapter 6's horn form. Head marks: β, β′, βC, η, η′, cone, cone′ are inv; a Lim leg over a marked arrow is inv; generic operations and generic cells of Δ carry their Δ marks (BREP-mark). Positivity is stricter than §9.3 (sources X or Δ-free, targets X, cells only between two such operations), which is a sound restriction. No defects found. Limits: comp/id heads exist only up to dimension 3 (an incompleteness, reported as an error).

## 5. Heads in coherence types

The S67 defect is that the Agda binder's `cattSide` accepts e.g. `coh_{(x:⋆), π₁ → π₂}[x]` over `lim[x, x]`. Natively:

- the context of a head must pass `is_pasting`, whose entries are built from levels only;
- the ⋆-level endpoints of the head's type must be the first and last object levels (`ends_ok`, and `op_case` at ⋆);
- every other endpoint and t, u go through `top_s`, which errors on anything but `Lvl` and `Coh`;
- an operation-case `Coh` has all its arguments visited by `top_s`;
- a coherence-case `Coh` returns ∅ without visiting its arguments. It occurs either as t/u (then its type is A, visited) or as an argument of an operation-case coherence, whose other arguments are its boundaries (visited). Each of its own arguments is used (`varFull`): either it occurs on a visited operation path of the instantiated type, or it is an iterated boundary of such an argument, and boundaries of pure terms are pure (types are compared by node identity in `check_sub`). Objects are endpoints of 1-cells, which are always operation case.

So every term position of an accepted head type is a level or a coherence. This is an argument, not a proof. Probes (run), all rejected: the S67 example; π and Λ terms as endpoints at dimensions 1 and 2; a Λ under `lu`; a BREP object as the object argument of `id` in both endpoints; a head applied to both sides of an associator.

**Recommendation K-R2:** make the invariant explicit: one walk over the head's context and type rejecting every node but `Lvl` and `Coh` before `gray.side`. It costs one pass per head (heads are memoised) and removes the reliance on the argument above.

## 6. Items filed

- **S68** in `notes/open-issues.md`: K-R1 (retarget the cross-check, regression head, operation-case form, docs) and K-R2 (explicit purity check). Owner: thread "Build a runnable kernel checker and dogfood proofs" (the author).
