# Honesty review: R3 part 1, BREP at a general cone target (Rocq)

Date: 2026-12-22. Scope: `git diff origin/main...r3-local -- rocq notes`, that is `rocq/Kernel/Cones.v`, `BrepPhi.v`, `BrepPhiNatural.v`, `BrepPhiTyped.v`, `BrepPhiExamples.v`, `rocq/_RocqProject`, the S86 edit in `notes/open-issues.md` (line 178) and row R3 in `notes/archive/port-scope.md` (line 35). I also read the uncommitted working-tree change to `BrepPhi.v` and `BrepPhiExamples.v`, which adds `top_tm`, `to_top_tm` and two `reflexivity` examples. I compared against spec 09 §9.3 (BREP-form, BREP-leg, BREP-intro), spec 05 §5.4.1–5.4.2, `notes/archive/rocq-kernel-design.md` §5, `rocq/Kernel/Brep.v`, and the handoff note `rocq-handoff/brep-general-diagrams.md` §1, §3.

**Verdict: PASS WITH FIXES.** I found no axiom, no hidden postulate and no unsound rule. The fixes are to the ledger text, to two comments, and to test coverage. The cone construction is covered by premises, as claimed. The main gap is that the ledger claims composite boundaries, which no example tests.

## 1. Build and assumptions

- The whole project builds (`make -j3 -f Makefile.rocq`), and the five files also compile one by one with no errors, working-tree changes included.
- There is no `Admitted`, `admit`, `Axiom` or `Parameter` in the five files. The only `Hypothesis` lines are the section hypotheses `separate` and `bodies` (`BrepPhiNatural.v:13-14`), which become explicit arguments of `phi_natural`.
- `Print Assumptions phi_natural`, `Print Assumptions phi_results_typed` and `Print Assumptions phi_eqb_sound` each print *Closed under the global context*.

## 2. The statements against their claims

- `phi_results_typed` (`BrepPhiTyped.v:18`) is `result_typed sig kit r ix` for every kit. That is the exact obligation of `Presupposition.v:22`, and it is as general as `Registry.v:28` needs ("in any kernel that contains them"). It is not weakened. The ∀ case uses the third premise `has_ctx (take q E) (below q ms)`, a leg uses its `has_ty` premise, and Λ uses `ok_arr` on its two typed premises. This matches the file comment (`BrepPhiTyped.v:7-11`).
- `phi_natural` (`BrepPhiNatural.v:137`) is the per-rule form of `natural`, under `separate : forall b, defs (phi b) = None`. This is stronger than `natural`'s `plain` (`Definitions.v:101`), exactly as with `brep_natural`. The file comment says so honestly ("for any table that defines no name of BrepPhi.v"). The ledger, however, says "`natural` … proved" without the qualification, while row R2 lists the plain-to-separate bridge as open (fix F4). The bridge looks easy here, because every phi name that a result mentions (∀ and legs at the same index) has a rule whenever the rule that mentions it does.
- There is no theorem about cones (`Cones.v:18-21`). This is stated honestly.

## 3. The rules against spec §9.3

| Spec | `phi_rule` | Agreement |
|---|---|---|
| BREP-form: Δ positive, Φ a cone target over Γ, Δ ⟹ ∀Δ.Φ : ⋆ over Γ | `BrepPhi.v:129-139`: parameters q, arity `take q E`, result ⋆; tests `phi_decl` (`positive`, `sub_len θ = len Θ`, `target_ok`, former-free); premises `has_ctx E`, `has_ctx Φ(W)` over E, W : ⋆, and `has_ctx (take q E)` | yes, with the deviations below |
| BREP-leg: σ : Δ[A/X] ⟹ π_σ : Φ(∀Δ.Φ)[σ] | `:140-151`: one head per entry j < len Θ, parameters q, arity E, so the instance substitution is the model σ. The result is entry j of Cone(Θ)[θ, apex ∀[id_q], earlier legs]. Premises `has_ctx E`, `has_ctx Φ(U)` over E, `has_ty E T` | yes; one head per component, as in design §4 |
| BREP-intro: Γ, Δ ⊢ c : Φ(W), W over Γ alone ⟹ Λc : W → ∀Δ.Φ | `:152-168`: parameters p = len P, result `W → ∀[υ]`. Premises: P well formed, ∀[υ] : ⋆ over P, W item 0 : ⋆ **over P** (so it is over Γ alone), F := Φ(W) over D = P, Δ[υ] well formed, and (id_D, c) : D → F | yes |

The cone formula agrees with spec 05 §5.4.1: `rhs` (`Cones.v:151-158`) nests p_{σᵐt} ∗₀ t innermost, and `arrow_cone_cell` gives p_f : p_y ⇒ p_x ∗₀ f, which is spec's example. I checked by hand that θ is checked as a substitution Θ → E without a separate premise. Every entry of Θ occurs in some p_t's type: θ(x) in p_x : W → θ(x), and θ(t) as the last argument of the outermost whisker. So the coherence typing inside `has_ctx Φ(W)` forces θ(t) : T_t[θ].

Deviations from the spec, all of which restrict it (none admits more than the spec):
1. **Target condition.** θ may send objects only to sort variables or to Δ-free objects (`BrepPhi.v:104-115`), where the spec allows any object `lim` over Δ. Positivity is Brep.v's fragment. The comment says so, but the ledger does not (F6).
2. **Former-free Θ, fillers and cone** (`BrepPhi.v:84-87`). No (DES) inverse or other former may occur in them. The comment says so, but the ledger does not (F6).
3. **Composite boundaries.** Their fillers Π(Q, B) are data in the index, not computed by RC. A filler's type is never checked against P(τc₀) → T_{c₀}. It is checked only through `has_ctx` of the cone context it enters.
4. **Extra premises:** each cone context as `has_ctx`, the ∀ rule's `has_ctx` on its parameter context, and the leg's `has_ty` on its entry. These are the soundness side of the design, so that a wrong cone construction cannot give an ill-typed result. Their derivability is completeness, and S86 records it as open ("completeness, i.e. that these premises are derivable whenever the diagram is"). The `has_ctx (take q E)` premise follows from `has_ctx E`, and the leg's `has_ty` should follow from the cone premise by substituting the earlier legs, so these two cost no completeness.
5. **Minor, index not canonical.** All three rules match `d_ctx Θ _` and ignore Θ's marks (`BrepPhi.v:129, 140, 152`), but the ∀ inside a leg's or Λ's type is rebuilt with `[]` (`:122, :158`). So a ∀ whose Θ has non-empty marks is formable but has no legs and no Λ of its own. This is harmless, but it is junk (F7). The filler marks (`:53`) are ignored too. That case is consistent, because `fsd` is reused unchanged.

"Soundness needs no cone theorem" (S86) is honest for the syntactic soundness that `result_typed` states. It does not show that the context the kernel accepts is the spec's Cone(Θ; W). That holds by construction for fillerless Θ. With fillers it relies on the filler's type being forced by the surrounding entry types (deviation 3), which nothing proves. One half sentence in the ledger would make this exact (F8).

## 4. The junk default in Cones.v

`lift` returns `var n` (the apex, of type ⋆) for a coherence with no filler, and for a former or constant (`Cones.v:135-137`). Formers and constants cannot reach it, because `pure_ctx Θ` excludes them. The coherence case is guarded only by the `has_ctx` premise of the head that uses the cone, as intended. In a target position it gives a ⋆-typed source against a higher-dimensional right side. In a source position it gives a whisker substitution of the wrong length. I tested this with a scratch file outside the repository, compiled against the project: Θ = (x, y, z, f, g, h, a : f ∗₀ g ⇒ h) with no fillers has a junk p_a, and `refuted` rejects ∀ there. So junk is not accepted in that case, and in no case can it give an ill-typed result. But no theorem says that junk is always rejected, and the comment "junk, which the kernel rejects" (`Cones.v:135`) states it as a fact (F5).

## 5. Examples and controls (BrepPhiExamples.v)

Each example tests what its name says:
- `top_formed` (:58), `to_top_typed` (:64), `top_is_generic`/`to_top_is_generic` (:62-63, uncommitted).
- `prod_formed`, `fst_typed`, `snd_typed`, `pairing_typed` (:71-84).
- `arrow_limit_formed` and `arrow_cone_cell`, which gives the third leg exactly p_y ⇒ p_x ∗₀ h (:97-104).
- `precomposite_is_cone`, which checks all 7 components against Cone(Θ; c) (:123).

The controls are genuinely ill-typed. `swapped_rejected` (:88) is a sound refutation (`rejected_sound`, via `refuted_sound`): c_x := g : W → B where W → A is needed, with A and B distinct variables. `precomposite_needs_assoc` (:127) is `checks … = false`, not a refutation. It is genuine given R1's complete checker, and the 6th entry exists, so `false` is not a lookup miss.

Coverage gaps:
- No example has fillers or a composite boundary.
- No example has a Θ of dimension ≥ 2.
- No example has a non-empty Δ (every E is all parameters).
- No example is a target_ok control.

I ran the following in a scratch file, and all of them behave correctly:
- ∀ and the α-leg over Θ = (x, y, f, g, α : f ⇒ g) are accepted.
- ∀ over a 3-cell Θ is accepted.
- ∀ over E = (A, X, z : A → X), Θ = (x), θ = X, with q = 1, is accepted.
- θ = z (not an object) is refuted.
- The junk case of §4 is refuted.

Composite boundaries with a real filler are untested.

## 6. Ledger text

- `archive/port-scope.md:35`: `| R2 || in progress` has a doubled pipe, so the row has 6 cells in a 5-column table (F2).
- S86 and R3 both say "cones over any globular Θ with composite boundaries". A globular context has variable boundaries by definition (spec §5.4.1), so the phrase contradicts itself, and the composite part is untested (F3).
- R3 names `top_tm` and `to_top_tm`, which exist only in the uncommitted working tree. `BrepPhi.v:24` calls ⊤ "`top` below" (F1).
- `notes/archive/rocq-kernel-design.md` §5 lists "Cones … each needs a theorem that its output is well typed", and `Cones.v:5` calls them "trusted algorithms". R3 replaces that theorem by premises, which is the better design, but the two texts now disagree with it (F5).

## Fixes

- **F1.** Commit the working-tree change (`top_tm`, `to_top_tm`, `top_is_generic`, `to_top_is_generic`), and change `BrepPhi.v:24` "is `top` below" to "is `top_tm` below".
- **F2.** `notes/archive/port-scope.md:35`: change `| R2 || in progress` to `| R2 | in progress`.
- **F3.** Either add examples or reword. Preferred: add to `BrepPhiExamples.v` (a) spec §5.4.2's τ : f ∗₀ g ⇒ h with its filler Π, with the ∀ formed and the τ-leg typed; (b) the control with no filler (`rejected`; the Θ of §4 works); (c) a 2-cell Θ (∀ formed, α-leg typed); (d) a Δ-nonempty target with a sort, plus the `target_ok` control θ = z. If (a) is not done now, reword S86 and R3 from "cones over any globular Θ with composite boundaries" to "cones over any finite Θ; composite boundaries through index fillers (not yet exercised by an example)".
- **F4.** S86 and R3: qualify `natural` as "`natural` in BrepNatural's form, for tables that define no BrepPhi name (`separate`, stronger than `plain`; the bridge is R2's open item)".
- **F5.** `Cones.v:5`: drop "trusted"; say they are computed and checked where used. `Cones.v:135`: change "junk, which the kernel rejects" to "junk; the has_ctx premise of the head that uses the cone decides". Add one sentence to `archive/rocq-kernel-design.md` §5 (or S86) saying that for cones the typing theorem is replaced by premises, which moves it to completeness.
- **F6.** S86 and R3: record the restrictions relative to spec §9.3. θ's objects must be sorts or Δ-free (not every `lim` object), and Θ, its fillers and its cone must be former-free.
- **F7 (minor).** Reject non-empty Θ marks in the three `phi_rule` patterns (match `[]` or test `ns' = []`), so that the index is canonical.
- **F8 (minor).** S86: "soundness needs no cone theorem" should read "`result_typed` needs no cone theorem; that the checked context is spec §5.4's cone holds by construction, and for filler types it is not proved".

## Fixes applied (by the author, 2026-12-22)

- F1: committed; the comment names `top_tm` and `to_top_tm`.
- F2: already fixed on main.
- F3: examples added to `BrepPhiExamples.v`: the composite boundary τ : f ∗₀ g ⇒ h with filler Π = p_v ∗₁ (p_u ∗₀ v) ∗₁ assoc⁻¹ (`filler_typed`, `composite_limit_formed`, `composite_leg_typed`), refused without a filler (`composite_needs_filler`) and with a wrong one (`composite_wrong_filler`); a 2-cell Θ (`cell_limit_formed`, `cell_leg_typed`); a sort target with a non-empty Δ (`sort_limit_formed`). No target_ok control: no Δ-term of type ⋆ other than a variable is formable here. Wording changed to "any finite Θ".
- F4, F6, F8: S86 and the R3 row say this.
- F5: both comments changed. The note that premises replace the cone theorem is in S86.
- F7: recorded in `BrepPhi.v`'s header as a restriction, not changed.
- After a merge of main, `Brep.plain_rule` appends the premise that the result is well formed, so `result_typed` is now read off that premise as in `BrepResults.v`; the extra premises of the reviewed version were removed. `Print Assumptions` is still closed for both theorems.
