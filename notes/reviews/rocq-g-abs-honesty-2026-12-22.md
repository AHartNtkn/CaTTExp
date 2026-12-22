# Honesty review: (G-abs), the former side, as closed heads in the Rocq kernel (PR 2140, R5b)

2026-12-22. Reviewed at `50ebffda` (branch `claude/project-thread-qhskng`). Files: `rocq/Kernel/GAbs.v`, `GAbsNatural.v`, `GAbsResults.v`, `GAbsFuel.v`, `GAbsExamples.v`, and the note `notes/g-abs-rocq.md`. I also read the PR's claims in ledger row E28 (`notes/open-issues.md`) and port-scope row R5b. I compared them with spec ch. 6 §6.10 (G-abs) and ch. 7 §7.1 (LIFT), with the kernel interface (`Rules.v`, `Worlds.v`, `Typing.v`, `Marks.v`, `Registry.v`), and with the sibling encodings `Kernel/Brep.v` (`whisk`, `cell_ty`, `plain_rule`) and `Kernel/Full.v`. The scratch files are in `/tmp/rv2` (`x.v`, `y.v`, `w.v`, `z.v`). All of them compile with `rocq c -R . CaTTExp`.

**Verdict: PASS WITH FIXES.** There are no axioms, no `Admitted` and no cheats. The heads match §6.10 in the map form. The map form is sound. It is equivalent to the section form, though only at argument level, and the note says so. The left whisker is a valid coherence over a canonical pasting context at every level I tried (1–7), and lifts and comparisons type correctly at level 3, beyond the examples. Every break attempt in point 4 was refused. One fix is required, in the note's §2: it names the wrong lift's comparison (point 1). The other points are recommended: they make tests and wording say exactly what is checked.

## What was checked

- **Axioms and flags.** None of the five files has `Admitted`, `admit`, `Axiom`, `Parameter`, `Conjecture`, `Unset …` or `bypass_check`. The `Hypothesis` lines are section variables of `GAbsNatural.v` and `GAbsFuel.v`, and they are discharged where the example kit uses them. `_RocqProject` has only `-Q . CaTTExp` and adds the five files. Every `.vo` is newer than its source. `Print Assumptions` (`/tmp/rv2/z.v`) gives "Closed under the global context" for `kit_conservative`, `kit_type`, `kit_ranked`, `gabs_natural`, `gabs_results_typed`, `gabs_ranked`, `eta_typed`, `lift_level2`, `abs_needs_grpd` and `rejected_sound`. `rocqchk -silent -o` on `CaTTExp.Kernel.GAbsExamples` and all its dependencies (50 s) reports no axioms, no type-in-type, no unsafe fixpoints and no assumed positivity. Only the standard inductives `eq`, `eq_true`, `eq_dep` and `btauto.null` appear under "indices not mattering". The whole-tree run is reported under point 8.
- **Premises (§6.10).** The index is `d_ctx P ns (d_tm G (d_tm Y (d_tm q (d_tm Z rest))))`, and `base_premises` (`GAbs.v:90–95`) asks for the following.
  - G : ⋆ with the required mark `grpd 1` (item 0). `grpd_le` accepts `grpd k` for k ≤ 1. That is right, since grpd₀ is stronger (scratch `t3`).
  - Y : ⋆ and Z : ⋆ (items 1 and 3), and q : Y → G (item 2).
  - The fibre F and the leg I : F → Y over P_g = P ▸ (g : ⊤ → G).

  Items count terms only (`Rules.v:50–55`), so u or α is item 4. G, Y, q, Z and the boundary are judged over P, so they are scoped to `len P` and cannot mention g = `var (len P)`. The spec's side condition holds by scoping. A Z or Y that mentions g is refused (`rule_scoped` fails) even in a context where g exists (scratch `t4`, `t4b`).
- **abs and β (LIFT₀).** abs has `parameters = len P`, so the premise u : F → Z over P_g is judged with g a **fresh** variable (`Worlds.v:172–180`, `view`). That is the "term judgment in Γ, g" reading the spec asks for. A mark on g cannot be smuggled in. A mark at index `len P` in ns fails the arity check, because `satisfies_marks` needs `i < sub_len s` (`Marks.v:175–177`). abs is then refused, and so is β, which carries abs (scratch `t5`, `t5b`). β : I ; abs u ⇒ u has `inv_verdict` and is stated over P_g with `parameters = S (len P)`. So it holds at every point t : ⊤ → G[s] (scratch `t10`), and it is refused when t is not a point (`t10b`). This differs from Brep's β, which has `parameters = p` over D, and it is correct here: β's premises are all over P or P_g.
- **lift and E (LIFT_k, k ≥ 1).** `cell_premises` checks that bnds = s₁, t₁, …, s_k, t_k is a real boundary of cells between maps Y → Z. α : I ◃ s_k ⇒ I ◃ t_k is item 4, judged over P_g with g fresh, and it has `lifted = true`. The rule has `is_lift = true`, so (LIFT-inv) applies. E_α : I ◃ ᾱ ⇒ α is `inv`. Both directions match LIFT's "R v ≅ θ" and FULL's E. Level 0 (`bnds` empty) and odd lengths 1 and 3 are refused, for both the lift and E (`t6a`–`t6e`).
- **Nothing else is required of the former side.** The spec's premises and conclusions are all present: grpd_1, q, the body over Γ, g, the side condition, the inv β, lifts at every level with inv comparisons, (LIFT-inv) through `is_lift`, and η derived rather than primitive (`eta_of`, `eta_triangle_of`; `eta_typed`, `eta_triangle_exact`). The only departure is the map form (point 2). Substitution and weakening are the kernel's generic ones: the index is closed data over the generic P, and an instance is the argument substitution. I found nothing to add.
- **Obligations.** These are proved for any ⊤, fibre and leg that commute with unfolding and are bounded:
  - `gabs_natural`, by case analysis on the five shapes, with `separate` in the corrected form;
  - `gabs_results_typed`, through `plain_rule`'s last premise as in Brep;
  - `gabs_ranked`, with abs and lift at `extra`, and β and E, which mention them, at `extra + 1`.

  The example kit discharges these and gets `registered_conservative` and `registered_type`. Those are the syntactic theorems of `Registry.v` (presupposition, and conservativity over definitions). The note does not claim they are semantic.

## Points

### 1. (Required) `g-abs-rocq.md` §2 cites the wrong comparison.

§2, fourth bullet: "The comparison of β_u with σ_u, which makes β_u a cell of sections, is LIFT₂'s E at Z := Y."

The cell needed is a 2-cell in 𝒦(Y_g, Y) between the restriction of the section witness, ι_g ◃ θ (reassociated), and (β_u ▹ r) · σ_u. Here θ : abs u ; r ⇒ 1_Y is the lift from the third bullet. α was defined as the composite assoc · (β_u ▹ r) · σ_u · unit⁻¹. So the comparison comes from that **LIFT₁** lift's E_α : ι_g ◃ θ ⇒ α (`a_lift_cmp` at k = 1, a cell one level above α), together with coherences. No LIFT₂ is used at this step. LIFT₂ enters only in the last bullet, which lifts 1-cells of fibre sections. With the reference corrected, the argument holds (point 2). Since §2 is the argument that E28 sends for independent checking, the citation must be right. Fix: write "is the E of that LIFT₁ lift at Z := Y (inv), with coherences".

### 2. (Recommended) The map form is sound and equivalent to the section form, at argument level. Make two steps of the derivation explicit.

- *Soundness.* Y ≃ colim_g Y_g over the groupoid G, and 𝒦(−, Z) turns colimits into limits. So R : 𝒦(Y, Z) → lim_g 𝒦(Y_g, Z) is an equivalence. This is the same argument as §6.10's own soundness bullet, and it is no stronger.
- *Map form from section form.* Take P := Y × Z → Y. P does not mention g, so the map form is an instance of the spec's rule, and it gives nothing the spec does not.
- *Section form from map form.* I checked the §2 argument, and it is right with point 1 fixed. Sect(P → Y) is the pseudo-fibre of r ∘ − : 𝒦(Y, P) → 𝒦(Y, Y) over 1_Y. Sect_{Γ,g}(P_g → Y_g) is the pseudo-fibre of 𝒦(Y_g, P) → 𝒦(Y_g, Y) over ι_g. Precomposition with ι_g maps the first cospan to the second, up to the associator and the unitor ι_g ; 1_Y ≅ ι_g. That map is an equivalence on the two outer legs (the map form at Z := P and Z := Y) and the identity on ⊤. Pseudo-pullbacks are invariant under equivalence of cospans, so the induced map of fibres is an equivalence. Its LIFT cells at each level are built from the component lifts and Es at Z := P and Z := Y, as §2 sketches.

Two steps are left implicit, and I recommend stating them in §2:
- (a) The step from a fibre section of P_g → Y_g to a pair (u : Y_g → P, σ_u : u ; r ⇒ ι_g) is the universal property of P_g = Y_g ×_Y P. The kernel does not have it yet (§3).
- (b) Cells of the section ω-category are tuples, which are not kernel objects. Until a fibre head exists, "derivable at every level" means that the restriction on sections is an equivalence, not that kernel terms of the spec's raw syntax abs(G, q, r; g. t : A) are formed.

§4 already says the section form is not written as kernel terms, and E28 says "derived at argument level … to be checked independently". So the claim is honest as stated, and these two sentences only make its scope exact.

### 3. (Recommended) The left whisker is correct at every level tried. Add a level-3 test.

`ldisk n` is the context c, a, h : c → a, b, s₁, t₁, …, x in the order of `Pasting.v`:
- `pss` gives c;
- `pse` adds a and h, then b and s₁;
- each later `pse` from the dangling s_j adds t_j and the next cell.

`check_pasting` accepts `ldisk n` for n = 1..6 (`y.v`, `ps_ok`). `coh (ldisk n) (lwty n) id` is typed in its own context for n = 1..7, and its type is `lwty n` (`w.v`, `all_levels`, `types`). At n = 0 it is refused (`lvl0`), and it is never used there. By `vm_compute` in `y.v`:
- `lwhisk_ty 1 = F → Z`;
- `lwhisk_ty 2 … θ` is `I ◃ f ⇒ I ◃ f′`;
- `lwhisk_ty (k+1) … x` is `lwhisk k … s_k ⇒ lwhisk k … t_k` for k = 2, 3.

So the source and the target are right. At level 1, `lwhisk 1` is the same term as Brep's `comp`, since `composition_context 0` is `ldisk 1`. This is why `eta_typed` holds, with β's type written with `comp` and the lift's premise with `lwhisk 1`.

Beyond the examples I ran LIFT₃ (`y.v`, `P4`). Ξ is a 3-cell between 2-cells θ, θ′ : s₂ ⇒ t₂, bnds has 6 entries, and α = `lwhisk 4 … Ξ`. Results:
- the lift has type θ ⇛ θ′;
- the lift is `inv` exactly when Ξ is marked;
- E is typed as `lwhisk 4 … ᾱ ⇒ α` and is `inv`;
- a level-2 boundary with a level-3 α is refused (`wrong_level`).

I recommend adding the LIFT₃ case to `GAbsExamples.v`. The current examples stop at k = 2, so `lwhisk 4` is never exercised there.

### 4. (Recommended) The examples hold, and refusals use `refuted_sound`. Two tests check less than their comments say.

All examples are sound: `rejected` is `refuted … = true`, and `rejected_sound` is proved from `refuted_sound`. The positive controls are `abs_typed`, `lift_typed` and `whisker_typed`.
- `abs_needs_grpd` (`GAbsExamples.v:104`) builds abs with index marks `gr = [(0, grpd 1)]` and applies it in a context with no marks. It is refused by the arity-marks check of the instance, not by the premise `has_item P ns 0 star [grpd 1]`. The comment "without the mark, abs is refused" is true, but the premise is not what is tested. In scratch `x.v`, an index with ns = [] is refused (`t1`, and `infer = None` in `t1'`), and so is ns = [(0, grpd 2)] (`t2`). So the premise is enforced. Add these cases.
- `abs_refuses_g` (`GAbsExamples.v:107–110`) applies abs with Z := var 5 in P1, which has only 5 entries, so var 5 is not g there. It is just out of scope. The refusal is real, through `rule_scoped`, but it is stronger evidence when the context is P_g, where var 5 is g. Scratch `t4` (Z := the fibre at g, in `Pg P1`) and `t4b` (Y := g) are both refused. Use the P_g form.
- The other break attempts were all refused. They are in `x.v` unless noted:
  - a wrong α: θ itself, not whiskered (`t7a`);
  - a degenerate boundary f, f (`t7c`);
  - the reversed whisker (the file's `lift_refused`);
  - a body of the wrong type, Y → Z instead of F → Z (`t8`);
  - a q that is not into G (`t9`);
  - odd and empty bnds (`t6a`–`t6e`);
  - a mark smuggled onto g (`t5`, `t5b`);
  - β at a non-point (`t10b`);
  - a boundary of the wrong level (`y.v`, `wrong_level`).

### 5. (Recommended) ⊤, the fibre and its leg are honest parameters. Say that the heads' soundness rests on them.

- `GAbs.v:33–38` and `g-abs-rocq.md` §3 say that ⊤, `fibre` and `leg` are parameters.
- The kit's header (`GAbsExamples.v:9–14`) says that `Fb` and `Lg` are placeholder formers with no other rule, and that "nobody claims … that they form a pullback, or that [top_obj] is terminal".
- The kit's Registry theorems are syntactic, so the placeholders cannot hide a semantic claim. A former with no rules can be read as any object with a map.

The heads are sound only when ⊤ is terminal and (F, I) is the pullback of q along g, though. With a generalized element in place of ⊤, or a non-pullback fibre, abs is unsound. No obligation checks either property: naturality and the rank bound are syntactic. I recommend two changes:
- Add one sentence to `GAbs.v`'s header and to §3 saying that soundness of the heads assumes this, and that it must be discharged at the Names.v join.
- In §3's list for the join, add the pullback square (an inv cell I ; q ≅ ! ; g) and the pullback's universal property, next to "its leg; commutation with unfolding; a rank bound".

### 6. (Recommended) "g is never substituted" (§1) is too broad.

The bound g in the premises of abs and the lift is a fresh variable and is never substituted. β and E, however, are stated over P_g with g as a parameter (`parameters := S p`, `GAbs.v:111, 131`). An instance substitutes any point for it (scratch `t10`), which is correct: β holds at every point. Reword as: "the g bound in abs's and the lift's premises is never substituted; β and E are stated at an arbitrary point g".

### 7. (Recommended) The E28 and R5b wording is accurate.

E28 and R5b say "former done … stated for maps Y → Z, with the section form derived at argument level (§2, to be checked independently)", and that ⊤ and the fibre are parameters. Both match the files. After point 1, this review can be cited as that independent check of §2 for the former side.

### 8. Whole-tree `rocqchk` (no action for this PR)

I ran `rocqchk -silent -o` on all 142 built modules (19 min, exit 0). Of the 144 `.v` files, `ExtractReference.v` and `Naturality/PsiSteps.v` are not built.
- It reports no type-in-type, no unsafe fixpoints and no assumed positivity.
- Under "indices not mattering" it lists only `eq`, `eq_true`, `eq_dep` and `btauto.null`.
- The only axioms are Corelib's primitive-type declarations and specifications: `PrimString.*`, `PrimInt63.*`, `Uint63Axioms.*`, `PrimArray.*` and `ArrayAxioms.*`.

These axioms come from `DagPacked.v:1`, which imports `Uint63 PrimString PArray`. That file predates this PR, and no other file imports it. It lies outside the G-abs dependency cone: the `rocqchk` run on `GAbsExamples` reports "Axioms: <none>". So nothing in the tree that this PR touches or depends on has an axiom.

## Fixes applied (author, 2026-12-22)

1. Required: §2 of `g-abs-rocq.md` now cites the E of the LIFT₁ lift θ (`a_lift_cmp` at k = 1) for the β/σ comparison; LIFT₂ only for higher cells.
2. §2 says that the pair (u, σ_u) uses the pullback property of P_g, and that "derivable" means the restriction on sections is an equivalence, with no section-form terms built.
3. `GAbs.v` header and note §3: the heads are sound only when ⊤ is terminal and (F, I) is the pullback; the join needs the square and its universal property.
4. Note §1: only the g bound in the premises of abs and the lift is never substituted; β and E have g as a parameter.
5. Examples: `lift_level3` (LIFT₃, exercising `lwhisk 4`); `abs_needs_grpd_premise` (no marks, grpd 2 refused, grpd 0 accepted); `abs_refuses_g` now in P_g, for Z and for Y.
