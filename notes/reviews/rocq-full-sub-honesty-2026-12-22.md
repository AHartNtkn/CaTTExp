# Honesty review: FULL and SUB as closed heads in the Rocq kernel (PR 2114, R5)

2026-12-22. Reviewed at `4e92dc2f` (branch `claude/project-thread-qhskng`): `rocq/Kernel/EndsIota.v`, `Full.v`, `FullMark.v`, `FullNatural.v`, `FullResults.v`, `FullFuel.v`, `FullExamples.v`, `Sub.v`, `SubMark.v`, `SubNatural.v`, `SubResults.v`, `SubFuel.v`, `SubExamples.v`. I also read the PR's claims in `notes/archive/port-scope.md` row R5 and in `notes/open-issues.md` S83 (the sentence "Rocq, FULL and SUB repairs"). I compared them with spec ch. 6 §§6.8–6.9, `spec/kernel-summary.md` (FULL, SUB) and ledger S83. I also compared them with the kernel interface: `Rules.v`, `Worlds.v` (`hook_stable`), `Definitions.v` (`natural`, `hook_natural`), `Fuel.v` (`ranked`), `Presupposition.v` (`result_typed`) and `Registry.v`.

**Verdict: PASS WITH FIXES.** There are no axioms and no cheats. FULL matches the spec, and so do the hooks at the levels and domains the spec allows. The examples hold, and so do the extra cases I ran. Two fixes are required. Point 1: SUB accepts profiles that the spec excludes, and its hooks then give `ps` marks that the spec has no rule for. Point 2: the notes claim a Registry theorem for SUB that the file does not state. Neither point shows an unsoundness, but point 1 puts a rule in the kernel that the spec does not have.

## What was checked

- **Axioms and flags.** None of the 13 files has `Admitted`, `admit`, `Axiom`, `Parameter`, `Unset Guard Checking`, `Unset Positivity Checking` or `bypass_check`, and `_RocqProject` has no flags beyond `-Q`. `Print Assumptions` gives "Closed under the global context" for `FullExamples.kit_conservative`, `kit_type`, `kit_ranked`, `eta_inv`, `intro_refused`, `lift_refused`, for `SubExamples.kit_conservative`, `kit_ranked`, `eta_typed`, `intro_refused`, `cons_refused`, and for the generic `sub_marks_unfold`, `sub_natural`, `full_marks_unfold` and `ends_unfold`. I ran `rocqchk -o` on `Kernel.FullExamples` and `Kernel.SubExamples` with all their dependencies. It reports no axioms, no type-in-type, no unsafe fixpoints and no assumed positivity. Only the standard library's usual inductives (`eq`, `eq_true`, `eq_dep`, `btauto.null`) appear under "indices not mattering". Every `.vo` is newer than its source.
- **(FULL-form), ⊤.** Full and ι exist only when `is_top T` holds (`full_needs_top`). c : A is typed over Q ▸ (x : T → L), and A, c, W and the whole boundary of a lift are in the index, as §1.1 asks.
- **(FULL-uni).** The premise is `has_tm (P ▸ w : T → W) ns c[v, w ; h] A[v, w ; h] ms`. The new variable w has no marks, and h : W → L[v] is item 4. ε_h : ⟨h⟩ ; ι ⇒ h is declared `inv`. This matches the spec.
- **(FULL-lift).** There is one rule for every k ≥ 1 in the code's count, where k = 1 means u, u′ : W → Full (the spec's k = 0). Its premises are that u and u′ are parallel cells (`cell_premises`), and α : u ▹ ι ⇒ u′ ▹ ι is the item with `lifted = true`. The rule has `is_lift = true`, so ᾱ is `inv` exactly when α is (LIFT-inv). E_α : ᾱ ▹ ι ⇒ α is declared `inv`. I ran the lift at k = 2, with u, u′ : f ⇒ g and α between their whiskers: it has type u ⇒ u′, it is `inv` when α is marked and not otherwise, and E is `inv`.
- **η.** There is no primitive η, ε⁻, η⁻ or inverse law in either former. η_f is the lift (FULL) or (SUB-cons) (SUB) at e = ε_{f;ι}, and its triangle is the comparison. The examples run η only at ms = [] (FULL) and at the profile [[inv]] (SUB). I also ran FULL at ms = [inv], where ⟨f ; ι⟩'s premise c(w ; f ; ι) inv must come from (FULL-mark), and SUB at the core Sub(L; ; inv), where the tail premise must come from the whisker clause. Both are typed and `inv`, and so are their triangles.
- **(SUB-uni).** The level-j premise (1 ≤ j ≤ n) is over P ▸ a generic j-cell α of 𝒦(T, W) whose boundary is unmarked, and it asks α ▹ h to have msⱼ. The tail premise is over P ▸ X : ⋆ ▸ a generic level-(n+1) cell of 𝒦(X, W). Both use `whisk (S j)` for a j-cell, which is the right whisker dimension (Brep's `whisk 1` is composition). I ran the two-level profile ([], [inv]; ∅). The level-1 whisker over ⊤ gets no mark, the level-2 whisker over ⊤ is `inv`, and the level-2 cell itself is not `inv`. A generic h is refused, and η is typed.
- **(SUB-cons).** The rule has the one premise "e inv" (a `required [inv]` item, not a lift flag), ē is declared `inv`, and C_e : ē ▹ ι ⇒ e is `inv`. It is given at every k ≥ 1, while the spec states it at maps. The spec covers the higher levels: "(SUB-cons) is the invertible case of (SUB-lift), at every profile", with Proposition H of `groupoid-core.md` §2.2. I ran it at k = 2: it is typed with e marked, and refused without the mark.
- **(FULL-mark).** The hook gives a term t the marks ms of Full(L; x. c ms) only when t is syntactically c[s₀, p], where p is a subterm of t and:
  - p is a composite (composition context 0) whose last factor is a known ι, or ends in one, in any bracketing, with any number of identity last factors skipped;
  - the first object of p is T[s₀] (the domain check);
  - the ι is a known former, so it has a rule at its index, and a definition is never an ι, because `plain` keeps defined names and names with rules apart.

  The search enters the arguments of a former only when the former is known, so no definition body is entered. A subterm of a typed term is typed in the same context, so p is a real point ⊤ → L[s₀] that factors through ι, and the marks are sound for every mark the kernel has. The examples check composites ending in ι, nested ones and ones with an identity skipped; a map W → Full ; ι, which gets no mark; and a composite that does not end in ι.
- **(SUB-mark), (SUB-tail).**
  - `whisker_marks` reads a whisker α ▹ v of an m-whisker with m ≥ 2, so α is a j-cell with j = m − 1 ≥ 1, and v ends in a known ι of Sub(L; π). For j ≤ n it gives msⱼ, and only when α's 0-source is T[s₀]. For j > n it gives τ over any domain, which is the spec's use rule.
  - `tail_marks` gives τ to a cell whose type has bottom W → Sub(L; π), Sub a known form, at level dim − 1 > n.
  - The index arithmetic is checked by the two-level run above and by `mark_inv`, `mark_needs_top`, `tail_inv` and `no_tail`.
  - SUB has no object hook (`object_hook := fun _ _ => []`), and Sub's form declares no verdict, so Sub(L; π) `grpd_{n+1}` is never concluded (S78).
- **Obligations.** `kit_natural`, `kit_stable`, `kit_hooks_natural`, `kit_results` and `kit_ranked` have exactly the kernel's types, and each example file states them for its kit. The generic lemmas have these hypotheses:
  - `separate`, in the corrected form of point 1 of `rocq-object-grades-honesty-2026-12-22.md` ("if the rule accepts n at some index, n is not defined");
  - `bodies`, `known_free` and `known_unfold`, which the kits derive from `plain` and `natural`;
  - `top_unfold`, which the kits derive from `plain` at `n_top`;
  - `eqb_refl` and `rank_full`/`rank_sub`, which hold by `eq_refl`.

  None of them asks for more than the kernel's obligations supply. `as_full_sound` is declared in `FullMark.v` but never used, so it is not a hidden assumption. `result_typed` holds by the `plain_rule` convention, whose last premise is the result's well-formedness, as in Brep.
- **Refusals** are stated with `refuted` (through `rejected_sound`), and each one has a positive control:
  - FULL `intro_refused`: η at [inv] (I ran it; see the η item above).
  - `lift_refused`: `lift_typed`.
  - SUB `intro_refused`, level part: `eta_typed`.
  - SUB `intro_refused`, tail part: none in the file. I ran η at the core.
  - `cons_refused`: `cons_typed`.

## Points

1. **Required: SUB accepts profiles outside {∅, inv}.**
   - **The spec.** §6.9 says: "Only `inv` is allowed as a mark (ledger S64(c⁗)(ix) …). A profile with another mark would need [a closure certificate], and its object is not known to be definable."
   - **The code.** `sub_name` stores the levels as `list (list mark)` and the tail as `list mark`, and `sub_rule` never checks them. In a scratch file, these are all typed `: ⋆`:
     - `Su [[ps_mark]] [] (var 0)`
     - `Su [] [ps_mark] (var 0)`
     - `Su [[grpd 0]] [grpd 3] (var 0)`
   - **The marks that follow.** At the tail [ps_mark], (SUB-tail) gives `ps` to a generic level-1 cell of 𝒦(W, Sub): `judge` returns `{| jinv := false; jps := true |}`. (SUB-mark) would likewise give `ps` to whiskers at a level [ps_mark]. That is a mark rule the spec does not have.
   - **Fix.** Make `sub_rule` return `None` unless every level entry and the tail is `[]` or `[inv]`. Add a refused example, for instance `rules (n_sub (mk_sub s_form [[ps_mark]] [])) ixS = None`. The hooks need nothing more, because both read only known Sub formers. If the extra profiles are wanted, they need the spec's closure certificate first.
2. **Required (notes): SUB does not get both Registry theorems.** Row R5 says "`FullExamples.v` and `SubExamples.v` … get both Registry theorems". `FullExamples.v` states `kit_conservative` and `kit_type`, but `SubExamples.v` states only `kit_conservative`. The obligations are already there, so the fix is one line: `Definition kit_type := registered_type names kit no_reserved kit_natural kit_stable kit_hooks_natural kit_results kit_unreserved.` Alternatively, correct the sentence.
3. **Recommended: the examples are thinner than the claims.** The claims are "at every level" and "η typed in the examples". Both are true, and I checked them, but in the files:
   - The lift and (SUB-cons) run only at k = 1.
   - FULL's η runs only at ms = [], where the premise is empty, so the file never shows (FULL-mark) discharging ⟨f ; ι⟩'s premise. The spec relies on that discharge ("FULL-mark makes the premise of ⟨ι ∘ f⟩ derivable").
   - SUB's tail premise has no positive case.
   - Both η triangles are checked only as `exists B`.
   - No profile with more than one level is tested.

   I suggest adding the cases I ran: FULL lift and E at k = 2, FULL η at [inv], SUB η at the core, (SUB-cons) at k = 2, and the profile ([], [inv]; ∅) with its level-1 non-mark and level-2 mark. Also pin the triangle's type, ᾱ ▹ ι ⇒ ε_{f;ι}. The object half of (FULL-mark) (`full_extra`, grpd grades) cannot be exercised in this kit, because no object term mentions a point. The notes should say it is proved stable and natural but not tested.
4. **Recommended: ⊤ is used unsubstituted.** The rules put the index's T into contexts over P (`extend P (arr star T W)`, `point_of`, `disk_over P T W j`) without applying v. The hooks compare with T[s₀]. This is right only when T is closed. That holds in both kits (`top_closed`) and will hold for ⊤ = lim_ε, but nothing in the generic files says so. Either state it as a hypothesis on `is_top`, or use T[v] in the rules. When the files join `Names.v`, `top_unfold` must also hold for the real ⊤.
5. **Notes: list the omissions in one place, and complete the list.**
   - S83's sentence lists three items left for R5, while row R5 lists four. The fourth is η and ⟨–⟩ on cells beyond η at maps. These are derived terms, so no rule is missing, but the two lists should agree.
   - I checked the spec's FULL and SUB rules for anything else missing. These are absent and not listed. Each only gives fewer marks or fewer formers, never wrong ones:
     - (SUB-tail) read at a shape input in a gap of a multimap cell with output Sub (§6.9, S78(a2)). It waits for marks on multimaps (R8).
     - FULL's ms can only contain the kernel's marks `inv`, `ps` and `grpd`, so property schemes and gap marks cannot be stated. This is kernel-wide (R6, R8), and the notes claim no more.
     - ⟨α⟩ on cells between ⟨h⟩'s, and the uniqueness 2-cell between two lifts. Both are derivable from the lift.

     Apart from these, the listed omissions are all that is missing: joining `Names.v`, (SUB-lift) for a β that is not inv, and the left-whisker clause.
6. **Minor.**
   - The header of `Full.v` says η is in `Kernel/FullDerived.v`, but no such file exists; η is defined at the end of `Full.v`.
   - `as_full_sound` in `FullMark.v` is unused and can be dropped.

## Fixes applied (author, 2026-12-22)

1. `sub_rule` now refuses a profile with an entry or tail other than ∅ or inv (`entry_ok`, `profile_ok`); `SubExamples.profiles_refused` checks the three profiles above.
2. `SubExamples.kit_type` (`registered_type`) added; `Print Assumptions` is closed.
3. Added examples: lift and (SUB-cons) at k = 2, FULL η at ms = [inv], SUB η at the groupoid core, the two-level profile ([], [inv]; ∅), and both η triangles with their exact types.
4. `Full.v` and `Sub.v` state that [is_top] must accept only closed terms (the example kits' `top_closed`).
5. The omission lists in port-scope R5 and S83 now agree and include the three further gaps; the untested object half of (FULL-mark) is noted.
6. The reference to `FullDerived.v` and the unused `as_full_sound` are removed.
