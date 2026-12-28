# Honesty review: FULL joins `Names.v` (PR 2311, 2026-12-22)

*Reviewed:* commit `fd56f75d` on `claude/project-thread-qhskng`. Scope: `git diff $(git merge-base origin/main HEAD) HEAD`. That covers `rocq/Kernel/Names.v`, the new `rocq/Kernel/FullKernelExamples.v`, `rocq/_RocqProject`, `notes/archive/port-scope.md` (R5 row) and `notes/g-abs-rocq.md`. The FULL files (`Full*.v`, `FullMark.v`, `ObjectHook.v`) were reviewed before and are not re-reviewed here.

*Method:*
- The branch tree is up to date: `make -n -f Makefile.rocq` has nothing to do, so every dependent of `Names.v` builds with the hook on.
- `Print Assumptions` in `/tmp/rv3/PA.v`.
- Probes in `/tmp/rv3/Probe.v`.
- The merge with the current `origin/main` (tree `cc211590`, made with `git merge-tree`, which reports no textual conflicts) was exported to `/tmp/rv3/merged` and built with `-j1`.

## Verdict

**PASS WITH FIXES.** The Rocq part of the change is sound and honest:
- there are no axioms;
- `is_top` accepts exactly `top_tm`;
- no theorem statement is weakened;
- the examples show what they claim.

Two fixes are required:
- **Fix 1:** the PR does not build once main is merged in (`Transparent.v`, from main, breaks on the new constructor).
- **Fix 2:** two pieces of text contradict the change: a code comment in `Names.v` and the R7 row of `archive/port-scope.md`.

## Points

### 1. Required: after the merge with main, `Kernel/Transparent.v` fails on the seventh constructor of `kernel_name`

`origin/main` has moved 90 commits ahead. In that time it added `Kernel/Transparent.v`, which does case analysis on `kernel_name` with six branches. In the merged tree:

```
File "./Kernel/Transparent.v", line 124, characters 16-31:
Error: Expects a disjunctive pattern with 7 branches.
```

Line 234 has the same error. The fix is one more `|` in each pattern:
- line 124: `destruct k as [ | | | | | |key]`;
- line 234: the same pattern.

With both lines patched in `/tmp/rv3/merged`, these build, along with `Names.v` and `FullKernelExamples.v` (which build unpatched): `Transparent.vo`, `TransparentExamples.vo`, `SchemeMarkExamples.vo`, `GlobeTensorGeneral.vo`, `BrepPhiHigher.vo`, `Shared.vo`, `CertificateExamples.vo`, `Examples.vo` and `SharedExamples.vo`. So turning the hook on breaks none of main's new users of `primitive_kit`, `primitive_stable` or `primitive_hooks_natural`. A full `make -k -j1` of the patched merged tree builds every file in `_RocqProject` except `Kernel/DualIndex.vo` (see below).

What to do: merge main, apply the two-character fix, and rebuild.

*Unrelated to this PR:* `Kernel/DualIndex.v` (`brep_index`, line 85: "Attempt to save an incomplete proof") fails in the merged tree. It imports none of the files this PR touches, so main itself has this failure, after its later `Brep.v` changes. The owner of `DualIndex.v` should be told about it.

### 2. Required: the comment on `as_sub` in `Names.v` contradicts the notes and the commit message

`Names.v` says:

> SUB is not joined: its profiles beyond the groupoid core are to become derivable by (EQ-pt) (groupoid-core.md §1.28), so it waits for that.

This says SUB is postponed. The commit message and the R5 row say something else: SUB "is not joined and will not be: the target kernel has no SUB (§1.30)". Main's `groupoid-core.md` §1.30 backs the notes. It makes K_A, with no SUB at all, the target, and its precondition 6 reads: "Formalization: the Rocq kernel gets no SUB former."

What to do: change the comment to cite §1.30 and say that SUB is not planned for this kernel. `as_sub := None` is then a permanent choice, not a placeholder.

### 3. Required: the R7 row of `archive/port-scope.md` is now false

The R7 row still says of `ObjectHook.v`: "Its instance in Names.v waits on R3 (⊤ = lim_ε)". It also lists "the FULL cases plugged in, the assembled hook_stable/hook_natural" under Next. This PR does both: `primitive_kit` uses `kernel_hooks`, and `primitive_stable` and `primitive_hooks_natural` are the assembled proofs.

What to do: update R7 to say that the instance is in `Names.v` with SUB empty (`as_sub := None`). In the same row, the planned evidence for object marks is still described through "s : C → Sub(C; …; inv)" and "waits for R5's SUB". That is out of date under §1.30, where `grpd_1` is the cotensor datum. Changing it is Recommended, and the owner may prefer to do it separately.

### 4. Pass: no axioms, `Admitted` or cheats

`Print Assumptions` gives "Closed under the global context" for all of these:
- `kernel_conservative`, `kernel_type`, `kernel_typed_decided` and `kernel_substitution`;
- `top_closed`, `top_kept`, `primitive_stable` and `primitive_hooks_natural`;
- `full_typed`, `point_marked` and `full_needs_top`.

The merged build prints the same for `FullKernelExamples.v`'s own `Print Assumptions point_marked`. A grep for `Admitted|admit|Axiom|Parameter|Conjecture|Abort` finds nothing in `Names.v`, `FullKernelExamples.v`, `Full*.v`, `Sub*.v`, `ObjectHook.v`, `ObjectGrades.v` or `EndsIota.v`.

### 5. Pass: `is_top` accepts exactly `top_tm`, and `top_closed` and `top_kept` are honest

`is_top` matches the single pattern `former (brep_phi (mk_phi g_all 0 0 0)) (d_ctx empty [] (d_ctx empty [] (d_sub sub_empty d_nil))) sub_empty`. Unfolding `top_tm` and `all_phi` with `Print` gives exactly this term.

- **Soundness.** `top_closed` proves `is_top T = true -> T = top_tm brep_phi` by exhaustive case analysis, with no assumptions.
- **Completeness.** `is_top T` computes to `true` for `T := top_tm brep_phi` (`Probe.v`). The closest closed variant, `all_phi … 1 …` (q = 1), gives `false`.
- **Closedness.** `top_tm` is closed: empty contexts, empty substitution. This is the condition that `Full.v` places on `is_top` (line 30).
- **`top_kept`.** It assumes `plain` (no definition overrides a primitive head) and uses `top_rule` to show that the `brep_phi` head of ⊤ is primitive. This is exactly the `top_unfold` hypothesis that `FullNatural.v`, `FullMark.v` and `ObjectHook.v` ask for. It is not stronger than needed, and it is not vacuous.
- **⊤ is typed.** `infer [] empty T = Some star`.

### 6. Pass: turning the hook on weakens no theorem

The diff changes no theorem statement in `Names.v`. It changes only proofs (`primitive_natural`, `primitive_stable`, `primitive_hooks_natural`, `primitive_results_typed`, `kernel_ranked`) and the definition of `primitive_kit`.

- **Statements.** `kernel_conservative`, `kernel_type`, `kernel_typed_decided`, `refuted_term_sound`, `kernel_substitution`, `pure_kernel_typed` and `pure_kernel_infer` are word for word as before.
- **Meaning.** Their meaning changes only in that `kernel_typed` and `judge_term` now include the FULL marks and the object grades. That makes the statements stronger: conservativity now carries the hook's marks through unfolding.
- **No dependence on an empty hook.** No dependent file uses `no_hook_stable` or `no_hook_natural` for `Names.v`'s kit. Those appear only in the separate kits of `BrepExamples`, `BrepPhiExamples` and `GAbsExamples`.
- **Dependents.** Every dependent in the branch tree builds without changes: `Library.v`, `Shared.v`, `CertificateExamples.v`, `SharedExamples.v`, the `Naturality/*` files that use `Names`, `DagOperations.v` and the other `*Examples.v` files. As point 1 shows, the same holds in the merged tree once `Transparent.v` is fixed.

### 7. Pass, with one Recommended addition: the examples show what they claim

- **`full_typed`.** In the real kernel (`infer_term` with `kernel_fuel`, `no_definitions`), these hold at `T = top_tm brep_phi`:
  - `Full(x. x ; inv) : ⋆`;
  - `ι : Full → L`.

  By `kernel_typed_decided`, this is `kernel_typed`.
- **`point_marked`.** For a point `u : ⊤ → Full`, `u ; ι` has the type `⊤ → L` and is `inv`. A probe shows that the `inv` comes from the hook's (FULL-mark) and from nothing else:
  - with the empty profile (`Fu []`, `Io []`), the same composite is typed but `jinv = false`;
  - `ι` alone is not `inv`.
- **`full_needs_top`.** The claim "a T that is not ⊤ is refused" holds. Recommended: strengthen the example, because it is weak in two ways.
  - It refuses at the level of `primitive_rule`, not by `infer`.
  - Its T is `var 1`, which is not closed, so it does not show that a closed object other than ⊤ is refused.

  A probe gives `infer … = None` for `Full` at T := `var 1` through the kernel. Better still would be a closed, typed object other than ⊤, such as a product or the arrow limit of `BrepPhiExamples.v`, refused by `infer`.

The row's own caveat still holds: the object half of (FULL-mark) has no example in the kernel either.

### 8. Pass, with Recommended points: the R5 row of `archive/port-scope.md`

The new sentences are accurate: "`full` names, ⊤ = `BrepPhi.top_tm`, the kernel hook of `ObjectHook.v` switched on; `FullKernelExamples.v`". So is "SUB is not joined and will not be: the target kernel has no SUB (`groupoid-core.md` §1.30)". §1.30, with its precondition 6, supports the second sentence.

Recommended:
- **(a)** §1.30 exists only on `origin/main`; the branch's `groupoid-core.md` ends at §1.29. The reference resolves after the merge of point 1, but not on the branch.
- **(b)** "will not be" is a little stronger than §1.30's status. §1.30 is a decision whose spec change waits on preconditions 1 to 5. Possible wording: "is not planned: the target kernel K_A has no SUB".
- **(c)** Items (2), (3) and (5) of the "Not yet" list are SUB items. Under the same decision, SUB is dropped, so they should be marked moot for the kernel, as item (1) now is.

### 9. Recommended: `notes/g-abs-rocq.md` is outside the commit's scope and repeats main after the merge

The commit adds a paragraph to `g-abs-rocq.md` headed "**Independent check** (`reviews/g-abs-map-form-check-2026-12-22.md`, PR 2222)". The commit message does not mention it. Its content is faithful to that review (the converse via P := Y × Z, the three refinements). However:
- the review file is not on the branch;
- main has already written a "**Checked independently 2026-12-22**" sentence into the paragraph just before it.

So the merged file states the result twice. What to do: drop one of the two in the merge, or move this paragraph to its own commit.

## Fixes applied (author, 2026-12-22)

1. Merged main (which added `ind` names); `Transparent.v`'s two `kernel_name` patterns take the extra branch; `Names.v`'s patterns and goal numbers updated for eight constructors.
2. The comment above `as_sub` now cites `groupoid-core.md` §1.30 and says SUB is not planned.
3. The R7 row records that the hook instance is switched on, and its planned datum is the cotensor one; the R5 row says "not planned" and marks the SUB items moot. The duplicated sentence in `g-abs-rocq.md` §2 is dropped.
