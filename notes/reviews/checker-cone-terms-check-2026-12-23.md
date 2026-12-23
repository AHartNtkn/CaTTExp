# Review of PR 4023: cone terms (item 4, slices 0, 1 and part of 3)

Reviewed at the PR head against origin/main (three-dot diff). The checker was built in a worktree and the whole corpus run in both modes.

**Verdict: passes, with one finding (K-1) on question (3).**

## What was run

- Default mode: all vignettes pass, 0 failed (75 included).
- `KLIM_SHEET=1`: exactly the 7 vignettes named in the Status fail (17, 18, 21, 25, 41, 44, 45).
- `--cohinv-audit` on vignette 75: built 2, given 0, legacy 1, and the one legacy read is `LamC (cone)`, as stated.

## (1) Is any Inv a label read in disguise?

`cone.rs` reads no marks at all: it has no `has_mark`, no `given_entries` and no label lookup. β (`cone_beta_eq`, also used at a projection end) and η (`cone_eta_eq`, at `Sig(true)`) are built from (lift), (unit), (nat), (nat-β) and coherences, so their Inv is built. The read of the legs' Inv for `LamC` at a cone is (LAM-inv), gated on `lam_inv` and named "LamC (cone)" in the audit. That matches the Status, and slice 6 owns deriving it.

There is one more read, which is not in cone.rs: the new `obj_marks` branch for a discrete cone (K-1 below). It is the same (T-lim) decision the old `Lim` had, and it is honestly counted as legacy. But the audit names it `grpd_k object (former grpd Some(1), level 1, no datum)`, and "former" is wrong for a cone.

## (2) Do the KLIM_SHEET readings match the old limit?

I compared each branch with its `Brep::Lim` counterpart on main.

- `obj_marks`: the meet of the legs' marks `without_linv()`, from trunc −2. It is the Lim branch restricted to object vertices, and a discrete cone has only object vertices. Same.
- `positive_src` and `limit_src`: all legs positive (or limit sources), after the same "mentions no generator" short cut. This is the Lim branch with no arrow vertices. ⊤ as the cone with no legs gives `all` = true, like the empty Lim. Same.
- `cell_end`: `Up(j)` (j ≥ 1) of the cone, with leg j−1 = x, returns `usize::MAX − (j−1)`. Main returns `usize::MAX − j` for `Pi(lb, [], j)` with th[j] = x. Vertex j of the Lim is leg j−1 of the cone, so the slot is the same.
- `src_action`: `(lift)` at the substituted cone with first entry S[a] and leg j given as π_j ; S_j(h) when the leg mentions X, or π_j otherwise. That is main's `Lam(bbr, sa, comps)` on object vertices. Same.
- ⊤ and P₁(C) are built as cones only under `lim_sheet()`.

All five read the cone as the limit it stands for.

## (3) Is anything changed in default mode? K-1

Yes. The `obj_marks`, `positive_src`, `limit_src`, `cell_end` and `src_action` branches for a cone are **not** gated on `lim_sheet()`. They fire on any `Last{ (W : *) (a_v : W → A_v) … }` a user writes. On main such a signature has no object marks and is refused as a source (`positive_src` returns false off `Obj`). The corpus doesn't exercise this, which is why it still passes with 0 failed.

The test, in default mode:

```
check (A B : *)^{grpd 1} (W : *) (f g : W -> Last{ (X : *) (a : X -> A) (b : X -> B) }) (t : f -> g) : g -> f := inv_l(t)
```

- On main it fails with `(DES) needs t inv`.
- On PR 4023 it is ok, and the audit reads `legacy 1 × grpd_k object (former grpd Some(1), level 1, no datum)`.

This is not unsound. The cone is the product, and this is the decision Lim already had. But it contradicts the claim that a Last cone only gains notation in default mode, and it adds a second Inv read beyond `LamC (cone)`.

Fix:

- gate the `obj_marks` branch on `lim_sheet()` (this is the one that gives Inv);
- gate the four source branches the same way, or state them in the Status as a default-mode change;
- give the audit its own label for the cone case, such as `(T-lim) at a cone`, so slice 6's work is counted by name.

## Not findings

- The surface aliases (`pi`, `Lam`, `beta`, …) on Last cones in every mode are announced, and their terms are built.
- The `sig_alias` change in sig.rs only carries names across substitution.
- The cohinv.rs and grpd2.rs changes are visibility and the audit label.
