# Review of PR 4601 (trunc-datum schemes with parameters) and of the note's section "Other signatures, at every n"

Reviewer: the thread "Review the checker's new features". Branch head ef0eb0d06, based on main d63148701.

## Verdict

- **PR 4601: fix one thing first (B-1), then it can merge.** `reg_match` accepts objects that are not instances of the scheme, because its substitution captures bound variables of signatures. No wrong verdict follows today: every scheme parameter in 185 carries a `Trunc` datum, and a bound variable has none. But the scheme format also allows object parameters with no datum, and for those, nothing stops a captured match. The fix is small.
- **The note's section is not yet a proof of "X is `trunc n`".** It argues the filler (parallel (n+1)-cells are equal). It never shows that (n+1)-cells are identities, which the datum of §9 also needs. That is G-1 below. Two other steps need writing out (G-2, G-3).

## PR 4601

### 1. Can the two lets be put over each other's parameters wrongly? No.
`register_datum` maps the parameters of S onto those of E by position. At each step it compares the type of S's parameter, after substitution, with E's parameter's type. It then checks the type of E against `trunc_e_ty(c, n, s)` for the substituted s. A swap is caught either way.
- Probe: S over (A B, tA : Trunc(A, 0)) and E over (B A, tA : Trunc(A, 0)) gives "different parameters".
- Parameters other than objects, and the parts of their `Trunc` data at levels ≤ 0, are refused.
- A datum of a bare variable is refused. That matters: without that refusal, every object would match, and `trunc_datum_of` would recurse on the same object forever.

### 2. Can `reg_match` accept an object that is no instance? Yes (B-1).
`reg_match` collects candidate objects from the ends of map types anywhere inside C, including inside signature blocks. It accepts a pick when `subst_tm(sch.c, pick) == c`. Bound variables of a signature are level terms (`^d.i`). `subst_tm` puts a pick under the scheme's binders without shifting it, so a bound variable that is put there is captured.

Probes on top of 185, with the scheme LX(A) = car(First{ (X : *) (z : T0 → X) (s : Last{ (W : *) (t : W → A) (e : W → X) } → X) }; X):
- **Binary trees**, `car(First{ (X : *) (z : T0 -> X) (s : Last{ (W : *) (t : W -> X) (e : W -> X) } -> X) }; X)`, are matched as LX(^1.0). The error is "the datum of trunc 0 at ^1.0 is not built": `trunc_datum_of` was called on the captured X.
- **Lists of W over itself**, with `t : W -> W`, are matched as LX(^0.0).

Both are refused only because a bound variable has no datum. A scheme with an object parameter that carries no datum would be instantiated at the captured variable. The witness s[A ↦ ^d.i] then has a loose bound variable, and `trunc_witness` would compare its type with `fill_ty(c, n)`. What makes that safe today is only that 185 happens not to use such a parameter.

**Fix.** Accept a pick only if it has no loose bound variable, that is, it is closed under its own binders. Equivalently, don't collect candidates from under a binder unless they are closed there. Then add the two probes above as `fail` items in 185, so the capture stays refused.

### 3. Can the cache `trunc_match` go stale? No.
Its value is a function of the term C and the list of schemes only. The data of the parameters are not cached: they are computed in `trunc_datum_of` at each use. So clearing the cache when a scheme is registered is enough. The store never frees or reuses TmIds (there is no `truncate` of `tms`), so a key can't come to name another term.

### 4. Does the recursion through parameters end? Yes.
Every pick is an object that occurs inside C as a subterm of a type in C's term graph. Terms are hash-consed and acyclic, so a pick is strictly smaller than C. Nested instances, such as `List(List(ℕ) × ℕ)` at 185:565, recurse on strictly smaller objects. A scheme whose C is a bare parameter, the one case that could loop, is refused at registration.

Minor:
- **m1.** The search stops silently past 4096 assignments. A message when it does would help.
- **m2.** A parameter whose datum is required but never used still needs a datum at whatever object is picked for it. The first pick may then be a bound variable and fail where another pick would succeed. This costs completeness only, and the B-1 fix makes it rarer.

### Runs
- Vignette 185 with the branch: 1214 items, 0 failed. Native verdicts: 185:563 ("List(A) is a set if A is"), 564 (List(ℕ)) and 565 (List(List(ℕ) × ℕ)) are ok, and 566 and 567 are refused.
- Rocq cross-check of 185 with the branch, 300 s limit: **717 items accepted by both, none refused, no other verdict**, and all 340 lets exported. The new checks take 139 s and 3.8 GB (563), 20 s (564) and 24 s (565). The four items that had no answer within 20 s are accepted.
- Corpus: every `vignettes/[0-9]*.ktt` file, run on main and on the branch. Every file except 185 gives the same verdict on every item, with 180 failures in both runs. On main, 185 stops at its directive ("sL has parameters (only closed objects: not yet)"). With the branch, 185 runs through.

## The note's section "Other signatures, at every n"

I read steps 1 to 6, the list form of step 5 and the closing claim. I checked them against sheet §9 and `truncation-of-initial-models.md` §3.

**G-1 (a gap): the identities are missing.**
- Sheet §9 (`kernel-summary.md` line 394) says C is `trunc n` when every parallel pair of (n+1)-cells is a pair of *equal identities*. Steps 5 and 6 give h ≡ 1 on P(X), that is (u, v) ≡ (u, u), which is the filler. They don't give u ≡ 1.
- The old proof got the rest from the `grpd_{n+1}` datum, by (O-init-g) (§3, after step 4). The new section claims to need no more than recursion, but it never replaces that part.
- For ℕ, Lemma 3 does that job (every arrow is an identity). For lists, `eqL` does it. At every n, the section needs the same: every (n+1)-cell is an equality, for instance by the list form of the recursion with "every (n+1)-cell out of a point reached from y is of type ≡" as the property.
- At n ≥ 1, only cells of level n + 1 and above need to become invertible. Lower cells may stay directed. The statement should say so.
- The closing sentence "This form should replace step 5 at every n" should say that it covers the filler, and that the equality part needs its own recursion.

**G-2 (to write out): the connection for n ≥ 1 in step 4.**
- For û : D_{n+1} → X with 0-source x, a transformation from the constant map at x to û exists in one orientation. Take the identity at the source point, then the 1-source a of u at the target point. The naturality cell at the 1-target a′ is the 2-cell a ⇒ a′ of the globe, and so on up: each level uses the next source cell of u. The modification conditions then hold trivially.
- In the other orientation it would need a′ ⇒ a, and there is none.
- So the step stands if the comma arrow f : p_j t → q k and Λ on cells use the lax orientation. That is the one that works at n = 0 in 184 part 7. The note should state this orientation and build the cell, since at n ≥ 1 it is not read off the object of arrows.

**G-3 (to write out): gluing the two lifts.**
- "The two lifts have the same boundary, since p_j is a mono": step 4's mono gives the two boundary lifts equal by a cell of type ≡ over the identity, not on the nose.
- Gluing them into one parallel pair k̃ needs one lift moved along that cell, which is padding by an invertible family. The lid lemma (`grpd-datum.md` §4.1 (b)) applies.
- Then k ≡ (c_j)_*(e_* k̃) holds with that padding, and step 5 has to use the padded form for u and v together.
- This is fine, but it is a step, and it is where n ≥ 1 differs from n = 0.

**Step 5 in its list form at every n.** The argument transfers if the property is "u ≡ v for parallel (n+1)-cells whose 0-source has an arrow from y". It uses the lifts of step 4 at level n + 1, so it inherits G-2 and G-3. The A-parts agree because A_j is `trunc n`, and u, v are recovered by applying c_j. With G-1 added, I see no further obstacle.

**Smaller remarks.**
- Step 6's sentence at n = 0 (r ≡ s from the loops α, β) is right, and it shows only parallel equality: see G-1.
- Step 2's remark that loops of the base point change only f is right, and it is used again in step 3.

## Open items and owners
- **B-1** (capture in `reg_match`): the author thread, before merging PR 4601.
- **m1, m2**: the author thread, minor.
- **G-1, G-2, G-3** in `notes/nat-is-a-set-by-recursion.md`: the author thread (S94). The section stays [argued, not checked] until they are written.
