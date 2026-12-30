# Review of PR 4632: the evaluator for closed points (`kcheck --canon`)

Reviewer: the thread "Review new images, groupoids and limits", 2026-12-30. Read on main at `3fa22de29`, after the merge.

**Verdict: it holds.** Every value with a step comes with a cell that the ordinary checker verifies, and the evaluator cannot change what the checker accepts. The note claims slightly more than is covered (C-1, C-2).

## 1. Is every printed value checked?

- **The witness.** `run_point` infers the type of the witness with the ordinary `infer` and compares it with point ≡ value. Every auxiliary coherence goes through `check_head`. A point without a witness counts only if its value is the point itself.
- **What the witness is about.** It is about the point after opaque definitions are unfolded, or about t ∘ ∗ if the input ⊤ is not used exactly once. The report says so in both cases.
- **A wrong value is refused.** I changed the program to print the first argument of the value in place of the value. On vignette 204, 36 values are then "REFUSED by the kernel", and the exit code is 1. The 3 values without an argument are not affected by the change.
- **Rocq.** `CANON=1 cross-check.sh` on 66, 125 and 204: 817 items accepted by both, none with another verdict, 1 without an answer. These are the numbers of the PR.

## 2. Can it affect what the checker accepts?

No. It runs after all items of the file, and no verdict is read from its state. `canon/pairs.ktt` is checked like any file, with nothing of the user in scope, and its items are not reported. On 66, 125 and 204 the ordinary report is the same with and without `--canon`.

## 3. All vignettes

I ran `--canon` on 198 vignettes. It checked 108 witnesses, and none was refused. 19 files end with an error, and these are the files with failing items that also fail without `--canon`. 18 terms get no value: 4 need a signature over ⋆ (listed in §8.6), and 14 are not points (transitivity between cells of type ≡ over ≡ is not built).

## 4. Own points

These get the right value, with the witness checked:
- the sum of a list, also of a list made by recursion on ℕ;
- recursion over trees whose operation has a last structure as its source;
- recursion into a stream, and the points of a stream and of a function object;
- points with two inputs ⊤, with one or both of them discarded;
- recursion out of the free arrow on ℕ, and 256 by doubling.

## Findings

- **C-1. A closed point without a value, for a reason that §8.6 does not list.** With p3 := `coh (x y z : *) (f g : (x, y |> z)) (p : f == g) : (x, y |> z)`, the point `mcomp(p3(refl(add)); one, two)` has no value. The cause is in the checker, and older than this PR. `slot_img` in `check.rs` reads the image of a composite of multimaps from its context without contracting its cells of type ≡. So f and g both count as nodes that make z, and `p3(refl(f)) == f` is refused ("the type has more than one map"). The sheet contracts these cells first (§4), and Rocq accepts this coherence and `p3(p) == f`. The version with one input is accepted. Something is refused that should be accepted, and not the other way round. Owner: "Compute closed terms to canonical form".
- **C-2. Some open points end in an internal error.** §8.1 says that the same program evaluates open points. For a variable n : ( ▸ ℕ), `mcomp(add; two, n)` gives "no value: internal: a leg" and exit code 1, and recursion into a stream at n gives "internal: a leg of another structure". `observe` takes every lift for a cone, and here it is [σ] applied to n for a first structure, which waits for n. Closed points are not affected, since there [σ] has been evaluated. Same owner.
- **C-3.** The program stops after 200,000 steps ("out of steps"). §8.6 should say so. Same owner.
- **Not reviewed.** §8.5, the argument for termination, still needs a reader. The note says so.
