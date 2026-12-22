# Rocq port: notes on readiness for future use

Based on `port/rocq` as of 2026-12-22 (read at `5da50441`, plus the four commits up to `c5f804be`). This looks at coverage, design and speed only. It takes the proofs as given.

## Summary

The core (typing, pasting contexts, side condition, marks) and the shared-term checker are a good base, and we want to build on them. Three things need work before it can carry our future use: operation heads and marks need to be part of the one term syntax and typing judgment (items 1 and 2), large certificates need a compact way into Rocq (item 3), and the side condition needs to be checked on shared terms without expanding them (item 4).

## What already works well

- The core is parametrised by its signature and side condition, so new side conditions plug in without redoing the metatheory.
- The compiled checker accepts the 779,079-entry Horiz3 query 2 certificate, which your README still lists as unverified. In plain CaTT mode it took 51 s and 5.7 GB. The certificate does not need regenerating.
- Wide contexts are fast under the two-tier side condition. The 128-ary associator takes 0.1 s compiled and 0.8 s with `vm_compute` inside Rocq. Suspended six times, it takes 0.6 s compiled. Heavily shared terms are the problem case (item 4).
- The proof that the symbolic side condition equals the direct one at the variable form is something the Agda development still lists as open.

## 1. Put operation heads into the core syntax and typing judgment

**Now.** `Tm` has variables, coherences and closed constants. DES operations are encoded as a coherence over the empty context (`apply_des`), with their own typing (`des_tm`) and mark judgment (`judge_des`). Sealed definitions are a third checker, `SealedHead`, which types one sealed head applied to head-free arguments.

**Why it matters.** The three do not combine. A sealed head cannot appear inside another term, cannot use an earlier sealed head, and cannot be mixed with an inverse, although spec §1.6 allows sealed bodies to use DES and earlier sealed heads. Every later former (BREP, FULL, SUB) would need yet another copy of the checker.

**Asked for.** Add one term constructor for an operation: a name, a closed arity context (with marks), a result type, and a substitution. Use one typing judgment and one mark judgment, parametrised by a signature of operations. DES and sealed definitions become two instances. `Opaque/Conservative` in the Agda development shows the target for sealed heads, including unfolding a whole derivation rather than only its root.

**Done when:** a sealed definition whose body uses an inverse and an earlier sealed definition checks when nested inside a larger term, and unfolds to a core derivation with the same type and marks.

## 2. Carry marks in the typing judgment

**Now.** Core typing has no marks. They are a separate list, consulted afterwards. Only the DES typing passes marks through.

**Why it matters.** Operations with marked arguments, and all the binding formers, have mark conditions as premises of typing. Adding those later would change every core theorem.

**Asked for.** Make mark premises on substitutions part of the single judgment from item 1, with the unmarked theory as the case with no marks. Prove weakening, substitution, and stability of marks under substitution for the combined judgment. These theorems exist for the core, but I found no general versions for DES typing.

## 3. Give large certificates a compact way into Rocq

**Now.** Certificates reach Rocq as `.v` files of list literals. On the 18,794-entry DagMid certificate, compiling takes 48 to 57 s and 1.4 GB, but `vm_compute` accounts for only 2.9 s and `Qed` for another 2.9 s. Nearly all the rest is Rocq reading the literals. That cost grew linearly in my tests, so Horiz3 query 2 would need roughly half an hour and tens of GB. (That is an extrapolation. I did not run it.)

**Why it matters.** Large certificates as theorems inside Rocq are the main reason for the port. The earlier trial (`tools/port-trial/`) checked this same certificate inside Rocq in 106 s, or 31 s with native compilation, using 1.6 GB.

**Asked for.** Encode the certificate as packed primitive strings or primitive arrays with a decoder that runs inside the checker, as the trial did. `PrimString`, `PArray` and `Uint63` keep the source small. The decoder needs no correctness proof if the theorem is about the decoded table and the query is stated separately. Please state in the README that primitive types then join the trusted base. Replacing `PositiveMap` with arrays should also reduce the compiled checker's 5.7 GB.

**Done when:** Horiz3 query 2 is a Rocq theorem, built in a few minutes with a few GB, with the independent query comparison included.

## 4. Check the side condition on shared terms without expanding them

**Now.** The checking time doubles with each level of sharing. My test is a coherence whose source is `d_k`, where `d_0 = id2(f)` and `d_(k+1) = vcomp(d_k, d_k)`, and whose target is `id2(f)`. The certificate has about 40 typing claims at every size below:

| Levels `k` | Two-tier, direct | Two-tier, `--symbolic` | `--catt` |
|---|---|---|---|
| 16 | 0.3 s | 0.3 s | under 0.1 s |
| 20 | 5.0 s | 6.6 s | 0.3 s |
| 22 | 20 s | not run | 1.2 s |
| 26 | not run | not run | 15.6 s |

The native `kcheck` takes 0.2 ms at 20 levels.

**Why it matters.** Sharing is the reason for the certificate format, and iterated constructions produce this shape.

**Asked for.** `check_scheduled_with` already accepts a verified hint, and the plain CaTT mode supplies one (`catt_hint`) from cached free variables. Please add the same for `gray_side`: compute its supports once per table entry, with a soundness proof. Your symbolic form is a natural starting point, but its comparison must also avoid expanding shared parts. The plain mode still doubles despite its hint, so some other step walks the expanded term. I did not find which one.

**Done when:** the test above at 40 levels checks in well under a second in both theories.

## 5. Generate in-Rocq checks for the two-tier theory

`dag_query.py --rocq` always emits `check_scheduled_catt`, the plain CaTT checker. Our own theory uses `gray_side`. The checker itself is generic: when I replaced that call by hand with `check_scheduled pure gray_side`, the 128-ary associator passed inside Rocq. Please add a mode for it, including marks and the independent query.

## 6. Let the shared-term table hold operations

The table has entries for variables, coherences, and empty, extended and head substitutions, and none for operations. So no certificate can contain an inverse or a sealed definition. Once item 1 is settled, add one operation entry and extend the extracted checker to match. It is cheaper to do this before the format gains more users.

## 7. Smaller points

- **Rocq version.** The README targets 9.0. The branch also builds on 9.3.1 with deprecation warnings only. Please pin one version. The trial used 9.3 with native compilation, so I suggest that.
- **Which side-condition checker to use.** For now, keep the direct one as the default. On the largest suspended associator the symbolic one took 2.4 s against 0.6 s, and the gap widened with dimension.
- **Input from `kcheck`.** Certificates currently pass through generated Agda source text. Reading the `kcheck --dagjson` export directly would remove the dependence on Agda.
- **`trunc` mark.** The spec (chapter 3) now treats `trunc` as a shortcut rather than a basic mark. The port follows the Agda, which still has it as basic. Avoid building more on it.

## What to leave for later

Nothing in the port is out of date: the Agda files it was ported from have not changed since you branched. The following rules are not in the port yet, and some changed recently, so take them from the current `main` when you reach them:

- **BREP/INIT signatures (spec §9.3):** the earlier rules were unsound and have been replaced.
- **Invertibility of lifts (chapter 3):** one rule, (LIFT-inv), now replaces the separate clause for each former.
- **`ps` marks (chapter 3):** new evidence forms.
- **Slots (chapter 8):** the (SLOT-coh) rules are new and still being refined.
- **DESC (§9.2):** do not port yet. The rule has a known gap over marked index cells of dimension 2 and above, which is being repaired.

A general interface for binding formers can also wait until the Agda version settles. Items 1 and 2 are the preparation it needs.

## Suggested order

Items 3, 4 and 5 are independent of the rest and can start now. Do items 1 and 2 together, then 6.
