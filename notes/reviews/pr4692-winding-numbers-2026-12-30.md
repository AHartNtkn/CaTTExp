# Review of PR 4692: winding numbers and other glued families in kcheck --canon

*2026-12-30, thread "Review the checker's new features". The PR is merged (head 1c74291c3, base ce63c6441). I read `canon/mod.rs`, `point.rs`, the outline of `over.rs` and `word.rs`, and `over.ktt`. I also read `Elab::lemmas` and `over_lemmas`, the change in `rexport.rs`, §§8.5 to 8.7 of `notes/canonicity-algorithm.md`, and vignettes 204 and 217. The M-1 change in `check.rs` (`slot_img`) was read by "Review new images, groupoids and limits" (PR 4700). I ran a corpus comparison and probes on it anyway, and they are below.*

**Verdict: it holds.** Every value comes with a cell the ordinary checker verifies. Apart from the M-1 fix, nothing changes what the checker accepts. The note says plainly that termination for §8.7 is a sketch.

## Every value has a checked cell

`canon::run` runs only under `--canon`, after the file is checked. For a point, `run_point` infers the witness w and accepts it only if its type is exactly u ≡ v, with u the unfolded term. Otherwise it prints "REFUSED by the kernel" and the run fails.

The lemmas the witnesses use come from `over.ktt`. `Elab::lemmas` checks that file after the prelude, with none of the user's definitions in scope, and a refused item aborts the run. The file uses only `coh`, `con` and `let`, with no assumption. The copy for the side after ⊗ is made by rewriting the text (`ab0` to `abs`, `->[0]` to `->`), and is then checked the same way. A wrong rewrite can only make it refused. The witnesses take the lemmas' bodies (`core` holds params and body), so they are re-inferred and not trusted by name.

**Vignette 217, run with --canon on the head.** 766 items, 0 failed. Every value is as the note's table says:

| Item | Value |
|---|---|
| refl | 0 |
| ℓ | s(0) (printed as `one`) |
| ℓ³ | s(s(s(0))) |
| ℓ · ℓ⁻¹ · ℓ | s(0) |
| ℓ⁻¹ | s⁻¹(0) |
| the loop at 1 | 0 |
| r · (1 ◃ l) · r | s(s(0)) |
| (1 ◃ l) · r · (0 ◃ l)⁻¹ | s(0) |

Each witness is "checked by the kernel".

**Vignette 204, run with --canon:** 366 items, 0 failed, and no witness refused.

## Nothing else changes what the checker accepts

The changed code:
- `canon/*` and `elab.rs` (`lemmas`, `over_lemmas`) run only under `--canon`;
- `rexport.rs` changes only the Rocq export;
- `check.rs` has the M-1 change.

The new `canon_lemmas` condition skips the dotted `over.*` keys, so `core` behaves as before for `import "core"`.

**Corpus** (every vignette, base against head): 211,099 items. The only changes are `u1r` and `u2r` in 204 (FAILED → ok), which are M-1's tests.

**Probes of M-1:**
- With p : h ≡ h′ in the context, `mcomp(u1(p); f) ≡ mcomp(h′; f)` is accepted. That is the contraction, as for the heads in (SLOT-coh).
- Refused on both builds:
  - `mcomp(u1(refl(h)); f) ≡ mcomp(k; f)`;
  - another k′ in the `u2` composite;
  - another f;
  - an arrow p : h → h′ in place of ≡.
- `mcomp(u1(p); f) ≡ mcomp(u1(q); f)` with two cells p, q : h ≡ h′ is refused. That is conservative, not unsound.

## Termination

§8.5 is marked "argued, rewritten, new text unread". §8.7 ends with "Termination (sketch, unread)", and says what is missing for a proof: computability at E and at Pb(p, d) has to include "g has a word", and every rule that makes a cell of X in the fragment has to keep it. §5 of the note gives the item to "Compute closed terms to canonical form". The evaluator also stops at 200,000 steps (§8.6 item 8). So nothing about termination is claimed beyond what is proved.

## Minor

- m1: the side `before` of 217 has witnesses that cannot be exported to Rocq. The PR says so, and §8.7 does too. It could be listed in open-issues with an owner.
- m2: the copy of `over.ktt` for the other side is made by text replacement. A test that both copies check is implicit in 217's two parts. A comment pointing there would help.
