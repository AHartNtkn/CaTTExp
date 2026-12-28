# Review of PR 4144: cones of diagrams with lax arrows (slice 2, step 1)

I reviewed the PR head against origin/main (three-dot diff), built it in a worktree, and ran the corpus by default and with `KLIM_ARROWS=1`.

**Verdict: passes once A-1 is fixed. A-2 is a nit.**

## What was run

- **Default mode:** every vignette passes except **`zz-p2.ktt`**, a scratch file this PR adds, which fails 3 of its checks (A-1).
- **`KLIM_ARROWS=1`:** 12 vignettes fail (04, 18, 21–25, 38–41, 44) besides zz-p2. This is expected, because the note says the translation waits for Λ on cells and β on cells, and the flag is off by default.
- **Vignette 78 with `--cohinv-audit`:** 0 reads.

## A-1: a failing scratch file is committed

`checker/vignettes/zz-p2.ktt` holds three `check … : * := …` probes (lift at x, lift at f, `ups f`) whose types are wrong on purpose. Each one fails, so the default corpus no longer passes. This is the same kind of slip as `zz-5a.ktt` in an earlier PR.

Fix: delete the file. If the probes are wanted, move them to project-files/scratch-checker/.

## 1. Heads

Every head goes through `mf_head` → `gen_head` → `check_head`. I read each context to check for directed cells with composite ends:

- **ac_hr, ac_invconj, ac_h4, ac_e2, ac_2cells (v3, va), ac_vwr, ac_conj_split, ac_unitw, ac_ru2.** Their directed cell variables (p, m, w, cj, a_i, f/g) all lie between map **variables**.
- **The rest** (ac_g1, ac_krefl, ac_kcong, ac_l1, ac_e1, ac_cancel, ac_unrefl, ac_kl, ac_acancel) have only maps and ≡ entries.

Each ≡ entry with composite ends sits behind one that contracts a variable. For example:

- ac_e1: Lx contracts kx, then ex contracts cx.
- ac_g1: D contracts d, then n contracts w.
- ac_krefl / ac_kcong: A contracts b, and G contracts e2.

No cell with a composite end stands as a free variable.

## 2. β at an arrow

`ac_beta_arrow` uses:

- (lift)'s cell at the arrow entry, `lifts[j]` : Nat⟨[σ]⟩(1 ◃ c_f) ≡ [σ] ◃ υ_f, reversed and composed with det at the cell (`ac_det_cell`, which is (nat) over the entries before j with base (nat-β) ; Hr ; H3);
- the vertices' β, `cone_beta_eq` at x and y;
- L1 to rewrite k′_v as λ ; e_v⁻¹;
- the user's c_f, which enters as `sg[j]` in ac_e2.

The type stated in vignette 78 is character for character the old former's statement in vignette 04 (S77(e)): (Λc ◃ π_f) ; assoc′(Λc, π_x, θ) ; (β_x ▹ θ) → β_y ; c_f. Its reverse is refused as a control.

## 3. η's cell at an arrow

`ac_eta_cell` is built from:

- `ac_det_cell` at the morphism (h, h⃗);
- `cone_det` at the two vertices, cancelled by ac_cancel and ac_unrefl;
- ac_kcong, ac_kl, mf_h3, ac_conj_split, ac_unitw, ac_vwr, ac_va, ac_acancel and ac_ru2, all of which are coherences.

η is then (unit) at C := ([σ] ≡ h_W), with p := refl. It uses no label and no user cell. η and η⁻ check at the old types from vignette 04.

## 4. is_arrow_cone

It admits a cell entry only when:

- its base is W → ?;
- its source is an earlier leg variable;
- its target is a `Coh` (a comp) whose map argument is an earlier leg variable;
- θ has no dangling bound variable, so it mentions neither W nor any entry.

These probes are refused:

- a cell to comp(comp(a, id), id), whose ends are not legs;
- θ := id(W), which mentions W.

**A-2 (nit).** A leg's **target** is not checked. Last{(W)(c : W → W)(x : W → A)(y : W → B)(f : y → x ; F)} is admitted as an arrow cone, even though c makes it coinductive. Every former over it is then refused by a type check:

- Lam: "k has type V → V, expected V → Co(F)";
- η: "(lift): at entry 2 … expected V → V".

So nothing is mishandled into acceptance. But the signature should not be read as a cone at all, and the two refusal messages disagree about what the leg's type is. `cone_legs` for discrete cones has the same gap. Fix: refuse leg targets that have dangling bound variables.

## 5. Vignette 78's controls

| Control | Refused because |
|---|---|
| β at an arrow in the reverse direction | a type mismatch between the two directions |
| Λ with no arrow component | "a structure has 3 terms, the signature 4 entries" |
| an arrow component in the wrong direction | "at entry 4, c has type comp(a, F) → b, expected b → comp(a, F)" |

Each fails for the reason it names.
