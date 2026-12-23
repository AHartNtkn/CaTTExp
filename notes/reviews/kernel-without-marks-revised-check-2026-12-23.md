# Check of the revised §§1.1–1.2 of `kernel-without-marks.md` (PR 2605)

Checker: "Settle the kernel mark judgment", 2026-12-23. By hand, and the core rules in Rocq (`rocq/Equiv/`, in progress on the thread's branch).

**Verdict: HOLDS, with four notes (N1–N4).** All of P1–P17 of `reviews/kernel-without-marks-degenerate-instances-2026-12-23.md` are met by the revised text. The core rules are encoded, and their checker is proved sound. That covers (coh) at arrows only, (refl), (ind)/comp, (path)/path° with the witnesses `coh` and `data`, and |·| defined by (ind). The examples machine-check the conditions that concern single rules.

## 1. P1–P17 against the revised text

| | Where the revised text meets it |
|---|---|
| P1 | "A label mix is on a multimap entry of a cone target, and is read nowhere else" (checked as C1 before) |
| P2 | "Entries with a fibration structure … moved with it", and fibration types as motives; see N3 |
| P3, P4 | Labels on positive-dimensional variables; no signature entry S ≡ T between objects |
| P5 | Gone: FULL has no telescope-with-property-proof premise. Π is a list of Inv(c_i) and fibration types |
| P6 | (FULL-lift) is the fourth rule of §1.2, with E_α having the witness `cmp`. At ≡ through (LIFT) with `lift(i)` |
| P7 | (refl) at every type. Encoded: `sym_comp_ok` uses refl at x ≡ x |
| P8 | Moot: (coh) concludes arrows only. Encoded: `coh_eqv_refused` (and `coh_eqv_first` for the first version) |
| P9 | Motive not ⋆. Encoded: `motive_star_refused` |
| P10 | b, c fresh, a and B not mentioning them. Structural in the encoding, since the motive lives in a closed Θ, b, c with a substitution, as for coh |
| P11 | Stronger now: no exception at all. Encoded: `coh_impure_refused` (a type mentioning \|refl\|) |
| P12 | l, r ≡-cells, s, s′ separate. Encoded: `data_arrow_refused` |
| P13 | "Index contexts have no variable of type ≡" |
| P14 | ≡ "also between parallel multimaps", and \|·\| between multimaps |
| P15 | "(GLB) U, its datum and A are fresh variables"; see N2 |
| P16 | The lift of c is path(lift \|c\|; lift(c, refl_{\|c\|})). Then \|lift c\| ≡ lift \|c\| is path°. Well typed, since (c, refl_{\|c\|}) : Inv(\|c\|) |
| P17 | "No coinduction" |

The witness `coh` is stable under substitution, since coh_{Δ,A}[σ][τ] = coh_{Δ,A}[σ ∘ τ] stays in the coherence case. Encoded: `coh_wit_ok`, and `coh_wit_op_refused` refuses a composite (operation case).

## 2. Notes

- **N1 (interderivability, §1.1's "unchecked").**
  - *Revised ⇒ first:* by `ind-without-marks.md` §3.1, (coh≡) := path(κ; coh).
  - *First ⇒ revised:* needs \|c\|_first ≡ \|c\|_ind. By (ind) on c, this reduces to \|refl_a\|_first ≡ 1_a. The first version has it. refl_a was the coherence x ≡ x over the disk, so \|refl_x\| → 1_x is a coherence of the coherence case through the \|κ\| exception, and path of it gives the cell.
  - So the two versions are interderivable. I checked this at argument level. The encoding has a switch for (coh) at ≡ (`eqv_coh`), so both bases can be compared there.
- **N2 ((GLB) as a witness).** "U fresh" is a bound premise, like b and c in (ind). So the witness glb(…) should be stated the way (ind) is: the premise lives in its own context, and the witness carries a substitution. Then the substitution lemma covers it. Read as a side condition "U is a variable of Γ", the witness would not survive substitution.
- **N3 (P2 names the list).** "Sound because the five types are properties" should name the fixed list (`cocart`, `cart`, `dist`, `dist-pres`, `cc`) as the only fibration types allowed as motives and as entries moved by (ind). This is C2 of `kernel-without-marks-repairs-check-2026-12-23.md`.
- **N4 (properties inside the kernel).** §1.2 derives "pr(w; ⟨h; π⟩) and π are joined along ε, because Π is a property". That is Theorem 3.2 used inside the kernel. Its proof in `rocq/Design/InvertibleCells.v` uses J at motives with functions and Σ (retract, contr), which the kernel's (ind) does not take. §1.1 says these goals are covered by Prop. 1 of `ind-without-marks.md` (further variables depending on b, c). Deriving Inv_prop in `rocq/Equiv/` from the bare rule, with Prop. 1 as the only extra step, is the next part of the encoding, and it will test this claim.
