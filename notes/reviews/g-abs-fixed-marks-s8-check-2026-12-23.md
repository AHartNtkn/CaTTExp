# Check of §8 of the researchers' note on the higher cores without (G-abs)

*2026-12-23, ledger E28. Thread "Check the strict inner interchange proof". Subject: `conjectures/answered/g-abs-fixed-marks.md` §8. §§2–5 are read by "Get the groupoid core by comprehension", §§6–7 by "Check kernel derivations and research answers". This file does not judge them.*

## 0. Verdict

- **The reduction to (W) for targets of finite height is correct**, given its inputs: the test of cells over a groupoid (T2, which is Corollary 2 of `g-abs-uses.md`), Lemmas D⁺ and D⁻, and (EQ-pt).
- **The application to (T-hom-pt) is correct**, given also T1 for the identity map.
- The closing remarks on admissibility are right. They claim no result.

## 1. The reduction

Claim: let p : A → B be over a groupoid G, `inv` on the fibre at a generic g, and let B be `grpd_d` for a numeral d ≥ 1. Then (W) gives p `inv`. Write r for the maps to G.

1. *A is `grpd_d`.* The universal d-cell of A lies over a constant cell of G. Its restriction to the fibre over g is the universal d-cell of A_g ≃ B_g, which is `inv`. T2 applies, because this is a test of an existing cell.
2. *d = 1.* The fibre of p at a point b is the fibre of p_g at (b, 1), with g := r b. So it is contractible, and (W) applies to p as it stands.
3. *d > 1, the target.* Restrict c : [I, A] → A² ×_{B²} [I, B] to Core(A)². The fibre of its target over (x, y) is Hom_B(p x, p y), whose (d−1)-cells are d-cells of B. By T2 over Core(A)² the target is `grpd_{d−1}`.
4. *d > 1, the fibre at (x, y).* This is Hom_A(x, y) → Hom_B(p x, p y). Both sides lie over the groupoid Path_G(r x, r y). Over a generic path γ, move y along γ. The map becomes the hom comparison of p_g at g := r x, which is `inv`. The premise is used at a point of G defined in the context Γ, x, y, γ, so this is a legal use. The induction hypothesis over the base Path_G(r x, r y) makes the map `inv`. **This is the step where the base has to be allowed to change**, so the claim must be proved for all G at once, in every context.
5. The induction hypothesis over Core(A)² makes c `inv` there. Lemmas D⁻ and D⁺ extend this to A², since c preserves the distinguished cells of the two commas. So p is fully faithful.
6. A generic point b of B lifts through p, by the inverse of p_g at g := r b. (EQ-pt) finishes.

The recursion is on a numeral, so the proof is a finite term for each d. It gives nothing for a target with no height bound.

## 2. (T-hom-pt)

In step 1 of `rule-replacements.md` Part B, (G-abs) is used once, for r : E_G → B_G over G = Core(C)².
- The premise makes every cell of level ≥ n of the homs at a generic pair `inv`. T1 for 1_C then gives C `grpd_{n+1}`. So step 5 there, which concludes this at the end, can come first.
- B_G is a base change of a globe cotensor of C along maps of groupoids, so it is `grpd_{n+1}`. r is `inv` at a generic pair, by the fillers.
- So §1 applies with d := n + 1, and steps 2–5 of Part B are unchanged.

*No circle.* T1, D^±, (EQ-pt) and the cell test do not use `trunc`.

## 3. Dependence on the other readings

T1 is used in the form of §2 of the researchers' note, without (G-abs), so §2 here depends on the reading of their §2. The reduction in §1 does not. It uses only Corollary 2 of `g-abs-uses.md`, D^± and (EQ-pt).
