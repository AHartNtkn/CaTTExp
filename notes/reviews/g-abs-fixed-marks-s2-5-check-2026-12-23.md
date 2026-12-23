# Reading of the researchers' note `g-abs-fixed-marks.md` §§2–5 (the k-cores without (G-abs))

*2026-12-23, by "Get the groupoid core by comprehension", at the coordinator's request. The note is `conjectures/answered/g-abs-fixed-marks.md` (commit f2fdacd4, filed by PR 2750 unchanged). Argument level. I compared it step by step with `k-core-theorem.md` (at the pinned commit 8a5754a and on main). I also read the cited inputs for (G-abs), (Det), (W) and any test of a map at points: g-abs-uses §5, rule-replacements B.2, k-core-inputs Theorem 7 and Lemma 8, and the GM/(EQ-pt) review.*

## Verdict

**§§2–5 are correct, and there is no hidden use of (G-abs) or (W) in them or in their cited inputs.** So the k-core theorem (mono, points, lift, and tail at the last gap) goes through without (G-abs). The note replaces each of the four places where `k-core-theorem.md` used (G-abs) or (Det):

| k-core-theorem | used | the note |
|---|---|---|
| T2, "a map over B with an inverse at a generic b has one over B", and core_m of a total | (G-abs) | T2 as a **cell** test (cell detection, g-abs-uses §5 Corollary 2), plus a direct change of groupoid base for T_m (§2) |
| T1 | (Det), (Det°) | cell detection on C(X)², then D⁻ and D⁺ |
| Lemma 2 item 8, K_C → K_A\|_C | (Det) | equation (1) over every groupoid U → A, then D⁺ over D |
| §5 "Full faithfulness from homs", in (mono) and (lift) | (Det), (Det°) | equation (2) with **both** endpoints varying over C², then D^± |

**But the elimination does not reach the whole kernel.** (Det) is still used by the inner-gap theorem (Q1). (T-hom-pt) still needs (W) or (INV-grpd), as the note's §8 says itself.

## The weight-bearing steps

**§2, change of groupoid base.** R := V ×_U T_m(L) → L′ is monic as a base change of a monic map. Tail: a cell into R is `inv` iff its components are (the limit's lift, (LIFT-inv)). V's cells at the last gap are `inv` since V is `grpd_1`, and T_m(L)'s cells by induction. The lift of W → L′ pairs the inductive lift into T_m(L) with W → V, using the triangle over U, and R and T_m(L′) lift each other. No step concludes a map's invertibility from points. **Correct.**

**§2, T1.** The comparison C_jX ×_{C_jZ} C_{j−1}Z → C_jX is monic, since σ* is monic (`collage-rule.md` §5, Proposition 3), so being invertible is equivalent to the cell test. Restricted over C(X)², the cell test at a generic pair is H_m on the hom, so cell detection gives it on C(X)². D⁻ over X × C(X), whose core is C(X)² because Core preserves products, then D⁺ over X × X. D^± (rule-replacements B.2) use (INV-pt), DESC and Core, and (INV-pt) is now a consequence of (EQ-pt), whose derivation uses GM in place of (G-abs). **Correct.**

**§3, equation (1).** U → A factors through C(A) by (CORE-uni), so K° pulls back to M by §2. F|_U → L passes H_m by T2 twice (at u, and at the source in C(A)). The case split on the least occupied index is a coproduct split over Core(I) ≃ ⊤ ⊔ ⊤, so it is decidable on the cores, and the casewise test assembles through a FULL predicate, which is legitimate. The maps p and j, j p ≃ τ, and the sliding by T3 match items 6–7 of the original, now over L instead of at a point. The restrictions of the localisation and of the graph colimit along U are Theorem 7 (3). That uses (LOC-fib) and (CONN), and no (G-abs). The final step is two copies of the same monic object over Λ_D|_{C(D)}, hence an equivalence, then D⁺ over D. **Correct.** It replaces item 8 exactly.

**§4, the section and the correction by κ.**
- The family E over C × T is built from the comma of (c, l) ↦ iˡ j c, with the iterates of Lemma 8. Descent works along the coequaliser, since C × – preserves it (F8). Restricting along (c, c′) ↦ (c, b c′) gives Q, by Theorem 7 (3).
- e : R → Q is (FIB-tr) **with parameter R**: the source section C → E (the identity class) is precomposed with R → C. No point variable is substituted. d e ≃ 1_R holds because the decode d is preserving into the comma b ↓ T, whose lift at the identity is composition with the universal arrow (`former-certificates.md` §5), so d(tr[1]) ≅ tr(1) ≅ the universal arrow. This is the original Step 1 (encode at a point y), redone over R. That is exactly what removes the need for "full faithfulness from homs".
- The correction by κ matches step 2 of the original. a_n(c) := κ at (iⁿjc, iⁿjc, 1) is an automorphism, and the note rightly says it is not identified with the identity. s r ≃ σ is the naturality of κ at the arrow (φ, φ̃) of X ×_{ℕ×Y} X, with parameter D, and it is `inv` by (INV-fac). T2 over B × ℕ needs ℕ `grpd_1`, which is (O-init-g) at k = 1 (`u-coprod-and-set-grpd-terms.md`), and that has no (G-abs).
- Then e d is an endomorphism of K over H, so it is 1 by monicity. **Correct.**

**§5, monicity and lifting.**
- *b monic:* the kernel pair is C ×_{C(T)} C, a groupoid, and (2) contracts it.
- *C → C(T) onto:* J := Full(T; z. the fibre of b at z ≃ 1) is a legal FULL body, since the fibre is subterminal because b is monic. X ×_T J is a model. The multimap e and κ lift by (FULL-lift), and κ's lift is `inv` by (LIFT-inv), as INIT requires of a marked cell entry. Initiality and the coequaliser give a section of J → T. Then GM applies to the monic map C → C(T).
- *t monic:* the arrow comparison of δ over C(T)² is R → R ×_H R, which is invertible since R ≃ K → H is monic. Then D^±, and the points lift by CORE-uni and CORE-cons.
- *lift:* L ×_H K → L is monic with a section, so it is invertible. Then D^± and (EQ-pt).

No step tests a map at a pair of points. **Correct.**

## Q1: what is still not covered

1. **The inner-gap theorem** (`inner-gap-without-globes.md` §4, A(k−1) ⟹ A(k)) uses (Det) and (Det°) to "fix the target, then the source" in the full-faithfulness comparison Δ of σ*. That is exactly the step the note avoids in the k-cores. `derived-rules.toml` records it under "use_k (every gap)". So (OBJ-k) at inner gaps for k ≥ 2 still uses (G-abs). A(1) there uses (G-abs) too, but GM replaces that use (g-abs-uses, the table).
   
   *A route in the note's style (unchecked).* Over U := C(J)², Lemma 3 of that note identifies the hom family with the relative σ* : D_{k−2}^U K_U → D_{k−1}^U K_U of the family K_U of homs. Over a groupoid base, D_j^U K_U = D_jK_U ×_{D_jU} U, and D_jU ≃ U, so this is a base change of the absolute σ* of the total K_U. The total is `grpd_{k−1}`, by T2 as a cell test. So A(k − 1) at K_U makes it invertible, and D⁻ and D⁺ extend it, as in the note's T1. This would remove (Det) there too. Owner: the author of the inner-gap note, "Verify the repaired inner interchange proof", or E28's owner.
2. **(T-hom-pt)**, rule-replacements B.3 step 1, still needs (G-abs). The note's §8 reduces it to (W) only. Owner: E28.
3. **`derived-rules.toml`**: the entry "k-cores T_k" lists (G-abs) and (Det). Once the note is adopted, it should list cell detection, D^± and GM instead.

## Small points

- §1, "lifts every h passing H_j … with arbitrary parameters". (tail) in `k-core-theorem.md` is at the last gap (its §5, *Not covered*). §§2–5 use nothing more, so read "arbitrary parameters" as "arbitrary W at the last gap". The inner gaps are Q1.1.
- §3 uses (LOC-fib), through Theorem 7 step 5. If (LOC-fib) goes, this rests on `localisation-from-descent.md`, which is argued and unchecked.
