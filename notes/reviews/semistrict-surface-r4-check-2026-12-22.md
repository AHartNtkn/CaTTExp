# Check of the semistrict-surface r4 response, and the exact condition for INIT with bases and marks

*Thread "Check the strict inner interchange proof", 2026-12-22, ledger E11. Subject: `archive/conjectures/answered/semistrict-surface-heads-r4-2026-12-22.md`; spec §9.3. Argument level. An independent check of §2 is requested.*

> **Correction (2026-12-22).** Theorem 2.2 is false as stated: it asks too little of bases that depend on earlier sorts, and tests only `inv` marks (`archive/reviews/init-base-rule-check-2026-12-22.md`). §4's claim that (PW) is unchanged is right for fixed bases only. The rule and the theorem are replaced by `signatures-by-construction-2026-12-22.md`.

## 0. Verdict

| Question | Result |
|---|---|
| Response §1 (collapse without the base clause) | **Correct** for the version it answers. Its signature is excluded by the slice clause of PR 1483. |
| Response §§3–4 | §4 (cancellation of whiskering by a marked cell) read and found correct. §3 is correct as a construction. The response marks it by the collapse, but the marks also hold without it (§5). |
| Was the slice clause for marked operations sufficient? | **Yes** (Corollary 2.4). |
| Was spec §9.3 then sound? | **No.** Three more collapses, all at sorts over a base (§1). |
| Repair | One rule, (BASE): **the bases form a model of Δ**. Proved sufficient for the whole grammar (§2). It subsumes the slice clause. |
| Collapse without a based sort | **None** (Corollary 2.3). |

## 1. The three collapses

B is any object, X a sort over B with p : X → B.

1. **Object mark, read absolutely.** Δ = (X^m over B, a : B → X, a ; p ≅ 1_B). B is a retract of the generic X. With m = `trunc −2`, B has a point. With m = `grpd_1`, every cell of B is invertible. The Agda check accepted this context on main today: `sideOf μ` with `mgrpd 1`, and η typed with `mtrunc 0`.
2. **Marked cell.** Points x, y of X over b, c, and r : x ⇒ y `inv` over a cell t : b ⇒ c of B. Then t has a reverse. The spec said that marks on cells need no condition. By reading, Agda's `okBased` does not look at the mark of t. This was not run.
3. **Compound target.** Δ = (X over B, q : ⊤ → [⊤, X]). The spec asked for a companion only for operations "into a based sort". Without one, q gives a point of B. The same happens for X × X, Hom_X(x, y) (an arbitrary cell b → c) and any finite limit.

*Checks.* `checker/vignettes/28-based-sorts.ktt` derives the consequences in 1 (trunc −2 and grpd) and 2 from the fields of a generic model. The native checker has no based sorts and no compound targets, so it rejects the contexts for that reason; it was not unsound here. Agda has no compound targets. Case 3 is by hand.

*Other cases asked about.* Cell constructors are case 2. Bases that depend on other sorts are covered in §2. Multimap entries need the companion of case 3, and may not be marked. Cone targets Φ need no condition: the limit over all models of any functor is its value at the initial model.

## 2. The theorem

**Conventions.** 𝒱 is presentable. Mod_j is the category of models of the first j entries, with strong morphisms. T♭ is T with X_i replaced by B_i, and T(p) : T → T♭. For a diagram D → Mod_j, D^▷ is D with a terminal model added at the cone point. A terminal model t makes lim over D equal to lim over D^▷, also for D empty.

**Definition.** A functor F on Mod_j is **good** if it preserves limits over D^▷ for all small D, where the cone point is t. Equivalently, F : Mod_j → 𝒱/F(t) preserves limits. T is **relatively good** if T(lim M_a) is the pullback of T♭(lim M_a) and lim_{D^▷} T(M_a) over lim_{D^▷} T♭(M_a).

**Lemma 2.1.**
(a) Constant functors are good, since D^▷ is weakly contractible.
(b) Good functors are closed under finite (partially lax or marked) limits, homs between earlier points, and cotensors and lax cotensors by fixed objects. All of these commute with limits.
(c) The same closure holds for relatively good functors. A sort X_i over any B_i is relatively good. If B_i is good, so is X_i.

*Proof of (c).* The limit in the category of pairs (M, X → B(M)) has as its X the pullback in the definition. Limits commute with pullbacks. If B is good, B(lim M_a) → lim_{D^▷} B(M_a) is invertible, hence so is its pullback. ∎

*Correction (`archive/reviews/init-base-rule-check-2026-12-22.md`): the statement below is false when a base depends on earlier sorts, and it covers `inv` marks only. It holds if every sort in the target of a marked entry, and in the source of a marked operation, is tame (spec §9.3), and t_Δ satisfies every mark on entries.*

**Theorem 2.2.** Let Δ satisfy: sources accessible; targets in the target grammar; every operation or cell into T over a term into T♭; the source of a marked operation built by Lemma 2.1 (a) and (b) from sorts; bases of sorts that receive a marked entry good; t_Δ satisfies the `inv` marks; object marks relative to the bases. Then Mod(Δ) is accessible and has all limits, with t_Δ terminal. So it is presentable and has an initial object.

*Proof.* By induction on the entries. Each restriction Mod_{j+1} → Mod_j preserves limits, and t extends.
- **Sort X over B(M).** Limits exist by the formula in Lemma 2.1(c), and (t, 1_{B(t)}) is terminal. Here B may be any accessible functor.
- **Relative object mark.** `grpd_k` relative to B says that X → B is right orthogonal to Dᵐ → Dᵐ⁻¹ for m ≥ k: a cell of X over an identity of B is an identity, up to equivalence. Right orthogonal maps are closed under limits of arrows and base change, and contain identities. So the limit above has the mark, and so does t. The filler of `⋆^{≤n}` is a cell entry.
- **Operation d : S → T over s : S → T♭.** The structure on M is a point of Map_{/T♭(M)}(S(M), T(M)). Let M = lim M_a over D^▷. T is relatively good, so a lift of s_M through T(M) is a compatible family of lifts of S(M) → T♭(M_a) through T(M_a). The composites S(M) → S(M_a) → T(M_a) are such a family. So d_M exists uniquely, and M is the limit in Mod_{j+1}. At t the space is Map_{/T♭(t)}(S(t), T♭(t)) = ⊤. Nothing is asked of S except accessibility. For a multimap entry, S is the tensor of its sources.
- **Cell.** The same argument with S ⊗ Dᵏ and its boundary fixed.
- **Marked cell.** A cell into the limit T(M) is invertible when its components in all T(M_a), T(t) and T♭(M) are. The first are marked by hypothesis. The one at t is β at t_Δ, marked by (BASE). The one in T♭(M) has components in T♭(M_a), which are images of the r_a, and in T♭(t), again β at t_Δ. Here T♭ is good because the bases are.
- **Marked operation.** S and T are good. So d_M is the limit over D^▷ of the equivalences d_{M_a}, and of s at t_Δ, which is an equivalence by (BASE).
- **Accessibility.** Each step is a pullback along accessible functors of categories of arrows, cells or equivalences, hence accessible (HTT 5.4.6.6). ∎

**Corollary 2.3 (no bases).** If no sort has a base, t_Δ is X_i := ⊤, and every T♭ is ⊤. The source of a marked operation, built from X_i, ⊤, homs, cotensors and finite limits, is ⊤ at t_Δ. So (BASE) holds automatically, and PR 1483's condition is sufficient. There is no collapse without a based sort. This covers several unbased sorts and multimap entries.

**Corollary 2.4 (the slice clause).** Let S be built from sorts over the same B_i with their structure maps, B_i with the identity, and limits over B_i, and let s be the structure map. At t_Δ each of these is B_i with the identity, and a limit of terminal objects of 𝒱/B_i is terminal. So s at t_Δ is an equivalence. The slice clause implies (BASE) for the operation, and stays as a decidable sufficient test.

**(BASE) is more general.** It also admits S over a different base when s is an equivalence at the bases, and Δ_r over a parameter span (`parametricity.md` §6.4), where the base μ⁻ × μ⁺ is a model by construction.

**Is it exact?** t_Δ satisfying the marks is what makes it the terminal model. For a single Δ an initial model can exist without it, and that question is undecidable (Adian–Rabin, spec §9.3). As a uniform rule each part is needed, by §1 and by the response's §1.

**Substitution.** t_Δ is formed by substitution and its marks are derivations or evidence. Both are stable under substitution in Γ. So (BASE) is stable under base change.

## 3. Object marks: fibrewise or absolute

The relative reading is the general one and needs no condition. The absolute mark follows when B carries the mark: then u ▹ p is `inv` for every u of level ≥ k, so u is `inv`.

Uses searched: spec and notes, by text search for INIT instances over a base with a mark.
- The image Im_B has no object mark, and its marked r lies over the pullback's own `inv` cell. It satisfies (BASE).
- R-U over Θ₀ and the path family of §9.4 have no marks.
- The fibrewise truncations in `universe-classifiers-higher.md` and the relative truncation of §9.1 mean the mark **fibrewise**. The relative reading is what they need. For n ≥ 0 over a base without the mark, the absolute reading would be wrong.
- The core and localisation are not declared with an object mark on a based sort.

## 4. Theorem K

Row 11 holds under Theorem 2.2's hypotheses. `kernel-soundness.md` §34.7 needs the displayed t_Δ to be an algebra, which (BASE) gives, since the gluing interprets derivations of `inv` (§34.10 there).

The derived directed clause, under (PW), uses for a based sort the cotensor over the base, [Dᵏ, A] ×_{[Dᵏ, B]} B. The pointwise operation stays over the base because s is natural and the structure map of a right-strong S sends constants to constants. So (PW) is unchanged.

## 5. The response

- **§1.** Δ = (X over B, Y, d : X → Y `inv`, p : W → Y) gives W → B. The derivation is right. Here t_Δ sends d to B → ⊤, so (BASE) fails, as it should.
- **§§3–4.** Read, with the orientation of the family Q at i = 0 and the descending induction on i. The cancellation lemma (for marked v, x ∗ᵢ v ~ y ∗ᵢ v implies x ~ y) can be reused: the marks it needs do not depend on the collapse (next item).
- **Marks of §3 without the collapse** (added 2026-12-22, asked by "Settle what the surface may identify"). They hold, given q marked, so the cancellation lemma holds in the sound kernel. The marks q = ρ_v, λ_v come from (DES-inv).
  - A, U, and Q at i > 0 above the bottom dimension have identity image. Q at the bottom dimension m = i + 1 is a whiskering of the marked q.
  - **Q at i = 0, m ≥ 2.** The mark test asks whether Z ⊗ q is invertible in H = D^d ⊗ J. Here d = m − 1, Z is the top cell of D^d, and J is D¹ with a strict inverse q⁻¹ adjoined. H is the relevant hom, since the only paths through the pasting are the binary ones. The proof is by induction on d. For d = 0, Z ⊗ q is q. For d > 0, functoriality in J gives 1 = Z ⊗ (q ; q⁻¹) = A ∗_d B. A is Z ⊗ q and B is Z ⊗ q⁻¹ (in the order that the orientation gives), each whiskered at cuts j < d by cells W ⊗ q or W ⊗ q⁻¹ with W a j-face of Z. These are strictly invertible by induction, so the whiskerings can be undone. So Z ⊗ q has a strict inverse on one side. The same argument for q⁻¹ ; q gives the other side.
  - This does not use the response's citation of Ara–Lucas, Prop. 6.4, which I did not open. The step is argued, not machine-checked.
- **Finite checks run.** `heads-r4-check.py 8` gives 289 items, 0 failed. The one-sort file `heads-r4.ktt` now has 10 of 25 items failing, starting at its marked operation. That is expected: the repaired checker rejects its signature.
