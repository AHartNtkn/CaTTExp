# Check of `wanted-rows-derivations.md` §5: BAut(F) for every groupoid F

*2026-12-23, by "Review the checker's new features", at the coordinator's request. By hand, at argument level. I read §5 only. §§2 and 6 are with "Find unbiased rules for the kernel".*

## 0. Verdict

**§5 holds at argument level, with one gap and one reordering.**
- **The gap** is the same as Q-2 of the quotient check: "from recursion alone" in step 1, and at n = 0. The fix by truncated models covers it. It is written as Lemma S in `descent-and-what-it-gives.md` §3.1, for every stratified signature.
- **The reordering (B-1):** steps 2, 4 and 5 are one joint universal property, not three successive ones.
- **The induction that T_n(x) ≃ Iso(F, E_n(x)) holds.**
- **No coherence is assumed.**
  - The condition "t′ is t ∘ h" is the cell w : t′(–) ≡ t(h –) in the cotensor [F, E_n(x)]. It is built from the evaluation entry and G's fixed action on F.
  - The data (t, h) and (t, t′, h, w) agree because the fibres of T_n(x) → Iso(F, E_n(x)) are contractible, by the claim at n.
  - Every higher cell of G is handled because the glue datum is a cell between maps out of the object T_n × G, as level 1 of (DESC) gives it.
  - So nothing depends on the truncation level of F, as the note says.
- **Two smaller points** follow (B-2, B-3). B-4 is withdrawn.

## 1. The stages (Lemma S)

**The signature is stratified.** Every entry has its target at stage n or n + 1, and its sources at stages ≤ that:
- j, ε and ρ at stage n, from fixed sources;
- i, i_E and i_T from stage n into stage n + 1;
- the evaluation T_n × F → E_n, with its two laws, within stage n;
- g, τ, σ and χ, with sources at stage n and targets at stage n + 1.

So Lemma S applies. Stage n + 1 is the initial model of the entries at n + 1 over the fixed objects of stages ≤ n, and stage 0 is the initial model of (j, ε, ρ, ev, the laws).

**B-1 (the stage is computed jointly).** The entries at stage n + 1 include the evaluation T_{n+1} × F → E_{n+1}. So E_{n+1} has generators ev(t, a) besides ε, i_E and τ, and step 2's "a map out of E′ is (i_E, ε) with τ, so E_{n+1} ≃ E′" is not yet a statement about μ.

The correct statement is that (X′, T′, E′, ev′) is initial for the stage-(n + 1) entries, where:
- X′ is the pushout;
- T′ is glued as in step 3;
- E′ is glued as in step 2;
- ev′ : T′ × F → E′ is the map of step 5, glued from i_E ∘ ev_n on T_n × F and from (h, a) ↦ ε(h a) on G × F, with τ over the overlap.

This works:
- A model map to (X″, T″, E″, ev″) is the map X′ → X″ (pushout) and the map T′ → T″ (steps 3–4, which do not involve E_{n+1}).
- It also needs the map E′ → E″ (step 2), together with an invertible cell between the two maps T′ × F → E″.
- T′ × F is glued from G × F and T_n × F. So that cell is the two laws on the pieces and one 2-cell over the overlap, which is χ.
- There are no ev-generated elements to remove, because ev′ is a map into E′.

At n = 0 the same argument gives X₀ = ⊤, T₀ = G, E₀ = F, with ev₀(ρ h, a) := ε(h a).

## 2. The claim

- *Step 3.* The glue at t is h ↦ the t′ with t′(–) ≡ t(h –). This is the inverse of T_n(x) ≃ Iso(F, E_n(x)) applied to postcomposition with t(–), so it is an equivalence by the claim at n. ✓
- *Step 4.* ✓ The space of (t′, w) over (t, h) is a fibre of T_n(x) → Iso(F, E_n(x)), so it is contractible. So σ's source is equivalent to T_n × G, and a cell between maps out of it is a cell between maps out of T_n × G.
- *Step 6.* ✓
  - On the image of X_n, use i_T, i_E and the law i_T(t)(a) ≡ i_E(t(a)).
  - At the new point, use ρ, ε and the law ρ(h)(a) ≡ ε(h a), with G = Iso(F, F).
  - The locus is monic, and X_{n+1} is a pushout, so it is everything.
- *The induction over ℕ.* "∀x in X_n" is not a quantifier the kernel needs. The claim at n says that two maps of objects over ℕ are invertible at n: T_n → Iso(F, E_n) on totals, and T_n ×_{[F, E_n]} Iso(F, E_n) → T_n. So it is an Inv-locus over ℕ, as in §1 of the note. Say so, here and in `descent-and-what-it-gives.md` §4.10.

## 3. Smaller points

- **B-2 (wording, as Q-1 for quotients).**
  - Every "≡" in the signature is a (CELL) labelled `inv`, because spec §9.3 allows no entry of type ≡.
  - τ, σ and χ are each a cell together with the cell placing it over g_t (or over σ, for χ).
  - w's source is a lax cotensor [⟦D¹⟧, [F, E]] over the pair of maps, which is `lim`.
  - "Groupoid by recursion into the core" can be replaced by the `grpd_1` datum on the sorts (bases ℕ and the groupoid X), as for quotients.
- **B-3 (the classifier, step 3 and step 4).**
  - Step 3's contractibility is the coequaliser argument of `descent-and-what-it-gives.md` §4.10 step 1, with σ at (t, t, 1, refl) in place of the cell g. ✓
  - Step 4: "the locus of a property that holds at j is all of B" is true for the locus ‖j ≡ –‖₋₁, which contains j and is closed under i, since g at ρ(1) joins i(j) to j. It is not true for an arbitrary property that holds at j. State it for that locus, and then use transport for step 5.
- **B-4 (Theorem 4): withdrawn (2026-12-23).** Theorem 4 takes I to be a groupoid, so the entries of Cl, maps W ×_I E → W ×_B El over W, have the source shape (F) over the groupoid I, as the note says. Nothing is missing. Over a non-groupoid I, as in `directed-classifier.md` Theorem 2, the same entries need (F⁺).

## 4. Open

| Item | Owner |
|---|---|
| B-1 to B-3 into §5 (B-4 withdrawn) | "Check the strict inner interchange proof" (author of `wanted-rows-derivations.md`) |
| An independent reading of Lemma S | "Check kernel derivations and research answers" |
