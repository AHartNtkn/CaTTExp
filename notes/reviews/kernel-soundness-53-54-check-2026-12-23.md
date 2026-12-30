# Check of `kernel-soundness.md` §§53–54: projection heads, and C as a model of the whole kernel

*2026-12-23, thread "Verify the repaired inner interchange proof". Ledger S92, S95, E31. By hand, at argument level. Gepner–Heine arXiv:2607.18418v1 was read at Defs. 2.2.3, 3.2.2–3.2.13, Cor. 3.2.11, Prop. 3.2.12 and Thm 1.7.1.*

## 1. Verdict

- **§53.2 (C models the whole kernel): the conclusion holds, given (No Inv templates). One argument in it is wrong and is replaced here (§2).** The text argues that a `cocart` tower is genuine in C because the comparison on homs is essentially surjective at every level with genuine witnesses. ℰ → ⊤ has exactly that property and is not an equivalence in C. The right argument uses the adjunction of (CF-1) and is shorter.
- **"Every `inv` has finite evidence" is not literally true** since the uniform (tr-lift) and (GLB). The claim needed is that every derivable `inv` is genuine in C, and that is true (§3).
- **§54 (tr-lift over ⊤): holds,** but because globes detect equivalences in C, not because the evidence is finite (§3).
- **The dropped limits: each had only that limit** (§4). Limits of other kinds stay, and are listed.
- **§53.1 (projection heads): holds with two repairs** (§5). As written, step 2 is circular and does not respect substitution. The rule must also say which evidence the heads carry, which the rule text merged since does.
- **The condition is not in the spec yet.** Spec §3.9 still allows a template that concludes Inv, and a template instance as the member of an `inv` clause. Until it changes, the claim is about a kernel that the spec does not state.

## 2. `cocart` towers in C

**The argument in the text fails.** It says: the comparison map on homs is essentially surjective at every level, with genuinely invertible witnesses. "That is not ℰ → ⊤, where the witnesses are only towers. Such a map is an equivalence after every truncation τ_n."

*Counterexample.* Take ℰ → ⊤ itself. Every cell of ⊤ with a lifted boundary lifts to ℰ, and the witness of essential surjectivity is a cell of the *target*, here an identity of ⊤. So the map is essentially surjective at every level with genuine witnesses. It is not an equivalence in C. The step to τ_n fails because τ_n takes cores of the top homs. For τ_n F to be surjective there, F must *reflect* genuine invertibility: a lift of an invertible cell must be invertible. That is what ℰ → ⊤ lacks, and level-wise surjectivity does not give it.

**Replacement.** Let p : E → X have a `cocart` tower in C whose `inv` entries are genuine.
1. *Level 0 is finite data and gives a genuine equivalence.* (CF-1) is an adjunction ℓ^♮ ⊣ r^♮ between objects of C, with η genuinely invertible, ε^♮ pseudo with genuine naturality cells, and the triangle τ_ℓ. The other triangle is derived. Adjunctions induce equivalences of hom objects, with inverse α ↦ ε^♮ ∘ ℓ^♮α, so no detection level by level is involved. At the identity arrow 1_z as target this says that, for λ : x → y in the image of ℓ^♮,
   Hom_E(y, z) → Hom_E(x, z) ×_{Hom_X(px, pz)} Hom_X(py, pz)
   is an equivalence of C. So λ is cocartesian in the sense of Gepner–Heine Def. 3.2.2 (1). Their Cor. 3.2.11 is this statement: p is a 1-cocartesian fibration iff the map from Fun(D¹, E) to the comma has a fully faithful left adjoint.
2. *Each further level is the same statement for the hom maps,* by (CF-hom), with (CF-wh) for the condition on whiskering.
3. *The infinite height is in the definition.* For n = ∞, Def. 3.2.6 asks for a cocartesian lift of every k-cell, for each finite k. Level k uses k levels of the tower. By Prop. 3.2.12 the hom form and the lifting form agree at each finite n, hence at all of them. Nothing is concluded "at infinity".
4. *The model is the right one.* Their ∞Cat is the limit of the nCat along the core functors (Def. 2.2.3). That is the inductive notion, C before univalence. C is the full subcategory of univalent objects, and the equivalences and pullbacks used above are the same there.

So **a `cocart` tower in C with genuine `inv` entries is a genuine cocartesian fibration,** by the definition in the source. (FIB-tr) and DESC read exactly that. `cart` is the dual.

*Where the genuine entries matter.* If η were invertible only by a tower, step 1 would give an equivalence only in D. So (No Inv templates) is used at every level, and nothing more is needed.

*Citation.* In v1 of 2607.18418, Def. 3.2.3 is about cells. Fibrations are Defs. 3.2.6 and 3.2.9. Spec §9.2 cites Def. 3.2.3 for the fibration. The variance the spec states agrees with Def. 3.2.9: if p^co is anticocartesian then Hom_p^op is, so Hom_p is cartesian.

## 3. Towers that conclude `inv` and are harmless

§53.2 says that under the condition every `inv` has finite evidence, by §38.7's list of tower sources. That list is older than two rules which conclude `inv` from infinitely many premises:
- **(tr-lift) at a distinguished cell.** The filler is `inv`, and the premise is a `dist` tower, possibly given by a cyclic certificate;
- **(GLB),** whose premise is a family over the globes 𝔻 → ℕ. (In the finite form (GLB-Σ) too, the premise is about cells of W of every dimension.)

Also, evidence that a variable stands for need not be a finite term. So the induction should run over derivations, with this statement:

> **(Gen_C).** Every derivable `t inv` is interpreted in C by a genuinely invertible cell. Every fibration mark is interpreted by a tower whose `inv` entries are genuine.

*The two kinds of tower.*
- *A tower of inverse data for one cell.* Each level asks for inverses of the witnesses of the level before. No level is ever genuine by itself. This is ℰ, and (No Inv templates) excludes it.
- *A tower over the cells of a parameter object W.* Each level holds cells that are already genuine. This is `dist`, and (GLB).

**Lemma [argued].** Let θ : f ⇒ g be a lax cell between maps W → E in C, all of whose components, at points and at cells of every dimension, are genuinely invertible. Then θ is invertible.
*Proof.* θ is a map W ⊗ D¹ → E, and it is invertible iff it factors through W ⊗ D¹ → W. Both sides preserve colimits in W, and W is a colimit of globes, so it is enough that θ factors at W = Dⁿ, for each n. The map Dⁿ ⊗ D¹ → Dⁿ is the localisation at the atoms x ⊗ τ (the atom criterion F4, in the form for C below), and these are finitely many. θ inverts them, by hypothesis. Factoring through a localisation is a property, so the factorisations glue. ∎

*The atom criterion in C.* F4 of `marks-soundness.md` is stated and proved for coinductive equivalences only (`conjectures/answered/lax-functor-invertibility-2026-12-14.md`), and §12.4 there says that the C-side proofs do not use it. The rules (tr-lift), (GLB) and (MIX-intro) do need it. I went through the answer's proof, and it holds in C with these readings:
- its §1: q₁ : D¹ → D⁰ is the localisation at a genuinely invertible arrow. This is univalence of C (F1⁻);
- its §2.1, §2.3, §§4–6: formal in any presentable ∞-category in which preserving functors preserve invertible cells;
- its §2.2 (suspension): a cell of Z(a, b) is genuinely invertible iff it is so in Z, and homs of univalent objects are univalent;
- its §3: Campion's suspension formula is proved in the flagged theory, and passes to C along a colimit-preserving strong monoidal completion (Cor. 3.15 with R = 0), as in `marks-soundness.md` F3_C.
So **F4 holds in C with genuine invertibility** [argued here].

So (tr-lift) is sound in C. At distinguished χ, the filler v has invertible components, because two cocartesian lifts of one cell are compared, and so has every naturality cell, one level up in the hom fibration. The Lemma applies. Over ⊤ this is the assumption that §54 discusses. §54 says instead that the inverse is built as a lax transformation whose "naturality is again given by evidence". That construction goes on through all dimensions, which is the pattern that fails for ℰ, so it does not prove the statement by itself.

**(Gen_C) by induction on derivations.** Row (I) rules: functors preserve equivalences. inv-intro: the bi-inverse lemma. Projection onto an `inv` clause of a certificate instance: the member is `plain`, so it was derived earlier, and it is genuine by the induction hypothesis and substitution. Projection from a variable: by the interpretation of contexts. (tr-lift), (GLB): the Lemma. (PROP) and property certificates: their `inv` members are `plain`, and a path between two towers is a compatible family of paths, one for each level, so nothing is concluded at infinity.

*User schemes.* A cyclic P of coinductive inverse data can still mark a variable, and C interprets that variable by ℰ's tower. I looked for a rule that would read it as an equivalence and found none. Projections give cells with P-marks. (S-conj) moves the tower along a genuine path. FULL needs a property certificate for P, whose ζᵢ need `inv` evidence that is genuine at ℰ's tower too, so none exists if the rules used are sound. INIT refuses user schemes (`archive/fixed-marks-kernel.md` §2). An entailment into Inv is excluded. The recursive built-in marks are only `cocart`, `cart`, `dist`, `dist-pres` and `cc`. The clauses of `ps`, `mix`, `grpd_k`, `trunc n` and `linv` do not refer back to those marks, so a certificate for them has no cycle.

## 4. Each rule whose limit is dropped

The question is whether the tower sources were the only limit in C.

| Rule | Why it is sound in C at genuine `inv` | What else it rests on, and keeps |
|---|---|---|
| (S-conj), every P | an `inv` cylinder is a path in the space of cells (F1_C) | nothing further |
| (CYL-ind) | the same. At object entries it is univalence, so C must be the univalent objects | the scan (no gap mark, no bare atom), compared entries at user schemes, (Core), Theorem R |
| (S-∀-nat) | an instance of (CYL-ind) | natural reading of ∀-clauses. Its R1 is now automatic |
| (INV⇒PS), (FULL-mark) with `ps by inv(e)` | Lemma 2.1 with F1_C, F3_C | nothing further |
| (GRPD-intro), (GRPD-intro-rel), (MIX-intro), target, (TRUNC-intro) | the marked cells are genuine, F1⁻ (PR 2426), and F4 in C (§3) for the two-sided form | A4 for the k-core inputs |
| (OBJ-gap), k ≥ 3 | ε_C is genuine | F4_C (Campion's exponential ideal) |
| DESC₀, DESC_{k+1}, (DESC-cc), (LOC-fib) | θ, κ_v and the cocone cells are genuine, and `cocart` is genuine by §2 | A8 (descent theorems), the vertical cotensor lemma |
| INIT, BREP legs, marked limits and colimits at `inv` entries | the recursor sends a marked generator to an equivalence, and a localisation has the universal property for those | A7. The question of BREP-cone between models with tower components no longer arises |
| (FULL-uni), (LIFT-inv) and (LAM-inv) at FULL | a lift of a genuine cell lies in the full sub-object | A9 for (E_FULL) |
| (GB-cut) at (×-out), marked evaluation | the failure came from (MIX-intro) and (INV⇒PS) | nothing further |
| (EQ-pt) | a lemma, from the rules above | nothing further |
| (SUB-cons), (SUB-uni) | not in the kernel | – |

So **every scope "without the tower sources" can go. The other assumptions of §51 (A3, A4, A7–A10) stay for C,** and dropping the scope must not be read as removing them. Theorem 9.5′ is stated for D and the marked gluing only. Its scope line can now include C.

## 5. S92: the projection heads

**H1. Step 2 is circular as written, and it does not respect substitution.** Step 2 interprets πᵢ(t; e) as the transport along the displayed part of κ_e. But κ_e is a cylinder that *starts* at the heads πᵢ, so its displayed part presupposes theirs. There is a second problem. πᵢ(t; x), at an evidence variable x, is interpreted as the projection of the tower that x stands for. If ⟦e⟧ is the recipe's tower and ⟦πᵢ(t; e)⟧ is something transported, then ⟦πᵢ(t; x)[e/x]⟧ and ⟦πᵢ(t; e)⟧ differ.

*Repair: put the choice into the evidence.* Let B be the object of pairs (T, κ), with T a Q-tower over t and κ a path from T to the recipe's tower. It is a based path space, so it is contractible on both sides of Gl, and its comparison map s is a right map between contractible objects. The syntax gives a point of 𝓛N(B): the heads with κ_e. Choose a displayed point over it. The choices form a contractible space. Define ⟦e⟧ to be its tower and ⟦κ_e⟧ its path, and let ⟦πᵢ(t; e)⟧ be the i-th projection of ⟦e⟧, as at a variable. Then substitution of evidence is strict by definition, and nothing is circular. In C and D take the recipe's tower and the constant path. This is still §46.3 steps 1–4 at c := 1_t, and step 3 for property schemes is the same with a certificate's path in place of κ_e.

**H2. The rule must say which evidence the heads carry.** The clause cells s_i come with members m_i. At a proof-relevant clause mark, for example "η carrying P" in a cyclic P, the next projections are taken from the evidence on the *head* πᵢ. If that evidence is not related to m_i, nothing joins the projections at depth 2 to the recipe, and the point of 𝓛N(B) in H1 does not exist. *Repair:* the evidence on πᵢ(t; e) is m_i moved back along κ_e by (S-conj). Then the comparison at depth 2 is the same rule at that evidence, and so on at each depth. For `inv` clauses §53.1 item 4 says this already.
*Met by the rule as now written.* `archive/s92-projection-rule.md` (PR 2523, merged while this check was being written) has a comparison q_i : proj_i(t; e) ≈ m_i at every clause mark in (S-proj-cmp). That is H2.

**H3, on §2 of `archive/s92-projection-rule.md`.** At a property scheme it takes the comparison of the heads with the recipe from the certificate for ≈_Q at (e_π, e). This works only if the generic context of the certificate has the *clause cells as variables*, with marks on them. Then the instance at the heads and at the recipe's cells is a cylinder between those two. If instead the generic pair is two *evidence variables* and the cylinder runs between their projections, the instance at (e_π, e) runs from πᵢ(t; e_π) to πᵢ(t; e). Both are heads, and the recipe's cells do not occur. Spec §3.9 says "the doubled context, with generic evidence e and e′", which can be read either way. The certificates that exist (Inv in that note, `cocart` in `property-certificates.md` §4.1) are written on cells, so they are fine. *Repair:* one sentence in §3.9: Δ_P is the telescope of the base cell, the clause cells and their marks. The rest of that note I did not check.

The other steps hold. Item 1: κ_e's `inv` evidence is primitive to its rule, so κ_e ∈ D. Items 4 and 5 follow with H1. Item 6 needs H1.

## 6. §54, the four restored conditions

F1, F2, F3 and F5 are read correctly: in each case the cited proof used the condition. T1, T2 and the derivation of (tr-cc) are as I stated them in `detection-rules-check-2026-12-23.md`.

## 7. What is left

| Item | Owner |
|---|---|
| Put (No Inv templates) into spec §3.9 and the kernel sheet. Then remove the scope sentences in spec §§3.2 ((EQ-pt)), 3.9 (twice), 6.9 and 9.2 | "Find unbiased rules for the kernel" (S95) |
| H3: the wording of Δ_P in spec §3.9, with the projection rule. H2 is met by (S-proj-cmp) | "Settle the kernel mark judgment" (S92, rule side) |
| §§2, 3 and H1 are applied to `kernel-soundness.md` §§53–54 with this review. Second reading | "Prove the whole kernel sound" |
| Fibration citation: Defs. 3.2.6 and 3.2.9 in place of 3.2.3 in spec §9.2 | applied with this review |
