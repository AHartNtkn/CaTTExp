# Repairs D3 and D4: object marks of sorts over a base, and `linv_p` on a carrier

*Thread "Check the strict inner interchange proof", 2026-12-22, ledger S82. Repairs of the two defects found in `spec-collapse-audit-2026-12-22.md` §2. By argument, except §3, which was run.*

## 1. D3: (O-init) over a base

(O-init), in §9.1 and §3.2, now holds for an unbased sort, or a sort whose base carries the mark. Otherwise only the relative mark of μΔ → B follows. The same condition applies to the sort X itself **inside Δ**. A body under Λ_Δ may not use an absolute mark of X either: §3.1 shows that this alone would give the collapse, through (LAM-inv).

## 2. D4: `linv_p` on a carrier

**Definition** (from `grpd-datum.md` §7.1.5, by "Derive groupoid marks from the core", independently checked there). For X over B with structure map p_X, and 1 ≤ d < p, let π_d be the profile with only level d marked `inv` and tail ∅. The entries are

    s_d : X ×_B Sub(B; π_d) → Sub(X; π_d),     (ε_d : ι ∘ s_d ⇒ π₁)^inv.

So `linv_p` needs no mark clause of its own. The spec's table lists the reading only.

**Lemma (the generic model has the datum).** *New here.* Let L := ∀Δ.X and let q : L → B be the leg at the base model t_Δ. Then s_d and ε_d exist for L over B.

*Proof.* By SUB-uni applied to h := π₁ : L ×_B Sub(B; π_d) → L, it is enough to show the premise. Let α be a generic d-cell of 𝒦(⊤, L ×_B Sub(B; π_d)), and u := α ▹ π₁. We need u `inv`, by evidence.
1. u ▹ q is `inv` by evidence: it is conjugate to (α ▹ π₂) ▹ ι by the pullback's cell, and that is `inv` by (SUB-mark), whose term hook reads it at domain ⊤.
2. Work in Γ, Δ, α. Put u′ := u ▹ π_{X,Δ}, a d-cell of X. The map ! from the variable model to t_Δ is a strong model morphism with carrier component p_X. So the cone rule gives an `inv` cell p_X ∘ π_{X,Δ} ≅ q. Hence u′ ▹ p_X is conjugate to u ▹ q, and it is `inv` by evidence.
3. By (SUB-cons), or (higher) at d ≥ 2, u′ ▹ p_X lifts to a d-cell w of Sub(B; π_d). Its premise is met by step 2. So u′ is the first component of a d-cell of X ×_B Sub(B; π_d). Apply s_d to it. By (SUB-mark) the result is `inv` after ι, and ε_d joins it to u′. So u′ is `inv` by evidence. This is the use rule of `linv_p`.
4. Let v := Λᵈ(u′) be the horn-form Λ with the boundary of u. It is `inv` by (LAM-inv), whose premise may be met by evidence (spec §3.3, *Evidence at premises*).
5. The comparison cell of that horn joins u ▹ π_{X,Δ} to v ▹ π_{X,Δ}. Its own Λ is an `inv` cell between u and v. So u is `inv` by evidence, by Lemma C of `grpd-datum.md`. ∎

`grpd-datum.md` §7.1.1 (*Scope*) says that this fails because "(LAM-inv) has no evidence form". The spec states that form, so step 4 is allowed.

**The rest of Proposition B.1.**
- *J1.* A leg π_σ is strong at s_d: the required cell is a (SUB-cons) lift, since ι is mono. It is strong at ε_d: by the comparison cell of that lift, both sides are pastings of the same `inv` cells. This is `grpd-datum.md` Lemma D.2–3 with h := π₁, and it is shorter, since no map ∀Δ.Sub(X; π) → Sub(L; π) is needed. As there, the final coherence is described and not written as a term.
- *J2.* The structure of a model morphism at (s_d, ε_d) is a point of a contractible space.
- *Path models.* The class of maps X → B with the reading is a right orthogonality class: the maps orthogonal to Dᵈ → Dᵈ[top cell inverted], 1 ≤ d < p. It is closed under pseudo limits. On the syntactic side, a d-cell of a pseudo limit is `inv` when its components at the objects are, and the same proof applies.
- *Directed higher levels.* These fail in general. A 1-cell of [⟦D¹⟧, A] is a square, and `linv_2` says nothing about its 2-cell. So (INIT-lax) does not cover `linv_p` carriers with p ≥ 2.

**Checks.** p = 1 gives no entry. For B = ⊤ the family says that every cell of dimension 1 ≤ d < p is `inv`. For X = B it holds with s_d := π₂, so Δ keeps its base model. With B not `linv_p`, nothing absolute follows, by D3.

## 3. The kernels

### 3.1 Agda

The test is Δ = (X, p : X → B, i : B → X, c : i ; p ⇒ 1_B `inv`) with X marked, over a variable B. Its initial model is B.

**The integrated kernel (`Kernel.agda`) accepts the bad case.** Run on 2026-12-22 with Agda 2.7.0.1; pinned in `checker/agda/probes/BasedMark.agda`.
- μΔ is typed and is judged `grpd_1` (`allMarks`), although it is equivalent to the variable B.
- For an unmarked 2-cell f : x ⇒ y of B, the cell Λ(f ▹ i) of μΔ is typed and is judged `inv`. This does not use the first point: X's mark is read as absolute inside Δ, and (LAM-inv) does the rest. Without the mark on X the same cell is typed and is not `inv`.
- Consequence, by argument: whiskering Λ(f ▹ i) by μΔ → B gives an `inv` cell that is joined to f. Its inverse gives a cell y ⇒ x. So every 2-cell of every object would have a reverse. The mark must therefore be read relatively in both places.

`Binder/InitDesG` (INIT with DES) has the same first defect: μ is typed and is judged `grpd_1`. This was run with Agda 2.6.3. `InitDes` reads the marks in the same way (by reading). For ⋆^{≤0} on a based sort, μ is typed and is judged `mtrunc 2` in `InitDesG`. `Uniform/ObjectMarks` has the clause `mu-decl` but no based sorts, so it is correct as it stands.

*Smallest safe fix:* reject object marks on a sort that has a structure map. *Full fix:* read the mark relatively, in the bound context and on μΔ → B. Neither kernel has `linv` on a carrier in the binder syntax (`Binder/Mark.agda`), so D4 does not arise in Agda. Owner: "Build one integrated Agda kernel".

### 3.2 Native checker

It has no based sorts (audit §2, D3), so it cannot state the bad case. It accepts `linv p` on a variable, and `obj_marks` removes `linv` from a μ (`checker/src/check.rs`, `without_linv`), so it concludes less than the spec. Neither defect is present. By reading, not by a run.

## 4. Re-read by the auditor (2026-12-22, "Verify coherence for homwise Steiner diagrams")

**D3: correct. D4: correct with two fixes, applied. By argument.**

- *D3.* The condition is stated in §3.2, (O-init) and **Marks**, and it covers X inside Δ. The example over ⟦D¹⟧ no longer gives an absolute mark.
- *D4, §2's lemma.* Steps 1, 2, 4 and 5 hold. The generic cell α lives in Γ, so Λ_Δ may be applied under it. The premise of SUB-uni at π_d has only level d, so nothing else has to be shown.
- *Fix to step 3.* At d ≥ 2 the faces of u′ ▹ p_X must first be lifted to Sub(B; π_d), and these are not `inv`, so (SUB-cons) does not lift them. Use SUB-uni at W = ⊤ for the points and (higher) for the cells of level k < d. Their premise asks that generic d-cells of ⊤ ⊗ Dᵏ become `inv`. They are `inv` already by (O-pd), since d ≥ k + 1. The lifted faces agree with the given ones up to ε, which conjugates the top cell. After this, step 3 goes through.
- *Fix elsewhere.* The case (PW-mark) of §9.3 exempted "an entry that an object mark unfolds to". Now that `linv_p` also unfolds to entries, that wording would have covered them, and it is false for p ≥ 2, as §2's last item says. The spec, the kernel summary and Theorem L now name `grpd_k` and `trunc n`.
- *Found on the way.* (T-init) has the same kind of exemption, and it is false when a parameter lacks the mark: `../t-init-inv-operations.md` §5.
