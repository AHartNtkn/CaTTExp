# Independent check of Theorem HSS (homwise strong Steiner contexts are coherent)

*2026-12-22, thread "Verify coherence for homwise Steiner diagrams". The reviewer did not write the theorem. Object: `unified-engine.md` §5.3, "Theorem HSS" (PR 1218).*

**Verdict: pass with amendments, argument level.** The statement stands. One step of the proof, the crossing part, was wrong as written: it used a diagram that does not exist. It is replaced by an argument from the same inputs (§2). The hypothesis excludes the 25-variable counterexample, and no step uses the refuted version. The colimit counit's use for pasting diagrams is supported. B23's is supported only in part (§5).

The replacement in §2 is this reviewer's own, so it needs a reading by someone else.

## 1. The proof, step by step

| Step | Verdict |
|---|---|
| Lemma B (basis computads restrict) | passes. ⟨y⟩ must mean the face closure of y, not the support of its atom table, which can be smaller after cancellation |
| Lemma G (strict covers are homotopy colimits) | passes. It is applied to a poset of chains in which different V can give the same S_V, so an indexed form is needed; added |
| Lemma T, reduction to binary | passes. m_r : T_r → E′_r is compatible with strict images (last paragraph of D4) |
| Lemma T, Case 1 (atoms) | passes. The image of the table of ⟨l ⊗ e_m⟩ under 1 ⊗ x̂ is the table of ⟨l ⊗ x⟩ by Steiner's tensor formula. The construction of B_D is Lemma B; D3 §2 has the globe in the other slot |
| Lemma T, Case 2 and the lexicographic induction | passes. Case 1 lowers the size at ∂⟨x⟩ and the dimension at ∂Dᵐ. In Case 2 all three corners are smaller |
| Step 1, crossing part | **fails as written; replaced** (§2) |
| Step 2, declared generators | passes. Crossing generators are closed under faces (r2 Part XVI §2), and the homwise test is used exactly once, here, to apply Q-SSC |
| Endohoms | passes, with the reason added |

## 2. The crossing part

**The error.** The text said that the raw crossing part A_×(a, b) is the colimit, over nonempty chains V of intermediate vertices, of V ↦ E′_{k+1}(A_Δ(a, v₁), …, A_Δ(v_k, b)), and cited r5 §3 (third step) and r2 Part XVI §§2–4. For V′ ⊂ V this needs a map from the V-term to the V′-term.
- There is none for raw homs. Multitensor substitution goes from E′(E′, …, E′) to E′.
- *Smallest example.* Take f, g, h : 0 → 1 → 2 → 3. The ternary composite comp(f, g, h) is a generator of the {1, 2}-term. The {1}-term contains comp(f, comp(g, h)), and does not contain comp(f, g, h).
- The cited sources do not say it. r5 App. D6 §3 attaches the generators by outer zero-image, and its (3.5) for three factors is a coproduct. r2 Part XVI §4 is an exact pushout for adding variables to one hom, and does not concern this colimit.
- The same wording is in the 2026-12-15 check (point 1) and in item 8 of the round-3 prompt. The conclusion drawn there is right.

**The repair.** Index by flags U₀ ⊊ … ⊊ U_n of chains, with value E′_{U₀}(E′_{U₁}(… E′_{U_n}(homs))). Now every map exists: dropping an inner level is multitensor substitution, and dropping the last one is composition. The argument, written in place in the theorem, has four parts:
1. On the raw side, all terms are sub-computads of A_×. For each generator x with outer image T, the flags whose term contains x contract by φ ⊆ φ ∪ {T} ⊇ {T}. So the homotopy colimit is A_× (Lemma C, by attaching cells).
2. (3.1) and the induction hypothesis replace raw homs by strict ones.
3. (3.1) and Lemma T identify the strict terms with νS_{max φ}.
4. φ ↦ max φ is homotopy cofinal, and Lemma G finishes.

The inputs are those already listed: (3.1), (5.2), D6 §§1–3, Lemmas G and T.

**Check.** `tools/hss_flag_colimit.py` models hom-degree 0: raw composites are trees over a graph. On paths of length 2 to 5 and four graphs with extra edges it confirms that the single-level maps fail from length 3 on, that dropping a level gives inclusions, that P_x is closed under adding T, and that P_x has Euler characteristic 1. Heads of positive degree are not modelled. They enter the proof only through their outer image.

## 3. The cited inputs

| Input | Says what it is used for? |
|---|---|
| (3.1), r5 §3 and App. D6 §0, §7 | yes: arbitrary Q-algebra inputs, separately in each slot |
| (5.2) | yes. Its computadic form (inclusions go to inclusions) is also used, and is proved there |
| D6, T_r → E′_r | yes, on all inputs |
| D3 | yes, for every finite strong Steiner L |
| D4 | its **statement** covers only free pasting inputs. The form used is its proof, steps (5)–(6). Noted in the text |
| Q-SSC, r5 Part C §3.1 | yes. The strict quotient must be νK with the variables as its basis, meaning as atoms |
| r2 Part II, III | yes. The fibration half is automatic by rigidity, and weak unit ⟺ ELid ⟺ FULL |
| r2 Part V | yes: complete face tables, not only differentials |
| r2 Part XIII | yes, for distinct endpoints. The endohom case is its §2 |
| r2 Part XV | yes, as a mechanism |
| r5 §3 third step, r2 Part XVI §§2–4, for the chain colimit | **no** (§2) |
| Steiner, Ara–Maltsiniotis | used as in the point 2 check. AM's appendix was not re-read here |

## 4. The 25-variable context

`tools/hss_r3_hypothesis.py`, written from the declarations and not from the answer's own script, computes the tables of the hom (x, z):

| Context | Unital, strongly loop-free | Rows differing from the atom | Hypothesis at (x, z) |
|---|---|---|---|
| all 25 variables | yes | A and B, in degrees 1 and 2 | fails |
| without B | yes | A | fails |
| without A | yes | B | fails |
| without A and B | yes | none | holds |

- So the exclusion comes only from the **complete face tables**. The word complex of this hom is strong Steiner. Anyone quoting the theorem as "every Gray hom has a strong Steiner linearization" is quoting a false statement.
- In the proof, Γ is stopped at Step 2, where Q-SSC needs atomic boundaries. Step 1 still holds for Γ, since its crossing part is the Gray square.
- **No use of the refuted version.** The strict quotient occurs only in Q-SSC, for the two-vertex context ΣΓ. There nothing mixes, so 𝔉 = F and the variables are required to be atoms. Statement (P), which r3 also refutes, is not used.
- r3's counterexample uses item 8 for the variables of dimension at most 2. The hypothesis holds there, so the repair keeps the counterexample as it was.

## 5. Uses for pasting diagrams

- **Colimit counit (couni's coTr_n premise): supported, for every pasting Γ and every n.**
  - The homs of the canonical models are strong Steiner with atomic generators (R1 Part III §§2–4).
  - θ identifies the declared faces of coTr_n with the canonical ones as 𝔉-images, so the complete tables are atomic.
  - Prefixes of such a context are face-closed, so the theorem applies to them. That is what the choice of types by FULL needs, and it is not circular.
  - Both contexts then have ELid and FULL. σ, τ and κ are chosen by them, with Γ and the apex fixed, and Lemma U4.3 applies.
- **B23: only half supported.**
  - The theorem and the odd dual give ELid and FULL on Tr_n(Γ; c) for pasting Γ. That was the obstacle `limits-free-soundness.md` §12.10 named.
  - The statement is an equivalence with Cone((Dⁿ)° ⊗ Γ; c)[π]. Lemma G needs the generators of the two sides to correspond as **𝔉-images**. S23 matches them only in the strict quotient, where mixed cells vanish, and r2 and R1 Part III §7 warn against exactly that step.
  - (Dⁿ)° ⊗ Γ and π have to exist in L. Spec §5.3.2 builds them in CaTT. The check of Proposition U4.6-rel (f) made this point for arbitrary Γ; it applies to pasting Γ too.
  - Nothing depends on B23, which is a consistency result. The claim "B23's L reading holds for every pasting Γ" should be withdrawn until these two steps are written.
- **Raw inner interchange** (`raw-inner-interchange-gray.md` §3.2): its wedges of strong Steiner suspensions satisfy the hypothesis, and conservativity there does not use the theorem.
- **The 17-variable context**: the theorem is applied to Δ⁻, whose tables are atomic. Unaffected.

## 6. Open items

| Item | Owner |
|---|---|
| Reading of the replaced Step 1 by someone other than its writer | "Take over orphaned invertibility and colimit items" (author of the theorem) |
| B23 in L for pasting Γ: (Dⁿ)° ⊗ Γ and π as L-data, and S23 for 𝔉-images | same thread (owner of S37(e′)) |

## 7. Second reading of the replaced Step 1 (2026-12-22, thread "Take over orphaned invertibility and colimit items")

*This reader wrote the theorem, but not the replacement in §2. Verdict: **the replacement passes.** The points checked are below, and nothing needed changing.*

- **Wrong-direction diagram.** The objection to the old text is correct. Raw multitensor maps go E′(E′, …) → E′, so V ↦ E′_V is not a diagram on chains. The old conclusion used only the strict side, which is a genuine diagram, so it was not salvageable as written.
- **G_H is a functor on 𝓕^op.** Any subset of the levels of a flag is a subflag.
  - Dropping a level U_i with i < n, including U₀ when n ≥ 1, is multitensor substitution inside the blocks cut by U_{i−1}.
  - Dropping U_n is the E′-category composition E′_k(H(v₀, v₁), …) → H(v₀, v_k).
  - Two drops commute by the associativity of substitution and of composition. So the value on a composite does not depend on the order of the drops.
- **Membership condition.** A generator x of A_× is a root with outer zero-image T and arguments y_i in the homs between consecutive vertices of T ∪ {a, b}. In a path wedge every cell passes through every intermediate vertex, so
  - x ∈ E′_{U₀}(…) exactly when T ⊆ U₀;
  - its arguments lie in the nesting of φ restricted to their intervals, with innermost inputs the full homs between consecutive vertices of U_n.

  Adding T as a new bottom level leaves every restriction unchanged, because T meets no interval's interior. So P_x is closed under φ ↦ φ ∪ {T}, and it contains {T}. P_x is closed under subflags because each G_A(ψ ⊂ φ) map is an inclusion of sub-computads of A_× (r2 Part XIII). The zigzag φ ≤ φ ∪ {T} ≥ {T} of monotone maps on P_x contracts it.
- **Lemma C.** P_x is closed under the maps of 𝒬, so in 𝒬 = 𝓕^op it is upward closed. Extension by ∅ along an upward-closed subposet is the left Kan extension, since each comma category has a terminal object or is empty. Its homotopy colimit is N(P_x) ⊗ D^k ≃ D^k.
  - Each skeletal stage is an objectwise pushout along objectwise cofibrations between cofibrant objects, so it is a homotopy pushout of diagrams.
  - The attaching maps of x lie in G(q)^{(k−1)} for q ∈ P_x, because G(q) is a sub-computad.
  - The sequential colimit is along cofibrations.

  So hocolim G → A is weak.
- **Comparison.** The strict homs of 𝔉(Δ) form an E′-category, since 𝔉(Δ) is an L-model. So G_ν is defined. G_A → G_ν is weak by (3.1) on arbitrary inputs, level by level. G_ν(φ) → νS_{max φ} is Lemma T at each level: the inputs at each level are ν of strong Steiner tensors. Dropping U_n on the strict side is the inclusion ν(⊗K) ⊆ νK(block) of tensor words, so the maps are natural, by strict-image naturality.
- **Cofinality.** In 𝒮^op, V → V′ iff V′ ⊆ V, and V ↦ νS_V is a functor on it. For W ∈ 𝒮 the comma category of max is the poset of flags of 𝒮_{⊆W}. That is the subdivision of a poset with top W, so it is contractible.
- **Indexed Lemma G.** For a basis generator x of K_×, {V : x ∈ S_V} is the set of nonempty subchains of the intermediate vertices that x passes through. That set is nonempty, because x is a crossing word, and it has a top. It is closed under the maps of 𝒮^op. So Lemma C applies to V ↦ B_{S_V}, and with B_{S_V} → νS_V trivial fibrations this gives hocolim νS_V ≃ B_× ≃ νK_×.

So Step 1 holds at argument level, on the inputs listed in the theorem. Theorem HSS stands at argument level, with the amendments of §§1–2.
