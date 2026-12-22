# Independent check of `k-test-closure.md` (the assembled proof)

2026-12-22, thread "Build one integrated Agda kernel", at the coordinator's request. Checked by hand, at argument level, against the pieces it cites (PRs 2136, 2141, 2143, 2145) and my check of the earlier route (`k-core-block-check-2026-12-22.md`). The question was how the parts join, whether every object is a legal kernel term, and whether the earlier counterexamples are handled.

## Verdict

**The assembly is sound in outline. It handles my counterexamples. The joins in §2 hold. One step needs repair before the proof stands, and three need a sentence each.**

- **J1, needs repair: step 3's base (§3).** DESC₀ glues along the lax arrow over the *Gray* cylinder A ⊗ ⟦D¹⟧, but the note uses A × ⟦D¹⟧ and G × ⟦D¹⟧.
- **J2, needs a sentence: step 8's least-element choice.** It is a kernel term only through Core(⟦D¹⟧) ≅ ⊤ ⊔ ⊤.
- **J3, needs a sentence: step 4's conditions.** They must be `inv` marks, not equalities.
- **J4, needs a sentence: the ℕ-indexed coproducts.** They are not a finite graph, and need their own short argument.

No step uses a recursion into families, and no object needs INIT outside its source and target classes.

## 1. How the parts join (§2)

- **Gluing (step 1).** It needs (REL′)'s equivalences K_C ≃ K_A|_C along every arrow of the graph, and step 9 provides them. DESC₀ at a pseudo colimit over a finite graph is the rule's own shape. DESC₁ and (DESC-cc) are used as stated. **Holds.**
- **The two-condition FULL (step 2).**
  - The body is a cell in context x : ⊤ → S, namely the maps P_x → K_x and P_x → core_m(Λ_x) between fibres along x. Its marks are `inv`, so this is FULL's form.
  - The pieces map into F because (REL′) gives the fibre equivalence as a term, not only semantically: step 8 ends in an equivalence with inverse data, so the marks follow by (DES).
  - The cells along the arrows lift by (FULL-lift), since FULL is full on cells. A finite graph needs one cell per arrow, the same as a pushout.
  - **Holds.** Using P_x, so that H_m of K_x is never assumed, is the right repair of PR 2136's step 4.
- **Encoding (step 3).** The identity at h s lies in core_m, which keeps every object. It lifts through the fibre equivalence by its inverse, and (G-abs) assembles that inverse over U. DJ_L and DJ-uni_L finish. **Holds.**
- **Conclusion (step 4).** ĥ factors fibre by fibre as L_S(s)_x → K_x ≃ core_m(Λ_x) → Λ_x, so it passes H_m = H_{k−1} on fibres. **Holds.**

## 2. (REL′), step by step (§3)

- **Steps 1–2.** These hold.
  - Over the groupoid Core(A), a cell of Λ ×_A Core(A) factors as a cocartesian lift of an invertible cell, which is invertible, followed by a vertical cell. So the absolute m-core is the fibrewise one.
  - G_{a′} → Λ_{a′} passes H_m: a j-cell of G_{a′} (j ≥ m) has a K° part at level j, which is inverted, and a Hom_A part, a (j + 1)-cell of A with j + 1 ≥ k, which h_A inverts.
  - The section s and "M → G_a → M ≅ 1" use only that M → Λ_a is monic.
- **Step 3, J1.** DESC₀ glues data over a *kernel colimit*. The lax colimit of id_A over the walking arrow is the Gray cylinder A ⊗ ⟦D¹⟧, or ⟦D¹⟧ ⊗ A, not the product. So two claims are off:
  - **"(DESC-univ) identifies its total with the pushout of G × ⟦D¹⟧ and Λ along G".** It gives the pushout of G ⊗ ⟦D¹⟧. The two differ at the mixed cells (x ⊗ (0 → 1) for cells x of G), which is the same lax-versus-pseudo point as the constructor correction of `groupoid-core.md` §1.20.
  - **"So Cyl is in Fib(A)".** That needs the composite Cyl → A ⊗ ⟦D¹⟧ → A to be a cocartesian fibration. That is not shown, and the Gray projection is not obviously one.

  The mixed cells are harmless for step 8. Under the collapse Cyl → Λ, a mixed cell over a cell x of G goes to a degenerate cell on g x, which is invertible. What matters is whether Cyl, and so Č, is in Fib(A), because steps 6–7 apply (LOC-fib) in Fib(A).

  **Repair:** form Cyl in Fib(A) directly, as the mapping cylinder of the preserving map g : G → Λ: the colimit G × ⟦D¹⟧ ⊔_{G × {1}} Λ *in Fib(A)*. Here G × ⟦D¹⟧ ∈ Fib(A) is the product of G with the constant ⟦D¹⟧, which is a limit, and the colimit is by (LOC-fib) at a finite graph of preserving maps, as step 7 already uses.

  Its ends are G and Λ because colimits in Fib(A) commute with restriction to points. That is the clause step 7 cites, so the "by the rule itself" property of the descent version survives. Cyl → ⟦D¹⟧ is then the composite with the projection, which is cocartesian.
- **Step 4, J3.** "S nonempty" and "σ over indices ≥ N lies over 1" must be FULL conditions, which are marks on cells, not equalities of points. They can be:
  - (S below N contains 0) as "the canonical cell 0 ⇒ min_{i<N} S(i) of ⟦D¹⟧ is `inv`";
  - (above N everything is 1) as "the canonical cell S ∘ (N + –) ⇒ const 1 of ℕ\⟦D¹⟧ is `inv`".

  Both use maps between fixed objects: the meet ⟦D¹⟧ × ⟦D¹⟧ → ⟦D¹⟧ (curried as ⟦D¹⟧ → [⟦D¹⟧, ⟦D¹⟧]), +, and min_{i<N} as ℕ-recursion into the fixed object [ℕ\⟦D¹⟧, ⟦D¹⟧], with a step that reads S(N), so primitive recursion over ℕ × R. No Fin_N family is needed. **Legal**, but write it this way.
- **Step 5.** ℕ\(–) is a residual, so it is functorial on cells and preserves the adjunction data and the `inv` marks of (CF-1)/(CF-hom) coordinatewise. Restricting along the diagonal and FULL preserve fibrations because the FULL condition is stable under transport: transport acts entrywise and keeps S, as step 6 says. **Holds** (the author's look-hardest item 1). The note should cite FULL's sub-fibration clause, the transport-stable condition, explicitly.
- **Step 6.** W is defined by a limit (coordinatewise cocartesian lifts over ⟦D¹⟧). It is vertical over Λ under the collapse map and stable under transport. **Holds**, given J1, since it needs Cyl → ⟦D¹⟧ cocartesian.
- **Step 7.** The pseudo coequaliser of 1 and T is the telescope, because N is a discrete coordinate: L = ⊔_N L_N with T : L_N → L_{N+1}. On ℕ × M with the shift it is M, since hocoeq(1, succ) on discrete ℕ is a ray. **Holds.** Add that remark: a coequaliser of 1 and an endomap is not a telescope in general.
- **Step 8, J2.** "The least element of the end set" for a cell with groupoid parameter U needs a map U → ℕ. A case split on the value S(i) ∈ ⟦D¹⟧ is not a kernel map ⟦D¹⟧ → ℕ, because the arrow 0 → 1 has nowhere to go in discrete ℕ. It is available because U is grpd_1: U → ℕ\⟦D¹⟧ factors through Core(ℕ\⟦D¹⟧) = ℕ\Core(⟦D¹⟧), with Core(⟦D¹⟧) ≅ ⊤ ⊔ ⊤ by Core's lifting (ABS(1)), and a map out of ⊤ ⊔ ⊤ is a case split. Write this. It is exactly why the M-test needs only groupoid parameters, the author's look-hardest item 2. The rest of step 8 holds:
  - the chosen coordinate stays over 0 on the whole cell, since arrows only forget entries, and it lies in G_a over the λ-cell;
  - the span T ⟸ e ⟹ c lies in W;
  - c factors through ℕ × M;
  - the interleaving is right.

  This is the join construction of the image (Rijke), done fibrewise with the directed cylinder and one localisation. Test 2's homology check, where the shift is null, is the expected behaviour.
- **Step 9.** Naturality of steps 3–7 in preserving maps, then (Det) at groupoid points. **Holds.** With the J1 repair, step 3 is a colimit in Fib(A), so it is natural too.

## 3. The theorem's scope, J4

§0 counts coproducts over ℕ as "the pseudo colimit of the discrete diagram over ℕ, … the same proof with ℕ as index". DESC₀ and the gluing step are stated for finite graphs, and an ℕ-indexed family of pieces is a family over ℕ, not a diagram the rule takes.

But this case needs no gluing:
- the coproduct X → ℕ is itself one object;
- a cell of X with groupoid parameter U lies over one point of ℕ after U → ℕ, which factors through Core(ℕ) = ℕ;
- so H_k on the generic fibre X_n gives H_k on X, by the mark judgment at the generic n.

Replace the sentence with that short argument.

## 4. The earlier counterexamples

- **The free composable pair x → y → z** (A = B = D¹, C = {y}), which refuted the zig-zag (K2). The assembled proof never computes homs of S. It builds K_A, K_B and K_C from cores of the pieces and glues them, so the missing stage maps do not arise. At m = 1, K_A is the marked comma h s ↓^♮ h_A, and gluing gives Hom_S(x, z) = {g f} with its image in core_1. **Handled.**
- **D² ⊔_{∂D²} D²**, where the old (K2) double-counted f and g. Test 4 runs it through the marked comma. If h α is invertible, each K is a fibration and they glue. If h α is not, K_A fails to be a fibration, which is where the hypothesis is used. **Handled.**
- **My J1 test.** For A = D¹ (a non-groupoid base), the Gray and cartesian cylinders differ by one mixed 2-cell. The repaired Cyl (colimit in Fib(D¹)) has the cartesian form. So the repair changes the object only where the note's claim was wrong.

## Owners

- J1–J4: "Get the groupoid core by comprehension", the author.
- The comparisons (ABS(k) from closure), which the note lists as open: same owner, unchanged.
