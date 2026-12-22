# Check of the second proof of the lax cotensor pushout formula (`-gluing`)

*2026-12-22, thread "Check the strict inner interchange proof", at the coordinator's request. Object: `conjectures/answered/lax-cotensor-pushouts-gluing-2026-12-22.md`, with the overview `-followup-2026-12-22.md`. The reviewer wrote neither, nor (K2′). Checked by hand at argument level; one finite check by script. `-suspension` and `-change` were not checked: they concern a rule list weaker than the kernel's.*

## 0. Verdict

**The proof holds at argument level, with one step to be replaced (G1) and one to be spelled out (G2). Both are supplied here from inputs the note already uses, and neither changes the statement.**

What is proved: let K₀ ⊆ K₁ be a face-closed part of the basis, b : K₀ → K₂ any strict map, and let K = K₂ ⊔_{K₀} K₁ be the strict pushout, with all four complexes finite loop-free Steiner. Then C_K Y → C_{K₁}Y ×^{ps}_{C_{K₀}Y} C_{K₂}Y is a derivable equivalence in T + (INV-fac). The suspension formula follows for every j, without the probe comparison.

- Both extension operations of §2 are correct (§1 below).
- Theorem HSS cannot be quoted for the two adjacent homs, because M is only loop-free. The note's extension of its Lemma T is correct (§2).
- All four cited inputs have been checked by someone other than their author, with one exception: Theorem H had no separate check. It is read here (§4).

## 1. The two extension operations (§2)

**The collapse is a weak equivalence.** The old context is M (case 1) or I ⊗ M (case 2). The pair added for an atom z of N has dimensions k, k+1. Write D for the dependency closure of the old k-cell z̄, which is z or t ⊗ z.

| Step | Check |
|---|---|
| z̄ can be taken last in D | yes: every other atom of D has dimension < k, so nothing in D depends on z̄ |
| Doubling z̄ in D keeps the basis unital and loop-free | yes. A relation between the two copies at a level i < k would make ⟨z̄⟩ᵢ⁺ and ⟨z̄⟩ᵢ⁻ meet, which loop-freeness excludes. Every other relation projects to one of D, so a cycle projects to a cycle |
| Context with both k-cells and no comparison → strict doubled target is weak | yes. The lower pairs are a trivial extension by induction, so the lower part collapses weakly. Retract it onto the old lower part and attach both cells along the images. Both attaching terms have strict image ∂z̄, so Theorem H applies to the doubled basis |
| The faces of the comparison go to the two copies | yes. In case 1 the top row of ∂⟨e₁ ⊗ z⟩ has one end term on each side, and the rest contains e₁ and projects to zero. In case 2 the same holds for e₂ ⊗ z with the two parallel arrows, and the terms with vertices of the parameter are the common ends. Lower rows agree by unitality and loop-freeness |
| Decorated disk | both boundary maps lie over one sphere of the doubled target. So the two pushouts agree over the collapse, and the standard one is the elementary horn. No directed cell is inverted |
| Base change to the whole context | yes. The new pair's types lie in D and the entries over it. The step is a literal pushout of a trivial cofibration between cofibrant objects, and later old variables that depend on z̄ stay untouched |

The case k = 0 is included: z̄ is then a 1-cell W → Y, and the horn is D₀ → E₁.

**Filling outside N.** The target νM or ν(I ⊗ M) has no nonidentity equivalences, so the weak collapse lifts cells at literal prescribed faces. The new entry lifts the old atom, and the comparison lifts an identity.
- *Comparison marks.* The only variables erased in their own degree are comparisons, their inverses and their cancellation cells. All are marked by rule 3 ("the inverses are inv", "inv counits").
- *New arrow entries in case 2.* Their top chain is the single letter t ⊗ z. The variables over that letter are the old arrow and, for z in N, the prescribed new one. Both are marked by hypothesis.

**Prescribed ends.** In case 2 all of A and B is held fixed, and the entries of A, B over N are the literal common ends of p|_N and r. This is consistent, because e₂ ⊗ z introduces no new vertex entries. In case 1 the prescribed end over N is generic when the lifts are made, so it may later be any diagram, including a degenerate b\*B. That is why extending before substituting works, and why no unmarked generator is ever collapsed inside the calculation.

**Finite check.** `tools/lax_gluing_two_tops.py` tests this on 12 shapes: globes, orientals and cubes up to dimension 4, and the 8-label complex that is loop-free but not strongly loop-free. For 304 pairs (shape, atom, case) the doubled closure is unital and loop-free, and the projected table of e_r ⊗ z is the two copies, row by row. Dʳ ⊗ M (r ≤ 3) and I ⊗ I ⊗ M are loop-free for all 12. It tests chains, not derivations.

## 2. Two adjacent homs (§1)

HSS assumes strong Steiner homs, and M need not be strong. What is needed is E′₂(νJ, νM) → ν(J ⊗ M) weak for J strong and M loop-free.

- **The induction is right.** It is Case 1 of Lemma T with the whole earlier part M′ in place of ∂⟨x⟩. That proof never uses that ∂⟨x⟩ is an atom boundary. It uses only that νM is the strict pushout along ∂Dᵐ → Dᵐ, that the span has cofibrant basis computads, and that the new attaching term has strict image ∂⟨l ⊗ x⟩. So Case 2 is not needed here.
- **It does not repeat an old error.** `unified-engine.md` records an earlier version that attached x along ∂Dᵐ → M′ and was wrong for atoms that are not globes. There ν(L ⊗ Dᵐ) stood for a face-closed piece of L ⊗ M. Here it is only a corner of a pushout, and the other leg is lifted, not included.
- **Native first, then α_!** is right. Q-SSC is stated for strong Steiner bases, so the note uses Theorem H for ordinary CaTT on J ⊗ M and carries the weak map across the unary Quillen equivalence. α_! is a left adjoint and keeps the pushout.
- **J ⊗ M is loop-free** by §6.1 of the tensor answer, since J is strong and on the left. Two arbitrary loop-free factors would fail, and the note never needs them. In every use J is a globe or a globular pasting.

**G1 (step to replace): extra map slots.** For reassociation past a map a\* : C_M Y → C_N Y the note says the comparisons "can be made on each face globe with the maps present by HSS itself". Working one globe at a time does not suffice. The boundary of an atom z is in general a composite, so the comparison already chosen there is a lift over that composite, and it does not come from a context that sees only z's globe. The lift has to be made over all of N.
*Repair.* Do the same induction with three homs, E′₃(νJ, ν pt, νN) → ν(J ⊗ N). The case N = Dᵐ is Lemma T, and slot three uses (3.1) as slot two did. The hom between the outer objects now has two intermediate vertices. HSS Step 1 (the flag diagram) applies: there are no declared cells across an intermediate vertex, so every word passes through both, and every strict corner is ν(J ⊗ N). So FULL holds over the whole of N at once, and the identity lifts are made in face order. The same works for any number of map slots.

**G2 (step to spell out): the restricted universal diagram.** f followed by the universal diagram is not literally a diagram in the chosen presentation, since whiskering a composite is not literally the composite of the whiskerings. F_M(f) must be defined by lifting D⁰ ⊗ M in the two-hom context. This is the case J = D⁰ of the same lifting, and the prompt's "pasted by coherences" is exactly this. Likewise, reading rule 2's cone over the constant diagram as a diagram on K uses the prompt's stated convention.

**The mark test.** It is correct, and uses the kernel's (OP-inv) with (INV-fac), which together are the note's (F). For a head with a top atom x₁ ⊗ … ⊗ xₙ, the chain of the substituted atom is the tensor of the chains of the factors. If it is zero, some factor is zero. That factor has positive dimension, because a degree-0 term has augmentation 1. By induction it is marked. The support version uses that a tensor of two positive chains has as support the full product of supports. The test is made before any substitution, as the note stresses.

## 3. The rest of the proof (§§3–5)

- **F_M is an equivalence of groupoids.** Essential surjectivity, fullness and faithfulness are Λ on cones, on 1-cells and on 2-cells, with marks by rule 3's last clause. Making F_M a functor on marked paths is where (INV-fac) enters: φ ⊗ U_z is marked because φ is.
- **Naturality (3).** The square crosses φ with the map comparison β, in the context J = I, M = I ⊗ N. Its top components are marked by (INV-fac), from either factor.
- **§4.** Surjectivity uses operation (1) and injectivity uses operation (2). The glued data is literal because the presentations of K and I ⊗ K are literal pushouts and b, I ⊗ b are lifted once. This uses that K itself is loop-free, a hypothesis of the question.
- **§5.** The bijection on components at every apex W is enough. W = P gives v and uv ≃ 1, and W = C_K Y gives vu ≃ 1. The higher homotopy of the groupoids is not needed. The note is right that the joining cell in u's cone has to be the canonical one, and checks it.

**b is an arbitrary strict map.** It may send a generator to a composite or to an identity. The note's disclaimer about a "monomorphism taking a generator to a nontrivial composite" is about the other leg, K₀ → K₁. The scope table in `lax-cotensor-response-vs-k2-prime-2026-12-22.md` put it on the b leg; corrected there. So the two proofs differ only in the shapes: (K2′) covers all finite computads, and this proof covers loop-free Steiner ones.

**Convention.** Composition inside one hom is ordinary CaTT, and only crossings over an object are directed. This is the kernel's two-tier L (`spec/kernel-summary.md` §2).

## 4. Status of the four cited inputs

| Input | Part used | Checked? |
|---|---|---|
| `limits-free-soundness.md` §§1.1–1.4 | Theorem H on loop-free contexts; lifting at prescribed faces | The core (relative coherence ⟺ homotopical, one-rank lifting) is relative-coherence r8 Response 18, **verified** 2026-11-20. The review in §10 of that note uses Theorem H but gives it no verdict of its own. **Read here: passes.** Campion's Theorems B and C are for the canonical polygraph. They cover arbitrary attaching terms, because by induction the lower stage is already strict, and a map from a globe boundary into it is determined by its strict image |
| `loop-free-steiner-tensor-2026-12-14.md` §§6.1, 7–8 | strong ⊗ loop-free is loop-free; the tensor is the strict Gray tensor | **verified** 2026-12-14, with both proofs read and the scripts re-run |
| `unified-engine.md` §5.3, Theorem HSS | (3.1), unary comparison, Lemma T, crossing part | **independently checked** 2026-12-22 (`theorem-hss-2026-12-22.md`): Lemma T passed. The crossing part was replaced by the checker, and the replacement had a second reading. The extension to loop-free M is new in the note, and is checked in §2 above |
| `gray-catt-base-fixing-decorations-analysis-2026-12-22.md` §§1–2 | the decorated disk, two independent tops | **checked twice** 2026-12-22: the verification in the file, and `archive/reviews/base-fixing-response-2026-12-22.md`. The use on the pair of parallel arrows is new, and is checked in §1 above |

All of this is argument level. None of it is formalized.

## 5. What follows

- The use rule above level k (S78(a3″)) now rests on two proofs with different methods: (K2′) by lid transport, and this one by free-context coherence. They share only (INV-fac) and rule 2.
- No kernel rule changes. No follow-up question is needed.
- G1 and G2 are closed by §2. Nothing is left open by this check.
