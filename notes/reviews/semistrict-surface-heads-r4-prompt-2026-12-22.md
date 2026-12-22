# Check of the round-4 surface-heads prompt

*2026-12-22, thread "Verify coherence for homwise Steiner diagrams", ledger S66(c). Object: `archive/conjectures/answered/semistrict-surface-heads-r4-2026-12-22.md` as of 3c81c3a5, and `r222-full-kernel.md` §4.4. Argument level, plus one small computation. The prompt was corrected in the same PR.* (The prompt has since been answered and filed as `archive/conjectures/answered/semistrict-surface-heads-r4-2026-12-22.md`.)

**Verdict.** The draft was not ready. Its central question is the right one, but three statements in it were false or stronger than what is known, and several rules were too loose to exclude an artificial counterexample. The corrected version can be sent once its owner has read §4.

## 1. What was wrong in the draft

1. **Cone was defined by a principle that is false in the Gray kernel.** Π(Q, B) was built by "relative coherence" for terms of equal *strict* image. In CaTT_G the two composites of 2-cells in adjacent homs have equal strict images and no `inv` comparison (spec §5.4.3 says the same: across objects, L does not accept those fillers). The kernel's definition chooses the heads by FULL with a prescribed Gray image (`unified-engine.md` §5.3). The prompt now says so.
2. **Q1 claimed an equivalence with the existence of labels.** Only one direction is proved. For the other, conservativity gives a cell p → q when p ≈ q. It gives neither its mark nor its label, and it says nothing about coarser labels. The converse in item 5 is now stated in that weaker form.
3. **The claim that all formers have coherent actions, unique up to contractible choice,** was stated as a fact about 𝒦. By §4.4 itself, changes of Δ and the forms over Desc^μ are open. It is now in item 6, with that limit.
4. **Condition (2′) was claimed for FULL and SUB.** It fails as stated (§3 below).
5. **D₀ needs f to be a 1-cell.** Without that, the law contains the interchange that the Gray kernel does not have.
6. **Descriptions that differed from the spec** (question (b)):
   - *BREP:* several sorts and sorts over a base, marks in Δ, BREP-mark, and the clauses (C1)–(C4) were missing. "W ⊗ Dᵏ" used a tensor that the prompt never introduced. Cells are now given by the shapes Tr_k, as in spec §6.2.
   - *FULL:* "a list of marks" was undefined. It is now `inv`.
   - *SUB:* the domain condition on levels below the tail and the premises of the factorization were missing.
   - *DESC:* cocartesian structure was undefined, and DESC-univ was missing.
   - *Cone:* P is defined on variables and coherences only, so the diagram context may not contain other formers. The substitution into it may.
7. **Item 4 linked to a repository file.** The counterexample is now described in the prompt, which makes it self-contained.

## 2. The cone argument (question (d))

**The strict argument holds.** The chain complex of c ⋆ Q is acyclic, so it has no cycles in its top degree, and two parallel cells of top dimension agree. Cells above the top dimension are identities. One case to add: an operation head can have dimension greater than dim Q, as the interchanger does. Its strict image is an identity, and so is that of its cone cell, so the argument covers it.

**The Gray version, lemma J_G, also holds.** There are two reasons.
- *By definition.* In two-tier L the chosen heads have the canonical 𝔉-image. A term's cone cell is the image of a generic one under the Gray functor induced by Cone(γ), and that functor carries the generic lax cone over Q to the one over the target. So the image of P(t) is the component at ⟦t⟧.
- *By uniqueness, whatever term of the right type is chosen.* Let Q = ΣT₁ ∨ … ∨ ΣT_m and let H_i be the hom complex from c's side at the i-th vertex, with H_i = C(T_{i+1}) ⊔_{T_{i+1}} (T_{i+1} ⊗ H_{i+1}).
  - H_{i+1} contractible makes T_{i+1} → T_{i+1} ⊗ H_{i+1} an equivalence, so H_i is contractible. By induction all are acyclic, and the top degree of H₀ is 1 + Σ dim T_i.
  - If c₀ is an operation, its dimension is that of the total cell, 1 + Σ dim T_i. So its cone cell lies in the top degree, where there are no cycles, and its boundary determines it.
  - If c₀ is a coherence, source and target of its cone cell have equal images by induction on dimension. A cell from w to w in a loop-free Steiner hom is an identity.

  A computation over 20 pastings (one to three suspensions of globes) confirms the top degree, the absence of top cycles and acyclicity.

For Tr_n the hom complexes are H_i ⊗ λDⁿ, and the same two reasons apply over each face of Dⁿ. For Desc^μ the image of the templates on Q ⊗ D¹ can be prescribed in the same way. I did not check uniqueness there.

**Consequence.** Condition (2) for Cone and Tr_n is settled on pure expressions, given labels that identify pure expressions on Cone(Q; c) with equal Gray image.

## 3. Marks are not label-invariant (question (c))

FULL-mark concludes c(p) `inv` when p is written as a composite whose last factor is ι. SUB's term hook has the same pattern. The labels identify p with p ; 1_L, which does not match. So §4.4's claim that these premises depend only on labels is false.

This matters for the criterion's proof. Boundary correction replaces a point p by a ; p ; b with b a comparison arrow, and that destroys the pattern. The translated term then lacks the mark that the rule for ⟨h⟩, or a destructor, asks for. I did not find a failure of conservativity from this: the missing cell can be replaced by a conjugate of the marked one, at the cost of a different term. That replacement has to be part of the proof. The question now asks for the case to be reported separately if it is the only obstruction.

**For the kernel.** It is worth deciding whether FULL-mark and the SUB hook should be closed under the unit and associativity laws. FULL-mark accepts any bracketing (spec §6.8), so units are its only gap. SUB's hook is described for right-nested composites (spec §6.9), so there bracketing needs checking too.

## 4. Labels must be Gray (question (e))

Right. For 2-cells α and β in adjacent homs, the composites (α ▹ g) ; (f′ ◁ β) and (f ◁ β) ; (α ▹ g′) are raw and parallel, and have equal strict image. The interchanger between them is a generator without inverse in 𝔉, so no `inv` cell joins them, and condition (3) fails for any label that identifies them.

## 5. What the prompt leaves out of the kernel

The prompt covers unary maps, `inv` marks, and the formers DES, Cone/Tr, BREP, FULL, SUB and DESC. An answer will not cover:
- chapter 8's multimap judgment, the tensor and the residuals, including tensors in sources of positive contexts;
- DESC-tr and the truncation marks;
- FULL at marks other than `inv`, and the marks `ps` and `linv_p`;
- the evidence layer.

These need a sentence in S66(c) saying who carries the result over to them.

## 6. Open items

Proposed to "Settle what the surface may identify":
- read the corrected §2 against the spec once more and declare the prompt ready;
- (2′) for FULL-mark and the SUB hook, and whether to close these rules under units;
- (2) for Desc^μ;
- the formers in §5.
