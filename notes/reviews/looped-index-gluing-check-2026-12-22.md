# Check of (G), gluing of computed shapes over looped indices (`conservativity-reduction.md` §9)

*2026-12-22, thread "Check the strict inner interchange proof", at the coordinator's request. Object: the paragraph "(G) over looped indices: a reduction" as of PR 1975 (PRs 1972–1975). Checked from the definitions of P, Π and Cone (spec §5.4), the r6 follow-up §§1, 3, 5 and Theorem HSS. `kernel-soundness.md` §42 was not used. Argument level, by hand, with two finite computations.*

## 0. Verdict

1. **The pasting-level choices and their gluing are right,** once the choices are indexed by rewriting steps and not only by pairs of heads (§1).
2. **The reduction to "V_∞-distinct over the pasting scheme, V_∞-equal after substitution" is right. The later narrowing to "the second route" is not proved,** because its list of two routes is not exhaustive (§2).
3. **The remaining case does no harm for Cone and for Tr₁, over every finite unmarked index, looped or not** (§4, new). The comparison of cone values over a given change of the index is unique up to contractible choice. So it does not matter whether cone values become equal downstairs, or how the Π's were chosen. This is argued here and needs a reading by someone else.
4. **Both named test cases are computed, and both are harmless** (§3).
5. **Still open:** Tr_n for n ≥ 2 (the same argument should work, not written), Desc^μ, and indices with marked generators.

As in the note, everything about V_∞ is conditional on the r6 follow-up §1. Its D₀ input passed a recheck the same day (`reviews/whisker-distribution-resolution-recheck-2026-12-22.md`).

## 1. Choices at the pasting level

- **What holds.** Over Cone(Q; c), Q pasting, Theorem HSS and the follow-up §1 give V_∞ → 𝔉 weak, with discrete cores in 𝔉. So paths between two lifts of one 𝔉-cell, relative to given face paths, form a contractible space. P commutes with substitution on the nose, and so do decorations. A face shared by two generators gets one image of one choice. The closure of a compound face is not needed. So the gap that PR 1901 found is avoided.
- **To correct: what the choices are indexed by.** The note makes one choice for each pair (Q, B) ≈ (Q, B′). That covers congruence in the type of a head. An A, U or D₀ step does not relate two heads over one Q. For example comp(comp(f, g), h) and comp(f, comp(g, h)) are different nested values over the 3-chain. The choice must be made for each elementary step w → w′ over its own pasting scheme R, between P(w) and P(w′) over Cone(R; c). The same proof gives contractibility there. The downstairs paragraph already uses this form.
- **To add: composites of steps.** Two chains of steps from u to u′ need not have a common pasting scheme, so choices for single steps do not compare the two chains. At the index, the decorated changes are joined (follow-up §5.1). P is defined on all raw terms, so it carries that join to the shapes.

The **upstairs case** is correct: a loop formed over Cone(Q; c) is null there, and the null-homotopy is substituted.

## 2. The downstairs case

- **Withdrawing "it never arises" was right.** It does arise: see test 2 in §3.
- **The two routes of PR 1975 are not all routes.** The text says that two cone values are ≈ either by congruence at one Π, or inside one Π's body after a base variable goes to an identity.
  - *Composite values.* If γ(q) = a ; b, then a body containing q ; r becomes (a ; b) ; r and can be rebracketed. No identity is involved. In the same way P(γ(q)) is itself a composite and can be rebracketed with its surroundings, and D₀ applies to it.
  - *Zigzags.* ≈ is an equivalence relation. A chain between two cone values can pass through terms that are not cone values, and mix the two routes.
  - *Congruence.* The null loops in the first bullet are for chains that stay congruent all the way.
- So the class "downstairs" is larger than the note's last formulation. §4 does not depend on any list of routes.

## 3. The two test cases

**Test 1: α : 1_f → 1_f, and P(A ; B) against P(B ; A).**
- *The pair is not produced by one step upstairs.* Over the pasting scheme with α, β separate, A ; B and B ; A differ by an interchange, which is not in ≈. So the comparison to test is not the image of the interchange. The two words are related downstairs through α ; α, by unit steps.
- *The S² model cannot decide it.* In the cone, p_α goes from the identity to p_X ∗ α. After inverting everything it kills α, so hom(c, C) becomes contractible and every loop there is null. The directed cone has to be computed.
- *The directed computation.* Write a for p_f ∗ (p_X ∗ α). Cells from the identity on p_f to aⁿ are ways of creating n strands at the wall p_f, followed by a braid. A Gray presentation gives two kinds of relation: inserting above a neighbour equals inserting below it and crossing, and two insertions commute. For n = 2 there are no further cells. The space of values is a graph with vertices b tᵏ, b′ tᵏ and edges b′ tᵏ — b tᵏ⁺¹ and b′ tᵏ — b tᵏ. **It is a line, and ℓ acts by moving it one step.** So P(w) followed by ℓ is joined to P(w), in exactly one way up to homotopy, and that join is P(ℓ).
- *Answer.* The interchange route and the unit route between P(A ; B) and P(B ; A) differ by ℓ, but only because the two changes of the **index** differ by ℓ. Over one change of the index there is one comparison. So ℓ is not conjugated into the cone as a loop at a fixed value.
- `tools/cone_scalar_births.py` checks the line for n = 2, and for n = 3 that both generators of the braid group are absorbed. If the commuting of insertions is left out, ℓ is not absorbed, as expected.

**Test 2: Π(D¹ ∨ D¹, composite) at g := 1_y, against P(f) = p_f.**
- With P(g) = p_g and the formula of `specified-cones.md`, the value is ((p_g) ; (p_f ▹ g)) ; assoc. At g := 1_y it is (ρ⁻ ; (p_f ▹ 1_y)) ; assoc, which is ≈ p_f by (U) and (ii). So this is a real downstairs equality.
- The word f ; 1_y has the pasting scheme f : x → y. Both values and both comparisons already live over Cone(D¹; c), which satisfies HSS, and their 𝔉-images are constant. So this is the upstairs case, and the loop is null.
- `checker/vignettes/35-cone-value-at-identity.ktt` (kcheck: 25 items, 0 failed) builds the comparison given by the cone's action on f ; 1_y → f, over f : x → y and over a loop f : x → x. A control with a different cell in place of p_f is refused.

## 4. The remaining case is harmless for Cone and Tr₁ [argued here, needs a second reading]

> **Update 2026-12-22.** Steps 1 and 2 below do not cover nested composites (second reading, `reviews/looped-index-gluing-second-reading-2026-12-22.md` §2). They are replaced by Propositions 1 and 3 of `reviews/looped-index-gluing-k-mark-2026-12-22.md`. Step 3 stands.

**Proposition G1.** Let Γ be a finite pure context without marks and u a term of Γ. In H Cone(Γ; c), any two parallel invertible cells y₀, y₁ whose iterated boundary starts at the value P(u), relative to its type, are joined by an invertible cell. So the space of invertible loops at P(u), with its type fixed, is contractible.

*Proof.*
1. **Cone twice.** Cone(Γ; c) is a finite context, so spec §5.4.2 applies to it with a new apex c′. Call the recursion P′. Define a substitution m from Cone(Γ; c) into Cone(Cone(Γ; c); c′) that is the identity on Cone(Γ; c), with
   c′ ↦ c,  p′_c ↦ 1_c,  p′_t ↦ p_t for t in Γ,  p′_{p_t} ↦ a cell with identity image.
   - p′_t ↦ p_t type-checks, because the recursions for P and P′ on Γ are the same.
   - p′_{p_x} : p_x → 1_c ; p_x is a unitor.
   - For t of positive dimension, the type of p′_{p_t} asks for a cell from P′(T_t)[m] to p_t with units added, where T_t is the target of p_t. Strictly this is the multiplication c ⋆ c ⋆ Q → c ⋆ Q, which sends these cells to identities. So over a pasting Q the cells exist by lifting (Theorem HSS), and P′(Π(Q, B))[m] is joined to a cell with identity image. These choices are made over pasting contexts and substituted, as in §1. At a generator t with composite boundary, the cells already obtained at its faces are invertible, and the cell for the disk is transported along them.
2. **Consequence.** For every term v of Γ, K_v := P′(P(v))[m] is invertible. P′ sends invertible cells to invertible cells, since it sends inverses and cancellations to such data up to coherence.
3. **Cancellation.** Let y₀, y₁ be as in the statement, with common source s and target s′. Each of s, s′ is P(u) or an invertible cell over it, so K_s = P′(s)[m] and K_{s′} are invertible. The cell P′(yᵢ)[m] goes from K_{s′} to K_s composed with yᵢ, up to units, and is invertible. The two ends do not depend on i except for yᵢ. Cancelling K_s joins y₀ to y₁. The same argument applies in every dimension. ∎

*Why this does not kill ℓ.* For a cell w of Γ itself, P′(w)[m] = P(w), which is not invertible. So nothing follows for loops at w. For loops at P(w) the proposition agrees with the line of §3.

**Consequence for (G).** Let p be the comparison given by the shape's action along a ≈-produced change of the index, and q a word conversion between the same two values.
- Work by induction on faces. The path of types under p consists of the face paths and of T applied to the change of the index. The faces are null relative to q's by induction. The change of the index is decorated, that is, it comes with a homotopy to a constant in V_∞.
- So p followed by the inverse of q is a loop at P(w) whose loop of types is null. It deforms to a loop with fixed type. By G1, and since H → UV_∞ is weak on Cone(Γ; c) (follow-up §1), that loop is null, and so are all higher spheres.
- **So (G) holds for Cone over every finite unmarked index, for every admissible choice of the Π's.** No constraint on the Π's is needed, and no list of routes.

*The restriction to ≈-produced changes is used once,* to say that the change of the index is null in V_∞. For the interchange route it is not, and the comparison then moves by ℓ, as it should.

**Tr₁.** Let p⁻, p⁺ be the two cones and N the transfor cells. The same argument contracts onto the minus copy: p′_t ↦ p⁻_t, p′_{p⁻_t} and p′_{N_t} degenerate, and p′_{p⁺_t} ↦ N_t.
- The orientation fits. P′ asks for a cell from p⁻_f ; (N_x ▹ f) to N_y ; p⁺_f, which is Tr₁'s m_f (`specified-cones.md` Def. 4.1).
- It gives G1 at the values P⁻(u) and N(u).
- At P⁺(u) the cell K is N(u), which is not invertible, so another argument is needed. **Support:** in a free raw algebra on a context without marks, an invertible cell z uses the same variables as its source. Its top chain is zero, by positivity. A coherence uses all its arguments in its source and in its target. In an operation, every top product has a factor with zero chain, and by induction that factor uses the same variables as its two faces, so each remaining factor occurs in the source. So an invertible loop at P⁺(u) lies in the plus cone, where G1 for Cone applies.

**Where the argument stops.**
- *Tr_n, n ≥ 2.* The contraction onto the first pole of Dⁿ should exist, with the same support argument at the other poles. The generators' orientations have to be checked.
- *Marked index generators.* The support statement fails with marked variables (an `inv` 2-cell α : 1 → 1 is an invertible cell not supported on its source). For Cone it is not used, but step 1 then needs P′ on destructors, with marked legs.
- *Desc^μ.* Its shape Γ ⊗ D¹ has no apex, and it has marks and the identification over the boundary. The contraction above does not apply. **This is what is left of (G).**

## 5. Corrections for the author

1. Index the pasting-level choices by elementary steps over their schemes (§1).
2. Drop "exactly the second route" (§2).
3. Test 1: replace "in the S² model" by the directed computation. That model makes the test pass for a reason that says nothing (§3).
4. Restate what is open in (G) as: a second reading of §4; Tr_n for n ≥ 2; Desc^μ; marked indices.

| Item | Owner |
|---|---|
| Corrections 1–4; Tr_n for n ≥ 2, Desc^μ and marked indices | "Settle what the surface may identify" (author, owner of S66) |
| Second reading of §4 by someone other than its writer | same thread, or as the coordinator assigns |
