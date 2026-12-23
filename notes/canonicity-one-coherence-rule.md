# Canonicity with one coherence rule for invertible cells

*2026-12-23, by "Find unbiased rules for the kernel", at the coordinator's request. Ledger S105 (b). Object: `invertible-cells-by-coherence.md` (**C**) §§2–5, version of PR 2813, and the removal of the fibration types. It continues `canonicity-without-marks.md` (**K**). Argument level, unchecked. §§1–2 are run by `tools/contractible-contexts/canonical.py`.*

## 0. Result

1. **The rule needs one more conclusion.** In its general form (types with other formers in them) the rule does not say what its term is once the contracted cells are identities. So some closed terms are undetermined, and canonicity fails for objects with a loop, such as the circle (§1). For the free shapes, the proof breaks at the same place. I don't know whether the statement fails there.
2. **The repair is the comparison cell that every other former has.** Same premises, second conclusion:
   ```
   (coh-β)     β :  coh_{Δ,A}[κ]  ≡  coh_{Θ,A₀}[ρ]          over Γ₀
   ```
   Both sides have literally the same type, since A[κ] = A₀[ρ].
3. **With it, ind and comp are single instances** (§2). The recursion on dimension in C §4 is not needed.
4. **The canonicity argument gets shorter** (§3), and so does the normalization for Lemma P (§4). The (ind) case does not disappear entirely: what remains is the lemma on open terms, which is needed anyway.
5. **Without the fibration types** a whole section of the argument goes, and nothing coinductive is left (§5).

## 1. Why the comparison cell is needed

*Example.* Let Δ be x, w : x ≡ x, y, c : x ≡ y. Contract y and c. What is left is Γ₀ = (x, w). This is not a pasting context, so the plain form does not apply. The general form does: A = (x ≡ y) contracts to x ≡ x, an instance of the pattern (u : ⋆ ⊢ u ≡ u). So there is a term q : x ≡ y over Δ. ✓

What is q at y := x, c := refl? It should be refl. **This cannot be proved.**

> **Proposition 1.** In the rules of C §2, with the present other formers, q[x, refl] ≡ refl_x is not derivable over (x, w).

*Proof.* Define a translation T of the kernel into itself. It replaces the operation q, that is, coh with this one index, by the term w · c, and changes nothing else.
- w · c has the same type over the same context.
- T preserves the premises of (coh). Literal equalities stay literal. The patterns A₀ do not contain q, because its index does not contract to a pasting context, so it is not pure.
- No other rule mentions q.

So T sends derivations to derivations. A proof of q[x, refl] ≡ refl becomes a proof of w · refl ≡ refl, hence of w ≡ refl for a variable loop w. That is false in the ω-categorical model, for the circle. ∎

*Closed terms.* Let S be the initial model of a point a with an invertible loop, and ω its loop. Take Δ = (y : ⊤ → S, c : a ≡ y) and A = (a ≡ y). This gives a closed loop ℓ : a ≡ a. If ℓ ≡ ωⁿ were provable for some n, then the translations q ↦ c and q ↦ ω · c would give refl ≡ ωⁿ and ω ≡ ωⁿ, so ω ≡ refl. So **ℓ is a closed loop of the circle that is not joined to any power of ω**.

*At free shapes.* The same construction gives closed loops in ⟦Θ⟧ about which no rule says anything. They are trivial in the models. The gluing argument needs a path over them, and has none. So Theorem 5 of K cannot be proved for the rule as it stands. Whether it is false there I leave open, since the repair makes the question moot.

*C §4 is right, but it does not help here.* It normalizes e_p by composing with the inverse of its own loop. That gives a good ind. The undetermined e_p remains a term of the kernel.

*The plain form has no such defect.* If Δ itself contracts to a pasting context, then coh[κ] ≡ coh_{Γ₀,A[κ]} is an instance of the plain form, since both sides have the same value.

## 2. What the comparison cell gives

> **Proposition 2.** Let A be a cell type over Γ, y : B, c : a ≡ y, of dimension n, with any formers in it. Then ind(d) is one instance of (coh), and comp(d) is (coh-β) followed by one plain coherence.

*Proof.* Take Δ = Γ, d : A[a, refl], y, c. Contracted, A is A[a, refl]. That is the type of the top cell of the disk Θ = Dⁿ, instantiated at the ends of A[a, refl], with top cell d. The disk with its own top type is accepted: it is the unary composite. So ρ := (ends, d). By (coh-β), ind(d)[a, refl] is the unary composite of d, and that is ≡ d by a plain coherence. ∎

✓ Run for arbitrary heads as ends, → and ≡, in dimensions 1 to 3, and for ≡ between cells of type ≡. The programs of `induction.py` for dimension 2 become one line. Multimap types use the planar disk (not run).

> **Proposition 3.** The general form with (coh-β) is equivalent to: the plain form, together with ind and comp.

*Proof.* One direction is Proposition 2. For the other, start from coh_{Θ,A₀}[ρ] over Γ₀, and undo the contraction steps one at a time by ind (with the later entries of Δ carried along, `ind-without-marks.md` Prop. 1). The comparison is the composite of the comps. ∎

So (coh-β) adds nothing to the present kernel. It is comp, stated once for all contexts. I recommend the general form with (coh-β), because then ind is not a rule of its own.

## 3. The canonicity argument

The gluing and the clause for t ≡ u are as in K §§1–2.

**Lemma 1 of K** (terms of t ≡ u are the paths of the syntax) stands. Where it used the witness `coh`, use the plain form: for a coherence t, the type |coh_≡| ≡ t is accepted, since |c| has the value of an identity. Where it used `data`, use (eqv). That Inv(t) is a property is Lemma E of C.

### The row of (coh)

Let σ be a glued instance of Δ.
1. **Δ → Γ₀ is an equivalence in the gluing.** Each contraction step removes a pair (y, c : u ≡ y). By the clause for ≡ this is a based path space, so it is contractible. Hence κ is an equivalence of spaces of glued points, and the same holds on the syntactic side.
2. **The pattern has a value**, by step 4 below. Instantiate it at ρ. This gives a glued value of A[κ] over the term coh_{Θ,A₀}[ρ]°.
3. **Move it.** By (coh-β) it becomes a value over coh_{Δ,A}[κ]°. Both sides are now sections over Δ, and Δ is equivalent to Γ₀, so it extends to a value over coh_{Δ,A}[σ]°, uniquely up to contractible choice. *This is where the comparison cell is used, exactly as comp is used in K §4.1.* The value of β itself is the path of this step.
4. **The pattern** (Θ, A₀), with Θ → Θ₀ a pasting context. By steps 1–3 for the plain form, it is enough to treat A₀[κ₀] over Θ₀. That is the present row P1, once its two ends are known to be ordinary CaTT terms up to ≡. This is Lemma 4.

> **Lemma 4 (elimination).** Let Θ₀ be a pasting context and t a pure term over it, possibly with mixed indices. Then t is joined to a CaTT term t̂ with the same value and the same support, compatibly with chosen joins of its boundary.

*Proof.* By recursion on t: first the arguments, then the terms in the index.
- *The value exists.* A mixed coherence has the value of its contraction. An argument c_i : u_i ≡ y_i has ends of equal value.
- *The support is right.* By recursion u_i and y_i have the support of their common value. So dropping y_i and c_i drops no variable. The contraction covers its context, as in CaTT.
- *The join.* Take a CaTT term t̂ with the value of t, over the chosen boundary terms (relative coherence, `relative-coherence.md` §7.15). Conjugate it by the joins of the boundary. Then t ≡ (conjugate of t̂) is a type over Θ₀ whose ends have equal value and full support in the subcontext that supports them. The plain form accepts it. ∎

**This also answers the point that C §6 asks to check first.** In a model, the pasting shape has only sets of cells. So all arguments c_i are constant paths there, a mixed coherence is evaluated at a point in the image of κ, and its value is that of its contraction. Two pure terms with equal values are therefore equal in the shape. No further statement about parallel cells is needed. The planar case is the same, over the present row of (SLOT-coh), which rests on (Syn-Pair) clause 1.

At cubes and under binders, K §4.3 applies: everything over a ≡-cell is a ≡-cell, and the contracted telescope at J is again a based path space.

### The other rows

| Rule | Row | Compared with K |
|---|---|---|
| (coh), plain and general, (coh-β) | above | replaces refl, ind, comp, and the witness `coh` |
| comparison cells of type ≡ | the universal property upstairs gives the path itself | shorter: no step from an invertible arrow to a path |
| (LIFT) at ≡ | restriction is fully faithful, so it is an equivalence on path spaces. The pairs (lift, comparison) form a contractible space, upstairs and in the syntax | replaces `lift(i)` |
| (eqv) | K Lemma 2: l and r have paths as values, so t′ is an equivalence. The value is the point of a contractible fibre, whatever l and r are | the witness `data`, with one inverse |
| (A1), (C1′), (CONN) | K Lemma 2, as for `const` | same |

**Theorem 5 of K** keeps its statement. Part 2 now reads: every closed c : e_Θ w ≡ e_Θ w′ is ≡ to a coherence of type w ≡ w′, instantiated at η. The proof is unchanged.

## 4. The normalization for Lemma P

The fragment gets the plain form, the general form at types with formers of 𝒞, and (coh-β). It loses refl, ind, comp, path and path°.

| Place in `syn-pair-algebraic-gluing.md` §10 | With the new rule |
|---|---|
| §10.11: c⁻¹, composites, path, path°, \|q\| | gone. These are plain coherences, so clause 2 covers them. Clause 2 needs Lemma 4 over strong Steiner contexts, with the same proof |
| §10.9: transport ind(d; e), motive with only `coh` and slot heads | gone, the same |
| §10.9: motive with a cut, ev, Λ or a leg in it | **stays**, but only as Lemma OTS. T = coh_{Δ,A}[σ] is the conjugate of the pattern's instance by the cells p(u) ≡ p(y), for the ends p of A, and the square of each is the open-term square of p |
| Q2: comp as an atom | (coh-β) as an atom. Its square compares T at refl with the pattern: Lemma OTS at a constant cylinder, then the unit coherence |
| the 2 open pairs of the script, transport along c⁻¹ · c | plain coherences for motives with pure heads. Otherwise ind on c, then (coh-β) twice |
| row 5, F(c⁻¹) against F(c)⁻¹ | for F a slot action, a plain coherence. For other F as now |
| the step cells (β, rebracketing, κ_n) | now have type ≡. Nothing else changes |

So the special section for (ind) can go. Lemma OTS is the one statement left that is not about composites, and the second reading showed that nested steps need it in any case.

## 5. Without the fibration types

**What goes:** K §5 (the clause for Q, projections, inst, certificates with their stages and induction on levels), the exception for fibration types in Proposition 3 of K, the entries carrying Q in (ind), and `kernel-soundness.md` §56 as an input. After this:
- ≡ exists at every type that a context entry can have. So Proposition 3 of K (contexts form a path category) meets the hypotheses of the cited theorem directly.
- No rule reads an infinite tower, and no rule is recursive. Every row is about finite data.
- FULL's tests are Inv of a cell, so K Lemma 2 is all its row needs.

**What is not settled:** a rule that takes a fibration as input, such as descent, needs its glued input to be a genuine cocartesian fibration, at all levels. K got this from the clause for Q. With finite data (E, p, α with two ≡-cells) it is a theorem about the model: such an α must make p a cocartesian fibration, in C and in the gluing. 

*Update, the same day.* The statement about C is `cocart-as-comma-algebras.md`, checked with repairs (`reviews/cocart-as-comma-algebras-check-2026-12-23.md`): the data are α and a : αη ≡ 1, both over X, and Inv(α·ρ). **The gluing half then follows [argued].** Limits and cotensors of glued objects (S, X, s) are computed on S and X, and G preserves them. So glued data for p give the data in C for the displayed map and for the realized one, and both are genuine cocartesian fibrations. The comparison s commutes with the two α's, so it is a map of fibrations. What remains for the rows of descent is to state descent with these data. If those rules go as well, nothing is open here.

FULL as a full image (`full-by-image.md`) would replace a row by the row of initial models and one operation of type Inv. For that operation one has to show that Img adds no objects in the gluing. I have not done that.

## 6. Open

| Item | Owner |
|---|---|
| (coh-β) into C §2 and the checker | "Rebuild invertible cells in CaTT style" / "Make the kernel uniform in CaTT style" |
| Check of §§1–4 | requested from the coordinator |
| Descent stated with the finite transport data (§5) | "Settle the kernel mark judgment" |
| §10 rewritten for the new rule, once the rule is fixed | "Build comparison cells for closed binders" |
