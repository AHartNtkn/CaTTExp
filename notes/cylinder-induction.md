# Induction on invertible cylinders

The rule (CYL-ind) proposed in `parametricity-axiom.md` §3 and taken as the target for scheme instances in `s-forall-nat-draft.md` §3 (ledger S66). This note derives (C1)–(C5) from it in every dimension (condition 3 of that section) and lists the kernel rules it makes derivable. §4 treats opaque definitions. All of it is a hand argument [argued], not independently checked. The rule is not adopted. Its soundness is checked separately.

## 1. The rule, stated precisely

Let Π be a finite marked telescope over Γ, and δ a point of Π over Γ.

**Unconditional cells.** `s-forall-nat-draft.md` §5.1 requires every cell of the cylinder to be `inv` by unconditional evidence: no tower, and no leaf that is a hypothesis `inv` variable or an opaque name (except one whose interface allows it). The type A in the rule, however, is written over a *generic* cylinder. If the cells of that generic cylinder were ordinary `inv` variables, A could not mention ind at them, and no induction could be iterated. So a second mark is needed:

- `uinv`: a cell variable that may be instantiated only by cells with unconditional `inv` evidence. It gives `inv`. Unconditional evidence may have `uinv` variables as leaves.

*Checked 2026-12-22 (`reviews/cyl-ind-uinv-check-2026-12-22.md`): as defined here, `uinv` is neither stable nor sound in C. Marks other than `inv` can also rest on a tower, and Π may not have plain `inv` entries. In the coinductive model it is sound and equals `inv`.*

This is stable under substitution, since a `uinv` leaf is replaced by unconditional evidence, and a tower can never enter through it. In C it denotes an equivalence, which is what the soundness argument uses.

**The telescope.** E_δ is (δ′ : Π, c : δ ⇝ δ′), with every cell of c marked `uinv`. At an entry marked by a proof-relevant scheme Q, c also carries the comparison Cmp_Q of the evidence at its two ends. Cmp_Q is itself a scheme on the cell of c at that entry, with one clause for each clause of Q: an `inv` cell between the two projections for an ∃-clause, and Cmp_R of the two instances at a generic `uinv` cylinder of parameters for a ∀-clause that carries R. So E_δ is a finite marked telescope. Its base point is (δ, 1), with the reflexivity comparisons (Lemma 6).

```
(CYL-ind)      Γ, E_δ ⊢ A,   Γ ⊢ d : A[δ, 1],   Γ ⊢ (δ′, c) : E_δ
               ⟹   Γ ⊢ ind(A; d; δ′, c) : A[δ′, c],     κ_d : ind(A; d; δ, 1) ≅ d   inv
(CYL-ind-inv)  d inv   ⟹   ind(A; d; δ′, c) inv,  unconditionally if d is
```

A is a cell type, or a judgment of scheme evidence or a cylinder of such evidence. It mentions no gap mark and no bare object atom. Below, ind(d) over Γ, E_δ means the rule in the context Γ, E_δ at the generic point of E_δ, which is allowed because its cells are `uinv`. Three points were not explicit in the earlier statements:

- **`uinv`, as above.** Without it the types that give (C2′)–(C5), and the level-k types A_k of `s-forall-nat-draft.md` §5.3, are not well formed, since they mention ind at the generic cylinder.
- **Π is any telescope over Γ, not only a clause context.** Γ may contain earlier cylinders. In particular Π may be the telescope of cylinders between two fixed ends, so that c varies with its ends fixed.
- **(CYL-ind-inv) is a clause of its own.** The rule gives an inverse of ind(d) and its cancellation cells, but `inv` asks for a tower of such data, which no finite use of the rule supplies. Semantically ind(d) is a transport of d, so the clause has the rule's own soundness scope.

## 2. Iterated telescopes

**Lemma 1.** Let Θ be Γ extended by E₁, …, E_n, each E_i of the form above over the telescopes before it, and let p be the point where all of them are at their base.
1. For A over Θ and d : A[p] there is a : A over Θ with a[p] ≅ d.
2. If a, b : A over Θ and a[p] ≅ b[p] by an `inv` cell, then a ≅ b by an `inv` cell over Θ.

*Proof.* (1) By induction on n. Over Γ, E₁, …, E_{n−1} there is a term of A at the base of E_n, and (CYL-ind) for E_n extends it. The induction runs from the last telescope to the first, so no hypothesis ever has to be moved past an E_i. (2) Apply (1) to the type a ⇒ b, with (CYL-ind-inv). ∎

**Lemma 2 (every term acts).** Let t be a term over Γ, Π without C2 forms (gap marks, the bare object atom), and let c : δ ⇝ δ′ be a cylinder as in E_δ. There is an unconditionally `inv` cylinder t[c] : t[δ] ⇝ t[δ′] over the actions on the faces of t, joined to the reflexivity cylinder at c = 1. Its construction uses the type of t and the name of its head only. It does not recurse into t.

*Proof.* By induction on the dimension n of t, over the generic point of E_δ.
- *n = 0.* t is an object. A := (t[δ] → t[δ′]) and d := 1.
- *n > 0.* The faces of t are terms over Γ, Π of lower dimension, so they act, and a face shared by two others gets the same term both times, since t[c] is a function of t. These actions form an `inv` cylinder over the boundary of Dⁿ, with ends the faces of t[δ] and t[δ′]. A := the type of a top cell that extends it to a cylinder from t[δ] to t[δ′]. This is a type over Γ, E_δ. It mentions ind at the generic c, for the faces. At (δ, 1), the κ's of the faces join the boundary cylinder to the reflexivity cylinder, so the lid lemma (`mark-schemes.md` §9.6, Lemma F) gives an `inv` d.

In both cases t[c] := ind(A; d; δ′, c), and it is `inv` by (CYL-ind-inv). κ_d gives the last claim. ∎

**Lemma 3 (change of base point and shape).** The conclusions of Lemma 1 hold for Θ based at any point p′, and for any telescope that is a retract of such a Θ up to an `inv` cylinder.

*Proof.* By Lemma 1, the identity of Θ and the constant map at p′ are joined by an `inv` cylinder, since they are at p once p and p′ are. (The cylinder p ⇝ p′ comes from the cylinders that make up p′.) A acts along it by Lemma 2, so d at p′ gives a term over Θ. Its value at p′ is d transported along a loop at p′, and Lemma 1(2) joins that loop to the identity. For a retract, use the same action along the cylinder from s ; r to the identity. ∎

## 3. (C1)–(C5)

Write F(δ) for the value whose naturality is wanted: inst(e, δ), or any term over Π.

**The simplex telescopes.** Θ_n consists of points δ₀, …, δ_n of Π with δ₀ fixed in Γ, a cylinder c_{ij} for i < j, an `inv` cell c_{ij} ∗ c_{jk} ⇒ c_{ik} for i < j < k, and so on up to one top cell of dimension n, in the shape of the n-th oriental. The point o_n is the constant one: every δ_i is δ₀, every c_{ij} is 1, and the higher cells are the unit coherences.

**Lemma 4.** Θ_n satisfies Lemma 1's conclusions at the base point o_n.

*Proof.* Θ_n is Θ_{n−1} followed by the simplices that contain the vertex n. Pair each such simplex S without the vertex n−1 with S ∪ {n−1}, in order of dimension. The first pair is (δ_n, c_{n−1,n}), which is E at δ_{n−1}. In every later pair, the filler S ∪ {n−1} is an `inv` cell in which S occurs once, whiskered by `inv` cells, and all other faces are already present. By the lid lemma, S and its filler are determined up to `inv` cells by those other faces, so the pair is a retract of a telescope E over the cylinders with that boundary. Lemma 3 allows the retracts and moves the base point to o_n. ∎

**Theorem 5.** For every n ≥ 1 there are terms N_n over Θ_n, an `inv` filler of the n-simplex whose faces are the N_{n−1} of the faces, and κ_n, an `inv` cylinder from N_n[o_n] to the constant n-simplex at F(δ₀) that extends the κ_{n−1} of the faces.

*Proof.* By induction on n, with N₀ := F(δ) and κ₀ := 1. The boundary of N_n is given over Θ_n. At o_n, the cylinders κ_{n−1} join it to the boundary of the constant simplex. The lid lemma, applied to the filler of the constant simplex, gives a filler d of the boundary at o_n, together with a cylinder that joins the two. Lemma 4 extends d to N_n over Θ_n, and its computation cell composed with that cylinder is κ_n. ∎

| Condition | Where it comes from |
|---|---|
| (C1) N[c] is a cylinder from F(δ) to F(δ′), and `inv` | N₁, by (CYL-ind-inv) |
| (C2′) N[1] is joined to the reflexivity cylinder | κ₁ |
| (C3) N[c] ∗ N[c′] ⇒ N[c ∗ c′] | N₂ at the triangle with c₀₂ := c ∗ c′ and the identity filler |
| (C4) an `inv` cell Θ : c ⇒ c′ gives N[c] ⇒ N[c′], and so on in every dimension | (CYL-ind) on (c′, Θ), with the ends of c fixed, at d := 1_{N[c]}. For a cell between two such cells, the same with d := 1_{N[Θ]}, and so on |
| (C5) associativity, units, naturality and all higher coherences | N₃, N₄, … and the κ_n; the cells of (C4) are joined to those obtained from triangles with an identity edge by Lemma 1(2) |

*The step that needs care.* It is not enough to induct on c and then c′ for (C3). At the base, the goal is about N[1 ∗ 1], and 1 ∗ 1 is not literally 1, so κ₁ does not apply. Either (C4) is proved first and used at the unitor 1 ∗ 1 ⇒ 1, or the composite is a variable with a filler, as in Θ_n. The second way gives all dimensions at once. So condition 3's sketch, "at d′ = 1 both sides are ind(d) up to the computation cells", omits a use of (C4).

**Uniqueness.** Two systems N and N′ satisfying Theorem 5 are joined by `inv` cells in every dimension: apply the same induction to the simplices with a comparison between their ends. In particular, an action of a former that is built by hand for `inv` cylinders, stable under substitution, with (C2′), automatically has (C3)–(C5), because it is joined to ind. This would settle the open (C3)–(C5) entries for BREP at a change of Δ in `kernel-soundness.md`, for a kernel that has (CYL-ind).

**What it uses.**
- `uinv` (§1): every type above that mentions N over a generic simplex uses it.
- Composites and unit coherences of cylinders over Π (spec §5.3.1 and §5.1), for the oriental shapes.
- The lid lemma, on evidence cylinders too. For a proof-relevant scheme it is applied clause by clause, to the finite depth fixed in `s-forall-nat-draft.md` §2, item 3.
- Unconditional evidence: every cell that the proof supplies to a cylinder is a coherence, or is built by (DES), ind and composition from the given `uinv` cells.

## 4. Opaque definitions

Let o be an opaque definition with arity Δ_o, type B_o and marks M_o, whose interface records that its body has no C2 form. M_o has no gap mark and no bare atom (spec §1.6).

**Lemma 6 (reflexivity comparisons).** Let Q be a proof-relevant scheme that is not cyclic through a proof-relevant clause. For every cell a with Q-evidence e, there is a Q-comparison between conj(1; e) and e over the reflexivity cylinder of a, and one between e and itself.

*Proof.* By induction on the clause depth of Q, which counts the schemes that mark its clauses and the entries of its ∀-clauses' parameters. So the telescopes E over those parameters have their base points by the induction.
- *∃-clauses, in order.* The projection of conj(1; e) is the lid of πᵢ(e) along a cylinder joined to the reflexivity one by the fillers of the earlier clauses (`mark-schemes.md` §9.6). Its filler, corrected by unitors, is an `inv` cell between the two projections. If the clause is marked by a proof-relevant scheme, the induction gives the comparison of its evidence.
- *∀-clauses ∀ π : Π′, s carries R.* What is needed is Cmp_R between inst(e, π) and inst(e, π′) at a generic `uinv` cylinder p : π ⇝ π′. Apply (CYL-ind) to p. The type is that Cmp_R, over the action of s (Lemma 2). At p = 1 the base is the reflexivity comparison for R, which has smaller clause depth. The comparison for conj(1; e) follows in the same way, since its instances are conj of instances of e along the transported parameters.
- *Property clauses* need nothing, given uniqueness of evidence for property schemes (owed for user property schemes, `s-forall-nat-draft.md` §5.6). ∎

**Theorem 7 (conversion inside opaque arguments).** Let σ, σ′ : Δ_o be substitutions over Γ and c : σ ⇝ σ′ a cylinder of unconditionally `inv` cells, with a Q-comparison at each entry marked by a proof-relevant Q, no such Q being cyclic through a proof-relevant clause. Then:
1. There is an unconditionally `inv` cylinder o[c] : o[σ] ⇝ o[σ′] over the action of c on the faces of B_o. It uses the name o and its interface, and not the body.
2. If M_o has a proof-relevant scheme S, o[c] carries Cmp_S between the evidence that (opq-mark) gives at the two ends.
3. The cylinders o[c] satisfy (C1)–(C5) in every dimension.
4. After o is unfolded to its body b, o[c] is a cylinder b[σ] ⇝ b[σ′], and it is joined by `inv` cells to any other action of b on unconditional cylinders that is stable under substitution and satisfies (C2′). In particular this holds for the export b ⊗ P.
5. For every term t in which o occurs, applied to arguments anywhere, Lemma 2 gives t[c]. So nested opaque names and occurrences under formers and binders need no separate argument.

*Proof.*
1. Lemma 2 for t := o[id] over Π := Δ_o. The type A mentions o[δ′] at the generic point δ′ of E_σ. It is well formed by (op), because δ′ is a substitution into Δ_o whose marked entries carry their marks, and the entries marked by Q carry Q-evidence there. The base point of E_σ exists by Lemma 6. The faces of B_o may mention other opaque names. They are terms of lower dimension, so the induction of Lemma 2 covers them, with their interfaces only.
2. (CYL-ind) with A := the judgment that o[c] carries Cmp_S. At c = 1, κ joins o[c] to the reflexivity cylinder, and the base is Lemma 6 for S at the evidence of (opq-mark), moved along κ. This needs S not to be cyclic through a proof-relevant clause.
3. Theorem 5 at F := o[–].
4. Unfolding sends ind(A; d; σ′, c) to ind(|A|; |d|; |σ′|, |c|), which is well formed because |A| has no C2 form, and the evidence stays unconditional. Both actions are given over the generic E_σ and are joined at c = 1, by κ and by (C2′). Lemma 1(2) joins them. The uniqueness statement of §3 gives the higher cells.
5. Lemma 2 makes no assumption on the head of t beyond the C2 condition. ∎

**Example with a proof-relevant parameter.** Let Q(a : x → y) := ∃ r : y → x, ∃ ρ : a ; r ⇒ 1, with ρ marked `inv`, and let o have the arity (x, y : ⋆, (a : x → y)^Q) and the type y → x. The body may be r, or r ; a ; r, and a client can't tell. A cylinder from (a, r, ρ) to (a′, r′, ρ′) consists of an `inv` cell a ⇒ a′ and the comparison of evidence, an `inv` cell from the transport of r to r′ and one for ρ. The theorem gives an `inv` cell o[a; r, ρ] ⇒ o[a′; r′, ρ′]. Without the comparison there would be none to expect: with the body r, two unrelated right inverses of the same a would be joined.

**What is not covered.**
- *Cyclic proof-relevant schemes*, such as a right inverse whose cancellation cell again has a right inverse. There the target evidence must be conj(c; e), and the base of E_σ is σ with conj(1; e) in place of e. The rule then relates o at conj(1; e) to o at conj(c; e), and nothing yet relates o at e to o at conj(1; e). This needs a corecursive reflexivity comparison, that is, a closure certificate for Cmp_Q. [open, S89(e)]
- *Cylinders whose cells are `inv` by hypothesis or by a tower.* Conversion does not produce them.
- *Which comparisons conversion supplies.* The theorem takes the Q-comparison as given. That the conversions of the surface produce one at every proof-relevant entry is part of the conservativity argument (`s-forall-nat-draft.md` §5.4), not of this note.

## 5. Existing rules that become derivable

| Rule | Derivation | What must stay |
|---|---|---|
| (S-∀-nat), with its block per dimension | Theorem 5 at F := inst(e, –) | nothing |
| (S-conj), and conj for `ps`, at unconditional cylinders | A := the judgment that the end of c carries P, d := the evidence at the start | (S-conj) at cylinders with hypothesis or tower evidence; conj for gap marks, which A may not mention |
| (DES): t⁻ˡ, t⁻ʳ, λ_t, ρ_t, for t unconditionally `inv` | for t : u ⇒ v, induct on (v, t). A := (v ⇒ u) with d := 1_u gives the inverse. A := (t⁻ ; t ⇒ 1_v) with d := a unit coherence corrected by κ gives λ, and ρ is the same | (DES) at an ordinary `inv` variable and at tower evidence, which is most of its use |
| (DES-inv) | (CYL-ind-inv) | the same |
| actions of formers along unconditional cylinders, including (E-act) and the action of an opaque definition | Lemma 2, Theorem 7 | actions along all other cylinders (N, spec §5.2) |

*Correction.* The first version of this table claimed (DES) and (S-conj) except at tower evidence. It overlooked that the rule also excludes cells that are `inv` by hypothesis.

With evidence in A, the statements "a composite of `inv` cells is `inv`" (OP-inv) and "an interchanger with an `inv` factor is `inv`" (INV-fac) also follow at unconditional cells, by induction on those cells. They should stay: they are clauses of the mark judgment, which a checker applies without being given evidence.

**Not derivable:** (LIFT), (LIFT-inv), (BREP-cone) along model morphisms that are not `inv`, (FULL-mark), (INV-pt), (PS-fac), (OP-ps), and descent. They concern cells that are not `inv`, or have content beyond invertibility.

**The converse at cell types.** Given (DES) and actions of all formers along `inv` cylinders, ind(d) at a cell type is definable: d composed with the action of A's ends on c. So at cell types (CYL-ind) is equivalent to (DES) together with those actions, and it adds strength only where a term has no action, at neutral ∀-instances.

**What this says about condition 2.** (E-act) is not needed in order to use the rule, since the rule implies it. It is what the rule's soundness has to check.

## 6. Is it a simplification?

The rule could replace the planned (S-∀-nat) block, and any action rules for formers or opaque definitions, by one head, its computation cell and one mark clause, at the cost of the mark `uinv`. It does not replace (DES) or (S-conj), which are needed at `inv` hypotheses.

| | With (S-∀-nat) and exports | With (CYL-ind) |
|---|---|---|
| Heads for transport | a family per dimension for nat and its computation cells, and generated exports for each opaque definition | ind and κ |
| Marks | `inv` | `inv` and `uinv` |
| What a checker sees | many simple heads | one head that binds E_δ and a type A |
| Actions of formers | proved former by former | derived, at unconditional cylinders |

**Recommendation.** If the checks pass, adopt it for (S-∀-nat) and for conversion inside opaque arguments. Keep (DES) and (S-conj). Dropping the restriction to unconditional evidence (option 2 of the second check) would let the rule cover `inv` hypotheses, and so replace both, and would make `uinv` unnecessary. It needs a model in which tower-sourced cells are paths, and C is not one.
