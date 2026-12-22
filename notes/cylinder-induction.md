# Induction on invertible cylinders

The rule (CYL-ind) proposed in `parametricity-axiom.md` §3 and taken as the target for scheme instances in `s-forall-nat-draft.md` §3 (ledger S66). This note derives (C1)–(C5) from it in every dimension (condition 3 of that section) and lists the kernel rules it makes derivable. All of it is a hand argument [argued], not independently checked. The rule is not adopted. Its soundness is checked separately.

## 1. The rule, stated precisely

Let Π be a finite marked telescope over Γ, and δ a point of Π over Γ. E_δ is the telescope (δ′ : Π, c : δ ⇝ δ′), where c is a cylinder with every cell `inv` by non-tower evidence, carrying a comparison of evidence at each entry marked by a proof-relevant scheme. The base point of E_δ is (δ, 1).

```
(CYL-ind)      Γ, E_δ ⊢ A,   Γ ⊢ d : A[δ, 1]    ⟹   Γ, E_δ ⊢ ind(d) : A,   κ_d : ind(d)[δ, 1] ≅ d   inv
(CYL-ind-inv)  d inv                              ⟹   ind(d) inv
```

A is a cell type, or a judgment of scheme evidence or a cylinder of such evidence. It mentions no gap mark and no bare object atom. Two points are needed below and were not explicit before:

- **Π is any telescope over Γ, not only a clause context.** Γ may contain earlier cylinders. In particular Π may be the telescope of cylinders between two fixed ends, so that c varies with its ends fixed.
- **(CYL-ind-inv) is a clause of its own.** The rule gives an inverse of ind(d) and its cancellation cells, but `inv` asks for a tower of such data, which no finite use of the rule supplies. Semantically ind(d) is a transport of d, so the clause has the rule's own soundness scope.

## 2. Iterated telescopes

**Lemma 1.** Let Θ be Γ extended by E₁, …, E_n, each E_i of the form above over the telescopes before it, and let p be the point where all of them are at their base.
1. For A over Θ and d : A[p] there is a : A over Θ with a[p] ≅ d.
2. If a, b : A over Θ and a[p] ≅ b[p] by an `inv` cell, then a ≅ b by an `inv` cell over Θ.

*Proof.* (1) By induction on n. Over Γ, E₁, …, E_{n−1} there is a term of A at the base of E_n, and (CYL-ind) for E_n extends it. The induction runs from the last telescope to the first, so no hypothesis ever has to be moved past an E_i. (2) Apply (1) to the type a ⇒ b, with (CYL-ind-inv). ∎

**Lemma 2 (every term acts).** Let t be a term over Γ, Π. For every `inv` cylinder c : δ ⇝ δ′ there is an `inv` cylinder t[c] : t[δ] ⇝ t[δ′] over the action on the boundary of t, joined to the reflexivity cylinder at c = 1.

*Proof.* By induction on the dimension of t. For an object term t, take A := (t[δ] → t[δ′]) and d := 1. For a cell, the boundary acts by induction. A := the type of a top cell of the cylinder over that action. At (δ, 1) the boundary action is joined to the reflexivity cylinder, so the lid lemma (`mark-schemes.md` §9.6, Lemma F) gives d. ∎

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
- Composites and unit coherences of cylinders over Π (spec §5.3.1 and §5.1), for the oriental shapes.
- The lid lemma, on evidence cylinders too. For a proof-relevant scheme it is applied clause by clause, to the finite depth fixed in `s-forall-nat-draft.md` §2, item 3.
- R1: every cell that the proof supplies to a cylinder is a coherence, a (DES) cell or a composite of given `inv` cells, so no tower evidence enters.

## 4. Existing rules that become derivable

| Rule | Derivation | What must stay |
|---|---|---|
| (S-∀-nat), with its block per dimension | Theorem 5 at F := inst(e, –) | nothing |
| (S-conj), and conj for `ps` | A := the judgment that the end of c carries P, d := the evidence at the start | (S-conj) at cylinders with tower evidence, if those are admitted there; conj for gap marks, which A may not mention |
| (DES): t⁻ˡ, t⁻ʳ, λ_t, ρ_t | for t : u ⇒ v `inv`, induct on (v, t). A := (v ⇒ u) with d := 1_u gives the inverse. A := (t⁻ ; t ⇒ 1_v) with d := a unit coherence corrected by κ gives λ, and ρ is the same | (DES) at tower evidence (R1) |
| (DES-inv) | (CYL-ind-inv) | the same |
| actions of formers along `inv` cylinders, including (E-act) and the action of an opaque definition | Lemma 2 | actions along cylinders that are not `inv` (N, spec §5.2) |

With evidence in A, the statements "a composite of `inv` cells is `inv`" (OP-inv) and "an interchanger with an `inv` factor is `inv`" (INV-fac) also follow, by induction on the `inv` cells. They should stay: they are clauses of the mark judgment, which a checker applies without being given evidence.

**Not derivable:** (LIFT), (LIFT-inv), (BREP-cone) along model morphisms that are not `inv`, (FULL-mark), (INV-pt), (PS-fac), (OP-ps), and descent. They concern cells that are not `inv`, or have content beyond invertibility.

**The converse at cell types.** Given (DES) and actions of all formers along `inv` cylinders, ind(d) at a cell type is definable: d composed with the action of A's ends on c. So at cell types (CYL-ind) is equivalent to (DES) together with those actions, and it adds strength only where a term has no action, at neutral ∀-instances.

**What this says about condition 2.** (E-act) is not needed in order to use the rule, since the rule implies it. It is what the rule's soundness has to check.

## 5. Is it a simplification?

The rule could replace the four (DES) heads, (DES-inv), (S-conj), the planned (S-∀-nat) block and any separate action rules by one head, its computation cell and one mark clause.

| | Now, with (S-∀-nat) | With (CYL-ind) |
|---|---|---|
| Heads for inverses and transport | four for (DES), a family per dimension for nat and its computation cells | ind and κ |
| What a checker sees | simple closed heads | a head that binds E_δ and a type A |
| Inverses at tower evidence | (DES) | (DES) must stay, or towers must be handled separately |
| Actions of formers | proved former by former | derived |

**Recommendation.** If the soundness check passes, adopt it for (S-∀-nat) and (S-conj). Keep (DES) as heads for now: R1 leaves tower evidence to it, and its heads are simpler for a checker. Whether tower evidence needs (DES) at all is the question that decides if (DES) can go.
