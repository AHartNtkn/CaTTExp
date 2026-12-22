# Induction on invertible cylinders

(CYL-ind) is the target rule for scheme instances (`s-forall-nat-draft.md` §5; ledger S66, S89). It was proposed in `parametricity-axiom.md` §3, and its soundness was checked in `reviews/cyl-ind-check-2026-12-22.md`. This note derives (C1)–(C5) from it in every dimension (§3), treats opaque definitions (§4), decides whether the comparison of evidence needs a second introduction rule (§5), and lists the kernel rules it makes derivable (§6). All of it is a hand argument [argued], under independent check. The rule is not in the spec yet.

*This is the final version for checking (2026-12-22, third version).* It follows the decision of `s-forall-nat-draft.md` §5.0: the cells of the cylinder are `inv` by any evidence, and there is no mark `uinv`. Evidence is compared by a judgment. The earlier versions restricted the cells, and claimed less about (DES) and (S-conj).

## 1. The rule, stated precisely

Let Π be a finite marked telescope over Γ, and δ a point of Π over Γ.

**Comparison of evidence.** For a proof-relevant scheme Q, an `inv` cylinder c : a ⇝ a′ and Q-evidence e for a and e′ for a′, there is a judgment q : e ≈_c e′. It can be declared in a telescope. Its introduction rules are refl_e : e ≈₁ e, and (≈-intro) of §5. It is read as a path over c in the space of Q-towers.

*It is needed at every level.* For a cell Θ : c ⇒ c′ of cylinders, and comparisons q over c and q′ over c′, there is a judgment q ≈_Θ q′ with refl, and so on upwards. Each use has a finite level. (C4) relates N[c, q] and N[c′, q′], and is false if q and q′ are not compared: with Q := ∃ Z : ⋆ and Θ := 1, q and q′ can be the identity and the swap of ⊤ ⊔ ⊤. Taking q′ to be the transport of q does not avoid this. From the 3-simplex on, q₀₃ is a composite in two ways, and the two have to be compared.

**The telescope.** E_δ is (δ′ : Π, c : δ ⇝ δ′, q⃗), where every cell of c is marked `inv` and q⃗ has one comparison for each entry of Π marked by a proof-relevant scheme. If Π contains comparisons, their targets are compared one level up. E_δ is a finite marked telescope, with base point (δ, 1, refl⃗). Below, c stands for (c, q⃗).

```
(CYL-ind)        Γ, E_δ ⊢ A,   Γ ⊢ d : A[δ, 1],   Γ ⊢ (δ′, c) : E_δ
                 ⟹   Γ ⊢ ind(A; d; δ′, c) : A[δ′, c],     κ_d : ind(A; d; δ, 1) ≅ d   inv
(CYL-ind-mark)   d m   ⟹   ind(A; d; δ′, c) m            for every mark m that A[δ, 1] may carry
```

A is a cell type, a mark judgment, a comparison, or a cylinder of these. When A is a judgment of evidence, κ_d is a comparison over 1. The parts of A that depend on E_δ mention no gap mark and no bare object atom (C2). Below, ind(d) over Γ, E_δ means the rule in the context Γ, E_δ at its generic point. Two points matter in what follows:

- **Π is any telescope over Γ, not only a clause context.** Γ may contain earlier cylinders. In particular Π may be the telescope of cylinders between two fixed ends, so that c varies with its ends fixed.
- **The mark clause is a clause of its own.** The rule gives an inverse of ind(d) and its cancellation cells, but `inv` asks for a tower of such data, which no finite use of the rule supplies.

## 2. Iterated telescopes

**Lemma 1.** Let Θ be Γ extended by E₁, …, E_n, each E_i of the form above over the telescopes before it, and let p be the point where all of them are at their base.
1. For A over Θ and d : A[p] there is a : A over Θ with a[p] ≅ d.
2. If a, b : A over Θ and a[p] ≅ b[p] by an `inv` cell, then a ≅ b by an `inv` cell over Θ.

*Proof.* (1) By induction on n. Over Γ, E₁, …, E_{n−1} there is a term of A at the base of E_n, and (CYL-ind) for E_n extends it. The induction runs from the last telescope to the first, so no hypothesis ever has to be moved past an E_i. (2) Apply (1) to the type a ⇒ b, with (CYL-ind-mark). ∎

**Lemma 2 (every term acts).** Let t be a term over Γ, Π without C2 forms (gap marks, the bare object atom), and let c : δ ⇝ δ′ be a cylinder as in E_δ. There is an `inv` cylinder t[c] : t[δ] ⇝ t[δ′] over the actions on the faces of t, joined to the reflexivity cylinder at c = 1. Its construction uses the type of t and the name of its head only. It does not recurse into t.

*Proof.* By induction on the dimension n of t, over the generic point of E_δ.
- *n = 0.* t is an object. A := (t[δ] → t[δ′]) and d := 1.
- *n > 0.* The faces of t are terms over Γ, Π of lower dimension, so they act, and a face shared by two others gets the same term both times, since t[c] is a function of t. These actions form an `inv` cylinder over the boundary of Dⁿ, with ends the faces of t[δ] and t[δ′]. A := the type of a top cell that extends it to a cylinder from t[δ] to t[δ′]. This is a type over Γ, E_δ. It mentions ind at the generic c, for the faces. At (δ, 1), the κ's of the faces join the boundary cylinder to the reflexivity cylinder, so the lid lemma (`mark-schemes.md` §9.6, Lemma F) gives an `inv` d.

In both cases t[c] := ind(A; d; δ′, c), and it is `inv` by (CYL-ind-mark). κ_d gives the last claim. ∎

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
| (C1) N[c] is a cylinder from F(δ) to F(δ′), and `inv` | N₁, by (CYL-ind-mark) |
| (C2′) N[1] is joined to the reflexivity cylinder | κ₁ |
| (C3) N[c] ∗ N[c′] ⇒ N[c ∗ c′] | N₂ at the triangle with c₀₂ := c ∗ c′ and the identity filler |
| (C4) an `inv` cell Θ : c ⇒ c′ gives N[c] ⇒ N[c′], and so on in every dimension | (CYL-ind) on (c′, Θ), with the ends of c fixed, at d := 1_{N[c]}. For a cell between two such cells, the same with d := 1_{N[Θ]}, and so on |
| (C5) associativity, units, naturality and all higher coherences | N₃, N₄, … and the κ_n; the cells of (C4) are joined to those obtained from triangles with an identity edge by Lemma 1(2) |

*The step that needs care.* It is not enough to induct on c and then c′ for (C3). At the base, the goal is about N[1 ∗ 1], and 1 ∗ 1 is not literally 1, so κ₁ does not apply. Either (C4) is proved first and used at the unitor 1 ∗ 1 ⇒ 1, or the composite is a variable with a filler, as in Θ_n. The second way gives all dimensions at once. So condition 3's sketch, "at d′ = 1 both sides are ind(d) up to the computation cells", omits a use of (C4).

**Uniqueness.** Two systems N and N′ satisfying Theorem 5 are joined by `inv` cells in every dimension: apply the same induction to the simplices with a comparison between their ends. In particular, an action of a former that is built by hand for `inv` cylinders, stable under substitution, with (C2′), automatically has (C3)–(C5), because it is joined to ind. This would settle the open (C3)–(C5) entries for BREP at a change of Δ in `kernel-soundness.md`, for a kernel that has (CYL-ind).

**What it uses.**
- No restriction on evidence: every type above that mentions N over a generic simplex has ind at `inv` variables.
- Comparisons at every level (§1), at the entries of Θ_n marked by proof-relevant schemes.
- Composites and unit coherences of cylinders over Π (spec §5.3.1 and §5.1), for the oriental shapes.
- The lid lemma, on evidence cylinders too. For evidence, a lid is the transport of the comparison, given by (CYL-ind).

## 4. Opaque definitions

Let o be an opaque definition with arity Δ_o, type B_o and marks M_o, whose interface records that its body has no C2 form at positions that depend on its arguments. M_o has no gap mark and no bare atom (spec §1.6).

**Lemma 6.** Let e be Q-evidence for a, and let C : a ⇝ a be a cylinder with an `inv` cell k : 1 ⇒ C between cylinders with fixed ends. Then e ≈_C e. Also conj(1; e) ≈₁ e, where conj(c; e) := ind(e) at the type "the end of c carries Q".

*Proof.* The first is (CYL-ind) on the cell k, with refl_e at k = 1. The second is κ. Q may be cyclic, since nothing recurses on its clauses. ∎

**Theorem 7 (conversion inside opaque arguments).** Let σ, σ′ : Δ_o be substitutions over Γ and c : σ ⇝ σ′ a cylinder of `inv` cells, with a comparison at each entry marked by a proof-relevant scheme, cyclic or not. Then:
1. There is an `inv` cylinder o[c] : o[σ] ⇝ o[σ′] over the action of c on the faces of B_o. It uses the name o and its interface, and not the body.
2. If M_o has a proof-relevant scheme S, the evidence that (opq-mark) gives at the two ends is compared over o[c].
3. The cylinders o[c] satisfy (C1)–(C5) in every dimension.
4. After o is unfolded to its body b, o[c] is a cylinder b[σ] ⇝ b[σ′], and it is joined by `inv` cells to any other action of b on `inv` cylinders that is stable under substitution and satisfies (C2′). In particular this holds for the export b ⊗ P.
5. For every term t in which o occurs, applied to arguments anywhere, Lemma 2 gives t[c]. So nested opaque names and occurrences under formers and binders need no separate argument.

*Proof.*
1. Lemma 2 for t := o[id] over Π := Δ_o. The type A mentions o[δ′] at the generic point δ′ of E_σ. It is well formed by (op), because the marked entries of δ′ carry their marks and evidence. The base point is (σ, 1, refl⃗). The faces of B_o may mention other opaque names. They are terms of lower dimension, so the induction of Lemma 2 covers them, with their interfaces only.
2. (CYL-ind) with A := the comparison over o[c] of the evidence at the two ends. The base is a comparison over o[1], which Lemma 6 gives from κ⁻ : 1 ⇒ o[1].
3. Theorem 5 at F := o[–].
4. Unfolding sends ind(A; d; σ′, c) to ind(|A|; |d|; |σ′|, |c|), which is well formed because |A| has no C2 form that depends on E. Both actions are given over the generic E_σ and are joined at c = 1, by κ and by (C2′). Lemma 1(2) joins them. The uniqueness statement of §3 gives the higher cells.
5. Lemma 2 makes no assumption on the head of t beyond the C2 condition. ∎

**Example with a proof-relevant parameter.** Let Q(a : x → y) := ∃ r : y → x, ∃ ρ : a ; r ⇒ 1, with ρ marked `inv`, and let o have the arity (x, y : ⋆, (a : x → y)^Q) and the type y → x. The body may be r, or r ; a ; r, and a client can't tell. A cylinder from a with evidence (r, ρ) to a′ with evidence (r′, ρ′) consists of an `inv` cell a ⇒ a′ and a comparison of the evidence, which gives an `inv` cell between r and r′. The theorem gives an `inv` cell o[a; r, ρ] ⇒ o[a′; r′, ρ′]. Without the comparison there would be none to expect: with the body r, two unrelated right inverses of the same a would be joined.

The theorem takes the comparison as given. Whether conversion can always supply one is the question of the next section.

## 5. The comparison needs a second introduction rule

**Proposition 8 [argued].** With refl as the only introduction rule, the comparison (S-coh′ at κ) ≈_c (S-coh′ at κ′) is in general not derivable for a coherence cell c : κ ⇛ κ′ between coherences with different heads. Conversion needs it, so conversion along ≈ would not be conservative.

*Proof.* Give each piece of evidence a label. Evidence by (S-coh′) at κ is labelled by the head of κ, (S-intro) and each certificate by its name, a variable by a variable label, and conj, ind and substitution keep the label. Read q : e ≈_c e′ as the usual path together with equality of labels. Then refl holds, E_δ is still contractible, since the label at the far end is determined, and so (CYL-ind) holds with its mark clause. The projections and the ∃-clauses ignore labels. A hypothesis with a ∀-clause is a natural section, which may read the label of its argument, since labels are constant along paths. In this reading the comparison above is empty when the heads differ.

Conversion needs it in the example of the first refuted request (`conservativity-reduction.md` §9, round 1). There Q(a : p ⇒ q) := ∃ b, c : p ⇒ q, d := f ; 1_y, a₀ is the coherence w → w at the word w = h ; 1, and a₁ := 1_d. Clause (ii) gives a₀ ≈ a₁, and both carry Q by (S-coh′). For f marked by a scheme with a ∀-clause over Q-marked cells, with values R := ∃ Z : ⋆, conversion makes the two values Z₀ and Z₁ equal, so Z₀ → Z₁ is inhabited. In the kernel, choose the section with value ⊤ at the label of a₀ and μ(X) at every other label. This gives ⊤ → μ(X), so the type is not inhabited. ∎

So the expectation in `s-forall-nat-draft.md` §5.1, that ≈'s cylinders are at fixed evidence, fails exactly at (S-coh′) for a proof-relevant user scheme. Choosing conj(c; e) as the target evidence does not help, since the evidence at both ends is fixed by the terms that the user wrote.

**The rule.** Let Q have clauses c₁ : A₁, …, c_r : A_r, some of them marked, and ∀-clauses.
```
(≈-intro)   c : a ⇝ a′ an inv cylinder,  e, e′ Q-evidence for a, a′
            qᵢ : an inv cell that extends c, q₁, …, q_{i−1} to a cylinder πᵢ(e) ⇝ πᵢ(e′)       for each ∃-clause
            rᵢ : e.i ≈ e′.i over that cylinder                                                  for each clause mark Qᵢ that is proof-relevant
            s  : inst(e, π) ≈ inst(e′, π′) over the action of the clause's term,
                 in the context extended by a generic cylinder π ⇝ π′                           for each ∀-clause with a proof-relevant value
            ⟹   intro(q⃗, r⃗, s⃗) : e ≈_c e′
(≈-β)       the cells and comparisons that (CYL-ind) derives from intro(q⃗, r⃗, s⃗) at each clause
            are joined to qᵢ, rᵢ, s   by inv cells and by comparisons one level up
```
- *Cyclic schemes: certificates.* The comparisons rᵢ may be given by a finite set of templates, as in a closure certificate (`mark-schemes.md` §9.2): each rᵢ is a premise, refl, or an instance of a template of the set.
- *Soundness [argued].* A tower is a point of the final coalgebra of a polynomial functor (Theorem 9.5). A path between two points is a compatible family of paths of their components, coinductively, and a path between two natural sections is a natural family of paths. That is what the rule and its certificates give. (≈-β) says that the components of the path are the given ones.
- *No loops collapse.* The rule compares the data of e and e′ over a cylinder that is given. It makes no cell of the kernel `inv` and joins no two cells that were not joined by the premises.
- *(≈-β) is needed.* Otherwise the cell derived at a clause and the cell supplied there are two unrelated choices with the same boundary. That is the defect that `comparison-triangles.md` describes.
- *Uniqueness is derived.* q ≈ intro(components of q): by (CYL-ind) on q it is enough at refl, where (≈-intro) one level up applies, with (≈-β).

**The two test cases.**
- *Round 1.* The clause cells b, c of (S-coh′) at a₀ and at a₁ are coherences with the same ends up to the cylinder, so they are joined by coherences. That gives q₁ and q₂, and Q has no marks on its clauses. So Z₀ → Z₁ is inhabited in the kernel, as conversion requires.
- *S89(e), a cyclic scheme.* Take RInv, whose clause ρ again carries RInv. For e against itself refl is enough, so Theorem 7 needs nothing new. For (S-coh′) at κ and at κ′, one template is enough: for a cylinder of coherences from κ to κ′, the evidence by (S-coh′) at its ends is compared. Its recipe takes coherences for the qᵢ, and the marks of the clause cells are again (S-coh′) at coherences, so rᵢ is the same template. Without certificates the comparison would need infinitely many steps.

**What conversion needs [argued].** The evidence at a proof-relevant entry has one of these forms:

| Form of the evidence | Comparison along a conversion |
|---|---|
| a variable, (opq-mark), (FULL-mark), projections and instances of these | congruence: (CYL-ind) in their arguments, from refl |
| conj(c; e), also against e | (CYL-ind), Lemma 6 |
| (S-intro) and certificates at one name, with converted components | congruence, from refl |
| (S-coh′) at one head, with converted arguments | congruence, from refl |
| (S-coh′) at two different heads | **(≈-intro)**, with the one template above if Q is cyclic |

Schemes with a ∀-clause have no (S-intro), certificate or (S-coh′), so the ∀-part of (≈-intro) is not used by conversion. It is stated because the rule is the same and is sound (standard 4). If it causes trouble in the gluing, it can be left out with no loss for conversion.

## 6. Existing rules that become derivable

| Rule | Derivation | What must stay |
|---|---|---|
| (S-∀-nat), with its block per dimension | Theorem 5 at F := inst(e, –) | nothing |
| (S-conj), and conj for `ps`, at every cylinder it accepts | A := the judgment that the end of c carries P, d := the evidence at the start | conj for gap marks, which A may not mention |
| (DES): t⁻ˡ, t⁻ʳ, λ_t, ρ_t, at every `inv` cell | below | nothing |
| (DES-inv) | (CYL-ind-mark) | nothing |
| actions of formers along `inv` cylinders, including (E-act) and the action of an opaque definition | Lemma 2, Theorem 7 | actions along cylinders that are not `inv` (N, spec §5.2) |

**(DES), also at `inv` hypotheses.** Let t : u ⇒ v be `inv`: by the judgment, as a variable marked `inv`, or by evidence, towers included. Then (v, t) is a point of the telescope based at (u, 1), because a marked variable may be instantiated by a cell with evidence.
- t⁻ := ind(1_u) at the type v ⇒ u.
- λ_t and ρ_t are ind at the types t⁻ ; t ⇒ 1_v and t ; t⁻ ⇒ 1_u. At t = 1_u the base is κ followed by a unitor.
- (CYL-ind-mark) makes all three `inv`. One t⁻ serves as left and right inverse.

There is no circle: neither the rule nor E_δ mentions (DES), and where §§2–4 use an inverse, this one serves.

The statements "a composite of `inv` cells is `inv`" (OP-inv) and "an interchanger with an `inv` factor is `inv`" (INV-fac) also follow, by induction on the `inv` cells, as evidence. They should stay: they are clauses of the mark judgment, which a checker applies without being given evidence.

**Not derivable:** (LIFT), (LIFT-inv), (BREP-cone) along model morphisms that are not `inv`, (FULL-mark), (INV-pt), (PS-fac), (OP-ps), and descent. They concern cells that are not `inv`, or have content beyond invertibility.

**The converse at cell types.** Given (DES) and actions of all formers along `inv` cylinders, ind(d) at a cell type is definable: d composed with the action of A's ends on c. So at cell types (CYL-ind) is equivalent to (DES) together with those actions. It adds strength only where a term has no action, at neutral ∀-instances.

## 7. Is it a simplification?

| | Without (CYL-ind) | With it |
|---|---|---|
| Heads for inverses and transport | four for (DES), conj, a family per dimension for nat and its computation cells, exports for each opaque definition | ind and κ |
| Mark rules | (DES-inv), (S-conj) | (CYL-ind-mark) |
| Comparing evidence | clause by clause, inside each premise | the judgment ≈, with refl, (≈-intro) and (≈-β), at every level |
| What a checker sees | many simple heads | one head that binds E_δ and a type A |
| Actions of formers | proved former by former | derived |
| Models | for (S-conj): the coinductive model, and C without tower sources | the same |

**Recommendation.** Adopt it for (S-∀-nat), (S-conj) and conversion inside opaque arguments, with (≈-intro). Once it is in, (DES) and (DES-inv) can be dropped from the rules and kept as definitions. That is a separate step, because every use of t⁻ˡ in the notes and in Rocq would then be a defined term, and the gluing for (DES) would have to be replaced by the one for ind, which is still owed.
