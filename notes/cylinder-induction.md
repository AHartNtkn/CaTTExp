# Induction on invertible cylinders

(CYL-ind) is the target rule for scheme instances (`s-forall-nat-draft.md` §5; ledger S66, S89). It was proposed in `parametricity-axiom.md` §3, and its soundness was checked in `reviews/cyl-ind-check-2026-12-22.md`. This note derives (C1)–(C5) from it in every dimension (§3), treats opaque definitions (§4), shows that the comparison of evidence needs no second introduction rule if (S-coh′) is stated at the generic identity (§5), and lists the kernel rules it makes derivable (§6). All of it is a hand argument [argued], under independent check. The rule is not in the spec yet.

*This is the final version for checking (2026-12-22, third version).* The independent check of §§2–4 (`reviews/cylinder-induction-derivations-check-2026-12-22.md`) read the second version, and its fixes F1–F4 are applied here. The unrestricted form, the new Lemma 3, Lemma 6 and §5 were checked after that (`reviews/cylinder-induction-s89f-check-2026-12-22.md`), and its fixes are applied too. It follows the decision of `s-forall-nat-draft.md` §5.0: the cells of the cylinder are `inv` by any evidence, and there is no mark `uinv`. Evidence is compared by a judgment. The earlier versions restricted the cells, and claimed less about (DES) and (S-conj).

## 1. The rule, stated precisely

Let Π be a finite marked telescope over Γ, and δ a point of Π over Γ.

**Comparison of evidence.** For a user scheme Q, an `inv` cylinder c : a ⇝ a′ and Q-evidence e for a and e′ for a′, there is a judgment q : e ≈_c e′. It can be declared in a telescope. Its only introduction rule is refl_e : e ≈₁ e (see §5). It is read as a path over c in the space of Q-towers.

*Which schemes.* At an entry marked by a scheme with a property certificate, and at every built-in mark, the comparison is not free: it is the certificate's instance (spec §3.9, "Certified entries"; `reviews/prop-exemption-check-2026-12-22.md`). At every other scheme it is a variable q. Theorem 9 depends on q not being free at Inv. The certificates of the object marks and of `mix` are in `object-mark-certificates.md`; §1.1 says how those entries fare. Below, "proof-relevant" means "with a free q".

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

### 1.1 One entry is enough

It is enough to have the rule for a telescope Π with **one** entry x : B:
```
Γ ⊢ a : B,   Γ, b : B, c : a ⇝ b inv, q⃗ ⊢ A,   Γ ⊢ d : A[a, 1, refl⃗]
⟹   ind(A; d) : A over Γ, b, c, q⃗,      κ_d : ind(A; d)[a, 1, refl⃗] ≅ d   inv
```
- c is a cylinder over the identity of the boundary of B: one cell, whose type is that of a cell a → b up to unitors.
- q⃗ is one comparison if the entry carries a user scheme or is itself a comparison, and nothing otherwise.

*The form with a cell c : a → b* (`rocq/Kernel/Ind.v`, entries without q⃗) gives this one. Write ν(c) for the cylinder made from c by unitors, with inverse ν̄. Move d along 1 ⇛ ν(1_a), use the rule at the type A[b, ν(c)], put c := ν̄(c_x), and move along ν(ν̄(c_x)) ⇛ c_x. The computation cell is then obtained as in step 5 below. With a comparison q this does not work directly, because q would have to be carried through ν. So for entries with a user scheme the rule should be stated with the cylinder over 1, which is also where refl lives.

*Status.* An earlier proof, by Lemma F and for entries without comparisons in effect, was checked in `reviews/cylinder-induction-prop0-check-2026-12-22.md` (CORRECT WITH FIXES H1–H3). The proof below replaces it. It covers user schemes, and does not use Lemma F or compare loops. It is checked: `reviews/cylinder-induction-prop0-second-check-2026-12-22.md` (CORRECT; its four points R1–R4 are now in the text).

**Moves.** Let Φ be a telescope for which the rule holds, with base point δ and generic point (y, c) of E_δ; c includes the comparisons. Write T_c(d) := ind(A; d)[y, c], and call T_c : A[δ, 1] → A[y, c] a *move along Φ*. The cylinders between two fixed ends form a telescope with as many entries as Φ, whose entries over marked ones carry comparisons. For θ : w ⇛ w′ between two such cylinders, the rule there gives the *fixed-end move* M_θ : A[y, w] → A[y, w′]. Write x ~ y if there is an `inv` cell between them, or, for evidence and comparisons, a comparison over 1. This relation is symmetric and transitive: comparisons are reversed and composed by the rule, as §6 does for cells.

All composites below are *defined by the rule*: c ∗ u by the rule on u, with base c, so that c ∗ 1 ~ c by κ. Comparisons are composed along with the cylinders in this way, so nothing but refl is needed to introduce them.

**Lemma 0.** Let n ≥ 1, and suppose the rule holds for every telescope with n entries. Then for moves along telescopes with n entries:
1. d ~ d′ implies T_c(d) ~ T_c(d′).
2. θ ~ θ′ implies M_θ(d) ~ M_{θ′}(d), and M_θ(d) ~ d if θ ~ 1.
3. M_{θ′}(M_θ d) ~ M_{θ ∗ θ′}(d).
4. Every move T has a composite of moves S with S(T d) ~ d.
5. The same S satisfies T(S y) ~ y.

*Proof.*
1. The rule on c. At c = 1 the base is κ, the given cell, and κ⁻.
2. The rule on the cell θ ⇛ θ′, one level up. At the identity both sides are the same term. If θ ~ 1, add κ.
3. The rule on θ′. At θ′ = 1 the left side is joined to M_θ d by κ, and the right side by (2), since θ ∗ 1 ~ θ.
4. *Construction.* By the rule on (y, c) there is c̄ : y ⇝ δ with base 1, so κ : c̄₁ ⇛ 1. Let ρ : c ⇛ c ∗ 1 be the reverse of the computation cell of c ∗ –. Let σ : 1 ⇛ 1 ∗ 1 ⇛ 1 ∗ c̄₁ be ρ at c = 1, followed by 1 ∗ κ⁻. By the rule on (y, c) there is ε : c ∗ c̄ ⇛ 1, with base σ⁻ at c = 1. For z : A[y, c] put S(z) := M_ε(T″_{c̄}(M_ρ z)), where T″ is the move based at y for the family A″(x, u) := A[x, c ∗ u].

   *S(T_c d) ~ d.* The rule on (y, c). At c = 1, by κ and (1), the goal is M_{ε₁}(T″_{c̄₁}(M_ρ d)) ~ d.
   - T″_{c̄₁}(z) ~ M_{1 ∗ κ⁻}(z), by the rule on the cell 1 ⇛ u that is moved along. At the identity both sides are joined to z.
   - By (3) and (2), the left side is joined to M_ℓ(d) with ℓ := σ ∗ ε₁ ~ σ ∗ σ⁻ ~ 1. The base of ε was chosen for this, so no coherence has to be compared with 1.
   - By (2), M_ℓ(d) ~ d.
5. S is a composite of moves, so by (4) and (1) it has a left inverse R. Then T(S y) ~ R(S(T(S y))) ~ R(S y) ~ y. The second step is (4) at d := S y. ∎

The inverses σ⁻, κ⁻ with their cancellations are (DES), which the rule gives by itself (§6), with comparisons reversed and cancelled in the same way. The cancellation σ ∗ σ⁻ ~ 1 is meant for the composite ∗ defined by the rule. §6 applies to it unchanged, or one compares ∗ with the kernel's composite by the rule on the second argument.

**Proposition 0 [argued, checked].** The rule for one entry, with its mark clause, gives the rule and κ for every Π. At entries with a gap mark this uses Lemma M of `object-mark-certificates.md` §5 (see "Gap marks" below).

*Proof.* Induct on the number n of entries, for all telescopes at once. Let Π = (Π₀, x : B), δ = (δ₀, a), and work over Γ′ := Γ, E_δ, with generic point z = (δ′₀, c₀; X), where X = (x′, c_x), with e′ and q if x is marked. The rule holds for Π₀ and for one entry, so Lemma 0 holds for both. The idea is to carry X back to the fibre over δ₀, instead of a forward. There X is a base value, so q never has to be taken apart.
1. *Carrying X.* Let (δ″, p) be the generic point of the telescope of Π₀ based at **δ′₀**, over Γ′. By the rule for Π₀ over Γ′ there is X^p, a value of the last entry over c₀ ∗ p, with its comparison to a. Its base value, over c₀ ∗ 1, is X moved along c₀ ⇛ c₀ ∗ 1. Put Z(p) := (δ″, c₀ ∗ p; X^p), a point of E_δ over Γ′.
2. *From Z(1) to z.* A[Z(1)] → A[z] is a composite of moves: one along the cell c₀ ∗ 1 ⇛ c₀, carrying the last entry with it, and then moves of the last entry alone. These are two one-entry moves: a move of x (with its evidence and comparison) along the computation cell, and a fixed-end move of (c_x, q), one level up. The second is where the one-entry rule is used at an entry that is a comparison. The cells and comparisons they need are computation cells and the cells of Lemma 0(1)–(3).
3. *From d to Z(c̄₀).* Let ε₀ : c₀ ∗ c̄₀ ⇛ 1 be as in Lemma 0(4) for Π₀. Carrying X^{c̄₀} along ε₀ gives a value X° of the last entry over (δ₀, 1).
   - The rule for one entry, at a, takes d : A[δ₀, 1; a, 1] to A[δ₀, 1; X°].
   - X° is defined as the carried value, so the move along ε₀ with the last entry carried goes from A[Z(c̄₀)] to A[δ₀, 1; X°]. Its inverse from Lemma 0(5) goes the way that is needed.
4. *From Z(c̄₀) to z.* The rule for Π₀ gives a move A[Z(1)] → A[Z(p)]. At p := c̄₀, its inverse from Lemma 0(5) gives A[Z(c̄₀)] → A[Z(1)], and step 2 leads to A[z]. Together with step 3 this is a term t(d) of A over Γ, E_δ.
5. *κ.* At (δ, 1), t(d) is literally P(d), for a composite P of moves from A[δ, 1] to itself. By Lemma 0(5) and (1) there is a composite of moves S with P(S d) ~ d. **Define ind(A; d) := t(S d).** Then ind(A; d)[δ, 1] = P(S d) ~ d, and this is κ_d.
6. *Marks.* Each move preserves marks by the one-entry mark clause, so S d and t(S d) have the marks of d. The joining cells are `inv` by the mark clause and (OP-inv). ∎

Lemma 0 and Proposition 0 use neither Theorem 5 nor Lemmas 3 and 4, so there is no circle. A checker never has to build a cylinder of a telescope. For the soundness argument this means that E_δ is the based path space at one cell.

*Which marks this covers.* The proof uses three things about a free q: refl, the one-entry rule at the marked entry, and the one-entry rule at comparisons, at every level. It uses nothing else about the scheme. The first three items were written by "Rewrite the kernel summary sheet" and read by this note's owner, who agrees.
- *Any scheme with a free q,* `cocart` and `cart` included: covered as written.
- *Certified entries:* E_δ has no variable q there, and any two pieces of evidence are allowed at the ends, as at Inv. The steps go through with q left out. The one place to look at is step 2: the evidence e^1 that was carried differs from e′, and the one-entry move from (x^1, e^1) to (x′, e′) is allowed because nothing relates the two.
- *Object marks.* `grpd_k`, `linv_p` and `trunc n` on an entry C : ⋆ are notation for further entries: s_C and ε_C, the pairs s_d and ε_d, and the filler fill_C beside the `grpd` datum. After unfolding, these are plain entries and `inv` cells. The comparison at the mark is the part of c at those entries. Covered. If the mark is certified, E_δ has no such part, and the previous item applies.

*Gap marks* [argued; checked with Lemma M in `reviews/object-mark-certificates-check-2026-12-22.md` §8]. Let x : (L, P, Q, R ▸ Z) with mix(P|Q) be the last entry of Π, where the inputs and Z may depend on Π₀. The only obstacle is in step 1: x^p has to carry the mark over the moved inputs, and a gap mark may not occur in A there. By Lemma M, x mix(P|Q) is interderivable with "□_x is `inv`", for a term □_x in the inputs, Z and x. That is a mark judgment without gap marks, so A may be the type of the entry together with this evidence, as a telescope of terms.
- *Base.* At p = 1, x^1 is joined to x′ by κ, with the inputs fixed. □_{x′} is `inv` by Lemma M (⇒), and one one-entry move carries this to □_{x^1}.
- *Step 1.* The rule for Π₀, at x^p and then at the evidence that □_{x^p} is `inv`, gives both for every p, and Lemma M (⇐) gives x^p mix(P|Q). So Z(p) is a point of E_δ. The same applies when X^p is carried along ε₀ in step 3.
- *Steps 2 and 3, moves of the last entry alone.* The inputs and Z are fixed. The one-entry rule at an entry with a gap mark asks only that both ends carry it.
- *Comparisons.* The evidence is evidence for `inv`, so there is no free q: the comparison is supplied by the certificate of `inv`. The entries c_x carry no gap mark, so the levels above need nothing.

So this needs Lemma M in both directions, as derivations stable under substitution. There is no circle: Lemma M (⇐) conjugates along an `inv` cell at one entry, which is the one-entry rule at a certified entry and not the telescope form. It does not need the action of A/⟦D¹⟧ on cylinders, since □_x is moved by the rule and not by an action. It also does not need the side condition on A to change. Lemma M rests on (MIX-intro) and C1′; without it, the rule for a telescope with a gap-marked entry would have to be assumed.

*What the check looked at.* Steps 1 and 2 at a marked entry, where the comparison q^p over c₀ ∗ p and its comparison with q one level up are used, and the claim that the rule for one entry is needed at entries that are comparisons, at every finite level.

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

**Definition.** A marked telescope Θ over Γ is *contractible* if it has a point p over Γ and an `inv` cylinder γ : p ⇝ θ over Θ, where θ is the generic point.

**Lemma 3.**
1. An iterated telescope as in Lemma 1 is contractible.
2. If Θ is contractible, and Ψ is a contractible telescope over the context Γ, Θ, then (Θ, Ψ) is contractible.
3. A retract of a contractible telescope, up to an `inv` cylinder, is contractible.
4. If Θ is contractible, both conclusions of Lemma 1 hold for Θ at **every** point p′.

*Proof.*
1. Build γ entry by entry with Lemma 1(1). The faces of each entry are the entries already built, and the value at p is the reflexivity cylinder.
2. Let q be the point of Ψ over Θ, and γ_Ψ : q ⇝ ψ. By Lemma 2, q acts along γ, which gives (p, q[p]) ⇝ (θ, q). Compose it with (1_θ, γ_Ψ).
3. Let s : Θ′ → Θ and r : Θ → Θ′ with ε : s ; r ⇝ id over Θ′. By Lemma 2, applied to the entries of r in turn, r acts along γ[s], which gives p ; r ⇝ s ; r. Compose it with ε.
4. Put γ″ := γ[p′]⁻ ∗ γ, a cylinder p′ ⇝ θ over Θ, and a := ind(A; d; θ, γ″), with E_{p′} taken over the telescope Θ. Then a[p′] is literally ind(A; d; p′, γ[p′]⁻ ∗ γ[p′]). (CYL-ind) along the cancellation cell γ[p′]⁻ ∗ γ[p′] ⇛ 1, with fixed ends, joins it to ind(A; d; p′, 1), and κ_d joins that to d. The second conclusion is the first at the type a ⇒ b, with (CYL-ind-mark). ∎

*Correction.* The earlier proof of part 4 joined a loop at p′ to the identity by Lemma 1(2), which does not apply to a loop. The repair is from the independent check (`reviews/cylinder-induction-derivations-check-2026-12-22.md`, F1). Parts 2 and 3 make explicit how the retracts of Lemma 4 are stacked (F2).

## 3. (C1)–(C5)

Write F(δ) for the value whose naturality is wanted: inst(e, δ), or any term over Π.

**The simplex telescopes.** Θ_n consists of points δ₀, …, δ_n of Π with δ₀ fixed in Γ, a cylinder c_{ij} for i < j, an `inv` cell c_{ij} ∗ c_{jk} ⇒ c_{ik} for i < j < k, and so on up to one top cell of dimension n, in the shape of the n-th oriental. The point o_n is the constant one: every δ_i is δ₀, every c_{ij} is 1, and the higher cells are the unit coherences.

**Lemma 4.** Θ_n satisfies Lemma 1's conclusions at the base point o_n.

*Proof.* Θ_n is Θ_{n−1} followed by the simplices that contain the vertex n. Pair each such simplex S without the vertex n−1 with S ∪ {n−1}, in order of dimension. The first pair is (δ_n, c_{n−1,n}), which is E at δ_{n−1}. In every later pair, the filler S ∪ {n−1} is an `inv` cell in which S occurs once, whiskered by `inv` cells, and all other faces are already present. By the lid lemma, S and its filler are determined up to `inv` cells by those other faces, so the pair is a retract of a telescope E over the cylinders with that boundary. Hence each pair is contractible over the entries before it, by Lemma 3(1) and (3), and Θ_n is contractible by Lemma 3(2). Its point p has composites c_{i,n−1} ∗ c_{n−1,n} and identity fillers. Lemma 3(4) gives the conclusions at o_n. ∎

**Theorem 5.** For every n ≥ 1 there are terms N_n over Θ_n, an `inv` filler of the n-simplex whose faces are the N_{n−1} of the faces, and κ_n, an `inv` cylinder from N_n[o_n] to the constant n-simplex at F(δ₀) that extends the κ_{n−1} of the faces.

*Proof.* By induction on n, with N₀ := F(δ) and κ₀ := 1. The boundary of N_n is given over Θ_n. At o_n, the cylinders κ_{n−1} join it to the boundary of the constant simplex. The lid lemma, applied to the filler of the constant simplex, gives a filler d of the boundary at o_n, together with a cylinder that joins the two. Lemma 4 extends d to N_n over Θ_n, and its computation cell composed with that cylinder is κ_n. ∎

| Condition | Where it comes from |
|---|---|
| (C1) N[c] is a cylinder from F(δ) to F(δ′), and `inv` | N₁, by (CYL-ind-mark) |
| (C2′) N[1] is joined to the reflexivity cylinder | κ₁ |
| (C3) N[c] ∗ N[c′] ⇒ N[c ∗ c′] | N₂ at the triangle with c₀₂ := c ∗ c′ and the identity filler, composed with unitors for the filler's whiskers by identities |
| (C4) an `inv` cell Θ : c ⇒ c′ gives N[c] ⇒ N[c′], and so on in every dimension | (CYL-ind) on (c′, Θ), with the ends of c fixed, at d := 1_{N[c]}. For a cell between two such cells, the same with d := 1_{N[Θ]}, and so on |
| (C5) associativity, units, naturality and all higher coherences | N₃, N₄, … and the κ_n; the cells of (C4) are joined to those obtained from triangles with an identity edge by Lemma 1(2) |

*The step that needs care.* It is not enough to induct on c and then c′ for (C3). At the base, the goal is about N[1 ∗ 1], and 1 ∗ 1 is not literally 1, so κ₁ does not apply. Either (C4) is proved first and used at the unitor 1 ∗ 1 ⇒ 1, or the composite is a variable with a filler, as in Θ_n. The second way gives all dimensions at once. It does not avoid (C4) at the unitor. The point p of Lemma 4 has 1 ∗ 1 where o_n has 1, and Lemma 3(4), which passes from p to o_n, uses a (C4) step. That step is a direct instance of (CYL-ind), so there is no circle. So condition 3's sketch, "at d′ = 1 both sides are ind(d) up to the computation cells", omits a use of (C4).

**Uniqueness.** Two systems N and N′ satisfying Theorem 5 are joined by `inv` cells in every dimension: apply the same induction to the simplices with a comparison between their ends. In particular, an action of a former that is built by hand for `inv` cylinders, stable under substitution, with (C2′), automatically has (C3)–(C5), because it is joined to ind. For a kernel with (CYL-ind), this settles (C3)–(C5) for BREP at a change of Δ through its parameters, along any `inv` cylinder. Changes under the binder, as in `r222-full-kernel.md` §3.6, are not covered. There Δ and Δ′ are not two points of one telescope over Γ, so the comparison is not an action along a cylinder, and its (C3)–(C5) stay with the argument of §3.6.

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

## 5. Comparing the evidence of two coherences

Theorem 7 takes the comparisons as given. Conversion has to supply them. The one case where refl and (CYL-ind) do not is a pair of coherences with different heads, each with its own (S-coh′) evidence. This is addition 1 of `reviews/cyl-ind-check-2026-12-22.md` §11.4, found independently there.

**Proposition 8 [argued].** With refl as the only introduction rule, and with (S-coh′) as it is stated now, cohS(κ) ≈_c cohS(κ′) is in general not derivable for a coherence c : κ ⇛ κ′ between coherences with different heads. Conversion needs it.

*Proof.* Give each piece of evidence a label. cohS(κ) is labelled by the head of κ, (S-intro) and each certificate by its name, a variable by a variable label, and conj, ind and substitution keep the label. Read q : e ≈_c e′ as a path together with equality of labels. Then refl holds, E_δ is still contractible, since the label at the far end is determined, and so (CYL-ind) holds with its mark clause. The projections ignore labels. A hypothesis with a ∀-clause is a natural section, which may read the label of its argument, since labels are constant along paths. In this reading the comparison above is empty.

Conversion needs it in the example of the first refuted request (`conservativity-reduction.md` §9, round 1). There Q(a : p ⇒ q) := ∃ b, c : p ⇒ q, d := f ; 1_y, a₀ is the coherence w → w at the word w = h ; 1, and a₁ := 1_d. Clause (ii) gives a₀ ≈ a₁, and both carry Q by (S-coh′). For f marked by a scheme with a ∀-clause over Q-marked cells, with values R := ∃ Z : ⋆, conversion makes the two values Z₀ and Z₁ equal, so Z₀ → Z₁ is inhabited. In the kernel, choose the section with value ⊤ at the label of a₀ and μ(X) at every other label. This gives ⊤ → μ(X), so the type is not inhabited. ∎

### 5.1 Is the rule (≈-coh) enough?

(≈-coh) says cohS(κ) ≈_c cohS(κ′). It gives the missing comparison, but alone it is not enough:

- *Higher levels.* Take three coherences κ₀, κ₁, κ₂ related by conversion. The comparison from κ₀ to κ₂ and the composite of the other two must be compared, because conversion does not distinguish them. The same holds for (≈-coh) at c = 1 against refl. So it would need a version at every level.
- *Clauses.* From (≈-coh), (CYL-ind) derives a cell between the clause cells πᵢ(cohS(κ)) and πᵢ(cohS(κ′)). Both are coherences, so a coherence joins them too. No rule relates the two cells. In the part of the kernel without formers they can differ: in the model with one object, one arrow, one 2-cell and 3-cells ℤ, (≈-coh) between different heads can be read as a path whose component is 1 ∈ ℤ, while the coherence is 0. This is the defect of `comparison-triangles.md`, a second chosen cell with no law. The same reading refutes the law for three coherences.

### 5.2 It can be derived, by stating (S-coh′) at one cell

(S-coh′) makes its check at one cell, the generic identity 1_u over the disk Dⁿ⁻¹ (`mark-schemes.md` §9.1). Then it concludes for every coherence. Conclude instead only there:

```
(S-coh₁)    Q passes the generic check                       ⟹   coh₁(u) : 1_u carries Q,   u : Dⁿ⁻¹ generic
definition  κ : p ⇒ q a coherence-case coh, so κ is inv,
            c_κ : 1_p ⇝ κ the cylinder with sides 1_p and κ
            and a unitor as top cell                          cohS(κ) := conj(c_κ; coh₁(p))
```
The generic check asks that Q, and every scheme its clauses name, have no ∀-clause with parameters (spec §3.9). (S-coh₁) itself is derived in `coh1-and-clock.md` §1 [argued, unchecked]. This is for user schemes. Evidence of Inv for a coherence stays (COH-inv), which c_κ uses, so the definition is not circular. The clause cells of coh₁(u) are the coherences of the recipe. A clause cell marked by a scheme Q′ carries cohS for Q′, one dimension up, as now. The cylinder c_κ is a point (q, κ) of the telescope based at (p, 1_p), so conj is ind at "κ carries Q", with (S-conj)'s scope.

**Theorem 9 [argued; (1) and (2) checked, `reviews/cylinder-induction-s89f-check-2026-12-22.md`; (3) corrected after that check].** With (S-coh₁) in place of (S-coh′):
1. Every coherence-case coh carries every scheme that passes the check.
2. For every cylinder of coherences from κ : p ⇒ q to κ′ : p′ ⇒ q′ there is a comparison cohS(κ) ≈ cohS(κ′) over it, derived from refl by (CYL-ind). These comparisons satisfy (C1)–(C5) in every dimension.
3. The clause cells of cohS(κ) are joined by derived `inv` cells to the ones that (S-coh′) chooses now, at every level.

*Proof.*
1. By the definition, since a coherence-case coh is `inv` by (COH-inv).
2. Let Π := (∂, u, v, x : u ⇒ v), x marked `inv`, with ∂ the boundary of Dⁿ⁻¹ and u, v parallel (n−1)-cells over it, and let F(u, v, x) := conj(c_x; coh₁(u)). This is evidence for a generic x, and cohS(κ) = F(∂p, p, q, κ) literally. So cohS is stable under substitution literally: cohS(κ)[σ] = cohS(κ[σ]). By (CYL-ind) over Π, with the comparison as A and refl at the base, F acts along every `inv` cylinder of Π. A cylinder of coherences is one, by (COH-inv). It needs no comparison at x, because Inv is exempt (§1). If Inv were compared, (COH-inv) at two heads would raise the same question again. Theorem 5 at F gives (C1)–(C5).
3. The projection of conj(c_κ; –) is ind at the type of the clause cell. By comp and the uniqueness of §3 it is joined to the lid of the recipe's cell along c_κ (`mark-schemes.md` §9.6). The lid is built from coherences, κ and an inverse κ⁻. The coherence κ* : q ⇒ p is also an inverse of κ, so κ⁻ is joined to κ*. Replacing κ⁻ by κ* gives a composite of coherence-case cells over the context of κ, and it is parallel to the cell that (S-coh′) chooses, so a coherence joins these two. The whole joining cell also contains comp and the cancellation cells of κ⁻, so it is `inv` but not a coherence. The marks of the clause cells are treated in the same way, one level down. ∎

*Models.* (S-coh′) is sound in every model of the unmarked kernel, and conj only where an `inv` cylinder is a path. Here conj is used along a cylinder of coherences, whose evidence uses no tower, so C itself is kept.

**Round 1.** a₀ and a₁ both have source d. cohS(a₁) is conj along a unitor of coh₁(d), and cohS(a₀) is conj along a₀ of the same coh₁(d). So they are compared, and Z₀ → Z₁ is inhabited. The labelled reading of Proposition 8 gives both the same label, so it no longer separates them.

**S89(e), cyclic schemes.** Take RInv, whose clause ρ again carries RInv. Theorem 7 needs only refl at a fixed e. For two coherences, Theorem 9 needs no recursion on the clauses, because one term F is compared with itself. So no certificate for comparisons is needed either.

**The comparisons that conversion must supply [argued].**

| Evidence at a proof-relevant entry | Comparison along a conversion |
|---|---|
| a variable, (opq-mark), (FULL-mark), projections and instances of these | congruence: (CYL-ind) in their arguments, from refl |
| e for a, used for a converted a′ | the target evidence is conj(c; e), and Lemma 6 and (CYL-ind) compare them |
| (S-intro) and certificates at one name, with converted components | congruence, from refl |
| cohS at one head or at two | Theorem 9 |

Conversion relates evidence of different forms in no other case, since ≈ is generated by A, U, D₀ and clause (ii) on cells and is a congruence on evidence. So with (S-coh₁), refl is the only introduction rule that conversion needs, and Theorem 7 applies to every conversion.

### 5.3 A stronger rule, not needed

A clause-by-clause introduction would build e ≈_c e′ from `inv` cells between the ∃-projections, comparisons of their marks, and comparisons of instances at a generic cylinder for the ∀-clauses. It is sound, since a path between towers is a compatible family of paths of their components. It needs a law that the derived cells at the clauses are the given ones, and certificates for cyclic schemes. It would let a user prove that two pieces of (S-intro) evidence agree. Conversion does not need it, so it is recorded here and not proposed.

| | (≈-coh) as a rule | (S-coh₁), comparison derived | Clause by clause |
|---|---|---|---|
| Rules added | the rule at every level, and a law for its clause cells | none; (S-coh′) gets weaker | the rule, its law, certificates |
| Enough for conversion | yes, with the laws | yes | yes |
| User can compare their own evidence | no | no | yes |
| Clause cells of cohS(κ) | coherences | terms derived along κ, joined to coherences by `inv` cells | coherences |

**Recommendation.** Take (S-coh₁).

## 6. Existing rules that become derivable

| Rule | Derivation | What must stay |
|---|---|---|
| (S-∀-nat), with its block per dimension | Theorem 5 at F := inst(e, –) | nothing |
| (S-conj), and conj for `ps`, at every cylinder it accepts | A := the judgment that the end of c carries P, d := the evidence at the start | conj for gap marks, which A may not mention |
| (DES): t⁻ˡ, t⁻ʳ, λ_t, ρ_t, at every `inv` cell | below | nothing |
| (DES-inv) | (CYL-ind-mark) | nothing |
| actions of formers along `inv` cylinders, including (E-act) and the action of an opaque definition | Lemma 2, Theorem 7 | actions along cylinders that are not `inv` (N, spec §5.2) |

**(DES), also at `inv` hypotheses.** Let t : u ⇒ v be `inv`: by the judgment, as a variable marked `inv`, or by evidence, towers included. Then (v, t) is a point of the telescope based at (u, 1), because a marked variable may be instantiated by a cell with evidence.
- *Models.* In C's own interpretation, (DES) is sound at tower evidence, and ind is not (`kernel-soundness.md` §46.2). So the derivation is for the models of (CYL-ind) only: the coinductive model and the marked gluing over C.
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
| Comparing evidence | clause by clause, inside each premise | the judgment ≈ with refl, at every level |
| Evidence for coherences | (S-coh′) at every coherence | (S-coh₁) at the generic identity |
| What a checker sees | many simple heads | one head that binds E_δ and a type A |
| Actions of formers | proved former by former | derived |
| Models | for (S-conj): the coinductive model, the marked gluing over C, and C itself without tower evidence (`kernel-soundness.md` §46) | the same, but (DES) loses C itself at tower evidence |

**Recommendation.** Adopt it for (S-∀-nat), (S-conj) and conversion inside opaque arguments, with (S-coh₁) in place of (S-coh′). Once it is in, (DES) and (DES-inv) can be dropped from the rules and kept as definitions. That is a separate step, because every use of t⁻ˡ in the notes and in Rocq would then be a defined term, and the gluing for (DES) would have to be replaced by the one for ind (`kernel-soundness.md` §46.3, argued, unchecked). It also has a cost: (DES) at tower evidence is sound in C itself, and ind is not.
