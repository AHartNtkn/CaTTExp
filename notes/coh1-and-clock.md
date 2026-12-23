# (S-coh₁) and `clock` from certificates

*2026-12-22, thread "Find unbiased rules for the kernel", ledger E32. Two rows of `kernel-shortcuts.md` that were "not known to be derivable". [argued; §1 checked 2026-12-23, `reviews/proof-versus-spec-conditions-2026-12-23.md` §8]*

**Answer.**
- **(S-coh₁)** follows from (CYL-ind) and a certificate with two templates per scheme. It had not been derived before. `cylinder-induction.md` §5 derives other things *from* it: the evidence at every other coherence, and the comparison of two such pieces of evidence. The derivation here gives only the restricted rule (§1.3).
- **`clock`** follows from a cyclic certificate for Inv, if a member of a certificate may be a transpose along [⟦D¹⟧, –]. The current format has "a former applied to members", which I read as allowing this. It adds no invertible cells of its own (§2).

The first should be checked before (S-coh₁) is removed. **`clock` was removed on 2026-12-23 because nothing uses it** (S95, `inv-certificates-uses.md`), so §2 is only a record. It would not be available if certificates may not conclude Inv.

## 1. (S-coh₁)

Let 𝒮 be the finite set of schemes reached from P by clause marks, all passing the generic check. Let n be the dimension where the check is made, and u : Dⁿ⁻¹.

### 1.1 The templates

**T1_Q, for each Q ∈ 𝒮.** Context: u, v parallel (n−1)-cells and x : u ⇒ v marked `inv`. Conclusion: x carries Q.
- *Recipe.* The generic check gives coherence cells c₁, …, c_k at x = 1_u. Let Aᵢ(v, x) be the i-th clause type, with the earlier clause cells already chosen. Take cᵢ(x) := ind(Aᵢ; dᵢ; v, x). The base dᵢ is cᵢ at i = 1, and for i > 1 it is cᵢ corrected along the `inv` comp cells of the earlier clauses (a lid).
- *Members.* cᵢ is `inv` by (COH-inv), so dᵢ is `inv` by (OP-inv), and ind carries the mark. So cᵢ(x) is `inv`. If the clause is marked Inv, this is the member. If it is marked Q′, the member is the instance of T1_{Q′} at x := cᵢ(x), suspended as needed. The evidence in that instance is ind evidence, which is complete.

**T0_Q.** Context: u. Conclusion: 1_u carries Q. The recipe is c₁, …, c_k themselves. The member for a clause marked Q′ is the instance of T1_{Q′} at x := cᵢ, which is `inv` by (COH-inv).

coh₁(u) := the instance of T0_P. Its projections are the recipe's coherences, as the spec asks. The number of templates is finite, and nothing appeals to (S-coh₁). The member "a coherence-case cell" of the format is used only at Inv, where it is (COH-inv).

### 1.2 What happens to `cylinder-induction.md` §5

One may define cohS(κ) as the instance of T1_P at x := κ, for every coherence κ. This is one term F(u, v, x) at a generic `inv` x. So the proof of Theorem 9(2) applies to it as written: two pieces of evidence are compared by refl and (CYL-ind). (1) is immediate. (3) is proved as before, by comp.

*Scope.* In C, ind at an `inv` cell whose evidence is a tower is not sound. coh₁ uses T1 only at coherences and at cells built from them by ind, whose evidence has no tower. So C is kept, as in §5.2 there.

### 1.3 Only the restricted rule comes out

The spec's rule had lost the condition that P has no ∀-clause with parameters (PR 2437). The derivation does not give the unrestricted rule.
- A certificate needs a member for the mark of *every* clause. For P(t : u → v) := ∀ (w : ⋆), (z : v → w). z Inv, the member would be evidence that a generic z is `inv`. No rule supplies one.
- (CYL-ind) does not supply it either. It moves evidence that is given at 1_u to other cells. It has a premise d at the base, and for this P there is none. In a model the rule says that a section over a based path space is determined by its value at the base point, which is true for every family A, ∀-clauses included.

So (CYL-ind) is not too strong. The fault was only in the introduction rule at 1_u.

*Also with ∀-clauses.* If a scheme has ∀-clauses and a user does supply evidence at 1_u, T1 without its recipe, that is conj, carries it to every `inv` cell. That is correct.

## 2. `clock`

**The rule.** s, t : a → a act by precomposition; u : s ⇒ t, v : t ⇒ s; the cells u ; v, (tu) ; (tv), (tv) ; (tu) and t·f are `inv`; W is a finite list of prefixes with a successor σ and `inv` comparisons w ⇒ σ(w) s. Conclusion: w₀·f is `inv`. The proof (`conjectures/answered/invertibility-certificates-r3-2026-11-23.md`, "One clock letter pays for one reversal step") is a coinduction over all w·A, with w ∈ W and A a *split contraction*: A : z → 0_m(y), with B : 0_m(y) → z, an `inv` cell A ; B ≅ 1_z, and tA, tB `inv`.

**Two worries, and why they are not obstacles.**
1. *The prefix grows.* It does not have to. One step replaces w·A by σ(w)·(sA), and the s goes into the new split contraction. So the prefix stays in the finite list W. No generic prefix is needed.
2. *The degree m grows.* This is the real difficulty. Suspension does not help, because it would also suspend s, t, u and v, which stay at the bottom. Instead let the target b of y : a → b be a generic object. A cell of degree m + 1 in 𝒦(a, b) with constant faces is a cell of degree m in 𝒦(a, [⟦D¹⟧, b]), and precomposition with s, t and w commutes with this. So the degree stays fixed, and b is replaced by [⟦D¹⟧, b].

**The certificate.** Fix the lowest degree m. One template C_w for each w ∈ W:
- *Context.* The clock's data; b : ⋆ generic; y : a → b; a split contraction (z, A, B, …) of degree m over y; a cell r with an `inv` cylinder r ≅ w·A.
- *Conclusion.* r is Inv.
- *Recipe.* The strip of u, v gives the split of s·(B ; A) through an `inv` cell. With h a left inverse of that cell, the two inverse candidates of sA are h ; (sB) and sB. Apply σ(w), and move the result along r ≅ w·A ≅ σ(w)·(sA). This is a fixed finite term, since m is fixed.
- *Members.* One cancellation is `inv` already. The other is, up to an `inv` cylinder, σ(w)·A′, with A′ a split contraction of degree m + 1 over sy. Its transpose is an instance of C_{σ(w)} at b := [⟦D¹⟧, b] and y := the constant cell at sy. The member is that instance, transposed back.

The generic r with its cylinder takes the place of "coinduction up to cylinders" in the original proof. So no member has to be conjugated, which the grammar would forbid (`inst` does not occur under ind).

**The root.** f is not a split contraction, but w₀·f is `inv` by one more step of the same kind: the two cancellations of w₀·f ≅ σ(w₀)·(sf) are σ(w₀) applied to split contractions. This is an (S-intro) whose two members are instances of C_{σ(w₀)}, transposed.

**What it needs from the format.** One member form: *if the transpose c̃ of c into [⟦D¹⟧, b] is a member, c is a member.* A cell of [⟦D¹⟧, b] has inverse data exactly when its components have, at every level, so this is compatible with the greatest fixed point. If "a former application to members, conjugated along named limit comparisons" is read as in the comma certificate, it is included. The text of the spec should say so.

**What it does not change.** `clock` fails in C, and so does this certificate: it is a cyclic certificate for Inv, so its conclusion rests on a tower. The condition of (EQ-pt), and everything else said about `clock` as evidence from a tower, applies to it unchanged. The marked gluing treats `clock` in its own section (Part II §3). It would then need that argument for this certificate, or the general one for cyclic certificates, which is recorded as open where a member is a former application.

## 3. What a check should look at

1. §1.1: that T1's clause types are the ones of the generic check, that lids of `inv` cells are `inv`, and that suspending a template that contains ind is allowed.
2. §1.1: whether an instance whose substitution contains ind evidence at the generic x counts as complete, as I read the grammar.
3. §2: that the split and both cancellations are terms at the lowest degree over a generic b, evidence for tA′ and tB′ included.
4. §2: the transposition of A′. Its faces are iterated units only up to unit comparisons, so pads are needed, as in Part II §3. The comparison goes into the cylinder r ≅ w·A.
5. §2: soundness of the transposed member with respect to the greatest fixed point.
