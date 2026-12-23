# Check: the free arrow as input

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request. Read: `conjectures/answered/free-arrow-2026-12-23.md`, its proof `conjectures/answered/free-arrow-proof-2026-12-23.md`, and the form (arrow) of `three-researcher-notes-judged.md` §2.1. Ledger S123. By hand, argument level. The researcher's script was run: 3,267 atoms, j ≤ 32, no failure. It tests the strict values of §2 only.*

Notation of the researcher's note: Sⱼ is (shape) at Dʲ with side inputs, Rⱼ the proposed rule for j-cells, Bⱼ = ⟦Dʲ⟧, I = B₁, T = Bⱼ ⊗ I, M the multimaps (L, –, R ▸ Z) with the gap after L.

## Verdict

**The proposal holds.** The rules Rⱼ, j ≥ 0, are equivalent to (shape) and (tensor) together, over the rest of the sheet. The four points:

| Point | Answer |
|---|---|
| The retract induction, §3, with sides and both inverse laws | **holds**; one compatibility to name (F-1); a second proof in §2 below |
| From (j, 1) to all lists, on the specified map | **holds**; it is the mirrored form of our own induction, with the same two provisos (F-2) |
| Failure in 𝒦ₙ at every cutoff | **right**: Rⱼ holds iff j < n. With the faces fixed, only the instance j = n fails, so **no instance j ≥ 1 is redundant** (§4) |
| On the sheet without a new program | **yes, as (arrow)**, which is equivalent to the researcher's rule; the type of the third entry has to be displayed (F-3) |

## 1. The rule and its three examples

The cell a stands in the gap before I, so the word of a[i] is D^d ⊗ D¹, and SC gives its boundary. With ∂(a ⊗ i) = ∂a ⊗ i + (−1)^d (a ⊗ 1 − a ⊗ 0):
- d = 1: u ; b → a ; v ✓
- d = 2: s · (p ▹ v) → (u ◃ q) · s′ ✓, the formula of `spec/05-derived-constructions.md` §5.3.1.

R₀ is S₁, literally.

## 2. The induction over globes

**The equivalence E : A(T) ≃ Cⱼ(M).** The first step is the first property of T with sides. It is about maps only, so the residuals on lists give it. The second step is Sⱼ with the right list (I, R), which the hypothesis allows, since it is for all lists. The third is Rⱼ. ✓

**The two maps.** u : Bⱼ₊₁ → T and v : T → Bⱼ₊₁ need E without sides only. ✓

**(a) and (b).** Write h · x for the action of h : (L, Y, R ▸ Z) on labels in Y. Three facts are used, for paths of whole lists:
1. h · E⁰(g) ≡ E(g plugged into h);
2. h · pad(x) ≡ pad(h · x);
3. h · top(y) ≡ top(h · y).

Then S(u\*g) ≡ g · top(E⁰(1)) ≡ top(g · E⁰(1)) ≡ top(E g), and E(v\*f) ≡ f · pad(η) ≡ pad(f · η) ≡ pad(S f). ✓

> **F-1.** The note announces two facts, 1 and 2, and uses 3 in (a). Its proof of 1 and 2 covers 3: the faces of top(y) are pastings of the labels, and "for any such pasting term t, compare applying h to t with doing t on the images" is what is needed. It should be listed.

*No coherence over a cylinder is used.* A cylinder is no pasting context. The note goes term by term, with each coherence over its own globular pasting under the vertex h, and substitutes afterwards. ✓ In pad everything lies over the generic globe, which is a pasting context. ✓

**The inverse laws.** The inverse of S is x ↦ u\*(E⁻¹(pad x)).
- S after it: top(E E⁻¹ pad x) ≡ top(pad x) ≡ x. ✓
- It after S: by (b), E⁻¹(pad(S f)) ≡ v\*f, so the value is u\*v\*f. By (a) without sides, S(u ; v) ≡ top(pad η) ≡ η, so u ; v ≡ 1 by the first property of Bⱼ₊₁. ✓

*It is not circular:* Sⱼ₊₁ is used without sides only, where it is the first property of Bⱼ₊₁.

**§1 of the note.** The correction ε′ is right: ε′ at f a is f(ηₐ) by the two naturalities, and the path g(p)⁻¹ · ηₐ carries ε′ to p. So a two-sided inverse gives contractible pairs (f, κ) with the given comparison, and these give (unit) and (unit-β). ✓

**A second proof of the step, by collapsing.** It agrees with the first and uses no top.
1. Let P be T with each end Bⱼ collapsed to a point, a pushout. A map P → Z is a cylinder labelling whose two ends are constant. Then each mixed label has a boundary with units at the ends, and moving along the unit cells makes it a label of the globe Dʲ⁺¹. Every step is an equivalence, in order of dimension. So P has the first property of Bⱼ₊₁, and P ≃ Bⱼ₊₁.
2. Pushouts are preserved by adding sides, by currying maps. So A(P) ≃ A(T) ×_{A(Bⱼ)²} A(B₀)² ≃ Cⱼ(M) ×_{Gⱼ(M)²} M², by E and Sⱼ. By step 1's count this is Gⱼ₊₁(M). ∎

## 3. From (j, 1) to all lists

**(j, 1) at the canonical map.** c ; d ≡ 1 because E⁰(d) ≡ q, and d ; c ≡ 1 because E⁰(d ; c) ≡ c · q ≡ E⁰(1). ✓ This uses the specified map, and no test by cells.

**(k, j) by induction on j.** It is `cells-of-structures-design-check-2026-12-23.md` §1.2 with the factors in the other order. The attachment of P = Bₖ ⊗ Bⱼ is a pushout along ∂Bₖ₊ⱼ → Bₖ₊ⱼ. Tensoring on the right by I and gluing the ends, it becomes one along ∂(k+j, 1), so one cell by (k+j, 1). The collapse of the ends of Bⱼ gives Bⱼ₊₁ by §2 above. ✓ The orientation needs no reversal: the suspended generators keep their signs for a right cylinder.

> **F-2.** The two provisos of the addendum (`cells-of-structures-check-2026-12-23.md` §5) apply here too.
> - Each step is an equivalence of data with arbitrary outside lists, not only a map. The note says so.
> - The new cell is identified as the total cell over the tree with the disks Dᵏ and Dʲ⁺¹ as vertices. Both candidate ends are coherences over that one tree, so (coh′) joins them, face by face. The reference to relative coherence over Steiner boundaries is not needed for this.

**All pasting contexts and lists.** Gluing on both sides along the same comparison, as in chapter 8 §8.4. ✓ The empty list is (prod) at n = 0, a separate rule, as the note says.

**The converse (§5 of the note).** (shape), the first property of the pairing, (tensor), and diagrams as inputs give Rⱼ with its comparison. ✓

## 4. The independence models

In 𝒦ₙ (`tensor-rule-independence.md` §1a) every rule but (tensor) holds, (shape) included. Given (shape), Rⱼ is the case (j, 1). So **Rⱼ holds iff j + 1 ≤ n**, and the first failure is at j = n. ✓ The square alone is not enough: 𝒦₂ has R₀ and R₁ and not R₂.

**With the faces fixed one gets more.** Take (arrow) at j, for given faces s, t.
- *j < n:* all cells are those of Cat_ω, and the rule holds.
- *j = n:* a cell s → t of maps out of I is one n-cell, so r at i is one (n+1)-cell. On the other side r may be any family over K. A family that is not constant has no lift. **It fails.**
- *j > n:* s and t may be families, and a cell s → t is a family Fₓ : sₓ → tₓ. For each point x of K it is the same as (pₓ, qₓ, rₓ), by the rule in Cat_ω. The boundary ∂_i(s, t; p, q) is formed at each x, since composites use the diagonal of K. **It holds.**

So 𝒦ₙ satisfies every rule of the sheet other than (tensor), and (arrow) at every j except j = n. **Each instance j ≥ 1 is independent of all the others**, together with the rest. The rule has no redundant instance above j = 0. For j = 0 I have no model.

*This agrees with Rⱼ failing for all j ≥ n:* a whole globe contains faces of dimension n.

## 5. On the sheet: the form (arrow)

> **(arrow) for all j is equivalent to Rⱼ for all j.** ✓

*Proof.* The boundary of a j-globe is two (j−1)-globes with a common boundary, and restriction sends it to the boundary of the cylinder data in the same way. Assume the rule for whole globes below j. Then restriction is an equivalence on boundaries, and an equivalence on whole globes is the same as one on each fibre. The fibre over (s, t) is the cells s → t on one side, and on the other the triples (p, q, r) with p : s[0] → t[0], q : s[1] → t[1] and r over the faces restricted from s and t. These faces are literally s[0], s[i] and so on, so p and q need no move. ∎

Its result is one cell and its comparison has three entries, so (lift) and (unit) keep their form.

> **F-3. The type of r must be displayed.** The sheet's SC checks a type and does not produce one. "The type that SC gives to a[i]" is not defined for j ≥ 2, where the boundary can be bracketed in several ways. So the rule should read: *∂_i is a displayed type over s, t, p, q which at p := a[0], q := a[1] is an operation-case type for the total cell a[i].* This is how (tensor) displays Ξ. Two displays give equivalent rules, since their ends are joined by coherence. The formulas of `spec/05-derived-constructions.md` §5.3.1 are one choice. The type of s[i] in ∂_i is the one displayed for s.

**Another way to cut S123's rule down.**

> **Proposition.** The rule of `tensor-as-lift.md` §1 at the lists (Dʲ, D¹), j ≥ 0, with D⁰ left out, gives (shape) for every disk with sides, (tensor), (arrow), and the rule of S123 for every list.

*Proof.* j = 0 is S₁. For j ≥ 1 the rule at (Dʲ, D¹) says (L, Bⱼ, I, R ▸ Z) ≃ Cⱼ(M), which with the first property of T is E. The first proof of §2 uses nothing else, so it gives Sⱼ₊₁, for each j on its own. Then Rⱼ is E after the inverse of Sⱼ. The rest is §3 and `tensor-as-lift.md` §2. ∎

**Recommendation: (arrow), with F-3.** I recommended S123's rule in `tensor-as-lift-check-2026-12-23.md` §5, before this proposal. (arrow) is better on standard 14. It assumes a universal property of one object, it names no other disk, no instance j ≥ 1 follows from the rest, and the strength is the same. S123's rule for all lists is then the derived rule for writing proofs. The Proposition is useful for the metatheory: there the thing contracted is one multimap over a closed list, which is closer to what is written for (shape) and (tensor).

*Should the rule exist?* The models show that an assumption of this strength is needed at every dimension. I see no earlier choice that would remove it: the disks of CaTT's contexts and the Gray product of inputs are both given, and this says that they agree.
