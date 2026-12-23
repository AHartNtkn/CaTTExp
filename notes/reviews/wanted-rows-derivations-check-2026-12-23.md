# Check of `wanted-rows-derivations.md` §§1–4 and 7

*2026-12-23, by "Find unbiased rules for the kernel", argument level. Read at PR 3003. §5 (BAut(F)) has another reader and is not covered here. §6 now contains no argument.*

## 0. Verdict

| Item | Verdict |
|---|---|
| (F⁺), §2 | **Sound**, for either variance. Cited theorem found, and a second proof given (§1) |
| Theorem 1, with step 2 | **Right** (§2) |
| Corollary 2 | **Right**; which base is used where is spelled out (§3) |
| §3, right adjoints | **Right after two repairs.** "g is monic since its composite is" is a false inference, but g is monic by the hypothesis. Step 3 should go through Corollary 2 (§4) |
| §4, n-categories by homs | **The definition is wrong for n ≥ 0, so the row is not obtained as written.** By it the walking arrow is `trunc 0`. Starting the recursion at sets repairs it, and the same proof then gives the usual statement (§5) |
| §7, Lemma 0ₖ and the (∞,k)-core | **Right**, step 2 with one more sentence (§6) |
| §1, recursion on ℕ | Right |

After the repairs of §§4–5 the rows for right adjoints and for n-categories stand.

## 1. (F⁺)

*Citation.* Gepner–Heine, *Colimits in oriented category theory*, arXiv:2608.02592, Theorem 4.7.3: every cocartesian fibration of (∞,∞)-categories is exponentiable, that is (Definition 4.7.1), base change along it preserves small colimits. This is exactly what is needed: W ↦ W ×_P N, from objects over P to objects over N. The cartesian case is its image under the duality that reverses all cells.

*A second proof.* Let N → P be the unstraightening of F : P → Cat_ω, and k : W → P. For any Z:
- maps W ×_P N → Z are maps W ×_P N → W × Z over W, with no condition on lifts;
- by straightening of arbitrary maps, these are lax transformations from F ∘ k to the constant functor at Z;
- so they are maps W ⊗ I → Cat_ω with F ∘ k at one end and constant at Z at the other.

The last description turns colimits of W over P into limits, because – ⊗ I preserves colimits. So W ↦ W ×_P N preserves them.

*Wording.*
- The cone lives over P: k : W → P is part of the base, as for ×_G in `core-and-points-operations.md` §2C. With that, L ×_P N may stand in the grammar of linear expressions in place of L ×_G A, for L over P and N → P a fibration in which neither W nor X occurs. The proof of the Claim there uses only that the sources preserve colimits.
- More generally k may be any map L → P with L linear, since L ↦ (L → P) then preserves colimits.
- The entry at the apex W ⊗ I has the source (W ⊗ I) ×_P N. When k does not depend on I this is not (W ×_P N) ⊗ I. The same holds for (F) and for A × W, so this is not new, but a rule for the directed cells of such a limit must use the first.
- In the counterexample, [2] is [1] ⊔ [1] *glued at the middle object*.

## 2. Theorem 1

*Step 1.* Right. The apex over which s, s′ and their cells live is W, and all sources are W ×_P M or W ×_P N, which (F⁺) allows. Being over W is a cell into P and is allowed too.

*Step 2.* Right. In detail, let σ : h_N m₀ ≡ m₁ h_M be the level-1 datum of m over W ⊗ I.
1. Let nᵢ be a right inverse of mᵢ. A map of fibrations n : N_h → M_h over W ⊗ I with ends n₀, n₁ needs h_M n₀ ≡ n₁ h_N. Since m₁ is invertible, take the cell whose image under m₁ is m₁ h_M n₀ ≡ h_N m₀ n₀ ≡ h_N ≡ m₁ n₁ h_N.
2. m n ≡ 1 is level 2 of (DESC-lax): the two cells mᵢ nᵢ ≡ 1 must be compatible with the data of m n and of 1. That is how the cell in 1 was chosen.
3. A left inverse is glued in the same way, separately. Inverse data on two sides asks for no relation between the two, so nothing else is to be checked.

The result is given by maps of fibrations. As data in Y they are plain maps over W ⊗ I. That is enough, since Y is monic over P and any inverse data will do.

"The lift is unique" gives what full faithfulness needs: Y → P is monic, so [I, Y] → [I, P] is, so [I, Y] → Y² ×_{P²} [I, P] is. The lift of the generic h is a section of it. The ends of the lift agree with the given ones for the same reason.

*Variance.* (DESC-lax) for cartesian fibrations is the image under the total duality, which keeps the order of ⊗. So the same W ⊗ I serves both, and the same [I, P] is used in (E′).

*Step 3.* Right.

## 3. Corollary 2

- *First use.* Fix the source over Core(P). Both sides are objects over Core(P) × P. They are cocartesian fibrations over the target P, being ι ↓ P and the pullback of (f ι) ↓ B along f. Theorem 1 with **base P, the target,** applies. Its hypothesis, over Core(P) in the target, is the hypothesis of the Corollary.
- *Second use.* Now both sides are cartesian fibrations over the source P, being P ↓ P and the pullback of B ↓ f along f. Theorem 1 with **base P, the source,** applies, and its hypothesis is the result of the first use.

So one never needs a fibration over P × P of mixed variance. The map preserves transport, since f preserves composites.

## 4. §3: a right adjoint from universal arrows

**Step 1: g is monic, but not for the reason given.** "Its composite with the projection to C is monic" does not imply that g is. *Example:* ⊤ → B(ℤ/2) → ⊤ has an invertible composite, and the first map is not monic. A reason that works:

> A cell g a ≡ g b, for a, b : W → Core(C), is a triple of u : a ≡ b, v : L₀ a ≡ L₀ b, and a cell saying that U v ∘ η₀ a and η₀ b ∘ u agree. Contract u. By universality of η₀ over Core(C), the pairs (v, cell) with v : L₀ a → L₀ a an arrow form a contractible object, with the element v = 1. This v is invertible, and being of type ≡ is a property. So the triples are the cells a ≡ b.

So Core(C) → K is monic. (img) needs that Core(C) → Core(K) is monic. That follows, as Core(K) → K is monic, and there the cancellation is legitimate: if i ∘ g′ and i are monic then g′ is.

**Step 2.** Right. The pseudo squares are needed here: with lax ones m would not preserve transport.

**Step 3** compares [I, K], whose third component is a map (W ⊗ I) × I → C, with a cell of type ≡ between two maps W ⊗ I → C, for every W. (C1′) alone says that (W ⊗ I) × I is (W ⊗ I) ⊗ I with its interchangers of type ≡. It remains to see that such a family is determined by its part at the ends of the first I and one cell. This is true, but takes an argument. It can be avoided:

> By Corollary 2, c : P → C is fully faithful as soon as it is so over Core(P)². There W is a groupoid, so W ⊗ I = W × I, and (W × I) × I is W times the commutative square. The square is two triangles joined by a cell of type ≡, by (C1′). So over Core(P)² an arrow of P is a triple (u, v, f′ ∘ u ≡ U v ∘ f), and given u, the pairs (v, cell) are the fibre of the hypothesis at f′ ∘ u, which is contractible.

The last sentence of Corollary 2 is then step 4. Step 2 is needed only in step 5.

**Step 5.** Right.

## 5. §4: n-categories by their homs

**The defect.** The recursion says, for all n ≥ −1, that K is `trunc n` when its homs over the core are `trunc (n − 1)`. Take K = I and n = 0. Core(I) is two points, and the homs are ⊤, ⊤, ⊤ and ∅, all of them `trunc (−1)`. So I is `trunc 0`. In the usual sense `trunc 0` means a set, and I is not one. In the same way `trunc 1` would be a category whose homs are posets. This is because going from (−1) to 0 by homs yields posets: that the arrows are invertible has to be asked separately.

Theorem 3 is true for the definition as written, but it is weaker than wanted. "Any two parallel (n+1)-cells agree" does not say that the (n+1)-cells are identities. The sentence "so the definition by homs over the core gives the usual one" is false for n ≥ 0. The definition comes from `core-and-points-operations.md` §2A, and `descent-and-what-it-gives.md` §4.5 uses it.

**The repair.** Start the recursion at sets. For K → U with U a groupoid:
- `trunc (−2)`: K → U is an equivalence. `trunc (−1)`: K → U is monic.
- `trunc 0`: d₀ : K → [∂D², K]_U, x ↦ (1_x, 1_x), is an equivalence.
- `trunc n`, n ≥ 1: the homs [I, K]_U over Core(K) ×_U Core(K) are `trunc (n − 1)`.

> **Theorem 3′.** For n ≥ 0, K is `trunc n` over U iff dₙ : [Dⁿ, K]_U → [∂Dⁿ⁺², K]_U, f ↦ (1_f, 1_f), is an equivalence.

That is the usual definition (`truncation-from-homs.md` §1), with any parameters.

*Proof.* Induction on n; n = 0 is the definition. Let n ≥ 1 and H := [I, K]_U over K ×_U K.
1. A k-cell of H over K ×_U K is a (k+1)-cell of K, and the same for boundaries. So dₙ for K is dₙ₋₁ for H, with cotensors over K ×_U K.
2. Both sides are fibrations in each variable. If E → S is one, so is its cotensor over S with a shape D: a map W ⊗ D → E over W → S and an arrow W ⊗ I → S give an arrow W ⊗ D ⊗ I → S by collapsing D, and transport of E gives the transported map. A boundary of cells is a finite limit of these. The map dₙ₋₁ is restriction along a map of shapes, so it preserves transport.
3. By the inductive statement over the groupoid Core(K) ×_U Core(K), the homs are `trunc (n − 1)` there iff dₙ₋₁ is an equivalence there.
4. By Theorem 1, once in each variable as in §3, this holds iff dₙ₋₁ is an equivalence over K ×_U K. ∎

So the note's own method gives the wanted row, in both directions. The filler of Theorem 3 follows.

*What changes elsewhere.* `descent-and-what-it-gives.md` §4.5 is right with the repaired definition: the homs between the vertices of a pasting diagram of dimension 1 are ⊤ or ∅, which are sets, and paths in a graph form a set by §4.8, so a free category on a graph is `trunc 1` in the usual sense. The definition in `core-and-points-operations.md` §2A has to be replaced.

*The case n = −1 of the note* (homs over the core contractible implies K → U monic) is right. By Corollary 2 applied to K → U, [I, K] ≃ K ×_U K. An arrow x → y then has an arrow back, over the inverse cell of U. The two composites have the same ends as 1, so they are joined to it, and the arrow is invertible. So [I, K] ≃ K and the diagonal K → K ×_U K is an equivalence. With the repaired recursion it is not needed.

## 6. §7: Lemma 0ₖ

*Step 2.* Right, with this detail. The component at a cell f : x → y of the boundary, over cells p : x ≡ x′ and q : y ≡ y′ already given, has the type f ; |q| ≡ |p| ; f′. After x′ and y′ are contracted it is f ; 1 ≡ 1 ; f′, and f′ is not yet one side of it. Compose with the units to get f ≡ f′. That is an equivalence of data, and now f′ can be contracted. The cells of the boundary of b are independent variables, and b is a variable whose type mentions them, so every step is an instance of induction.

*Steps 1, 3, 4.* Right. In step 1 the boundary of 1_a and 1_b as (k+1)-cells is a and a, b and b, so the two k-dimensional components are c₀ and c₁.

*The core.* Let X := |W|_k and let f, g : X → Y agree on W. Its generic (k+1)-cell is of type ≡, so [Dᵏ⁺¹, X] ≃ [Dᵏ, X]. So [Dᵏ⁺¹, E] is the object of cells of [Dᵏ, X] at which two maps to [Dᵏ⁺¹, Y] agree. Both factor through [Dᵏ, Y], and by the lemma it is the same to ask for agreement there. This is [Dᵏ, E]. Right.
