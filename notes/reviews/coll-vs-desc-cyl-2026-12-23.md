# (coll) against (DESC-lax) / (DESC-cyl)

*2026-12-23, "Extend classifiers and fibration colimits", for "Settle the kernel mark judgment" (`descent-from-algebras.md` §3.2a). Argument level.*

## Answer: (a). (coll) follows from (DESC-lax), so it is a lemma. The converse fails.

**(a) (coll) from (DESC-lax), for every cosieve pushout.** (DESC-cyl) is not needed for this. The chain is:
1. (DESC-lax) is input N1 of `universality-carry-over.md`.
2. With N1, N3 (`alpha-lift-cocartesian.md`), (gen) and (img), (COLL′) holds: κ : K(H_T) → T is invertible for **every** T → I, with no fibration condition on T (`collage-equivalence-new-kernel.md`; the same argument is §6 of `archive/homs-of-glued-objects.md`, written independently).
3. The bifibration half, H ≃ H_{K(H)}, comes from K §2 (`conjectures/answered/universality-from-descent-kernel-2026-12-23.md`). Its gluing step is (DESC-lax) over the presented collage, and its uniqueness is directed Yoneda for the free algebra. It is also an instance of the graph lemma of `archive/homs-of-glued-objects.md` §§1–2.
4. *(coll).* Take χ : A → I and f : A₁ → Y, and put C := A ⊔_{A₁} Y.
   - By (COLL′), A ≃ K(H_A).
   - Pushing out along f gives C ≃ K(L), where L is the composite bimodule. The two finite pushouts commute.
   - So H_C ≃ H_{K(L)} ≃ L, which is (coll).

The point is that (COLL′) applies to an *arbitrary* A → I. So the fact that A ⊔_{A₁} Y is the total space of a glued fibration only when A → I is one does not matter.

**Not (b): (coll) does not give (DESC-lax) or (DESC-cyl).**
- (coll) computes the homs of the collage C of h.
- (DESC-lax) also asserts two further things, and homs give neither:
  - *Existence of the structure.* C → S ⊗ I carries an algebra α : C ×_{S⊗I} [I, S ⊗ I] → C. That is a map **out of** a comma, and it needs the comma's universal property, not C's homs.
  - *The descent equivalence.* Every fibration over S ⊗ I is such a collage, uniquely. That is (COLL′), together with the gluing.
- Without (DESC-lax) the only fibrations are those built from α's of products and commas, and over S ⊗ I nothing produces an α with a non-identity transition. So (coll) cannot replace it.

## Recommendation

State (DESC-lax), or (DESC-cyl) if §3.2a's first step needs it, together with (DESC-po) or (DESC-loc). Drop (coll) as an operation and keep it as a lemma.

The wanted results that (coll) gave (`pushout-homs-operation.md` §5: disjoint coproducts, 0 ≠ 1, sets ℕ/ℤ/Bool, homs of pasting diagrams with (susp), collages and cones) then all follow from (DESC-lax). They also need N3, (gen) and (img), through (COLL′).

*Caveat.* (COLL′) uses (img), in order to get (Ends) : Core(I) ≃ ⊤ ⊔ ⊤. If (img) leaves the kernel, (Ends) is the one finite statement to keep in its place.
