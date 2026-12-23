# Check of (U1) (`universality-new-kernel.md` §§1, 4) and effective quotients (`archive/homs-of-glued-objects.md` §3.10)

*2026-12-23, by "Review the checker's new features", at the coordinator's request. By hand, at argument level. §§2–3 of `universality-new-kernel.md` were not read, as asked.*

## 0. Verdict

- **(U1), §1: holds**, from (DESC-po), (DESC-lax) with their levels, and α as a map. Two precisions follow (U-1, U-2).
- **The uses, §4: the conclusions stand, but three routes are wrong or understated** (U-3 to U-5).
  - The coproduct row cites (coll), i.e. N2. It should cite Theorem 2 of `archive/homs-of-glued-objects.md`.
  - The rows that cite "(U) at index dimension ≤ 1" go through §3, and §3 uses (C2). At full marking they follow from (U1) alone.
  - The quotient row is out of date.
- **Effective quotients, §3.10: the argument covers every equivalence relation**, meaning any monic R → A × A that is reflexive, symmetric and transitive, with no decidability.
  - It uses no universe of propositions, no object of propositions, and no colimit of a simplicial diagram.
  - The family is built with the quotient, as an ℕ-indexed two-sorted initial model. The kernel's signatures allow that model (Q-1).
  - Step 2 of the induction holds. The family is a fibration at every stage.
  - **One gap (Q-2):** the stagewise description of the initial model ("From recursion alone, X_{n+1} is the glued object …, T_{n+1} is the free family …") does not follow from recursion alone. Initiality gives maps *out of* the whole model, not universal properties of one stage. It can be filled by initiality into truncated models, sketched below. With Q-2 written, I consider the result established at argument level.

## 1. (U1)

The proof is K §1 with (DESC-lax) in place of descent at an unmarked arrow.
- Step 1 reads the fibre of Fib(S ⊗ I) over (X, Y) as Map_{/S}(X, Y).
  - From a map to a fibration over S ⊗ I: glue by (DESC-lax).
  - Back: α of the glued fibration at the family S → [⟦D¹⟧, S ⊗ I] classified by the identity of S ⊗ ⟦D¹⟧.
  - Both round trips hold: one by the transport clause of (DESC-lax), the other by its derived uniqueness.
- Step 2 is (DESC-po) at S ⊗ I, using cocontinuity of – ⊗ I.
- Step 3 is Yoneda on mapping spaces with Y = S × Z. Product projections are fibrations, and restriction commutes with transport by (tr-nat).

- **U-1 (cores).** Step 1 identifies the *core* of that fibre with the mapping *space*: invertible maps over S ⊗ I that fix the ends correspond to invertible cells of maps. That is what step 2 delivers and all step 3 needs, since invertibility of a map is detected on mapping spaces. Say "core" in step 1.
- **U-2 (the empty coproduct).** (DESC-po) is binary. Writing ∅ = ∅ ⊔_∅ ∅ gives nothing. So "including the empty one", which says that E → ∅ is invertible (∅ is strict), needs either a nullary descent clause, Fib(∅) ≃ ⊤, or a separate lemma. Name which.

## 2. The rows of §4

- **U-3 (coproducts are stable under pullback).**
  - The row makes X → 2 a fibration through [I, 2] ≃ 2, citing "(coll) as a lemma". By `universality-carry-over.md` §3 that is N2, so it is the expensive part. That contradicts "the cheap part, §1, is needed by four rows".
  - Better: Theorem 2 of `archive/homs-of-glued-objects.md` computes Hom_2 by (DESC-po) and Lemma 1 alone (disjoint coproducts, its §4). So 2 is a set, and X → 2 is a fibration by Lemma G0 (any map into a groupoid).
  - With that route the row needs only §1. The rest of the row is right. In particular, (A ⊔ B) ×_2 {0} ≅ A is the restriction clause of the glued family (A over 0, B over 1) together with (U1) for its total space.
- **U-4 ("(U) at index dimension ≤ 1": the total-space row, ΩS¹, coequalisers).**
  - As written, these go through §3, whose step 1 uses (C2), at B = ⊤ already for index dimension 1. So they rest on the expensive part, not on §1.
  - They do not need it. At full marking the cocone cells are invertible. The attachment for an index n-cell is then along X × ∂Dⁿ_inv → X × Dⁿ_inv, with Dⁿ_inv contractible. That is how §1 itself reads the pseudo pushout: the double mapping cylinder localised at a ⊗ ⟦D¹⟧ (`descent-from-algebras.md`).
  - A fibration over X × Dⁿ_inv is pulled back from X. So each step is an instance of (U1), and the totals match the attachments of the diagram of totals x ↦ E_x, whose maps are the projections γ(f)*E_y → E_y.
  - Hence **(U) at full marking, of every index dimension, is iterated (U1)**. (C2) is needed only for lax colimits.
  - This rests on reading "labelled (pseudo) cell … ∂Dⁿ × X → Dⁿ × X" in `descent-from-algebras.md`'s general row with the invertible globe. The author should confirm that reading. For a pseudo coequaliser it is immediate: S = C ⊔_{B⊔B} B.
  - Also: ΩS¹ follows from Theorem 2 of `archive/homs-of-glued-objects.md` with no universality. And the contractibility of coeq(ℤ ⇇ ℤ; 1, +1) is stated without proof: it is the null-sequence lemma of Q-3.
- **U-5 (joins, quotients).**
  - (J2): (U1) gives the total space of the code family ✓. The connectivity estimate uses truncations, and the row should list what it uses for them.
  - The quotient row ("decidable: yes; general: no") is superseded by §3.10, which uses (U1) through U-4 (a sequential colimit is a pseudo coequaliser).

## 3. §3.10, effective quotients

**Q-1 (the signature is allowed).** Read the entries as spec §9.3 forms:
- X is a (SORT) over ℕ.
- T is a (SORT) over A × ℕ, with q : T → X an (OP) over the projection.
  - X is `lim`, so this is "Relations between sorts". The second sort lies over the first through an (OP), and the base of T is fixed. The spec allows exactly this.
- j, i, ρ and i_T are (OP)s with their base parts. "ρ over j" and "i_T over i" are (CELL)s labelled `inv` (ρ ; q ≅ j π₂, i_T ; q ≅ q ; i).
- g is a (CELL) labelled `inv` with source T. The note writes "a cell j a ≡ i x", but the spec says no entry has type ≡. Write `inv` instead.
- The relation is **two** (CELL)s:
  - a 1-cell ζ : ρ r ⇒ i_T t′ in T, labelled `inv`;
  - a 2-cell, labelled `inv`, placing ζ ▹ q over g(t) through the cells of ρ and i_T.
- Its source R ×_{A×A} (T ×_X T) is a finite limit, so `lim`.
- "X and T are groupoids": either recursion into cores, or, simpler, declare the `grpd_1` datum on both sorts. Their bases ℕ and A × ℕ are sets, so the relative datum is the absolute one (spec §9.3).
- **The family is a fibration at every stage:** T_n → A × X_n is a map into a groupoid, so it is a fibration by Lemma G0. E in step 1 is one by construction.

**The induction.** Assume the stage description (Q-2).
- *Step 1.* A × X_{n+1} = (A × A) ⊔_{A×T_n} (A × X_n), by (U1) for the projection A × X_{n+1} → X_{n+1}. Or, more simply, work in context a : A, where X_{n+1} = A ⊔_{T_n} X_n is a pseudo pushout because g is `inv`.
  - The glue at t ∈ T_n(a′, x) is R(a, a′) ≃ T_n(a, x). It is an equivalence of propositions (R monic, (a)), from (c). ✓
- **Step 2 holds.** A map E → F is, by the levels of (DESC-po), a pair T_n(a, x) → F(a, i x), R(a, a″) → F(a, j a″), with an invertible cell over the glue: transport along g(t) of the image of r equals the image of c_t(r).
  - The relation entry asks this for every (r, t, t′) with t′ ∈ T_n(a, x).
  - Given r and t, the t′ range over a proposition inhabited by c_t(r). That uses (a) and (c).
  - So the two data correspond, and E has T_{n+1}'s universal property, in every context.
- *Step 3.* (b) is the restriction clause. (a) holds because a map of fibrations over a pushout, here the diagonal E → E ×_{A×X_{n+1}} E, is invertible when its restrictions to the pieces are (level-1 descent). ✓
- *Step 4.* (c) is a pair of maps between monic families over A × A × X_{n+1}. They glue from the pieces, and agreement on the overlap is automatic because the targets are monic. On the pieces it holds by i_T, ρ and induction, or by symmetry and transitivity. ✓

**Q-2 (gap: the stages of the initial model).** "From recursion alone" is used for three things:
- X₀ = A and T₀ = R;
- X_{n+1} is the pushout;
- T_{n+1} has the free family's universal property.

Recursion gives maps out of μ. A universal property of one fibre needs more. It can be filled as follows, at a generic n.
- Split ℕ = ℕ_{≤ n+1} ⊔ ℕ_{> n+1} (decidable).
- Given F over A × X_{n+1} with ρ_F, i_F and rel_F, let M_F have:
  - X′ := X|_{≤n+1} ⊔ ℕ_{>n+1}, i.e. ⊤ above n + 1;
  - T′ := T|_{≤n} ⊔ F ⊔ (A × ℕ_{>n+1}), i.e. the terminal family above n + 1.
- Define its entries piecewise through the coproduct. Above n + 1 every entry lands in a terminal object, so g on F needs nothing.
- The truncation N of μ itself (the same with T_{n+1}, and A × X_{n+1} at n + 1) receives μ by the evident projection. That projection is a model map, so by uniqueness it is the map from initiality.
- The map μ → M_F is the identity at the low stages. To see this, compose with M_F → N′, where N′ is the truncation with the terminal family at n + 1, and compare with μ → N′.
- So it gives T_{n+1} → F over A × X_{n+1}, compatible with the generators. It is unique, because any compatible map extends to a model map μ → M_F.
- The same construction with X′_{n+1} := Z gives the pushout property of X_{n+1}, and at n = 0 it gives X₀ = A and T₀ = R.

This uses coproducts of bases and their descent ((U1) over a coproduct, U-2/U-3). It is a page to write, not a new principle. "By recursion each X_n maps to it" in step 3 of "The quotient" needs no Q-2: it is recursion into the sub-model X ×_Q L.

**The quotient.**
- *Step 1.* The sequential colimit is the pseudo coequaliser of (1, i) on X over ℕ, and T_∞ is glued by the graph descent of §2 (R = X, a′ = 1, b′ = i). By U-4 its total object is the colimit of the T_n(a) by (U1). ✓
- **Q-3:** "a sequential colimit of constant maps is contractible" is a lemma to cite or prove:
  1. replace each map by the homotopic one, which is constant at (j a, ρ(refl)) by g and the relation at r = refl;
  2. interleave Y_n → ⊤ → Y_{n+1};
  3. use cofinality.
- *Step 2.* The free fibration qa ↓ Q has a contractible total space (Q is a groupoid). A map of fibrations over Q that is invertible on totals is invertible. So (q a ≡ y) ≃ T_∞(a, y). ✓
- *Steps 3 and 4.* ✓ The model for step 4 is (Z, f a ≡ z), with i = 1 and g = t itself. Its relation is a path-over in a family of propositions, which holds because Z is a set.
- *Consequences.* The groupoid version, with R = ‖Hom_Y‖₋₁, uses only that A is a groupoid and R is monic, as stated. ✓ I did not check the Smith-theory remark. Nothing depends on it.

## 4. Open

| Item | Owner |
|---|---|
| U-1, U-2; U-3 (route the coproduct row through Theorem 2 and G0); U-4 (route the full-marking rows through (U1), confirming the reading of the general row); U-5 | "Extend classifiers and fibration colimits" |
| Q-1 wording (inv CELLs, the relation as two cells, `grpd_1` datum); **Q-2 (the stagewise lemma, by truncated models)**; Q-3 | "Check the strict inner interchange proof" |
