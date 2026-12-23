# Check of `archive/homs-of-glued-objects.md`: the lemma, ΩS¹ ≃ ℤ, sets and quotients, and (COLL′)

*2026-12-23, ledger E28. By "Verify coherence for homwise Steiner diagrams". By hand, argument level. Read against `descent-from-algebras.md`, the kernel sheet §6, `core-and-points-operations.md` §§2A, 2C, `full-by-image.md` and `collage-rule.md`. Taken as given: (img), (gen), the shape F (an entry with source W ×_K A), and the soundness of (DESC-po) and (DESC-lax).*

## Verdict

| Part | Result |
|---|---|
| Lemma 1, Theorem 2 | **Correct**, if descent is stated for every fibration (H1). They have to be stated for a family of sources (H2) |
| 3.1, ΩS¹ ≃ ℤ | **Correct.** Written out in §2, with the composition of loops |
| 3.2–3.7 | **Correct**, with H2 in 3.5 (graphs) and 3.6 |
| 3.8, paths form a set; 3.9, decidable quotients | **Correct** |
| 3.10, all quotients | **Correct.** Its use of universality can be removed (H4) |
| §6, (COLL′) from (DESC-lax), (DESC-po), (gen), (img) | **Correct**, with H5 and H6 |
| §6, "(COLL′) gives (E′), so (gen) cannot be avoided" | **Not shown.** The cited proof does not work for the present definition of a fibration (H7). Nothing else uses it |

## 1. The lemma and descent

> **H1 (descent must speak about every fibration).** The proof of Theorem 2 sends E to an *arbitrary* fibration F over C, and Lemma 1 uses F := s ↓ C, which is not given as a glued one. `descent-from-algebras.md` §3.2 states the levels k ≥ 1 for "maps between glued fibrations". That is too little: from it one cannot compare s ↓ C with anything. The levels have to say: *for any two fibrations F, F′ over B ⊔_A C, or over S ⊗ ⟦D¹⟧, a map F → F′ is given by maps of the restrictions, and a cell of type ≡ that compares them with the transports of F and F′.* For (DESC-lax) the transports are tr_c for the generating arrow. Then it follows, by lifting the identity, that every F is the glue of its restrictions. This is also what the form (LIFT) says, whose faces are arbitrary.

With H1 the reading of a fibration over C as (F_V, φ_F, ψ_F) is right. Checked:
- *Every P is allowed.* V is a groupoid, so F_V → V is a fibration with α = 1. Its pullbacks to P are fibrations, and P itself needs no condition. (DESC-lax) at S = P takes any map P ×_a F_V → P ×_b F_V over P. Then (DESC-po) attaches the ends along P ⊔ P → V.
- *The comparison is data.* A map of (F_V, φ_F, ψ_F) is a map over V **with** cells for φ and ψ. That is also what a morphism of models of H is, so the two agree at every level.
- *Variance.* Fibres are covariant, and α(e, u) appends u at the end. So p·x is "x, then p", from H_a to H_b.
- *(–) ⊗ I and orientation.* An arrow of [I, X] from u to u′ is a square with a cell g u ⇒ u′ f, for the same ⊗ that is used in P ⊗ I. In the fibre this gives g_* u_* e → u′_* f_* e → u′_* e′, which is what α needs. For the opposite cell there would be no such map. So the definition of a fibration and the cylinder of (DESC-lax) are oriented together: reversing 2-cells turns the statement for – ⊗ I into the statement for I ⊗ –, with [I, –] replaced by its mirror image. So `descent-from-algebras.md` §4, item 4 is settled as soon as item 1 there is.
- *H is a legal signature.* The sources P ×_a X and R ×_{a′} X are limits. One detail: a label `inv` needs an invertible base part (sheet §6). The base part of r : R ×_{a′} X → X is b′ : R → V, which is not invertible. So the entry has to be R ×_{a′} X → R ×_{b′} X over R, as the words "an equivalence over R" say.

> **H2 (families of sources).** Lemma 1 and Theorem 2 take a point s : ⊤ → C. In 3.6 ("s in A", for any A), and in 3.5 for a graph with a set V of vertices, the result is needed for all s at once. From a statement at a generic point one cannot pass to the family; that is the test at a point that this note avoids. *Repair:* take s : W → C for any W, and T(W) = W ↓ C in place of s ↓ C. It is free on W → C by the same three cells (`descent-from-algebras.md` §2.5 at h′ ≅ α ∘ T(h′ ∘ η_W)). In Theorem 2 take W := V and e : V → X over 1_V. Then H ≃ V ×_C [I, C] ×_C V. In 3.6 take W := A: E is ([I, A], ∅), so the arrows from A to B form ∅, as an object over A × B. The proofs do not change.

- *Consequences read.* 3.4 and 3.5, step 1: X splits over a finite V because every map to a groupoid is a fibration, and then the entries are solved one vertex at a time. 3.5, step 2: "`trunc (n − 1)` over U" is an Inv of a map of objects over an iterated core U′ → U. That is again an entry with a source W ×_U A, so the locus exists. 3.7, step 2: the loops of A ⊔ B split because the arrows from A to B form ∅ (as a family, H2) and A → A ⊔ B is fully faithful, so monic.
- *Stability of coproducts, used throughout, without a circle.* Let E → ⊤ ⊔ ⊤ have fibres U₀, U₁. The inclusions give U₀ ⊔ U₁ → E. Level 1 of (DESC-po) at A = ∅ gives E → U₀ ⊔ U₁ over ⊤ ⊔ ⊤ from the maps U_j → (U₀ ⊔ U₁)_j. One composite is 1 by level 2, the other by the universal property of U₀ ⊔ U₁. Universality is not used.

## 2. ΩS¹ ≃ ℤ in full

S¹ := μ(X; x : ⊤ → X; ℓ : x ≡ x), and ℤ := μ(X; z : ⊤ → X; s : X → X, `inv`).

1. *Fibrations over S¹.* S¹ is ⊤ ⊔_{⊤ ⊔ ⊤} ⊤. By (DESC-po) with H1, a fibration F is an object F_x with an equivalence ℓ_F : F_x → F_x. A map F → F′ is a map h : F_x → F′_x with a cell h ℓ_F ≡ ℓ_{F′} h.
2. *The codes.* Let E be glued from (ℤ, s). For every F, a map E → F is a map ℤ → F_x with a cell for s, so it is a morphism of models once a point f of F_x is named as the image of z. By initiality it exists for every f and is unique up to ≡. Uniqueness needs level 2 of (DESC-po).
3. *Encode.* x ↓ S¹ → E, (c, u) ↦ α(z, u). It is the map of fibrations that sends 1_x to z.
4. *Decode.* E → x ↓ S¹ is the map of step 2 for F := x ↓ S¹ and f := 1_x. Here F_x = Hom(x, x), and ℓ_F is u ↦ ℓ ∘ u. So on the fibre it is ℤ → Hom(x, x), n ↦ ℓⁿ. This is where H1 is needed.
5. *Cancellation.* decode ∘ encode fixes 1_x, so it is 1 by the freeness of x ↓ S¹. encode ∘ decode fixes z, so it is 1 by step 2. At the fibre over x: **Hom(x, x) ≃ ℤ.** ∎
6. *These are loops of type ≡.* S¹ is a groupoid: Core(S¹) is a model, so Core(S¹) → S¹ has a section, and it is monic. Then [I, S¹] ≃ S¹, and Hom(x, x) is the object of cells x ≡ x. Without this step the result is about arrows x → x only. **The note should say it.**
7. *Composition is addition.* For a loop v let v_* : ℤ → ℤ be transport in E. The cell s s ≡ s s makes s a map of fibrations E → E, and maps of fibrations commute with transport. So v_* s ≡ s v_*. By initiality v_* is n ↦ n + v_*(z), with + defined by recursion on n. Hence encode(v ∘ u) = v_*(encode u) = encode u + encode v. So the equivalence is one of groups. ∎

*Values:* encode(ℓ) = s z = 1, encode(ℓ⁻¹) = −1, and ℓ ∘ ℓ⁻¹ goes to 1 + (−1) = 0.

## 3. Sets and quotients

**3.8.** Correct. Step 1 needs P ×_a Core(H) to be a groupoid. It is, as a pullback of groupoids over the groupoid V. In step 3, a loop of P ×_a H at (p, x) is a loop of P, trivial, and a loop of H at x, over V, where loops are trivial.

**3.9.** Correct. One line to add for "sends related elements to equal functions": split R × A by the value of r(x, z), by stability of coproducts. On each part symmetry and transitivity give the value of r(y, z).

**3.10.** Correct. The three steps named by the author:

- *Step 2 of the induction.* By (DESC-po), a map E → F over A × X_{n+1} is a pair u : T_n → F, w : R → F with a cell over A × T_n. That cell has the parameters (r, t) with r in R(a, a′) and t in T_n(a′, x). It joins w(r) to u(t′), where t′ is the element that (c) gives from (r, t). In the signature the relation has the parameters (r, t, t′). The projection (r, t, t′) ↦ (r, t) is an equivalence: its fibre T_n(a, x) is a proposition by (a), and it has an element by (c). So the two kinds of data are the same, and no operation producing t′ is missing. The uniqueness cells agree in the same way. ∎
- *"From recursion alone".* This is the usual argument with n as a parameter. Put M′₀ := (A, R), and let M′_{n+1} be the pushout with the free family over it, built from M_n. Then M′ is a model by way of M′ → M. Recursion gives M → M′, and the two composites are identities, the first by initiality and the second because M → M′ is a morphism. It uses ℕ ≃ ⊤ ⊔ ℕ and stability over it. The entry q : T_n → X_n adds no new points to X, since q(ρ r) and q(i_T t) are given.
- *Step 1 of "The quotient".* True, but universality can be avoided:

> **H4 (no universality is needed).** Apply Lemma 1 to E := T_∞ over Q, with W := A and e(a) := ρ(refl_a).
> 1. By (DESC-po), a map T_∞ → F over Q is a family of maps f_n : T_n → F over Q with cells f_n ≡ f_{n+1} ∘ i_T. By definition that is a map over Q from the coequaliser S of 1 and i_T on ⊔ₙ T_n. So no statement about the total object of T_∞ is used.
> 2. For any maps f : Y → Z and g : Z → Y, coeq(1_Y, g f) ≃ coeq(1_Z, f g), by comparing maps out of them. Take Y := ⊔ₙ T_n, Z := A × ℕ, f(t) := (a, n) and g(a, n) := ρ_{n+1}(refl_a). Then g f ≡ i_T, by the cell g of the signature and (a). And f g is (a, n) ↦ (a, n + 1).
> 3. coeq(1, succ) on A × ℕ is A: a map out of it is h : A × ℕ → Z′ with h ≡ h ∘ succ, so by recursion on ℕ a map A → Z′.
> 4. So maps T_∞ → F over Q are maps A → F over q, by restriction along e. Lemma 1 in the form H2 gives A ↓ Q ≃ T_∞. Q is a groupoid, by recursion into its core. Hence (q a ≡ y) ≃ T_∞(a, y). ∎

So 3.10 uses (DESC-po), recursion, and the shape F, and nothing else. Steps 3 and 4 of "The quotient" are correct. In step 3 the model to map to has the sorts X ×_Q G and T ×_X (X ×_Q G). In step 4 it is X := Z × ℕ with T := A × ℕ, embedded by (1, f). It is monic over A × Z because Z is a set.

- *The locus for the claim* has to be made in two stages: first the n with (a) and (b), then, over it, the n with (c). (c) is an Inv only when T_n is known to be monic.
- *"The homs of a 0-truncation":* correct. Only "A is a groupoid" and "R is monic" are used, and in step 4 a map from Y to a set respects ‖Hom_Y‖₋₁ by itself.

## 4. (COLL′), §6

**Part 1, κ is fully faithful.** Correct in the new form. Steps 1–7 of `collage-rule.md` §4.1 were read again with α in place of distinguished cells.
- *Step 2* is simpler: "preserves lifts" is one Inv of a cell between maps out of T E, so it is always the statement for the whole family.
- *Step 3, the piece H ⊗ I.* A map there is its two ends with a cell, by H1. If the ends are invertible, so is the map.

> **H5 (the attachments that invert a 2-cell).** The step cites Lemma L and (L3), which were proved with the removed fibration types. Here is a proof from the two operations. Let F, F′ be fibrations over Q ⊗ D²_inv ≃ Q ⊗ I, pulled back to Q ⊗ D². D² is I ⊗ I with two opposite sides collapsed. So by H1 for (DESC-lax) over S = Q ⊗ I and (DESC-po) for the collapse, a map between the pullbacks is a pair h₀, h₁ of maps over the two 1-cells with a cell h₀ ≡ h₁ relative to the ends, because the transports along the 2-cell are identities. The pair (h₁, cell) can be contracted. So the map is h₀, that is, a map over Q ⊗ I. By (DESC-po), maps over K are then the maps over K⁰ for fibrations that are defined over K. ∎

> **H6 (both variances).** Steps 3 and 4 use descent for **cartesian** fibrations over the source copy of K, and step 5 uses it for cocartesian ones over the target. The note says "in both variances", but §5 and `descent-from-algebras.md` §3.2 state only one. The cartesian form must be stated too, or be given by a duality of the rules. It is the image of the other one under the duality that reverses cells of **every** dimension: that duality keeps the order of the factors of ⊗, exchanges the ends of I, and turns p ↓ X into X ↓ p. So it is sound whenever the other one is, for every S.

**Part 2, the core.** Correct, and not circular: I → Img(g) comes from the arrow of I lifting along a fully faithful map. To see that ⊤ ⊔ ⊤ → I is monic, split its kernel pair over (⊤ ⊔ ⊤)², by the stability of §1. The parts are: at (0, 0) and (1, 1) a sub-object of Hom_I(j, j) ≃ ⊤ that contains the identity, and at (0, 1) and (1, 0) something that maps to Hom_I(1, 0) ≃ ∅. **The meet argument is not needed.** That settles point E5 of `reviews/collage-equivalence-new-kernel-check-2026-12-23.md`, and it agrees with E2 there.

**Part 3.** Correct: full faithfulness is the first premise of (E′), and Core(T) → K(H_T) is the second.

> **H7 ("(COLL′) gives (E′)" is not shown).** The proof cited, `collage-rule.md` Proposition 2, goes through (SEG) to `k-core-by-homs.md` §3, step 2. There E ⊂ s ↓ ΣW is the full part with fibres ⊤ and J, and one has to show that E is a fibration. In the old definition the lifts were tested at *pseudo* arrows, so the case from s to t concerned Core(W), whose map to W lifts to J. In the present definition α is a map on the whole lax comma. The arrows from s to t in it form W, and "α restricts to E" on that part says that W → W lifts to J. That is the conclusion. So the step is circular now, and (SEG) does not help, since it asks for a lift on that same part. Whether (COLL′) gives (gen) is open. **Nothing depends on it:** the note only uses it to say that (gen) is unavoidable for (COLL′). Replace "cannot be avoided" by "is what our proof uses". The same remark applies to Proposition 2 of `collage-rule.md`, read in the new kernel.

## 5. What descent has to say, in one list

For the uses in this note: (DESC-po) and (DESC-lax), with an arbitrary map in the second; levels k ≥ 1 for arbitrary fibrations (H1); parameters; and for §6 also the cartesian form (H6). Item 4 of the note's §5, that lifts of the squares of P ⊗ I are the comparison cells, is then part of H1. Total objects are used only over ⊤ ⊔ ⊤ and ℕ, where they are derived (§1).

## 6. Open items

| Item | Owner |
|---|---|
| H2, H4, H7, step 6 of §2, and the small additions | "Check the strict inner interchange proof" |
| H1 and H6 in the statement of the two operations | "Settle the kernel mark judgment" |
| H5, H7 in the version of (COLL′) of `collage-equivalence-new-kernel.md` | "Extend classifiers and fibration colimits" |
| Does (COLL′) give (gen)? Not needed by any wanted result | nobody needs it; recorded here |
