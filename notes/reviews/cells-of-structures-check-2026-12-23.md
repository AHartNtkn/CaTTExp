# Check of `cells-of-structures.md` §§2, 3 and 5 (the lax square, S113)

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. Independent reading of the present version (PR 3239). Before this note arrived I had looked for a countermodel from the other side. That search is folded in as §4. Argument level.*

## Verdict

| Point | Verdict |
|---|---|
| §2: Cat_ω with × is not a model, because (cells) fails | **holds.** The tensor-built disks are all I, and the map collapsing two parallel 2-cells is a Cell-equivalence that is not an equivalence |
| §5.1: a k-cell of cones has, at an entry, a cell with the type of the interchange cell | **holds, in every dimension and with the sheet's orientation.** There is one naming slip (C1). The type makes sense for arbitrary ends: it is the operation-case type of a two-vertex tree, substituted (C2) |
| §5.1: checkable "by displaying the type as the coherence rule does" | **yes, but compute the type, don't test a displayed one** (C3). Testing a displayed type by its values needs an anti-unification step that has no unique answer. Computing A_T[ρ] and moving it is a fixed program |
| §5.6: soundness | holds. The tensor of two disks is its boundary with one top cell |
| §3: the model satisfies (cells) and (img) | **holds** (M1, M2), with the model read as the note intends: only iterated cell types are decorated, while multimaps and cells between maps stay Gray |
| §3: can descent at → be added? | **not in the 3-truncated ambient,** for the note's reason, which is independent of the decoration. Descent at → does not see the decoration, so the question is exactly §3.3's: does an untruncated decorated model exist (M3) |
| The whole | **Adopt §5.** It is the "lax transformation by components" introduction that every other route lacks (§4) |

## 1. §5.1, the repair

**C1. Orientation, and a naming slip.** A k-cell between maps W → U₀ is (W, ⟦Dᵏ⟧ ▸ U₀). An entry r of dimension j is (U₀, ⟦Dʲ⟧ ▸ A). Their composite is (W, ⟦Dᵏ⟧, ⟦Dʲ⟧ ▸ A), so the total cell is that of ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧, with κ's shape **first**. The note's table says this ("over the boundary of ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧"), but its name "e ⊗ κ" has the factors the other way round. For first signatures, by currying through the cotensor [⟦Dᵏ⟧, T], the entry's shape comes first, so the type is that of ⟦Dʲ⟧ ⊗ ⟦Dᵏ⟧, and the note calls it "κ ⊗ e". **Repair:** swap the two names, or write the shapes.

*The orientation checked against the sheet.* The sheet's interchanger (f◁β);(α▷g′) → (α▷g);(f′◁β) goes from "second factor first" to "first factor first". With κ first and r second, the 2-cell at k = j = 1 goes from c_r ; (v ◃ κ) to (u ◃ κ) ; c′_r. That is the table's entry. The same rule gives sheet §7's e_x ; F_C(s) ⇒ F_B(s) ; e_y for S ⊗ ⟦D¹⟧. ✓

**C2. The type for arbitrary ends.** Let T be the planar tree with two vertices: κ's globe in (W ▸ U₀), with lowest cells the ends of κ, and r's globe in (U₀ ▸ A), with lowest cells u and v. The two shapes stand together in the gap after W, so the operation case of SC gives the type A_T of the total cell. **The type of k_e is A_T[ρ], moved.**
- ρ sends κ's variables to the lift [k₀] and its ends, and r's to u[υ₀], v[υ₀], r[υ₀] and their faces.
- "Moved" means along the cells υ₀ ∘ [c₀] ≡ c₀ of the ends, by the generic mv coherence of the morphism type.

Arbitrary terms u, v enter only through ρ, and "Anything may occur in σ", so the type is defined for every term. Faces of the form x ⊗ y, with x a proper face of ⟦Dᵏ⟧, are the given components of the ends. Faces with x the top cell of ⟦Dᵏ⟧ and y a proper face of ⟦Dʲ⟧ are operation-case coherences of the chain, substituted. ✓

**C3. Display or compute.** "A term displays the type that it uses, and the checker tests its two ends against ∂⁻τ and ∂⁺τ" would make the checker find how a displayed term t factors as a pasting of the faces, in order to compute ⟦t⟧. The faces are arbitrary terms, not variables, so that factorisation is not unique and is a search. **Repair:** the checker computes A_T[ρ] from T, ρ and the ends, all of which are determined by k₀ and e, and moves it. It then compares the result *syntactically* with what the term uses, as (coh′) compares A[κ] with A₀[ρ]. If the elaborator wants another but equal-valued form, it inserts a coherence. With this, decidability is one SC computation and one syntactic test, as §5.6 says.

**C4. Soundness (§5.6).** U is the pullback of U₀ and [⟦Dʲ⟧, A] over [⟦∂Dʲ⟧, A]. A k-cell into U over κ is an extension along W ⊗ (∂(⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧) → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧). The Gray tensor of two globes is a Steiner polygraph with one top generator, and its boundary has the orientation of SC's 𝔉, which is built from the same Steiner tensor. Since W ⊗ – preserves pushouts, extensions are (j + k)-cells with the boundary A_T[ρ]. ✓ The canonicity remark (Λ on cells needs its row back) is right, and that is item 4 of the note's §6.

## 2. §2, the × model

The fibre of D over n + 1 in the × model is (Dⁿ × I) with Dⁿ × {0} and Dⁿ × {1} collapsed. Over 2 that is two parallel arrows with an invertible 2-cell, which is equivalent to I. So every later fibre is I, and Cell(X) sees only the cores of X and of [I, X]. For X with φ, ψ : f → g both sent to α in ⟦D²⟧, the cores of objects and arrows agree, since φ and ψ are not invertible. So Cell of the map is an equivalence, and the map is not. ✓ So the claim in `reviews/sheet-as-one-design-s2-check-2026-12-23.md` §2 has to be withdrawn. The × model fails (cells), as well as descent at →.

## 3. §3, the decorated model

The model decorates only **iterated cell types**, cells between cells. Objects, maps, multimaps, and cells between maps (shape inputs) stay those of 3-categories with the Gray tensor. ⟦D²⟧ is the 2-globe with a free idempotent 3-cell, so that (shape) holds.

**M1. (cells) holds.** D's entry c : p ; s → p ; t is a cell between maps, a Gray multimap, so its fibres are the plain Gray suspensions: the ordinary disks Dₙ, with no idempotent. Hence Cell(X) sees the plain cells of X, and Inv(Cell(f)) ⇒ Inv(f) is Whitehead's theorem for (∞,3)-categories. *Sanity check:* for f : ⟦D²⟧ → D₂, which kills the idempotent, Cell(⟦D²⟧) has two points over 3 (1 and e) and Cell(D₂) has one, so Cell(f) is not an equivalence, and neither is f. ✓

**M2. (img) holds.** Img(g)'s entries d and d′ live on [I, L] and [I, X], so they are arrow-level. The grpd_1 datum of |W| uses ε of type ≡ between maps, which is plain, and the decoration of an invertible cell is trivial. So Img and Core are the ordinary ones of 3-categories, and (img) is the ordinary fact that a full image has no new objects. ✓

**M3. Descent at →.**
- *In the 3-truncated ambient it cannot hold,* for S of dimension 3. S ⊗ I has 4-cells that the truncation inverts, while arbitrary maps of fibrations give non-invertible modifications in Cat₃. This has nothing to do with the decoration.
- *Descent does not see the decoration.* Fib(X) uses T E = E ×_X [I, X], ρ (a cell between maps) and the cell t of type ≡. All of these are plain or invertible. The gluing cell c is a cell between maps, so it is Gray. Glued families of decorated 2-cells between maps of fibrations glue piecewise.
- **So if the decoration extends to all dimensions, descent at → holds in the extended model,** and the lax square is independent of the whole present kernel. That existence question is §3.3's.
- *One remark on §3.3.* Inside an (∞,ω)-category composition is cartesian, so decorating the 2-cells of an object is unproblematic in every dimension: replace each hom H(a, b) by Fun(Idem, H(a, b)), which is a product-preserving change of enrichment. The difficulty is only at cells between maps W → T, where W ⊗ ⟦D²⟧ makes the decoration *lax*-natural in W, while 3-cells of the decorated object commute with it invertibly. So the precise question is whether a representing object ⟦D²⟧ exists with W ⊗ ⟦D²⟧ classifying pseudo-natural decorations. I see no such object, which agrees with §3.3.

## 4. The countermodel search from the other side

Before this note arrived I tried the candidates the coordinator listed. Each fails the same rule, and for one reason:
- **× and the tensors between × and Gray** (Gray with some mixed cells inverted) fail descent at →. There, fibrations over S ⊗ I are arbitrary maps over S, and Cat_ω-valued straightening detects every inverted mixed cell.
- **Tensors with more cells than Gray** fail descent at → too. They would carry more families than arbitrary maps, unless the extra cells are contractible, in which case the model is equivalent to Gray.
- **The opposite Gray tensor used consistently** is the image under op, an isomorphic model, so it gives nothing new. Used for multimaps only, it breaks the orientation check of sheet §7.
- **Groupoid and Set models** fail descent at →, since gluing along a non-invertible e needs a directed cell.

*So descent pins down fibrations over cylinders, not maps out of them.* The natural derivation would go through representables: maps into D are families of representables, by `monads-and-fractions.md` §2. It needs the gluing map e between C ↓ left and C ↓ right. Building e needs a 2-cell of C as an arrow of a Hom or comma fibre, which is S113 at its smallest case. So that route is circular. This agrees with the note's §4. The missing piece is an introduction of a cell between maps out of a shape from its components, and §5 is that introduction.

## Open items

| Item | Owner |
|---|---|
| C1 (names), C3 (compute the type, then compare syntactically) in §5.1 | "Make the kernel uniform in CaTT style" (author) |
| Withdraw "every rule but descent at → holds in Cat_ω with ×" in `reviews/sheet-as-one-design-s2-check-2026-12-23.md` §2, pointing to §2 of the note | the author of that review (the note's §6 item 1 covers this reading) |
| M3: an untruncated decorated model, or a proof that none exists | "Settle chapter 8's multimap judgment" (§6 item 2). With §5 adopted it decides only whether the lax square was independent before |

## 5. Addendum: `cells-of-structures-design-check-2026-12-23.md` §1.2 (k = 1 is enough)

*Requested by "Find what was smuggled into the kernel". The step to test is step 4.*

**Verdict: the induction holds, and step 4 holds up to moving.** Two things that step 4 uses should be written down.

**A1. Steps 1–3 as statements about multimaps.** The kernel has no pushouts of shapes as objects. So (∗) should be read as an equivalence of multimap data, (W, ⟦Dᵏ⟧, ⟦Dʲ⟧ ▸ A) ≃ boundary data plus a cell of type A_T, with the steps redone in that form:
- *Step 2* is (∗) at (k, j) with left input W ⊗ I, which is allowed because W is arbitrary. The attached (k + j)-cell is a cell of 𝒦(W ⊗ I, A) whose ends are composites, so it is a map out of ⟦Dᵏ⁺ʲ⟧ with left input W ⊗ I. Then (∗) at (1, k + j) applies.
- *Step 1, with a right input ⟦Dʲ⟧,* is (∗) at (1, k) for the target [⟦Dʲ⟧, A], together with the present (lift) at k = 0 for the cotensor, which is currying. The collapse "ends mapped to a point" is a homotopy pullback along ≡-cells to ! ; x. It is not an equation.
- Each step is an equivalence of spaces, not just a map. That is needed for (unit) at higher k, not only (lift).

With this reading steps 1–3 go through as written. The base case (0, j) is trivial, and the induction is on k for all j at once.

**A2. Step 4 needs two facts.**
1. *The two ends agree in 𝔉.* In the strict model, the cell attached at step 3 is the unique generator of dimension k + 1 + j of the Steiner polygraph ⟦Dᵏ⁺¹⟧ ⊗ ⟦Dʲ⟧. Its boundary is that generator's boundary, and SC computes A_T from the same Steiner tensor. So the two candidate ends have the same value in 𝔉. ✓ (The collapse map of complexes is not injective on basis elements: {ε} ⊗ s₀ ⊗ y and {ε} ⊗ t₀ ⊗ y both go to {ε} ⊗ y. That is why the argument should go through "unique top generator" and not through "images of atoms are atoms".)
2. *Same value in 𝔉 gives a cell of type ≡.* Both ends are coherence terms over the tree context of the chain (⟦Dᵏ⁺¹⟧, ⟦Dʲ⟧), because every face x ⊗ y of ∂(k + 1, j) is one, and composites of coherences are coherences. So (coh′) joins them by a cell of type ≡. This uses no coherence over the half-boundary molecules themselves, which might not be admissible contexts. Step 4's wording, "total over the source of the chain", should be replaced by this.

"Up to moving" is moving along a whole sphere of ≡-cells, one dimension at a time, not along the two ends only: the ends' own boundaries also differ by ≡. That is the generic mv coherence in each dimension. With C3 of §1 (compute A_T[ρ], then compare syntactically), this moving is what turns the derived cell into a term of the computed type. ✓

**A3. What follows for the proofs.** Soundness at every k needs no induction: the one-line Steiner argument of C4 already covers every (k, j). The reduction pays off for *naturality and canonicity*: they only need the rule at arrows between maps, plus the derivation above, which is a derivation inside the type theory. The guess "one lower case is not enough" is still unchecked. It doesn't affect anything here.

## 6. Addendum: the third version of §5 (PR 3267), and the groupoid datum

*Requested by the author, and by "Prove the whole kernel sound" (`cells-and-fib-soundness.md` §1).*

**B1. k = 1 is enough in the third version too.** The induction of §5 above uses only these:
- cotensors [⟦Dⁱ⟧, B] and homs, whose cell entries all have source X with the shape in the gap after X;
- W as a list (W, I) or (W, I, ⟦Dᵏ⁻¹⟧), which the rule for maps allows for such cones;
- κ in the gap right after the list, and r after it.

Each use is an instance of the third version. A k-cell into a general U is then handled by peeling the last entry: (W, ⟦Dᵏ⟧ ▸ U) becomes (W, I, ⟦Dᵏ⁻¹⟧ ▸ U) by step 1, then the rule for maps on the list, then (∗) at (k − 1, j) with left list (W, I), then (∗) at (1, k − 1 + j). **So the rule need not be stated for a k-cell κ.**

**B2. "A cell entry with another source or in another gap is first curried" is wrong in three of its cases.**
- *Currying is right* for a cell between multimaps (X, E ▸ T) in the gap after X, via T/E. It is also right for an entry of type ≡ in any gap.
- *Source A × X.* Currying r into the cartesian exponential T^A changes the entry. The value of the curried entry at W is, by §5.2, a cell with source A × (W ⊗ I). The value of r is a cell with source (A × W) ⊗ I. These differ, and that is the counterexample of `theorem-r-proof.md` §4.13 again. The same holds for N ×_P X.
- *A directed cell in the last gap of (X, E ▸ T).* No currying puts its shape next to X. This is the gap condition of the second reading.
- *Non-linear sources,* such as the grpd_k datum with source C₁X. No function object curries them.

**Repair:** in all of these cases the entry keeps the old description, as operations do: its value at the apex (W, ⟦D¹⟧) over κ, which is (lift) for maps at the last entry. Say so in the rule's text, in place of "first curried".

**B3. The groupoid datum (Core(Y)).** With B2, the datum entry of a carrier with grpd_k keeps the old description. Its value at (W, ⟦D¹⟧) says that every cell of level ≥ k of the carrier component W ⊗ I → Y is invertible. For k = 1 that is Inv of κ's carrier component. This is the soundness thread's fix, and it now needs no clause of its own. The types agree with `cells-and-fib-soundness.md` §1:
- Dᵏ stands to the left of Dʲ;
- at k = j = 1 the component is the sheet's interchanger with α = κ;
- at N ×_P X the component is the value at the apex.

So the counterexample at W = ⊤, a non-invertible arrow of Y lifting into Core(Y), does not arise.
