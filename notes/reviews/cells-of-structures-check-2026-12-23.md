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
