# Canonicity with descent, the full image, (img), (gen) and the core as a limit

*2026-12-23, by "Build comparison cells for closed binders" (CCB), at the coordinator's request. These are rows R8 and R6b of `canonicity-new-kernel-assembled.md` (S107). Objects:*
- *`descent-from-algebras.md` (**DA**), second version: (DESC-po), (DESC-lax), and the variant (DESC-span) with (DESC-loc) of §3.2a;*
- *`full-image-and-core-draft.md` (**FI**), with `core-and-points-operations.md` §2C: the core as a limit, Img, (img) and (gen).*

*Argument level, **unchecked**. Also here: the associativity pairs of the clash script are closed.*

## 0. Result

1. **Descent: canonicity survives both operations, and no comparison cell is missing.** The rows in the gluing Gl = C ↓ G are componentwise, and they need four things:
   - descent in C (DA §4, citation level);
   - that G preserves fibrations given as finite data. It does, because G preserves limits and the lax cotensor;
   - level 1 of the operations (gluing of *pseudo* maps of fibrations), to build the glued structure map;
   - base change (DA §2.3).

   The span translation needs nothing new, because route (B)'s transitions are invertible (§1).
2. **One condition on the levels (D1).** Level 1 must glue maps of fibrations over a fixed pushout from maps of the pieces that commute with e (or h) up to an invertible cell. DA §3.2 states exactly this. Gl uses it with pieces that are pseudo maps, never lax ones, so the counterexample of `dj-over-l.md` §11.4 does not arise. A version of level 1 that glued lax maps would be false and is not needed.
3. **(img), (gen) and the core: no closed term is left stuck, given one statement about the core in Gl (K1).**
   - Every operation whose type is Inv(t) is determined up to ≡ by t, by O8. O8 is derived with two-inverse (eqv) (`canonicity-new-kernel-assembled.md` §5). So the translation test of O Prop. 1 finds no undetermined term (§2.1).
   - (gen) and (img) hold in Gl componentwise, *provided the core is computed componentwise in Gl*. That is K1: G(Core S) → Core(G S) is invertible for closed S. Without K1, (gen) in Gl would have no reason to hold, and its inverse map at a closed object would be a term with no glued value.
   - I give an argument for K1 from the core's universal property, at walking invertible disks (§2.2). It is the point to check.
4. **The clash script is closed.** With L's associativity oriented as a `coh` step, the run under (coh-β) has 229 pairs: 217 join, 12 are interchanges, and **none is open** (§3). Without (coh-β), only the 4 transport pairs of §10.9 remain.

## 1. Descent

### 1.1 The rows in the gluing

A glued object is (X, S, φ : X → G S), with X ∈ C and S closed syntax. Glued maps carry an invertible cell, since Gl is a plain comma (`canonicity-without-marks.md` Prop. 6).

- **Fibrations in Gl are componentwise.** G = E_D(⊤, –) preserves limits, the lax cotensor [⟦D¹⟧, –] included, so it preserves T E = p ↓ X. A glued fibration is therefore a fibration (E_X, p_X, α_X, …) in C and a syntactic fibration (E_S, p_S, α_S, …), together with a map of fibrations ψ : E_X → φ* G(E_S) over X.
  - ψ is a *pseudo* map: the cell of α's glued map is invertible, because maps of Gl carry invertible cells.
  - The entries o, a, t and i of Fib are cells and Inv's, and G preserves them.

  This is where finite data matter. The old coinductive certificates had no reason to be preserved by G.
- **Pushouts and Gray cylinders in Gl are componentwise.** Colimits in a comma category with G on the right are computed componentwise: colim X, colim S, and the map colim X → colim G S → G(colim S).
- **(DESC-po) in Gl.** Take glued F_B, F_C and e over a glued pushout. Then:
  - *Semantic component:* (DESC-po) in C at the semantic pieces.
  - *Syntactic component:* the term glue at the syntactic pieces.
  - *Structure map ψ_glue.* G does not preserve pushouts, so first pull G(glue_S) back along φ : X_B ⊔_{X_A} X_C → G(S_B ⊔_{S_A} S_C), by base change (DA §2.3). That gives a fibration over the semantic pushout. Its restrictions to X_B and X_C are φ_B* G(ι_B* glue_S), which G of the syntactic restriction maps identify with φ_B* G(F_B^S), and similarly for C. The glued pieces provide pseudo maps ψ_B and ψ_C into these, compatible with e up to invertible cells. **Level 1 of (DESC-po) in C** glues them to ψ_glue.
  - *The results.* The restriction maps with their Inv, and the cell compatible with e, are glued componentwise. Invertibility in Gl is componentwise, since the comma is conservative.
- **(DESC-lax) in Gl.** The same, over the glued Gray cylinder. Its h may be any glued map, with no condition, and the glued "transport restricted to the ends is h" cell is componentwise.
- **(DESC-span) and (DESC-loc)** (DA §3.2a). These go the same way. The localisation Y[W⁻¹] is a colimit, so it is componentwise. (DESC-loc) in Gl needs level 1 of (DESC-loc) in C, for pseudo maps of fibrations whose transport inverts W.
- **Levels k ≥ 1 in Gl.** Maps and cells between glued fibrations are glued the same way, one level up. Each level of the operation in Gl uses the next level in C for its structure map. So the tower of levels is used in C exactly as deep as it is stated, and no further.

### 1.2 The span translation

In route (B), the transitions of a J-point are derivably invertible ((B2); `coh-beta-span-translation.md` §2). An operation op with a fixed finite arity therefore has:
- *vertex clause:* op at each vertex;
- *transition cell:* one instance of the general coherence rule, since the cylinder of its arity contracts in R2's form (`coh-beta-span-translation.md` §5). The contracted type is op[σ_r] ≡ conj(refl; op[σ_r]), a pure pattern at the disk of op[σ_r]'s type (§2.2 there).

The entries of Fib in the arity are ordinary entries: ⋆, →, ≡ and Inv. Their cylinders along invertible transitions are ≡-cells, so α's cylinder is a ≡-cell α₁ ∘ T τ ≡ τ ∘ α₀. That is a pseudo map of fibrations, which is what level 1 needs. **So descent adds no comparison cell to the translation.**

### 1.3 What canonicity at free shapes then says

The theorem is about closed terms of the free shapes ⟦Θ⟧, and the gluing gives every closed term a glued value. Glue produces fibrations over pushouts. Its terms of type ⟦Θ⟧, for example transports followed by projections, have glued values like any others. So C5⁺ and parts 2–3 of the statement survive, given §1.1.

### 1.4 What to check (D1–D3)

- **D1.** Level 1 of each operation is stated for maps of fibrations, with Inv of the comparison, as DA §3.2 says. Gl needs exactly this, and nothing about lax maps.
- **D2.** G preserves the lax cotensor and T. This holds because G is representable, but it should be stated for the orientation of [⟦D¹⟧, –] chosen in DA §1.
- **D3.** The base change used for ψ_glue is DA §2.3. Its β-cells are BREP's, so it adds no rule.

## 2. Full image, (img), (gen) and the core as a limit

### 2.1 No undetermined terms from Inv-typed operations

(img) and (gen) have types of the form Inv(t), with t a canonical term, a map defined by initiality. By the agreed form, each is two operation symbols: c : a ≡ b and d : |c| ≡ t.

> **Lemma 2.1.** If c, c′ : a ≡ b, with |c| ≡ t and |c′| ≡ t, then c ≡ c′. So every operation of type Inv(t) is determined up to ≡ by t.

*Proof.* |c| ≡ |c′|, and O8 gives c ≡ c′. O8 is derived for two-inverse (eqv) (`canonicity-new-kernel-assembled.md` §4, read in §5). ∎

So the translation test of O Prop. 1, c ↦ c · z with |z| ≡ 1, only ever changes such an operation up to ≡. The same holds for the Inv-results of (DESC-po) and (DESC-lax), for mono, and for the inverse of the diagonal.

*Naturality of (gen) in B.* For h : B → B′, the composites Img(h) ∘ r_B and r_{B′} ∘ h become ≡ after composing with the invertible p_{B′}, so they are ≡. Here r is (gen)'s inverse and Img(h) is defined by initiality. So (gen) needs no naturality cell of its own. At invertible transitions, its span translation is a coherence instance (§1.2).

*The adjunction.* The triangle identities of Img ⊣ Core hold up to cells from initiality (FI §2). (img) and (gen) are the unit and counit made invertible, and Lemma 2.1 makes their inverses unique. So no comparison between them is needed.

### 2.2 The core in Gl, and K1

**The core as a limit** (§2C): Core(Y) := ∀().(e : |W| → Y), with |W| the free groupoid, an initial model. In Gl:
- |W|_Gl is an initial model, so INIT's row applies (R7);
- the limit with that entry is componentwise, **if G preserves it**.

That is:

> **K1.** For closed S, the comparison G(Core S) → Core(G S) is invertible in C.

Here G(Core S) has as k-cells the closed maps ⟦Dᵏ⟧ → Core S. Core(G S) is the largest groupoid in G S: closed k-cells of S whose iterated boundaries are all invertible, as closed ≡-data.

*Why it matters.* If K1 fails, the glued core of (X, S, φ) is not (Core X, Core S, …). Then the semantic component of Img_Gl(ι) is not Img_C(ι_X), so (gen) in Gl has no reason to hold. Its inverse r_B at a closed B would be a closed term with no glued value: the stuck term the question asks about. At B = ⟦Θ⟧ it would reach C5⁺.

*A shorter proof, for the present definition of Core, is M-3 of `reviews/s122-s123-metatheory-check-2026-12-23.md` §3: both sides are groupoids with the same points. It needs no J_k.*

*Argument for K1* [argued, unchecked].
- *Injective on components, and on homs.* ι : Core S → S is monic (mono, §2C item 5), and so is G(ι), because G preserves limits.
- *Essentially surjective.* Let c be a closed invertible k-cell of S whose iterated boundaries are invertible, with closed ≡-data. Let J_k be the walking invertible k-disk: the initial model of a k-disk in which every cell is an ≡-entry, a signature with ≡-entries (S105 (f)).
  - J_k is a groupoid, by its ≡-entries (§2C item 4 at J_k).
  - c gives a closed map J_k → S, by J_k's initiality.
  - **factor** (§2C item 3) turns it into J_k → Core S.
  - Precomposing with the generic ⟦Dᵏ⟧ → J_k gives a closed k-cell of Core S over c.
- So G(Core S) → Core(G S) is an equivalence, levelwise in k. With mono, the same argument works at every level.

*What to check.* The step "c with its closed ≡-data gives a closed map J_k → S" needs signatures with ≡-entries, whose rows are R7 together with S105 (f). If S105 (f) is not adopted, J_k has to be built differently. For k = 1 it is μ(x, y, e : x ≡ y), and higher k nest these.

**(img) and (gen) in Gl, given K1.** Both sides are componentwise, and invertibility in Gl is componentwise.
- *Semantic.* (gen) and (img) hold in Cat_ω (FI §2; `core-and-points-operations.md` §2A, "Sound").
- *Syntactic.* The operations' own terms.
- *The structure map.* It is induced by initiality of Img_Gl.

So both rows hold, and **no closed term is left stuck**, given K1.

### 2.3 The derived rules of FI §1

(E′), (FULL-uni), (FULL-lift), (FULL-pr), (INV-pt) over the core, and (CORE-uni) for a general W are derived (FI §1, table). They are terms, so they have glued values by the rows above, and they add no canonicity input. The varying tests of FI §4 (loci over Core(L) with the cone shape (F)) are limits. They need the row of that cone shape, which is `wanted-results.md` §4 (F), not yet in the table.

## 3. The associativity pairs

The two open pairs of `coh-beta-span-translation.md` §3 were comp(inv(A · B), A · B) against the inverse of a composite, open only because the script treated comp as a binary symbol. With `--assoc`, associativity is oriented as a rule, comp(comp(A, B), C) → comp(A, comp(B, C)), which is a `coh` step. The inverse laws are completed under a right-associated composite.

| Run (2026-12-23) | Pairs | Join | Interchange | Open |
|---|---|---|---|---|
| `--coh-beta --assoc` | 229 | 217 | 12 | **0** |
| `--assoc` (old kernel) | 242 | 226 | 12 | 4: transport along c⁻¹ · c, with and without a further composite (the §10.9 case) |

The outputs are `scripts/lemma-p/critical_pairs.coh-beta.assoc.out` and `scripts/lemma-p/critical_pairs.assoc.out`. **Under (coh-β), every first-order overlap of the fragment's steps is now joined by the rules, or is an interchange of the same pasting.** The limits of the script (§10.10 of `syn-pair-algebraic-gluing.md`) still apply.

## 4. Open

| Item | Owner |
|---|---|
| Check of §§1–2: first K1 (§2.2), then D1 | a thread other than CCB |
| K1 at J_k, if signatures with ≡-entries (S105 (f)) are not adopted | CCB |
| Row of the cone shape (F) for the varying tests of FI §4 | with `wanted-results.md` §4 |
