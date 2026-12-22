# Independent check: interpreting the multimap judgment (`chapter8-brep.md` §3.6, PR 1377)

*2026-12-22, thread "Check the strict inner interchange proof". Asked: does the interpretation work under S1′, does S1 need a strict model of the Gray multicategory, and does the S1′ argument cover every rule of spec chapter 8, including A1, C1′, (a′) and planar substitution. Context: `kernel-soundness.md`, Theorem K, rows 14 and 15. Everything here is at argument level.*

## 0. Verdict

1. **The interpretation works: pass with amendments.** The clauses of §3.6 are right, for the kernel in which planar substitution is a term former (`act`, `comp`). Amendments A1–A5 (§3) fill small gaps, and all are supplied here.
2. **The S1 half is not right as stated.** What needs a strict model is planar substitution *as a judgmental operation*. That is independent of S1 against S1′.
   - The spec's own S1′ text has judgmental planar substitution (§8.1: "Substitution is planar, as in a planar multicategory"; §3.5 of the note: "the multimap judgment stays"). So the objection applies to the spec as written.
   - The encoded S1 (`Gray/Biclosed`) has planar substitution as a term former `comp f gs`, with no equations. So the objection does not apply to it, and it is sound in X by §2 below without any rectification.
3. **Coverage: every rule of chapter 8 is covered**, at the grades in §4, once planar substitution is read as a former. Gap marks and \ᵐ are covered semantically; their encoding is still open.
4. **Needed change (owner: "Settle chapter 8's multimap judgment").** Spec §8.1 and kernel summary §8 should say that planar substitution is a former whose laws are cells. Both checkers already do this. Without the change, row 14 is proved for the checkers' kernel and not for the spec's.
5. **A gap found next to this, in row 11 (owner: "Prove the whole kernel sound").** `kernel-soundness.md` §9(i) uses a pointwise model on the lax cotensor. It does not exist for some positive contexts, for example Δ = (X, m : (X, X ▸ X)). Chapter 8's own formers are not affected. See §5.

## 1. When is a strict model needed?

Two presentations have to be separated.

- **(J)** Planar substitution is a meta-operation x ∘ᵢ y on terms. Then (x ∘ y) ∘ z and x ∘ (y ∘ z) are the same term, and so are the two orders of filling disjoint slots, and x ∘ 1 is x.
- **(F)** Planar substitution is a term former. Composites are nodes, the laws are cells (`nest`, `unit`, `swap`) or are absent, and the only meta-level substitution is that of kernel variables.

**Lemma.** Under (J), an interpretation that is compositional gives a strictly associative, unital and interchanging planar composition on the interpreted multimaps. *Proof.* Compositional means that ⟦t ∘ᵢ u⟧ = ⟦t⟧ ∘ᵢ ⟦u⟧ for a fixed operation of the model. It is needed, because the type of a cut cell contains r(c) = c ∘ᵢ m, and the instance at a composite t has the syntactic result of the substitution in its type. Apply it to three generic multimaps x, y, z. The two bracketings are one term, so their interpretations are equal. The same holds for units and for disjoint slots. ∎

So under (J) the chosen, bracketed ⊗ of §3.6 is not enough, and some strictification is necessary. This confirms the core of the PR's remark. Two corrections:

- **It is not about S1.** S1 and S1′ differ in whether the rows are primitive or derived from BREP. (J) and (F) are a different choice. Status today:

| Kernel | Rows | Planar substitution |
|---|---|---|
| spec ch. 8, kernel summary §8 (S1′) | BREP | (J), by the wording of §8.1 |
| `Gray/Biclosed` (S1) | templates | (F): the constructor `comp f gs`; `Subst` acts structurally on it |
| native checker | templates and BREP | (F): `mcomp`, and at unary maps the ordinary `comp` |
| `BrepMM`, `BrepMMSlot` (S1′) | BREP | (F): `act`, with the laws as cells |

- **Dendroidal rectification is more than is needed.** The multicategory is planar and representable. Rectifying a monoidal ∞-category to a strict monoid in marked simplicial sets (Lurie, HA §4.1.8) gives a strict tensor. **[recall]** This does not finish the job either. At n = 1, (J) also makes composition of 1-cells strict, while in S_L(Y) composites of 1-cells are coherence cells. So the hard part is the compatibility with S_L(Y), as the PR says, and that is not done.

**Recommendation: adopt (F) in the spec.** (J) at n = 1 is a second composite of 1-cells that is associative and unital by definition. Standard 5 excludes definitional equalities beyond CaTT's style, so (J) is also the worse fit there. (F) is what both checkers do. With (F), no rectification is owed, and that open item can be closed as not needed.

## 2. The cuts are sound directly

§3.6 says that GB-cut and GB-dcut need no separate argument, because Lemma R derives them. That is not enough yet. At levels ≥ 1 the derivation rests on S52(b), and under (F) it also needs the slot laws to act on cells (S40(e1), open). The "cross-check" at the end of §3.6 is the real argument. Here it is in full. It covers the cuts as primitive templates too, so S1 under (F) is sound.

**Proposition.** Let a row be given by v : P → S, where P is the tensor of the replaced inputs. Suppose that precomposition with L ⊗ v ⊗ R is an equivalence Map(L ⊗ S ⊗ R, Z) → Map(L ⊗ P ⊗ R, Z) for all L, R, Z (onto the marked components, for a marked row). Then every (GB-cut) and (GB-dcut) goal of the row, at every n, k and gap, has a solution in X, and the space of solutions (goal with comparison) is contractible.

*Proof.*
- *(GB-cut).* An invertible n-ball of operations with given boundary is a point of a fibre of Map(Dⁿ, M) → Map(Sⁿ⁻¹, M), for M the mapping space and Dⁿ, Sⁿ⁻¹ the topological ball and sphere. An equivalence M_H → M_B induces equivalences on these fibres. So a pair (c, ε) over (u, b, a) exists, and the space of pairs is contractible.
- *(GB-dcut).* Put the slot into L or R: a slot at a gap of (L, S, R) outside S makes Dᵏ part of L or of R. The hypothesis at L, R with Dᵏ, and with ∂Dᵏ, gives two horizontal equivalences in the square of restrictions along ∂Dᵏ → Dᵏ. This uses that ⊗ preserves colimits in each variable, so that a sphere of type H is a map out of the tensor with ∂Dᵏ. Equivalences induce equivalences on fibres over matching points. The collars a^± are the matching. So (d, comparison) exists over (u^±, b), and the choice is contractible. The slot is never moved.
- *Marked rows.* The mark cuts out components, read on the cell itself with its slot in the target (§8.1, *cells*). So the same argument applies on those components. ∎

The hypothesis holds for each row:
- *pair*: v is an identity. *unit*: v is I ≃ ⊤ (A1).
- *probe pair*: v is ⟦Δ⟧ ⊗ ⟦Θ⟧ ≃ ⟦Δ ⊗ Θ⟧.
- *(×-out)*: v = κ. By the closed structure the case of L, R reduces to the target L\(Z/R), and C1′ applies there.
- *evaluations*: these are the adjunctions, with (Φ ▸ A\C) → (A, Φ ▸ C) in place of a precomposition. The slot sits in Φ and stays there. The marked one is the next item.
- *marked evaluation*: by C1′ the marked maps (A, Φ ▸ C) are Map(A × ⊗Φ, C), which A\ᵐC := Fun(A, C) represents.

The contractibility also answers `kernel-soundness.md` §6's owed check for chapter 8's goals (§3, A5).

## 3. Half 1, clause by clause: amendments

The clauses for `lst`, `act`, `rsd`, `rl`, `rb`, `brep` at pt and the corollas are correct. List concatenation is strict on syntax, so ⟪L₁ L₂ Φ R₂ R₁⟫ is one chosen object and `nest` is well typed in X. Types only mention `act` and `lst` at their chosen values. No strict law is used.

- **A1. Units.** `act` with Φ or L, R empty also needs the unit equivalences D⁰ ⊗ A ≃ A ≃ A ⊗ D⁰, since ⟪L, R⟫ omits the empty block. The clause mentions associativity only.
- **A2. ⟪L, α, R⟫ with R nonempty.** One collapse Dᵏ → Dᵏ⁻¹ (F1 at the top level) is not enough. It gives a (k−1)-cell, whose own faces may be directed. The side condition of `sc` asks for `inv` at every level ≥ 1 of the tower, and that is what works. Collapse k times: α is then a k-ball in the *space* Map(Φ, S), with its boundary. The functor – ⊗ R acts on mapping spaces, Map(Φ, S) → Map(Φ ⊗ R, S ⊗ R), and carries the ball and its boundary along. So α ⊗ R exists with the right boundary. This also supplies the independent check that `BrepMMSlot`'s header asks for ("argued, not checked independently"): **the side condition is sound**, and it is needed at every level of the tower.
- **A3. Slots that are not last.** "Cells of 𝒱(⟦⟪S⟫⟧, ⟦T⟧)" covers only a slot after all inputs. A slot in another gap is an ordinary map out of ⟦L⟧ ⊗ Dᵏ ⊗ ⟦R⟧. Its faces are `act` at ⟦s⟧ and ⟦t⟧. Its `inv` mark (full currying) says that the map factors through the collapse Dᵏ → Dᵏ⁻¹ in that slot, by F1 and naturality of the adjunctions. So the mark does not depend on the gap or the order of currying, as §8.1 states.
- **A4. Cells for C/A, and the order.** `rl` and `rb` cover \ only. For /, a k-cell of maps ⟪Φ⟫ → C/A corresponds to a multimap (Φ, Dᵏ, A ▸ C). The rule for this already exists:
  1. residual BREP at apex ⟪Φ, Dᵏ⟫ gives (Φ, Dᵏ ▸ C/A) ≃ (Φ, Dᵏ, A ▸ C);
  2. the right row gives (Φ, Dᵏ ▸ C/A) ≃ (Φ ▸ (C/A)/⟦Dᵏ⟧);
  3. (a′) and lim's horn form turn that into a k-cell ⟪Φ⟫ → C/A.

  In X all four are the same space Map(Φ ⊗ Dᵏ ⊗ A, C). So no new former is needed for soundness. Steps 2 and 3 are also the only bridge in the kernel between a kernel k-cell and a multimap with a last slot ⟦Dᵏ⟧, which are different terms under (F). So (a′) belongs in the dependency order, after `rsd` and lim (item 6).
- **A5. Sections (C″).** Under `kernel-soundness.md` §6, fillers have to be chosen as sections over the generic point.
  - The packages (⊗, m, Λ, β, η), (I, x, …), (A\C, e^ℓ, Λ, β, η), its mirror and (A\ᵐC, e^m, …) are universal data with their witnesses, so contractible. The cut goals (c, ε) and (d, comparison) are contractible by §2. A1's inverse and (a′)'s inverse are DES packages.
  - `nest`, `unit`, `swap`, `sc` are **not** contractible as fillers of their types: invertible cells between two given maps form a torsor under automorphisms. Take the structure cells of the monoidal ∞-category, as coherence heads take S_L's own structure. These are natural in the maps and objects, so they are sections.
  - Over a bound object variable X, the term ⟪L, X, R⟫ with R nonempty is a functor of the underlying (∞,1)-category of 𝒱 only. It does not act on lax cells. BREP-form, Λ, β and η need only that much, because the limit over Mod(Δ) uses strong morphisms. §5 is where more was assumed.

## 4. Coverage of spec chapter 8

Grades: **P** proved here or in §3.6 at argument level; **C** cited and verified in the repo; **R** relative to another row.

| Rule | Reading in X | Status |
|---|---|---|
| GB-form ⊗, \, /, \ᵐ | tensor, right adjoints, cartesian Fun | P; \ᵐ uses C1′ (C) |
| multimap judgment, any arity | maps out of the left-bracketed tensor | P |
| planar substitution, one slot, Φ of any length | 1 ⊗ f ⊗ 1 with associators and unitors (A1) | P under (F); under (J) not covered (§1) |
| planar substitution f ∘ (g₁, …, gₙ) | one-slot actions, left to right; the order matters only up to `swap` | P under (F) |
| whiskering, one argument a cell | `sc`; R nonempty needs `inv` tower, otherwise the slot lands in an inner gap (A3) | P |
| L substitution on a time slot, composition in a one-hole hom | `act` at ⟦σ⟧; L's coherence in the last gap, and after currying in the others | P, R (⟦Θ⟧: INIT) |
| time slots and faces in every gap | A3 | P |
| `inv` at a slot in any gap | A3, F1 | P |
| (OBJ-k), (T-fill) at a slot in any gap | curry: L\(C/R) is `grpd_k` (Campion Thm 3.14) or `trunc n` when C is. For `trunc`: A ⊗ (∂Dᵐ → Dᵐ) attaches cells of dimension ≥ m only | C; P |
| corollas m, e^ℓ, e^r, tt | identity, counits, D⁰ → ⊤ | P; tt uses A1 |
| corolla e^m with its mark | counit of Map(A × –, C) | C (C1′) |
| probe corolla p and probe-pair row | derived from (a′) (§7.9), sound by §2 with F3 | R (lim row) |
| rows pair, unit, evaluations, (×-out), marked evaluation, every slot | §2 | P; the last two use C1′ (C) |
| (GB-cut) every n, (GB-dcut) every k and gap | §2 | P |
| A1 | I = D⁰, the terminal object of 𝒱 and the unit of ⊗ | R (INIT) |
| C1′ | A × W is A ⊗ W with mixed cells inverted; coinductive model by the reflector | C |
| (a′) | both sides represent W ↦ Map(W ⊗ Dⁿ, C) | R (lim row, B17) |
| gap marks: declared, target, source, closure, cells | `marks-soundness.md` §4.6 | P/C semantically; encoding open |
| (MIX-intro) | two-sided Lemma L | C; coinductive half of the citation settled |
| §8.4 derived rules | terms in the above | nothing separate |
| §8.5 conservativity | a metatheorem, not a rule | not part of Theorem K |

For (a′): the slot is last, so W ↦ Map(W ⊗ Dⁿ, C) is represented by C/⟦Dⁿ⟧ and by chapter 6's lax cotensor, and κ_n is the comparison between the two representing objects.

So rows 14 and 15 of Theorem K hold at argument level for the (F) kernel, relative to INIT's row and the lim row. In row 14, the status should read "(F)" where it now reads "S1′ only", and "under S1, a strict rectification is needed" should become "under judgmental planar substitution".

## 5. A gap in row 11 found on the way: no pointwise model on [D¹, M]

`kernel-soundness.md` §9(i) proves initiality on homs with the comma model, and says that sources need "a comparison S([D¹, M]) → [D¹, S(M)], which every (∞,ω)-functor has by acting on cells". Spec §9.3's (higher) clause likewise uses "the lax cotensor [⟦Dᵏ⟧, A] with the pointwise model". For a source with X in a non-last list position this comparison does not exist.

**Counterexample.** Let S(X) = X ⊗ W with W = D¹, and [D, M] := M/D with D = D¹, so that maps N → [D, M] are maps N ⊗ D → M. Suppose there is a comparison S([D, M]) → [D, S(M)], natural in M and lying over the two ends.
1. Take M = D, and restrict along the point pt → [D, D] given by the identity of D. This gives τ : W ⊗ D → D ⊗ W, which sends W ⊗ {i} to {i} ⊗ W by the identity.
2. Each of W ⊗ D and D ⊗ W is a lax square, with one generating 2-cell between its two boundary paths. By the ends condition, τ sends W-edges to W-edges. The other edges run from (w, 0) to (w, 1), and D ⊗ W has only the D-edge between the matching objects. So τ is the swap on 1-cells.
3. In a Gray square the 2-cell runs, for one fixed convention, between the path that moves in the first factor first and the path that moves in the second factor first. The swap exchanges the factors. So τ would need a 2-cell of D ⊗ W opposite to the generating one. The hom of D ⊗ W between the extreme corners is the poset [1], which has none. ∎

**Which contexts are affected.** The same missing map Dⁿ ⊗ D → D ⊗ Dⁿ, or P ⊗ D → D ⊗ P, blocks the pointwise model whenever Δ has:
- a list source with X in a non-last position, such as (X, U ▸ X) or (X, X ▸ X). With X only in the *last* position it exists, since W ⊗ [D, M] ⊗ D → W ⊗ M is evaluation;
- a right residual X/P in a source, or in the target of an operation whose source mentions X, for a general X-free P. Here (M/D)/P is M/(P ⊗ D) and (M/P)/D is M/(D ⊗ P). So "positive targets commute with the lax cotensor" fails for lax cotensor targets. Left residuals P\X are fine, and if the source is X-free the degenerate cell does the job;
- a directed cell operation w : a ⇒ b between maps out of a source that mentions X, where N ⊗ D ⊗ Dⁿ is available and N ⊗ Dⁿ ⊗ D is needed.

**What is not affected.** Existence of the initial model, rec, β, uniqueness up to `inv` cells, and Λ on cells *into* ∀Δ.Φ, which are the limit's universal property at the object W ⊗ Dᵏ. Contexts whose sources are X-free (⊗, I, ⟦Γ⟧, colimits with fixed cocones). Sources built from X by finite limits and products. So chapter 8's formers and §§2–4 above do not depend on this.

**What to do.** For the affected contexts, restrict §9(i) and the spec's (higher) clause to `inv` cells, or ask the user to supply the model on the cotensor. If X occurs only in first positions, the mirror cotensor D\M carries the pointwise model and gives the oplax version. For (X, X ▸ X) neither does. Also, "lists" in `kernel-soundness.md` §7 and §9(ii) are the input lists ⟪S₁ … S_k⟫ of `SrcO.lst?`, i.e. Gray tensors, and not countable coproducts of finite products. Accessibility still holds, since ⊗ preserves colimits in each variable. The sentence "every open kernel term in a sort variable X is an (∞,ω)-functor 𝒱 → 𝒱" fails for X ⊗ W.

## 6. Open items and owners

| Item | Owner |
|---|---|
| Spec §8.1, §8.0 item 1 and kernel summary §8: state planar substitution as a former with laws as cells; amend §3.6 (A1–A5, the (J)/(F) wording, §2 as the proof for cuts) | "Settle chapter 8's multimap judgment" |
| Rectification for judgmental planar substitution: not needed once (F) is adopted | same thread, closes with the item above |
| Row 14 wording in `kernel-soundness.md`; §5: row 11, §7 and §9, and spec §9.3's (higher) clause; whether Theorem L of `marked-init.md` (Lemma 2.1) needs the same restriction | "Prove the whole kernel sound" |
| Encoding of gap marks and \ᵐ | "Get the groupoid core by comprehension" (unchanged) |
| Action of the slot laws on cells (derivability only, not soundness) | "Settle chapter 8's multimap judgment", S40(e1) (unchanged) |
