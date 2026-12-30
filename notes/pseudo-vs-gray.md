# Pseudo ambient (P) vs Gray-style core (L)

> **Current state (2026-12-22):** the kernel is two-tier L (`archive/kernel-uniform-vs-two-tier.md`). This note is its main source: the rule (§3), its soundness (§3.6), and how the constructions work in it. Where §0 and §2.5 recommend uniform L as the kernel, that choice was replaced.

*Design notes, 2026-11-18. Answers the decision raised in `notes/limits-representables.md` §3 (PR #2), `notes/internal-hom.md` §2–3 (PR #3) and `notes/archive/agda-sketch-findings.md` finding 4 (PR #4). Background: `catt-survey.md` (project files). Redoing existing results is treated as free, per Anthony; only mathematical and practical upsides and downsides count.*

*Markers. **[paper]**: checked against the source this session. **[conj]**: my conjecture. **[proposal]**: a design choice being put forward. Every claim once marked **[recall]** was re-checked on 2026-11-18 (ledger G1) and now carries its source, a correction, or [conj]. Orientation conventions are fixed in `conventions.md`; long-term semantic gaps are collected in `semantics-gaps.md`.*

---

## Practical gains and losses

*Archived 2026-12-22 in [archive/pseudo-vs-gray.md](archive/pseudo-vs-gray.md): these compare P with L, and that choice is made; the outcome and reasons are in `design-decisions.md` §17.*

---

## Reconciliation with the other notes

*Archived 2026-12-22 in [archive/pseudo-vs-gray.md](archive/pseudo-vs-gray.md): it settles disagreements between early notes, and its conclusion (pursue uniform L) was replaced by the choice of two-tier L.*

### R11. CaTT_lim and directed interchange (verified researcher result)

**The result.** `notes/conjectures/catt-lim-pseudo-vs-gray.md` (answered and verified, PR #11) establishes three things.
- **Forced invertibility.** In a CaTT ambient, Mikhail's universal property forces the comparison cell m_f of every cone morphism to be invertible. The cell of ucone_*(β) is CaTT's invertible interchanger I_{β,λ_f}, and essential surjectivity transfers that invertibility.
- **Collapse.** With `uni` at all levels, every ambient cell of dimension ≥ 3 becomes invertible. There is a finite cartesian counterexample to the unchanged rules.
- **No oriented models.** Oriented (Gray-enriched) categories cannot model *unchanged* CaTT_lim, because unchanged CaTT already contains the invertible interchanger and its inverse.
- **Two repairs.**
  - Keep CaTT and restrict cone transfors to invertible comparison cells over positive-dimensional diagram variables. This must be done with marked declarations, not an invertibility rule.
  - Keep unrestricted lax transfors and change the base theory so that this interchanger is directed. This is option L.
- Separately, Mikhail's printed `ctrf` side condition (Def. 4.15) needs a repair under either option.

**What it means for each option.**
- **P.** It must use the restricted universal property. Its limits then classify lax cones with *pseudo* morphisms, and comma and hom objects built from limits have only invertible arrows (eq. (8) there: the cartesian arrow fibre is the core of the hom). Genuine hom objects and lax cotensors need the Gray tensor (G1), not limits.
- **Two-tier L.** Compatible with the *unrestricted* universal property, given two checks.
  - *Where the obstruction lives.* Every interchanger used in the argument composes a cell along c → L with a cell along L → (diagram), i.e. across an object. Two-tier L directs exactly those, so the forced-invertibility argument does not go through: ucone_*(β)'s comparison cell is a directed interchanger, and essential surjectivity transfers nothing invertible. The same holds for the ≥3-cell collapse argument (§4 there), which interchanges an arbitrary 3-cell along c → Y with a cell along Y → ·. Inside a hom, two-tier L's interchange stays invertible, and the argument never uses it **[checked against §§1–4 of the response; the semantic re-derivation is now done, see *Semantics* below]**.
  - *Orientation.* The direction is forced: the universal cone needs (u◁φ);(β▷v′) ⇛ (β▷v);(u′◁φ). §3.1 now fixes L's factor order so that this is the derivable direction. With the reverse order, ucone_* would be ill-typed in L.
  - *Semantics (answered, researcher result verified 2026-11-18; `notes/conjectures/oriented-lax-limits.md`).* In ∞Cat as an oriented category, the unrestricted lax universal property holds with no collapse. For an arrow F : X → Y the limit is `Fun^oplax([1], Y) ×_{ev₁,Y,F} X`, and it has cone morphisms with non-invertible m_F in every dimension. Every small diagram has such a limit, as a Gray-weighted limit. The response also locates the failed step of the cartesian argument: it needs the interchanger to be invertible. That is the line-by-line re-derivation asked for above.
  - *Marked legs.* A partially lax limit must respect its marked leg coherently: m_b invertible in every dimension. With an arbitrary m_b, a finite strict 2-category shows that no limit exists. With the coherent marking, the comma `⊤ →a C ←b ⊤` is the full `Hom_C(b, a)`.
- **Uniform L.** The same, plus the inner levels: cone transfors of higher dimension interchange laxly inside homs too, so `ctrf` shapes must use uniform Gray shapes. This depends on the construction problem of §2.5.

**Practical point.** Under L, comma objects, hom objects and lax cotensors come directly from the limit rules (with the ctrf repair). Under P they need the restricted rules plus Gray tensors.

---

## 0. Summary

*Update 2026-11-21 (ledger S5):* the statements below that the free structure for uniform L "has not been constructed" are superseded. Admissible theories exist in every dimension (T₁₂), the least one on pasting diagrams is V, and the kernel's side condition computes in V + S with S ⊆ {inner law, R}; see `archive/design-decisions.md` §1.7 and `spec/02-lax-core.md`.

1. **The target is not an ω-category.** The ω-category of ω-categories with lax transformations is a category *enriched over ωCat with the lax Gray tensor*, which Gepner–Heine call an **oriented category** ([2510.10504](https://arxiv.org/abs/2510.10504), §1.8, with ∞Cat's hom-objects being Fun^lax(S, T)) **[paper, intro level]**. A CaTT model is enriched over the *cartesian* product. So under P the ambient is a different object (ωCat with pseudo transformations), and the lax one appears only as a family of objects and maps inside it.
2. **Two versions of L.** In ωCat_lax only the outermost composition is Gray, since each hom Fun^lax(B, C) is an ordinary ω-category.
   - **Two-tier L** matches that exactly: plain CaTT inside homs, directed interchange only for composition across objects.
   - **Uniform L** makes interchange directed at every level. Its side condition needs a free "lax at every level" structure to compute supports in, and that structure still has to be constructed (§2.5).
   - Uniform L is weaker than two-tier L, which is weaker than P. Each stronger theory is the weaker one plus an invertibility marking, so every model of the stronger theory is a model of the weaker one, ωCat_lax included **[conj]**.
   - *Revised 2026-11-18 after Anthony clarified that "lax by default" means "the most general version until there is a concrete reason otherwise". The first version recommended two-tier L.*
3. **The L rule is a small syntactic change.** Contexts stay pasting schemes, and the coh rule keeps its shape. What changes is the side condition: free-variable sets are replaced by **supports in the Gray unfolding** of the pasting scheme. For Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ, that unfolding is the hom-level shape Θ₁ ⊗ … ⊗ Θₙ (factors in execution order; §3.1 explains why the order is forced). Supports are Steiner chains, so the check is integer linear algebra and decidable (§3).
   - *Stating* the rule is the small part. Its correctness for two-tier L is proved in the strict model modulo three combinatorial lemmas, and reduced to a known theorem's scope for (∞,ω) models (§3.6). The open pieces are written up as self-contained problems in `notes/conjectures/`.
4. **L absorbs the hardest open item of P.** Under P, lax homs [Θ, C]ₗₐₓ need a Gray *context former* whose generators x⊗y must be typed by composites of non-pasting molecules. PR #3 calls this "the biggest open technical point" (G1). Under L, a lax square in C is just the interchanger of a native 2-cell with an arrow of C, so lax homs are the native hom made into an object and Gray contexts become derivable (§4.2).
5. **L is the weaker theory, and P is recoverable from it.** Every cartesian-enriched model is also Gray-enriched, through the comparison map X ⊗ Y → X × Y. So **P ≈ L + "interchangers are invertible"** **[conj]**. "Pseudo = lax + marking", which PR #3 adopted for shapes, then holds for the ambient as well. Choosing L does not close off P; the reverse is false.
6. **L's real costs.**
   - The horizontal composite of 2-cells across objects no longer exists canonically. Users choose an order, and the laws carry directed interchangers.
   - Ordinary-math reasoning in low dimensions may meet interchangers that are semantically invertible but not syntactically so.
   - The metatheory (computads, models, invertibility, substitution) must be built for the new side condition.
   - Under two-tier L, a future universe object would be pseudo, not lax, so it would not match the ambient (§4.7). Uniform L removes this mismatch.

   None of these makes L ill-defined.
7. **Is there an unambiguous path?**
   - **P:** unambiguous to build, but it is the least general option.
   - **Two-tier L:** a target in the literature (oriented categories; the strict model of Ara–Maltsiniotis), a pinned-down rule change, and a finite list of lemmas.
   - **Uniform L:** the side condition needs the free strict structure with directed interchange at every level, which has not been constructed. Iterated Gray enrichment does not give it (Crans; Bourke–Lobbia). This is a construction problem, now posed in `notes/archive/conjectures/strict-lax-interchange-at-every-level.md`. It is not a reason to drop uniform L.

**Recommendation (revised): uniform L as the kernel**, with "ordinary ω-category" (interchange invertible inside an object) and "pseudo" as markings (§2.5, §7). Both two-tier L and P remain reachable by marking. The open problems behind each version are worked on in parallel, not used as gates.

---

## 1. What the question is

Three threads found the same obstruction. CaTT's coherence side condition admits the interchange cell in both directions, so in any CaTT model the naturality cell of a 2-cell at a 1-cell is invertible (Benjamin–Markakis, all coherences are invertible, [2406.12127](https://arxiv.org/abs/2406.12127)). Lax transformations do not have this property.

- **P:** keep CaTT. The ambient's 2-cells are pseudo transformations. Lax ones come from lax function objects [⟦D¹⟧, C]ₗₐₓ, built from Gray-tensored contexts.
- **L:** change the coherence rule so interchange across objects is directed. The ambient's 2-cells are lax transformations.

The comparison should be about which *mathematical object* each theory is the internal language of, and what working in it is like.

---

## 2. Structural facts that decide most of the comparison

### 2.1 ωCat with lax transformations is Gray-enriched

- **Strict.** Strict ω-Cat with the Ara–Maltsiniotis Gray tensor is monoidal biclosed, with Hom(A ⊗ B, C) ≅ Hom(A, Hom_oplax(B, C)) ≅ Hom(B, Hom_lax(A, C)) ([1607.00668](https://arxiv.org/abs/1607.00668)) **[paper: Thm A.15, §A.18]**. AM's names agree with Bénabou's (`conventions.md` §3.1). So strict ω-Cat is enriched over (ω-Cat, ⊗) in two ways: ∞-Cat_oplax with homs Hom_oplax, and ∞-Cat_lax with homs Hom_lax, enriched in the transposed tensor **[paper: AM Ex. C.18, §C.16]**. The latter, read in execution order, is L's ambient (`conventions.md` §4).
- **(∞,ω).** Campion constructs a unique monoidal biclosed Gray structure on Cat_n for n ∈ ℕ ∪ {ω} (Theorem A of [2311.00205](https://arxiv.org/abs/2311.00205)) **[paper, abstract/intro]**. A left-closed monoidal ∞-category is enriched in itself, with hom-objects the internal homs **[paper: Gepner–Haugseng, [1312.3178](https://arxiv.org/abs/1312.3178), Cor. 7.4.10]**. So Cat_ω is Gray-enriched, with hom-objects Fun^lax(A, B).
- **Named notion.** Gepner–Heine, *Oriented category theory* ([2510.10504](https://arxiv.org/abs/2510.10504)), define oriented categories as categories enriched in ∞Cat for the lax Gray tensor. Their compositions "only commute up to a coherent (anti)oriented interchange law". They state that ∞Cat viewed as an oriented category has hom-objects Fun^lax(S, T) **[paper, intro level]**. Their companion paper on oriented colimits is the one PR #2 already cites ([2608.02592](https://arxiv.org/abs/2608.02592)).

So **L's semantic target is an established notion. P's ambient is the cartesian (∞,ω)-category Cat_ω, which is a different object.**

### 2.2 Only composition across objects is Gray

In a Gray-enriched 𝒦:

- For objects a, b, the hom 𝒦(a, b) is an ordinary ω-category. All its internal compositions, which are 𝒦's compositions in dimension ≥ 1, interchange invertibly as usual.
- Composition across objects is 𝒦(a, b) ⊗ 𝒦(b, c) → 𝒦(a, c), with factors in execution order; this order is the lax/oplax convention, fixed in §3.1 and recorded project-wide in `conventions.md` §4. On generators it sends a pair (x, y) of cells of dimensions m and k (in the homs) to a cell of dimension m + k. So:
  - an object x (k = 0) whiskers: y ⊗ x has the dimension of y;
  - two 1-cells of homs (2-cells of 𝒦, i.e. transformations α, β) give a **2-cell of the hom, i.e. a 3-cell of 𝒦: the interchanger**, between the two whiskered composites. There is no horizontal composite in dimension 2.

This is the precise content of "lax by default" for ωCat. Inside an object C, cells are an ω-category, and CaTT reasoning in C is plain CaTT. Lax transformations compose vertically by the ordinary laws of Fun^lax(B, C). Directedness lives only where transformations are composed across different objects.

### 2.3 "Directed interchange at every level" is not a settled target

One could try a theory in which *every* pair of compositions interchanges directedly, i.e. Gray structure at every level. The evidence says this is not a well-understood structure:

- Crans showed that no monoidal biclosed structure on Gray-categories captures weak transformations. Bourke–Lobbia ([2212.12358](https://arxiv.org/abs/2212.12358)) recall this and work around it with *skew* monoidal closed structures, one for lax and one for pseudo transformations **[paper, abstract/intro]**. A related obstruction is Bourke–Gurski, *A cocategorical obstruction to tensor products of Gray-categories* (TAC 30, 2015; [1412.1320](https://arxiv.org/abs/1412.1320)): any monoidal biclosed structure on Gray-categories has undesirable properties, and none makes the model category of Gray-categories a monoidal model category **[paper, abstract]**.
- Gepner–Heine introduce *bioriented* categories, related to suspension. This is the frontier, not a foundation one can build a kernel against yet **[paper, intro level]**.
- The objects of ωCat are ordinary ω-categories anyway. A uniformly directed theory would describe something *other* than ωCat_lax.

*First-version conclusion, superseded by §2.5:* "L should mean two-tier L." That conclusion assumed the target was ωCat_lax exactly. Under the generality principle it does not hold, and §2.5 replaces it.

### 2.4 Every P-model is an L-model

There is a canonical comparison X ⊗ Y → X × Y, which collapses the mixed generators. It makes the identity a lax monoidal functor (ωCat, ×) → (ωCat, ⊗), and change of base along it turns a cartesian-enriched ω-category into a Gray-enriched one whose interchangers are invertible **[paper: AM Ex. C.17 gives the lax monoidal structure, with comparison (1_X ⊗ p_Y, p_X ⊗ 1_Y) : X ⊗ Y → X × Y and identity unit constraint; the change of base is standard enriched category theory]**. Since × is symmetric, the result can be read in either factor order, in particular in L's (`conventions.md` §4). The interchanger generators β ⊗ φ map to identities.

Consequences:

- Everything L proves holds in every CaTT model. **L is a weaker theory with more models**, including both ωCat_lax and ωCat_pseudo.
- **[conj]** L plus a rule "every interchanger is invertible" is equivalent to P, in the sense of having the same models, with a conservative translation of P-terms. Horizontal composites become definable by a chosen layering, and the two layerings are related by an invertible cell.
- PR #3's principle "pseudo = lax + marking" becomes uniform. It applies to the ambient's own cells, not only to shapes.
  - **Now proved** (researcher response, verified; `notes/conjectures/gray-vs-cartesian.md`, PR #14). (A ⊗ B)[mixed⁻¹] ≃ A × B in every Cat_n and in (∞,ω). Strong transformations, and their higher cells, are exactly the lax ones whose adjunct inverts every mixed cell, *including on boundary faces*.
  - **Caveat: the marking must be recursive.** The strong internal hom is **not** a locally full sub-ω-category of the lax one. Between two strong transformations there can be lax modifications whose naturality 3-cell is not invertible (counterexample with B = D¹, C = D³).
  - So "pseudo" cannot be a mark on a 2-cell alone. It must be a mark *on every cell in every dimension*: a pseudo transformation, pseudo modifications between those, and so on, each requiring its own mixed cells to be invertible. Equivalently, P ≈ L + "every interchanger, of every dimension, is invertible". The [conj] above is meant in this recursive sense.

### 2.5 Uniform L, and where generality stops

**The rule.** The coh rule of §3.3 is unchanged. Only the structure in which supports are computed changes.
- Two-tier L computes supports in ν(Θ₁ ⊗ … ⊗ Θₙ), a strict ω-category, so composition *inside* the hom interchanges strictly.
- Uniform L needs, in its place, the **free strict structure on Γ in which every interchange is directed**. Each hom is then itself such a structure, not an ω-category.

**Correction (2026-11-18).** An earlier version of this section defined uniform L by the recursion U(ΣΘ₁ ∨ … ∨ ΣΘₙ) := U(Θₙ) ⊗ … ⊗ U(Θ₁). That formula is wrong. U(Θ) is the shape of a *single hom* of Θ's free structure, so the recursion throws away all of Θ's lower-dimensional structure. For example, it sends a vertical composable pair of 2-cells to a point.

The right object is not a Steiner complex at all, because ν always produces strict ω-categories. Constructing it is a problem in its own right. Iterated Gray enrichment does not give it (Crans; Bourke–Lobbia), and Forest–Mimram's Gray presentations do it in dimension 3 only. The problem, with the properties the rule needs, is posed in `notes/archive/conjectures/strict-lax-interchange-at-every-level.md`.

**What it does.**
- Example: inside a single object C, take two 2-cells composable along a 1-cell, i.e. Γ = Σ(D¹ ∨ D¹) in C's own cells. This now gets a directed interchanger one dimension up, just as transformations do in two-tier L.
- So Eckmann–Hilton, horizontal composites and the like are directed everywhere, unless marked.

**Generality ordering [conj].** Uniform L ⊂ two-tier L ⊂ P, in the sense that each is the previous one plus invertibility markings:
- "interchange inside this hom is invertible" gives two-tier;
- "every interchanger is invertible" gives P.

Finer supports map onto coarser ones under the collapse X ⊗ Y → X × Y, so every pair of terms the finer rule accepts, the coarser rule accepts too. Hence every model of the stronger theory is a model of the weaker one, including ωCat_lax and every ordinary ω-category.

**What uniform L gains over two-tier L.**
- Objects need not be ordinary ω-categories. The theory also covers objects whose own compositions interchange directedly, such as Gepner–Heine's oriented categories, which are not ω-categories.
- The ambient and its objects are the same *kind* of structure again. This removes the universe mismatch of §4.7: a universe object can be lax.
- One rule at every level, with no special status for dimension 0. That is closer to the CaTT aesthetic than two-tier L.

**What has to be done, and what it costs.**
1. **No construction yet of the free structure the side condition needs** (above). This is open, not a reason against: the problem is posed and being worked on. If it is solved, the two-tier proof of §3.6 should transfer with Steiner chains replaced by the new generator sets.
   - **Constraints now known** (researcher response, verified 2026-11-18; see the end of `notes/archive/conjectures/strict-lax-interchange-at-every-level.md`):
     - *Higher interchangers must be boundary-adjusted.* A raw cell `(a ∗ₗ b) ∗ₖ (c ∗ₗ d) → (a ∗ₖ c) ∗ₗ (b ∗ₖ d)` for cells of dimension above l+1 forces strict interchange two dimensions down, so it kills directedness. The higher instances must be naturality comparisons. Not of the joint form `L_A ∗₂ χ_{a′} ⇛ χ_a ∗₂ R_A`: a second verified response (2026-11-18, `archive/conjectures/answered/directed-interchange-every-level-2026-11-18.md`) shows that this has no image in the Gray quotient. Instead they are tensor-shaped: one Leibniz-signed naturality cell per variable, and higher cells between routes. Uniform L's side condition must compute supports in a structure built that way. Under that corrected reading the problem is open, not refuted.
     - *Supports live in the expanded basis.* If support of a composite were the union of supports, every interchange would be forced strict. This is already how §3.2 computes supports for k = 0.
     - *Finiteness.* If F(Γ) has one finite generator set with injective support, it has only finitely many non-identity cells, so the tower of higher comparisons must stop in each F(Γ).
     - *Dimension 4.* Bourke–Lobbia's lax 4-categories (arXiv 2610.31448 §4.2.6) direct the outer interchanger but keep Gray-category homs, so they are two-tier, not uniform, in dimension 4.
2. **Usability, unless markings are cheap.** Plain CaTT reasoning inside an object (elements, the post's §Functors) now has directed interchange. The fix is a marking "C is an ordinary ω-category" that restores invertible interchange in C. The marking must be easy enough that ordinary use never notices it.
3. **Cost.** Unfoldings now multiply at every level, not only across objects. Symbolic supports should keep this polynomial **[conj]**, but it is a real constant-factor cost.

**Where generality stops.** One step further is to drop the interchanger entirely, i.e. an ω-sesquicategory: whiskering without any interchange cell (AM Appendix C define ∞-sesquicategories and use them as the underlying structure of Gray ∞-categories; Araújo studies n-sesquicategories, their computads and string diagrams, [2210.07704](https://arxiv.org/abs/2210.07704)) **[paper]**. *Correction:* an earlier version called this "the setting of Markakis's generalised signatures". Markakis's signatures ([2303.11978](https://arxiv.org/abs/2303.11978)) are about computads for operations over a direct category of sorts (weak ω-categories, semi-simplicial Kan complexes); sesquicategories are not their topic. That gives up the *existence* of naturality cells, which every lax transformation has. So there is a concrete reason to stop at directed interchange: it is the most general option that still contains the intended structure.

---

## 3. What the Gray-style coh rule looks like (two-tier L)

### 3.1 Contexts: unchanged

Pasting schemes as in Finster–Mimram. Every pasting scheme decomposes uniquely as a wedge of suspensions

```
Γ  =  ΣΘ₁ ∨ ΣΘ₂ ∨ … ∨ ΣΘₙ          (n ≥ 0; objects a₀, …, aₙ)
```

Here Θᵢ is the pasting scheme of cells in the hom from aᵢ₋₁ to aᵢ.

**Gray unfolding.** Define the hom-level shapes

```
U_{ij}(Γ)  :=  Θᵢ₊₁ ⊗ … ⊗ Θⱼ          (i < j, factors in execution order)
```

These are tensors of Steiner complexes, computed generator-wise, with generators θⱼ ⊗ … ⊗ θᵢ₊₁, dimension the sum, and boundary given by the Leibniz formula. Mikhail's `gray` judgment and PR #3 §4.1 give the same formula. The Steiner complex λ(S) of a pasting diagram is a strong Steiner complex, i.e. its basis is unital and *strongly* loop-free **[paper: AM Prop. 4.13]**, and tensors of strongly loop-free unital bases are strongly loop-free **[paper: Steiner, HHA 2004, Example 3.10]**. *Correction:* an earlier version said "loop-free"; Steiner's tensor statement is for the strong notion (which implies loop-free, Steiner Prop. 3.7). So the free strict ω-category on U_{ij} is ν of a strong Steiner complex, freely generated by its atoms (Steiner Thm 5.6), and its cells are determined by their chains.

The **order of factors** is the lax/oplax convention, and it is **forced by the limit rules**. The project-wide statement of this convention, with the Leibniz computation, is `conventions.md` §4. Mikhail's lax cones need the comparison cell of a cone morphism to go from "outer cell first" to "inner cell first". In execution order, for β : u ⇒ u′ (from c to L) and φ : v ⇒ v′ (from L to y), that is

```
(u◁φ);(β▷v′)  ⇛  (β▷v);(u′◁φ)
```

(`notes/conjectures/catt-lim-pseudo-vs-gray.md`, eq. (2), verified). With factors in execution order, the Leibniz formula gives exactly this orientation; the reverse factor order gives the opposite one. So U is Θᵢ₊₁ ⊗ … ⊗ Θⱼ.
- *Correction:* an earlier version used the reverse order, which would have made Mikhail's universal cone ill-typed under L.
- The same orientation makes the naturality cell of α : F ⇒ G at f : x → y go α_x ; Gf ⇛ Ff ; α_y (execution order), i.e. Gf ∘ α_x ⇛ α_y ∘ Ff. That is the lax convention of Bénabou and Johnson-Freyd–Scheimbauer.

### 3.2 Supports

For a term t : A in context Γ with endpoints aᵢ, aⱼ (dimension ≥ 1), define **supp(t : A)** as the graded set of generators of U_{ij}(Γ) that appear in the image of t and its iterated boundaries under the *strict* interpretation. That is, interpret t in the free strict Gray-enriched ω-category on Γ, which is computable through Steiner chains. For objects and terms of dimension 0 the support is just the variable.

**[proposal]** Read side conditions off the strict model. This is how the free-variable sets of CaTT behave too:

- **[conj]** On a single hom (n = 1), supp coincides with Finster–Mimram's Var. The intuition is that the free strict ω-category on a pasting scheme has no cancellation, so a variable used by a term stays in the support of its strict image.
- This is the same "linearity / no cancellation" principle that the survey (§13) identifies as recurring.

*Convention, as formalized (`notes/archive/agda-gray-findings.md`).* "Its iterated boundaries" means the cells in t's type, read type-directedly like Var(t : A). Side conditions compare the *downward closures* of these sets in K(Γ), as in §3.6. The table support alone, i.e. the union of the chains of ⟦t⟧'s table, is not enough here. For example, in D¹ ⊗ D¹ the 0-cells f⊗g′ and f′⊗g occur only in boundaries of atoms, so they are absent from the table support of the total cell but present in its closure, which is all of U. The same holds for single homs: in f ⇒ g ⇒ h the middle 1-cell g is absent from the table support of the vertical composite, so supp = Var on a single hom (§3.2 [conj]) can only hold for closed supports.

### 3.3 The rule

```
Γ ⊢ps     Γ ⊢ t :A    Γ ⊢ u :A      Δ ⊢ σ : Γ        (t, u with endpoints aᵢ, aⱼ)

(operation)  supp(t:A) = ∂⁻U_{ij}(Γ)   and   supp(u:A) = ∂⁺U_{ij}(Γ)
(coherence)  supp(t:A) = U_{ij}(Γ) = supp(u:A)
──────────────────────────────────────────────────────────────────────
Δ ⊢ coh_{Γ, t →_A u}[σ] : (t →_A u)[σ]
```

- ∂^± are taken in the molecule U_{ij} at dimension dim U_{ij} − 1, with all lower boundaries.
- *As formalized:* the operation case also checks dim A = dim U_{ij} explicitly. For A = ⋆ (composites of 1-cells and identities), the condition is dim U = 0, t = a₀, u = aₙ. Both cases compare downward closures (§3.2 convention). Implemented and checked in `archive/agda/src/CaTTExp/Gray/`.
- Composites and coherences relate the endpoints a₀ and aₙ, so in practice (i, j) = (0, n). The general indexing is for sub-terms.
- **The dimension changes.** The operation case over Γ produces a cell of 𝒦-dimension 1 + Σᵢ dim Θᵢ, not dim Γ.

### 3.4 Worked cases

**Whiskering.** Take Γ = ΣD⁰ ∨ ΣD¹, a 1-cell f followed by a 2-cell β : g ⇒ g′. Then U = D¹ ⊗ D⁰ ≅ D¹, and the operation case gives βf. This is the same as in CaTT.

**Horizontal composite: gone.** Take Γ = ΣD¹ ∨ ΣD¹, with α : f ⇒ f′ : x → y and β : g ⇒ g′ : y → z.

- U = D¹_α ⊗ D¹_β is the lax square in 𝒦(x, z). It has four vertices f;g, f′;g, f;g′, f′;g′, four edges, and one 2-dimensional generator α⊗β.
- No term of 𝒦-dimension 2 has full support, so there is **no coherence-case or operation-case horizontal composite**. The two whiskered composites (f◁β);(α▷g′) and (α▷g);(f′◁β) are both well typed, through ordinary whiskering and vertical cohs, but they are not identified.

**The interchanger: one direction only.** In the same Γ, the Leibniz formula gives, in execution order:

```
∂⁻(α⊗β) = (f⊗β) ∪ (α⊗g′)      i.e.   (f◁β) ; (α▷g′)      β first, then α
∂⁺(α⊗β) = (α⊗g) ∪ (f′⊗β)      i.e.   (α▷g) ; (f′◁β)      α first, then β
```

- So coh_{Γ, (f◁β);(α▷g′) → (α▷g);(f′◁β)} is an operation-case 3-cell.
- The reverse fails, because the support of its source is ∂⁺U, not ∂⁻U.
- With β : F ⇒ G a transformation and α an arrow of an object (an element 2-cell), this is β's lax naturality cell at α. With α = β of a cone morphism and β = a cone cell, it is the comparison cell Mikhail's universal cone needs (§3.1).

**The Gray cube.** Take Γ = ΣD¹ ∨ ΣD¹ ∨ ΣD¹. Then U is the 3-cube, and its top generator is a 4-cell of 𝒦 between the two hexagonal composites of interchangers.

- Each hexagon is a vertical composite of whiskered interchangers, plus associators to match bracketings. Each interchanger is a coh over a sub-wedge with one point factor (e.g. ΣD¹ ∨ ΣD¹ ∨ ΣD⁰), substituted. So **the source and target are ordinary terms over pasting schemes.**
- *Checked in Agda* (`archive/agda/src/CaTTExp/Gray/Cube.agda`). The ∂⁻ hexagon uses faces fβγ, αg′γ, αβh; the ∂⁺ hexagon uses αβh′, αgγ, f′βγ. hex⁻ ⇛ hex⁺ is accepted as one operation-case coh, and the reverse coh's side condition is false.
- No coh over a non-pasting context is needed. The Gray molecules appear only in the side-condition computation.
- This corrects PR #3 §4.3's expectation that a Gray core forces "molecular coh" into the kernel.

**Inside a hom.** Take Γ = ΣΘ. Then U = Θ, and by the [conj] of §3.2 the rule is plain CaTT. Suspension maps L-terms to L-terms, since the image lands in the cartesian tier.

### 3.5 Which cells are invertible

| Cell | Invertible? | Why |
|---|---|---|
| Coherence case (supp t = supp u = U) | yes | The reversed coh satisfies the same condition; Benjamin–Markakis's argument goes through unchanged. |
| Anything inside a single hom | as in CaTT | §3.4, last case |
| Composites (operation case, n = 1) | no, as in CaTT | |
| Interchangers y ⊗ x with dim x, dim y ≥ 1 | **no** | The source and target supports are different halves of ∂U. |
| Interchanger where one factor is invertible | yes **[proved]** | Rule (INV-fac) of `invertibility-markings.md` §1.2, sound by Lemma 2.1 there (Dᵐ ⊗ Eᵏ ≃ Dᵐ ⊗ Dᵏ⁻¹). |
| Interchangers with a transformation marked *pseudo* (as the **later** factor; `invertibility-markings.md` §1.6c) | yes, by marking | A pseudo transformation is a 2-cell whose interchangers are all marked invertible. Modifications between pseudo transformations are *not* automatically pseudo (§2.4, verified counterexample), so higher cells carry their own marks. |

**Naturality cells at invertible 1-cells: the classical semantic fact [proved here for strict 2-categories].** (The type-theoretic rule is (INV-fac) above.) Let α : F ⇒ G be a lax transformation between 2-functors A → B, with cells α_f : Gf ∘ α_x ⇒ α_y ∘ Ff, and let f : x → y be an isomorphism in A with inverse g. Lax naturality says α_{gf} is the pasting (α_g · Ff) ∘ (Gg · α_f), and α_{1} = 1. Since gf = 1, this gives (α_g · Ff) ∘ (Gg · α_f) = 1. Whiskering by Gf on the left and using GfGg = 1: (Gf · α_g · Ff) ∘ α_f = 1. Symmetrically, fg = 1 gives (α_f · Fg) ∘ (Gf · α_g) = 1, and whiskering by Ff on the right: α_f ∘ (Gf · α_g · Ff) = 1. So β := Gf · α_g · Ff is a two-sided inverse of α_f. For an adjoint equivalence the same computation goes through with the unit and counit isomorphisms inserted, using naturality of α with respect to 2-cells. The (∞,2) statement is Haugseng's Remark 3.11. Lax transformations at equivalences are therefore pseudo there, consistent with (INV-fac).

### 3.6 Soundness: proof attempt

**Precise form of §3.2.** Fix a pasting scheme Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ with objects a₀, …, aₙ. Let **𝔉(Γ)** be the free strict Gray-enriched category on Γ: the free category enriched in (strict ω-Cat, ⊗_AM) on the chain of hom-generators ν(λΘ₁), …, ν(λΘₙ). Because the underlying graph is a chain, its homs are

```
𝔉(Γ)(aᵢ, aⱼ)  =  ν(λΘᵢ₊₁) ⊗ … ⊗ ν(λΘⱼ)  ≅  ν(Kᵢⱼ),      Kᵢⱼ := λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ
```

where λ is the Steiner complex of a pasting diagram, and the isomorphism is Ara–Maltsiniotis's ν(K ⊗ L) ≅ ν(K) ⊗ ν(L) for strong Steiner complexes **[paper: AM §A.16, with Prop. 4.13 for λ(S)]**.

- Every L-term t over Γ has a **strict interpretation** ⟦t⟧, a cell of some 𝔉(Γ)(aᵢ, aⱼ), defined by induction on derivations (coh cases below; substitutions act through the strict Gray functors they induce).
- **supp(t : A)** := Supp(⟦t⟧), the downward-closed set of basis elements of Kᵢⱼ used by ⟦t⟧ and its boundaries. Supports of objects are the objects themselves.
- The rule of §3.3 reads: operation case if supp(t) = Supp(∂⁻T) and supp(u) = Supp(∂⁺T); coherence case if supp(t) = supp(u) = all of Kᵢⱼ. Here T := ⟨Θᵢ₊₁⟩ ⊗ … ⊗ ⟨Θⱼ⟩ is the **total cell**, the Gray tensor of the composites of the pasting diagrams.
- Everything is computable: tables of finite chains, and chain maps for substitutions.

**Three combinatorial lemmas**, about any Steiner complex K, in particular Gray tensors of pasting diagrams. They are posed precisely, with proof sketches, in `notes/conjectures/steiner-support-determines-cells.md`. *Literature update (2026-11-18): (A)–(C) hold for Gray tensors of pasting diagrams. They follow from Hadzihasanovic (arXiv 2404.07273), Prop. 8.3.17 and Thm 11.2.18; see that file's "Literature status".*

- **(A) 0/1 chains.** Every chain in the table of a cell of ν(K) has coefficients in {0, 1}.
- **(B) Support determines the cell.** Two cells of ν(K) of the same dimension with the same support are equal.
- **(C) Support is functorial.** For a strict functor F : ν(K) → ν(L), Supp(Fx) = ⋃_{b ∈ Supp(x)} Supp(F⟨b⟩).

**Theorem 1 (two-tier L, strict model), assuming (A)–(C).**

1. *Soundness.* Every derivable term has a strict interpretation. So every strict Gray-enriched category models two-tier L, by mapping 𝔉(Γ) into it.
   - *Operation case.* ⟦t⟧ and ∂⁻T have the same dimension and the same support, so ⟦t⟧ = ∂⁻T by (B). Likewise ⟦u⟧ = ∂⁺T. Interpret the coh as T, which has the right source and target.
   - *Coherence case.* ⟦t⟧ and ⟦u⟧ have the same dimension and full support, so they are equal by (B). Interpret the coh as the identity on ⟦t⟧.
   - *Substitution.* ⟦coh[σ]⟧ is the image of ⟦coh⟧ under the strict functor that σ induces between free objects.
2. *Non-degeneracy.* The reverse interchanger is not derivable. Take Γ = ΣD¹ ∨ ΣD¹ and K₀₂ = λD¹ ⊗ λD¹. A 2-cell from the ∂⁺-path to the ∂⁻-path would need a top chain z with z + σ a 2-cycle. But K₀₂ has the homology of a point, and degree 2 is its top degree, so z = −σ, which is not a non-negative chain. Since every derivable term is interpreted, no derivable term has that type.
   - The same argument works for every interchanger y ⊗ x with dim x, dim y ≥ 1. So L does not collapse to P.
3. *Conservativity on one hom.* For Γ = ΣΘ, supp(t : A) = Var(t : A).
   - "⊆": ⟦t⟧ is built from the images of the variables of t.
   - "⊇": induction on t, using (C) and the fact that both coh cases interpret with full support of their own context.

   So on a single hom, the rule *is* Finster–Mimram's rule, and L restricted to one hom is CaTT. The existing Agda checker is that fragment.

**What is proved outright** (no lemma needed): the decidability of the side condition and substitution admissibility. Side conditions are checked only on the coh's own pasting-scheme context Γ, never on the context Δ substituted into, so substitution cannot invalidate them, exactly as in CaTT.

*Correction (2026-11-18, from the formalization):* an earlier version also listed the non-degeneracy argument in 2 as proved outright. Its chain computation needs no lemma, but its last step, "every derivable term is interpreted", is soundness (1), and that uses (B) in both coh cases. So 2 holds under the same hypotheses as 1. Since (A)–(C) are now known for Gray tensors of pasting diagrams (Literature update above), the conclusion stands. Without (B), what is proved is only that the reverse interchanger *coh* is underivable.

*Formalization status (`notes/archive/agda-gray-findings.md`):*
- Machine-checked: decidability (by construction), substitution admissibility (`CaTTExp.Subst`, for every side condition), and that the reverse interchanger *coh* has no derivation.
- Machine-checked with no hypothesis (2026-11-18: (B) and (T) were module parameters and are now theorems, `Strict/Recon.b-bdry` and `Strict/Bridge.T-cell`): soundness (1) and non-degeneracy (2) for every *term*, in `archive/agda/src/CaTTExp/Strict/`. `Soundness.sound-tm` shows every derivable term over a pasting context is a cell of ν(K(Γ)); `ReverseInterchanger.no-reverse-interchanger` shows no term t at all has type (α▷g);(f′◁β) ⇛ (f◁β);(α▷g′). The former hypotheses were (B), in the form "same dimension and same downward-closed support ⇒ equal cells", and (T) "the total cell T of a pasting context, as `chainT` computes it, is a cell". (B) is this file's lemma, proved for every Steiner complex in `conjectures/steiner-support-determines-cells.md` and now in Agda, for the hom complexes K(Θ)(x, y) of pasting contexts Θ, by the atom-free proof (`Strict/Cut`, `Strict/Rad`, `Strict/Recon`); (T) is Ara–Maltsiniotis's description of the Gray tensor's top cell, now proved in Agda (`Strict/Tensor`, `Strict/TotalCell`, `Strict/Pasting`, `Strict/Bridge`). (A) is not needed, because chains are kept as non-negative bags. (C) is not needed as a hypothesis: the substitution case is proved directly (`Strict/Subst.topS-sub`, `Strict/L.transport-σ`).
- Not yet formalized: the term-level half of conservativity (3), supp = Var for derivable terms. Its ⊇ step needs the invariant "a cell with empty top support has boundaries with equal closed supports", which soundness now makes available.
- Checked by evaluation: the rule-level half of (3), for all 196 pasting diagrams with ≤ 6 edges (`Gray/Bounded.agda`).

**Theorem 2 (two-tier L, (∞,ω) models), conditional.** Assume (A)–(C) and the following three statements, posed in `notes/archive/conjectures/free-infinity-gray-of-pasting-diagrams.md`. *Literature update (2026-11-18): (D) and (E) are known (Campion, arXiv 2311.00205, Example 3.2 and Cor. 3.5; Chanavat, arXiv 2603.22242, Thm 3.29), and (F) follows. So the hypotheses (D)–(F) of Theorem 2 are discharged; see that file's "Literature status".* **Correction (2026-12-30):** the printed proofs of those results use lemmas that are false. (D) and (E) are now proved in `strict-equals-weak-steiner.md` (Theorem A and Corollary 7), and (F) follows as before.

- **(D)** For K = λΘ₁ ⊗ … ⊗ λΘₙ, the free (∞,n)-category on K's generators is equivalent to ν(K). This is Campion's pasting theorem, if K is torsion-free; Campion's theorem covers lax Gray cubes, and the question is whether it covers Gray tensors of pasting diagrams. *Proved:* Theorem A of `strict-equals-weak-steiner.md`.
- **(E)** Campion's Gray tensor of the free (∞,n)-categories on λΘᵢ is the free one on their Steiner tensor.
- **(F)** The free oriented ∞-category on Γ has homs given by tensoring along the chain. This is the ∞-version of the formula for 𝔉(Γ). For V monoidal with ⊗ preserving colimits in each variable, the free V-∞-category on the chain graph 0 → 1 → … → n with edge objects V₁, …, Vₙ has maps from i−1 to j given by Vᵢ ⊗ … ⊗ Vⱼ **[paper: Gepner–Haugseng, [1312.3178](https://arxiv.org/abs/1312.3178), §2.5, stated in the discussion of the graphs Δ_(V₁,…,Vₙ)]**. Campion's Gray tensor is biclosed, so this applies with V = (Cat_ω, ⊗).

Then every oriented (∞,ω)-category (Gepner–Heine), in particular ∞Cat with lax transformations, interprets two-tier L:
- operation-case cohs go to lifts of T;
- coherence-case cohs go to the invertible cells that (D) provides between parallel cells with equal strict image.

*Caveat shared with CaTT.* Interpreting a dependent type theory in an (∞,ω)-category needs a strictification or coherent-choice argument. That gap is not specific to L: it is open for CaTT in (∞,ω)-categories too.

**Uniform L.** The theorem above cannot even be stated yet, because the strict structure 𝔉ᵤ(Γ) (lax interchange at every level) in which supports would be computed has not been constructed. That is the problem in `notes/archive/conjectures/strict-lax-interchange-at-every-level.md`. Its requirements (support determines cells; reverse interchange uninhabited; substitution) are exactly what the proof of Theorem 1 uses. So a solution should give Theorem 1 for uniform L by the same argument.

**Every model of two-tier L is a model of uniform L [conj].** The uniform side condition is meant to be stricter: a uniform-admissible pair should stay admissible after collapsing the inner interchanges. Once 𝔉ᵤ is defined, this becomes a checkable statement about its collapse map to 𝔉. If it holds, Theorem 2 already shows that ∞Cat with lax transformations models uniform L.

---

## 4. How each option handles the main constructions

### 4.1 Lax and pseudo transformations

| | P | L |
|---|---|---|
| Lax transformation F ⇒ G : B → C | a 1-cell B → [⟦D¹⟧, C]ₗₐₓ over (F, G): an element of a pullback (PR #2 §6.3, PR #3 §5.2) | a native 2-cell |
| Pseudo transformation | a native 2-cell | a native 2-cell with marked (invertible) interchangers |
| Naturality "via coherence" (the post's §Functors) | pseudo naturality | **lax naturality** (§3.4) |
| Composing transformations across objects | maps [C,D]ₗₐₓ ⊗ [B,C]ₗₐₓ → [B,D]ₗₐₓ out of a Gray tensor of objects, or curried. The coherence laws come from universal-property (uni) rules, not from coh. | coh |
| Vertical composition | coh in [⟦D¹⟧, C]ₗₐₓ restricted along cohs (PR #3 §5.3) | coh |

**Why P cannot use the cartesian product here.** A map [C,D]ₗₐₓ × [B,C]ₗₐₓ → [B,D]ₗₐₓ would force (β,1)∘(1,α) = (1,α)∘(β,1) to map to isomorphic composites, i.e. an invertible interchanger. So under P the composition of lax transformations needs the Gray tensor *of objects*, or its curried form. Either way it is a new rule family whose coherences do not come from coh.

### 4.2 Gray shapes and lax homs

- **P.** [Θ, C]ₗₐₓ needs Γ ⊗ Δ as a *context former* (PR #3 §4–5.1). Its generators x⊗y must be typed by composites of molecules such as hexagons, and those composites must have syntactically matching boundaries (condition G1). Two routes are proposed:
  - layering with associator bookkeeping, which pushes CaTT_sua early;
  - molecular coh justified by Campion.

  Both are open.
- **L.** A lax square in C is the interchanger of a native 2-cell α : u ⇒ v (with u, v : ⟦D¹⟧ → C) with the generic arrow of ⟦D¹⟧, read in 𝒦(⊤, C) ≃ C. More generally, **[conj]** Δ ⊗ Θ-shaped diagrams in C are Δ-shaped families of cells of the native hom 𝒦(⟦Θ⟧, C).
  - So [⟦Θ⟧, C]ₗₐₓ is the native hom made into an object, by the same Σ ⊣ Hom-style rule PR #3 §5.4 proposes for P's pseudo hom.
  - Gray contexts become *derived* notation, and G1 disappears.
  - The Gray tensor still appears, but only as an algorithm on chain complexes inside the side condition, which is standard Steiner theory.

This is the largest concrete simplification L offers. It is also the place where the earlier threads underestimated L.

*Correction (2026-11-18, `invertibility-markings.md` §4.3).* "G1 disappears" holds for *using* lax cells (their Gray-shaped components are derivable L-terms), not for *introducing* a lax cell from component data, which still needs a Gray-shaped context with syntactically matching boundaries. That residue is Conjecture CT, `archive/conjectures/canonical-gray-terms.md`.

### 4.3 Internal homs

| | P | L |
|---|---|---|
| Native hom made an object | [B, C]: pseudo (PR #3 §5.4) | [B, C]: lax, by the same rule |
| Currying | Hom(A, [B,C]) ≅ Hom(A × B, C), using × from finite limits: all finitary | Hom(A, [B,C]) ≅ Hom(A ⊗ B, C). Needs a Gray tensor of *objects* A ⊗ B, given by a mapping-out rule (adjunction-style β/η). This is finitary as a rule, but it is a new object former. |
| The other hom | [B, C]ₗₐₓ for all B needs Gray tensors of objects as well (§4.1) | [B, C]_pseudo = the sub-hom with marked naturality. Cartesian currying via × from limits. |

So each option makes one hom native and gets the other from an extra rule family. The difference is which one CaTT's coh handles for free.

### 4.4 Limits (CaTT_lim)

- **P.** Mikhail's cone shapes apply as published ([2412.13310](https://arxiv.org/abs/2412.13310)). Lax cones have non-invertible ambient 2-cells p_f, so they are lax limits in ωCat_pseudo. Transfors between cones are Gray-shaped *contexts* (`ctrf`), whose existence is proved only for n = 1.
- **Verified (R11).** As written, Mikhail's universal property forces cone-morphism cells to be invertible in a CaTT ambient, and all cells of dimension ≥ 3 once every level of `uni` is imposed. So P must use marked (pseudo) cone transfors, and hom and comma objects from limits have only invertible arrows.
- **L.** The cone *shapes* are the same: a cone over Γ is the same context. The universal property becomes a Gray-enriched one, quantifying over native lax cells.
  - **[conj]** The `ctrf` shapes (transfors between cones) become native cells of the hom 𝒦(c, ·), so the `ctrf`/`star` machinery may shrink. A cone transfor would be a native cell between cones, with interchangers supplying the Gray squares.
  - *Update (2026-11-18, `limits-metatheory.md` §1, §5):* semantically yes. In strict ωCat with the Gray tensor, n-transfors are exactly n-cells of 𝒦(c, lim) (Theorem A). Syntactically, `star`/`ctrf` shrink to one horn context and one `uni`, shared with P. L needs only operation-case cohs over two-factor wedges `ΣDᵃ ∨ ΣDᵇ`.
  - In dimension 2, lax limits are special Cat-weighted limits, which are standard (Street 1976, Kelly 1989; surveyed in Lack, *A 2-categories companion*, [math/0702535](https://arxiv.org/abs/math/0702535), §§6.7–6.8) **[paper: Lack]**. *Correction:* an earlier version said "Gray-enriched weighted limits"; the dimension-2 theory is Cat-enriched, and Gray-enrichment only enters one dimension up.
  - Gepner–Heine's oriented colimits are the matching (∞,ω) notion. PR #2 §2.4 already suspects CaTT_lim's limits are "oriented" in their sense. Under L that becomes the expected reading rather than a mismatch.
- **Markings** (PR #2 §4.2) are needed by both.

### 4.5 Free objects and representables

- **Both.** PR #1's construction (initial object plus one-generator cell attachment) and PR #2's R-B (⟦Γ⟧ := lax colimit of const ⊤) are colimits and work in either ambient.
- **What changes is what Hom(⟦Γ⟧, C) means.**
  - Under P it is pseudo transformations of Γ-diagrams.
  - Under L it is lax ones, which matches Johnson-Freyd–Scheimbauer's lax transformations between diagrams and the "lax by default" decision.
- **Elements** (PR #2 §5.1, PR #4 finding 3): 𝒦(⊤, C) ≃ C holds in both, since 1 ⊗ X ≅ X ≅ 1 × X. Under L, the functor action is whiskering as before, but **the naturality square of α at an element arrow f is a directed interchanger**. The post's elementwise style then yields lax naturality, which is what Anthony's 2026-11-17 answers asked for.

### 4.6 The ω-category of ω-categories itself

- **P.** The ambient is Cat_ω with pseudo transformations, a (large) ω-category, cartesian closed.
  - Lax data is present as objects [B, C]ₗₐₓ and maps between them.
  - The Gray-enriched structure of ωCat_lax is *constructed*: composition maps out of Gray tensors of objects, plus their coherences via uni-style rules.
  - **Users who want to reason in ωCat_lax do so through universal maps, not through coh.**
- **L.** The ambient *is* ωCat_lax, an oriented category. Its compositions and their coherences are CaTT-style cohs. ωCat_pseudo is the marked sub-structure.

### 4.7 Universes (not on the current plan, but they affect the long term)

*Since 2026-12-23 a universe is a research goal (S139 in `open-issues.md`).*

- **P.** A universe U : ⋆ of small ω-categories is an ω-category whose cells are functors and pseudo transformations. That is the same *kind* as the ambient, so "ωCat : ωCat" is at least kind-correct (modulo size).
- **L.** Objects are ω-categories, but ωCat_lax is an oriented category, not an ω-category. So a universe *object* can only be the pseudo one.
  - Elementwise reasoning inside U would give pseudo naturality while the ambient gives lax: a mismatch.
  - A lax universe would need objects that are themselves oriented categories. That is the uniform/bioriented frontier of §2.3.

PR #1 recommends no universe for now, so this is a long-term cost of two-tier L, not a near-term one. **Uniform L removes it** (§2.5), because its objects may be oriented categories themselves.

---

## 5. Decidability, cost, usability

*Archived 2026-12-22 in [archive/pseudo-vs-gray.md](archive/pseudo-vs-gray.md): these compare P with L, and that choice is made; the outcome and reasons are in `design-decisions.md` §17.*

---

## 6. Side-by-side

*Archived 2026-12-22 in [archive/pseudo-vs-gray.md](archive/pseudo-vs-gray.md): these compare P with L, and that choice is made; the outcome and reasons are in `design-decisions.md` §17.*

---

## 7. Recommendation

*Archived 2026-12-22 in [archive/pseudo-vs-gray.md](archive/pseudo-vs-gray.md): these compare P with L, and that choice is made; the outcome and reasons are in `design-decisions.md` §17.*

---

## 8. Questions for Anthony

*Archived 2026-12-22 in [archive/pseudo-vs-gray.md](archive/pseudo-vs-gray.md): the plan is finished or was replaced, and the questions are answered.*
