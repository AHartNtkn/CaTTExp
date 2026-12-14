# Parametricity over diagram shapes for a dependent type theory of weak ω-categories with limits, colimits, closed structure and initial models

*A self-contained problem. §1 fixes the type theory and its intended model, §2 the notion of a diagram interpretation, §3 what is known, and §4 the questions. The main question is Q1. Q2 and Q3 are consequences or refinements, and §5 lists fallbacks.*

## 1. The theory 𝕋

**Base.** CaTT (Finster–Mimram, LICS 2017). Types are `⋆` and `u →_A v`. Terms are variables or `coh_{Γ,A}[γ]`, where Γ is a globular pasting context and A a type that is *full* in Γ (it uses every variable, or it is a composition type whose source and target use exactly the source and target boundaries). Substitutions are as usual. There are no definitional equalities other than those of substitution. Every equation one wants is witnessed by a higher cell.

**Intended model.** 𝒦 = Cat_ω, the (∞,1)-category of (∞,∞)-categories (or any presentable model of it), viewed as an ω-category in which ⋆ ranges over objects, `x →_⋆ y` over functors, and higher types over (lax) natural transformations and their higher cells. A context Γ is interpreted as a Γ-shaped diagram in 𝒦, i.e. a model of Γ.

**Extra term formers.** 𝕋 extends CaTT by the following formers. Each is a *head* h with an arity context Γ_h and a type A_h over Γ_h, used as h[σ] for σ : Δ → Γ_h. INIT is a *binder*. All universal properties are stated by further heads producing cells (fillers), at every level, never by definitional equations.

1. **Limits and colimits of finite diagrams, possibly partially lax.** For a finite context Γ (a diagram shape) with a set M of *marked* arrows: `lim_{Γ,M} : ⋆`, its cone components, and fillers for every horn of the cone context, at every dimension. A marked arrow's cone cell is invertible. Unmarked arrows get lax cells in a fixed orientation. M = all arrows is the ordinary (strict, homotopy) limit. Dually for colimits.
2. **Gray tensor and its two internal homs.** `A ⊗ B`, `A \ B`, `B / A`, with the evaluation (counit) heads and the fillers witnessing the two adjunctions, at every level.
3. **Inverses.** For a cell t marked invertible, heads for its left and right inverses and for the cells witnessing invertibility.
4. **Initial models of positive contexts (INIT, a binder).** A *positive context* is a finite context Δ with a distinguished object variable X such that:
   - in the target of every operation variable, X occurs only under limit-preserving operations: X itself, ⊤, hom objects `Hom_X(x, y)` at points x, y given by earlier variables, cotensors `[A, X]` and lax cotensors by objects A not mentioning X, and finite limits of these;
   - in the source of every operation variable, X occurs under accessible covariant operations: finite limits, colimits, ⊗ or × with fixed objects, and cotensors by fixed objects;
   - cell variables are cells (of any dimension) between composites of earlier operations, with targets obeying the target condition;
   - X never occurs contravariantly.

   More generally, the distinguished variable may lie **over a fixed base** B (a structure map X → B, with operations into X taken over B and B playing the role of ⊤ in the target condition); models then live in 𝒦/B. The formers are `μΔ : ⋆` with a generic model η : Δ[μΔ/X], for every model (A, σ) of Δ a map `rec_σ : μΔ → A` with invertible cells making it a *strong* model morphism (the structure cells are invertible), and fillers making any two strong model morphisms out of η invertibly connected, at every level. A model morphism is itself a finite context (two copies of Δ, a map of carriers, an invertible cell per variable of Δ). This is sound in 𝒦: the forgetful functor from models to 𝒦 is accessible and creates limits, and the target condition is exactly what gives a left adjoint to every target.

There are no universes, no type of objects, and no interval type.

## 2. Diagram interpretations

Let K be a finite 1-category. Fun(K, 𝒦) is again an ω-category of the same kind, and it has all the structure 1–4 (pointwise where possible: limits, colimits and ⊗ pointwise; internal homs by the usual end formula; initial models because Fun(K, 𝒦) is presentable). For an object k of K write ev_k : Fun(K, 𝒦) → 𝒦, and c : 𝒦 → Fun(K, 𝒦) for the constant-diagram functor.

Call k **maximal** if no non-identity arrow of K leaves k. Then ev_k preserves the internal homs, because the exponential at k is computed from the representable K(k, –) = {k}. If K has an initial object, c preserves internal homs.

A **K-interpretation** of a context Γ is a model of Γ in Fun(K, 𝒦), i.e. a K-indexed diagram of models of Γ with strong transition maps. Syntactically it is a context Γ^K: copies of the variables at each object of K, and for each arrow of K and each variable a transition component, with invertible cells for the strong structure. This is ordinary CaTT context syntax.

A **K-translation** of a term `Γ ⊢ t : A` is a term `Γ^K ⊢ t^K` denoting t in Fun(K, 𝒦), together with, at each maximal k, an invertible cell between the k-component of t^K and t at the k-copy of Γ. It is **admissible** if t^K is a 𝕋-term built by structural recursion on t, each former's translation being a 𝕋-term built from the universal property of that same former (and of limits, for the internal homs), with no new rule.

**The two cases that motivate this.**
- **K = Λ = (e⁻ ← r → e⁺)**, spans. A Λ-interpretation is a relation (a span of models with strong legs). At the apex r, the internal hom is *Reynolds' arrow*: the limit of `[A_r, B_r] → [A_r, B⁻ × B⁺] ← [A⁻, B⁻] × [A⁺, B⁺]`. Λ has an initial object, so constant spans are preserved ("identity extension").
- **The walking arrow [1] with lax squares** (Gray-lax functors [1] → 𝒦). A lax interpretation is a lax transformation between two models, i.e. a *cylinder*: for each variable x a cell x↑ : a_x → b_x. A translation then gives *lax naturality* t↑ : a_t → b_t. For plain CaTT (coherences only) this is known at every depth (see §3).

## 3. What is known

- **Coherences.** For plain CaTT, every term t over any context Γ and every up-closed set Y of variables has a naturality term t↑ over the cylinder context Γ↑Y (two copies of Γ joined by lax cells on Y), built from coherences by structural recursion. Up to depth 1 this is Benjamin–Markakis–Offord–Sarti–Vicary, *Naturality for higher-dimensional path types* (arXiv:2501.11620). At every depth it follows from "relative coherence": in every finite strong-Steiner computad, parallel terms with equal strict image are connected by a coherence term, in every dimension.
- **Lax naturality of the other formers fails without side conditions.** Three counterexamples in 𝒦 restricted to sets and posets:
  - (a) *Strict pullback.* Shape A → C ← B. Minus diagram constant at ⊤, so the limit is ⊤. Plus diagram A⁺ = B⁺ = ⊤, C⁺ = [1], legs 0 and 1, so the limit is ∅. The lax transformation with identity components on A, B and the constant 0 on C (cells 0 = 0 and 0 ≤ 1) would need a map ⊤ → ∅. The mirror choice refutes the opposite orientation.
  - (b) *Internal hom, contravariant argument.* With A⁻ = ∅ → A⁺ = ⊤ and B = ∅, there is no map [A⁻, B] → [A⁺, B].
  - (c) *Inverses.* The cylinder cell of t⁻¹ points opposite to the one obtained from t↑ by whiskering with inverses, so it exists only if t↑ is invertible.
- **Limits for lax morphisms.** Lack–Shulman, *Enhanced 2-categories and limits for lax morphisms* (Adv. Math. 229, 2012): for a 2-monad T, the limits that lift to T-algebras with lax morphisms are the *rigged* ones (projections tight, i.e. strict, and jointly detecting tightness). Examples are oplax limits of lax morphisms and comma objects g/f with g strict. Lax limits lift for colax morphisms. Ko, *Limits of (∞,1)-categories with structure and their lax morphisms* (arXiv:2505.15598), is an (∞,1) analogue.
- **Relational parametricity.** For System F, Reynolds' relational interpretation and the graph lemma give naturality along h for every term whose type is positive in X, even when the term uses X with mixed variance internally (Wadler, *Theorems for free!*; Hermida–Reddy–Robinson, *Logical relations and parametricity*, ENTCS 303, 2014). In directed type theories, a polarity discipline is needed for directed naturality (Laretto–Loregian–Veltri, *Di- is for Directed*, POPL 2026; arXiv:2409.10237).
- **Easy cases of the span translation.** Limits, colimits, ⊗ and inverses translate pointwise. The internal homs translate to Reynolds' arrow. For μΔ, ev_{e±} : Mod_Δ(Fun(Λ, 𝒦)) → Mod_Δ(𝒦) has a right adjoint given by right Kan extension (M at r and e±, ⊤ at the other end). This is a model because positive targets preserve ⊤ and limits, so ev_{e±} preserves initial models. When the parameter span of Δ is constant, or has one invertible leg, the apex can be taken to be μΔ at one end, with legs given by the identity and by rec. That rec exists because μΔ is functorial in its parameters along *arbitrary* maps: positivity makes sources covariant and targets contravariant in the parameters.

## 4. Questions

**Q1 (main).** Prove that for **every** finite category K, every term of 𝕋 has an **admissible** K-translation, with invertible comparison cells at every maximal object of K and compatibility with the constant-diagram functor whenever K has an initial object. Equivalently, the syntactic interpretation of 𝕋 in 𝒦 lifts along ev_k for all maximal k, uniformly in K, and is definable inside 𝕋. **Or**: identify a former of 𝕋 for which no admissible K-translation exists for some K, and give the most general corrected statement (for instance, a strengthening of positivity, or one extra rule per former) under which it holds for all K.

For INIT over a parameter K-diagram, the following is known for K = Λ (sketch). The initial span-model has ends μ± and apex the initial model, over the base μ⁻ × μ⁺, of the context whose targets are the apex components of Δ's targets (with Reynolds' arrow for cotensors by parameters). This is shown by pulling a span-model's apex back along the end recursors, and it uses that positive targets preserve pullbacks. Q1 asks for the analogue for every K, where the base is the limit of the components over the arrows leaving each object.

**Q2 (consequence: naturality of definable families, coherently).** Let Δ be positive in X and let `Γ, Δ ⊢ t : W → X` be a term of 𝕋 with X not free in W or Γ. Show that the assignment (A, σ) ↦ t[A, σ] extends to a natural transformation, coherent at all levels, from the constant functor at W to the forgetful functor U : Mod_Δ^{strong} → 𝒦, i.e. a cone over U. Use Q1 for K = Λ at graph spans (X⁻ ← X⁻ → X⁺ given by a strong morphism h) and for K = spines of spans (composable chains of graphs). Conclude that the limit (end) presentation of initial models, with introduction rule `Γ, Δ ⊢ t : W → X ⟹ Γ ⊢ Λ_Δ t : W → μΔ` and witnessing cells, is sound and interderivable with INIT. If Q2 fails at some level, give the obstruction.

**Q3 (directed refinement).** For Gray-lax interpretations of the walking arrow (cylinders with non-invertible cells), give a decidable variance discipline: each former declares each argument covariant, contravariant or tight (its cylinder cells must be invertible), with a fixed orientation. Show that every term passing the discipline has a lax naturality term t↑, built admissibly. Show the discipline is complete in the sense that each excluded case has a countermodel in 𝒦, as (a)–(c) of §3 do. In particular decide: (i) rec_σ along a *lax* model morphism, via initiality into a comma model, in which orientation(s); (ii) the Gray tensor applied to two arguments whose cylinder cells are both non-invertible.

## 5. Fallbacks (only if Q1 is out of reach in full)

- Q1 for K = Λ and finite spines of spans only, which is all Q2 needs.
- Q1 and Q2 with 𝒦 replaced by its (2,1)- or 2-categorical truncation (categories, functors, natural transformations).
- Q1 for the fragment without the internal homs, and separately for the fragment without INIT.
