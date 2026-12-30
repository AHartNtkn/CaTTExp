# Full sub-objects are not marked limits; the former FULL-inv; (REC-core) uniqueness derived, existence independent (ledger S64(c′), (e1)–(e3))

> **This note is about an earlier kernel**, which had a judgment for marks. In the present kernel invertibility is data, given by cells of type t ≡ u (`spec/03-invertible-cells.md`). The results here are kept for the proofs that cite them.

*Update 2026-12-16: the former of §2 is generalized from `inv` to any marks, Full(L; x. c ms), and its Agda premise check now uses the kernel's mark judgment in Γ, w: `full-any-mark.md`.*

*Thread "Settle full subobjects and REC-core", 2026-12-16. Follows `universe-classifiers.md` (PR 950) §3 and §5, which left S64(c′) (is the full sub-object of invertible arrows of the lax arrow object any lax or marked limit?) and S64(e1)–(e3) (the (REC-core) uniqueness lemmas, and whether existence is derivable). The kernel is two-tier L. No universe is proposed (standard 5). Agda: `archive/agda/src/CaTTExp/Descent/InvNotMarkedCotensor.agda` (new) and `Descent/FullSubInvArrows.agda` (PR 950).* Independent check 2026-12-16 (subagent review): Agda honesty PASS; Theorem 1 correct; its scope and wording points were applied.

## 0. Results

| Item | Result | Status |
|---|---|---|
| (c′) | **No.** Inv(Y), the full sub-object of [D¹, Y] on the invertible arrows, is not a marked cotensor [A, Y]^m for *any* marked shape A, finite or not, naturally in Y. Every kernel limit (chapter 6, lax, partially lax, weighted) of a one-level diagram whose vertices are Y is such a cotensor, up to equivalence (§1.2). The obstruction is a count: 3 one-cells of Inv(𝟚) between 1₀ and 1₁ against 2 objects of Inv(D¹), while every marked cotensor has equally many of each (§1.1). More generally (§1.3), for a finite marked computad A, the full sub-object of [A, –]^m on any property of objects that is preserved by strict functors and holds at constant objects is a marked cotensor only if the property holds at every object over every finite ω-category | **proved**; the core count is **Agda-checked** (`InvNotMarkedCotensor`, no postulates); §1.3 is a sketch |
| (LIM-pt) | Written up as a special case of a more general former, **FULL-inv**: comprehension of an object by an `inv` judgment at its points (§2). Map^{cc}_C(E, E′) := Full(Map_C(E, E′); i ↦ κ_i) is one instance; [⟦D¹⟧^{pt}, Y] = Inv(Y) is another. It is sound in Cat_ω, decidable, dual-invariant, and not a classifier | proposed, sound (sketch); adoption into spec §6 and the Agda encoding are open (S64(c″)) |
| (e1) | **Derived.** Fibrewise hom- and iso-objects over a set base are finite limits of R-cot⁺ (spec §9.7) | sketch |
| (e2) | **Derived, per former.** Each former's universal property, used with a parameter object W, gives a map Iso(X, X′) → Iso(G X, G X′), fibrewise over a set base. Mixed variance uses the inverse that the Iso data carries | sketch |
| (REC-core) uniqueness | **Derivable** from (e1) and (e2) by INIT's dependent eliminator on the base | sketch |
| (e3) | **Existence is not derivable.** The full sub-model of Cat_ω on the ω-categories with fewer than ℶ_ω cells is closed under every kernel former, but the tower E₀ = ℕ, E_{n+1} = E_n\2 has no total object there (§6). Finite towers (A a finite set, G built from finite-set operations) are derivable by encoding fibres as Fin(f(n)) | independence: sketch (closure checked former by former, §6.1); finite case: sketch |

So (REC-core) is a genuinely new principle, independent of the kernel, of the same kind as the axiom of replacement: it fails in a model that is "missing large sets" and in nothing else we know of. Its uniqueness half is already a theorem, so if it were added only the existence clause would be new.

## 1. (c′): full sub-objects on a property of points are not marked limits

### 1.1 The theorem

Notation. ω**Cat** with the lax Gray tensor, enriched over itself by Fun_lax (spec §6.1 semantics). D¹ is the walking arrow e : 0 → 1. 𝟚 = ΣD¹ is the walking 2-cell f ⇒ g : 0 → 1. For a marked ω-category A (a set of marked positive-dimensional cells), [A, Y]^m is the marked cotensor. Its objects are the strict functors A → Y sending marked cells to invertible cells. Its cells come from the cone condition of chapter 6: a cell of [A, Y]^m of shape W is a strict functor A → Fun_lax(W, Y) that sends marked cells to invertible cells of Fun_lax(W, Y). For W = D¹ that is a lax transformation whose naturality cells at marked cells are invertible. Δx denotes the constant functor at an object x.

Inv(Y) ⊂ [D¹, Y] is the full sub-object on the invertible arrows. Its 1-cells are all lax squares (u, ū, Σ : ζ₂u ⇒ ūζ₁) between invertible arrows.

**Theorem 1.** There is no marked ω-category A with Inv(Y) ≅ [A, Y]^m naturally in Y. In fact no A admits both an injection of the 1-cells Inv(𝟚)(1₀, 1₁) into [A, 𝟚]^m(Δ0, Δ1) and an injection of the objects of [A, D¹]^m into those of Inv(D¹).

*Proof.*
1. *The Inv side.* Inv(D¹) has two objects, 1₀ and 1₁, because e is not invertible. Inv(𝟚)(1₀, 1₁) has three 1-cells: (u, ū) ranges over {f, g}², and the filler Σ : u ⇒ ū exists for (f, f), (g, g) and (f, g).
2. *Naturality fixes the endpoints.* [A, ⊤]^m is a point, and so is Inv(⊤). The two points 0, 1 : ⊤ → 𝟚 send it to 1₀, 1₁ on one side and to Δ0, Δ1 on the other. A natural iso therefore restricts to an iso of hom ω-categories Inv(𝟚)(1₀, 1₁) ≅ [A, 𝟚]^m(Δ0, Δ1).
3. *The cotensor side (the bridge).* Let P_A be the preorder on A's objects generated by a ≤ b for each arrow a → b, and b ≤ a as well when the arrow is marked. A 1-cell Δ0 ⇒ Δ1 of [A, 𝟚]^m is a choice c_a ∈ {f, g} for each object, with a cell c_a ⇒ c_b at each arrow, invertible at marked arrows. Hence it is a monotone map P_A → {f < g}. An object of [A, D¹]^m is a strict functor A → D¹ with marked arrows sent to identities, that is, a monotone map P_A → {0 < 1}. Higher cells of A impose nothing: D¹ has no cells above dimension 1, and 𝟚 has at most one cell between parallel cells above dimension 1, so every higher datum and every law exists and is unique. So both sets are the up-sets of P_A.
4. Steps 1–3 give injections {3 squares} ↪ up-sets(P_A) ↪ {2 objects}, which is impossible. ∎

The opposite Gray convention reverses the order f < g. That swaps up-sets for down-sets and changes no count.

**Agda.** `Descent/InvNotMarkedCotensor.agda` formalises steps 1, 3 and 4 for A given by its marked underlying graph. It quantifies over every marked graph, and it uses generic definitions, over any locally posetal 2-category, of a marked graph morphism (`MFun`, without functoriality laws, which are automatic into the thin D¹ and hold for the constant functors) and of a marked lax transformation (`MTr`). D¹ and 𝟚 are instantiated as such 2-categories.
- `bridge` is step 3.
- `Counts` is step 1. It enumerates the three squares and shows that the objects of Inv(D¹) are classified by one bit.
- `no-marked-cotensor` is step 4.
- `hyp1-alone` (A the arrow) and `hyp2-alone` (A the point) show that each hypothesis is satisfiable alone, so the contradiction comes from their conjunction.

Three steps stay on paper: the modelling step (𝟚 and D¹ are the thin 2-categories `Wk` and `D1`, 1-cells of [D¹, Y] and [A, Y]^m are the squares `ISq` and transformations `MTr` in the stated orientation, and "invertible" there means equality); the reduction from an ω-category A to its graph (step 3's last sentence); and step 2.

### 1.2 Which kernel limits this covers

Chapter 6's lim_Γ[γ], with any marks, and its weighted limits (displays π : Ψ → Γ with a marking, spec §6.4) are marked lax limits. Take a diagram whose vertices are Y, with maps and cells natural in Y. Natural endo-maps of the identity are identities, so its limit is [A, Y]^m for the marked shape A = Γ° with its marks (spec §6.5, the constant-diagram row). *Iterated limits (sketch, not checked):* a limit of marked cotensors of Y should again be a marked cotensor of Y, by the marked weighted colimit of the shapes. This needs every natural map [B, Y]^m → [B′, Y]^m to be induced by a map of shapes, a Yoneda argument that is delicate when marks mean weak invertibility. So the claim is proved for one-level diagrams and sketched for iterated ones. Kernel limits are fixed only up to equivalence (J2), but ⊤, D¹, 𝟚, Inv of these and [A, 𝟚]^m, [A, D¹]^m are gaunt, so every equivalence between them is an isomorphism and the count of Theorem 1 applies unchanged. So Theorem 1 says that **no kernel limit of a one-level diagram whose vertices are Y is Inv(Y)**, even up to equivalence. This is the question (c′) asked.

Diagrams whose vertices use other formers in Y (residuals Y\Y, tensors Y ⊗ Y, μ) are outside its scope. Those are not limits of Y.

### 1.3 The general obstruction (sketch)

*Suspension lemma (sketch).* For a marked shape B and any ω-category Z, the objects of [B, ΣZ]^m(Δ0, Δ1) correspond to the objects of [B^δ, Z]^m. Here δ is the duality that reverses the cells whose naturality orientation flips. The reason is that a lax transformation between constant functors into a suspension has its Gray-cylinder boundaries reduced to the components alone, because every whisker is an identity. Equivalently, (D¹ ⊗ B)/(∂D¹ ⊗ B) ≅ Σ(B^δ). Step 3 above is the case Z = D¹.

**Theorem 1′ (sketch).** Let A be a finite marked computad, and let S be a property of the objects of [A, Y]^m that is preserved by strict functors Y → Y′ and holds at constant objects. If the full sub-object Full_S([A, –]^m) is a marked cotensor [B, –]^m naturally in Y, then S holds at every object of [A, Z]^m for every finite ω-category Z.

*Proof.* Write M := Full_S([A, –]^m) ≅ [B, –]^m. By the suspension lemma applied to B, the objects of M(Z^δ) correspond to the objects of M(ΣZ)(Δ0, Δ1). The latter equal the objects of [A, ΣZ]^m(Δ0, Δ1), because the sub-object is full and the constants lie in S. By the suspension lemma applied to A, those correspond to the objects of [A, Z^δ]^m. So the S-part of [A, Z′]^m is equinumerous with all of [A, Z′]^m for every Z′ = Z^δ. When Z′ is finite, these sets are finite, so S holds everywhere. ∎

So suspension commutes with marked cotensors but not with full sub-objects. A property of objects of ΣZ, restricted to constant objects, imposes nothing on the cells between them. For Inv: Inv(ΣZ)(1₀, 1₁) is the whole lax arrow object of Z, not Inv(Z). The same argument excludes the full sub-object on identity arrows, and every other point property that some finite example violates.

### 1.4 What this settles

- The object of cocartesian maps with all lax cells, Map^{cc}_C(E, E′) (Gepner–Heine's Fun^{oplax,cocart}), specialises to Inv(Y) (C = D¹, E = id_{D¹}, E′ = Y × D¹ → D¹), so no kernel limit of a diagram built naturally from E′ alone, with C and E fixed, gives it. (Diagrams that also contain constant vertices are not covered by Theorem 1 as stated.) `universe-classifiers.md` §3.2 showed only that it is not *the* marked limit, Map^{cc,ps}.
- The outbox prompt `archive/conjectures/retired/full-subobjects-as-lax-limits.md` asked exactly Theorem 1 as its main conjecture. It was never sent, and it is withdrawn (moved to `retired/`). Its fallback questions are moot, and §2 answers its question 2 well enough for the design.

## 2. The former FULL-inv (the write-up of (LIM-pt))

### 2.1 Rule

`universe-classifiers.md` §3.3 proposed (LIM-pt), a `pt` marking on limits. The general form behind it is a comprehension of *any* object by an `inv` judgment at its points (standard 4: the most general version). (LIM-pt) is then the instance on a lax limit.

```
(FULL-form)   Γ ⊢ L : ⋆      Γ, x : ⊤ → L ⊢ c(x) : a cell term of some object
              ──────────────────────────────────────────────────────────────
              Γ ⊢ Full(L; x. c) : ⋆      Γ ⊢ ι : Full(L; x. c) → L

(FULL-mark)   c(p) inv for every point p = u ; v with v = ι or v itself such a composite
              (any bracketing whose last factor is ι; spec §6.8)

(FULL-uni)    Γ ⊢ h : W → L      Γ, w : ⊤ → W ⊢ c(h ∘ w) inv
              ──────────────────────────────────────────────────────────────
              Γ ⊢ ⟨h⟩ : W → Full(L; x. c)      with  ι ∘ ⟨h⟩ ≅ h  (inv)
```

ι is *fully faithful at every level*. For every Dⁿ, a cell of [⟦Dⁿ⟧, L] whose vertices satisfy c factors through [⟦Dⁿ⟧, Full], uniquely up to invertible cell. Uniqueness at level 0 is the case n = 1 together with the invertibility of the comparison. So the universal property is FULL-uni read through the cotensor at every level, the same way chapter 6 states limits (horn form).

(LIM-pt) is lim^{pt}_Γ[γ] := Full(lim_Γ[γ]; x. λ_v(x)), the lax limit cut down by the `inv` of the cone cell at each `pt`-marked v. Two instances:
- Inv(Y) = [⟦D¹⟧^{pt}, Y] = Full([⟦D¹⟧, Y]; x. λ ∘ x), with λ the universal cone cell, so that λ ∘ x is the arrow named by the point x.
- Map^{cc}_C(E, E′) = Full(Map_C(E, E′); i. κ_i), where κ is the mate comparison of `universe-classifiers.md` §3.1. This needs no detour through [D¹, –].

### 2.2 Soundness in Cat_ω (sketch)

Interpret Full(L; x. c) as the full sub-ω-category of L on the objects x for which c(x) is invertible: all cells whose 0-dimensional source and target are such objects.
- *FULL-uni.* A strict functor W → L factors through a full sub-ω-category iff it does so on objects.
- *All levels.* The objects of Dⁿ ⊗ W are pairs of objects. So a cell of Fun_lax(W, L) lands in Fun_lax(W, Full) iff its two end functors do. Therefore Fun_lax(W, Full) is the full sub-object of Fun_lax(W, L) on those functors, which is the enriched universal property.
- *Invariance.* Weak invertibility of c(x) is stable under invertible cells x ≅ x′ and under strict functors, so FULL-uni's premise is stable under the substitutions the kernel performs, and ⟨h⟩ is unique up to invertible cell.

The same holds in oriented (∞, ω)-categories, where full sub-objects on a set of objects exist.

### 2.3 Decision procedure and fit

- *Side condition.* The premise of FULL-uni is an `inv` judgment in a context extended by one point variable, w : ⊤ → W. That is the same kind of binder as BREP's. `inv` is syntax-directed and decidable (chapter 3), so checking FULL-uni is decidable. FULL-mark is a head-mark clause like (UNI-inv).
- *§0.2 (no universes).* The former comprehends one fixed judgment. Its points are points of L that satisfy a property. It produces no object whose points are objects, types or judgments, so it is not a classifier. In character it is a restriction-by-mark, like the marked residual A\ᵐC (spec §8.2). The difference is that it restricts objects only and leaves cells free.
- *Rule-class aesthetic.* It is a CaTT-style former characterised by cells: there is no definitional β/η, and the universal property is witnessed by the invertible comparison ι ∘ ⟨h⟩ ≅ h.
- *Duality.* D_{2,3,…} fixes objects and 1-cells and sends invertible cells to invertible cells. So the dual of Full(L; x. c) is Full(L^D; x. c^D), and S64(b′)'s duality argument (`two-tier-redecisions.md` §1.5) extends to it with no new case.

### 2.4 Practical comparison

| Option | What you can do | What you cannot |
|---|---|---|
| **No new former** (current spec) | use cocartesian maps as a *context* (the `inv`-comparison subcontext of DESC_{k+1}, `dj-over-l.md` §9.3); use Map^{cc,ps} (pseudo cells, a marked limit, derived); over groupoid bases and between right fibrations Map_C is already right (`universe-classifiers.md` §3.4) | form Gepner–Heine's Fun^{oplax,cocart} as an object, so cannot state "the ω-category of cocartesian fibrations and their lax morphisms" over a non-groupoid base, nor take limits or residuals into it |
| **FULL-inv** (this section) | everything above, plus Map^{cc} and Inv(Y) as objects, any full sub-object on an `inv` property; and (LIM-pt) for free | — (one more former; it binds a point variable) |
| **Full images** (bo/ff factorisation of a map) | FULL-inv is derived from it: Full(L; x. c) is the full image of the marked limit {(x, inverse data for c(x))} → L. It also gives essential images | its universal property needs a choice of lift per object, or an ∃ over points (a truncation), so it is heavier to state; nothing in the project needs images beyond FULL-inv's cases |

*Worked example.* Over C = D¹ (not a groupoid), take E = E′ = the identity fibration D¹ → D¹. Map_C(E, E′) is a point, and Map^{cc} = Map^{cc,ps}. The difference appears with C = 𝟚 and fibrations whose fibres have non-invertible arrows. There a lax morphism between two cocartesian functors can have a non-invertible component cell at f ⇒ g, by the same square as `FullSubInvArrows.lax-sq`. That morphism is a cell of Map^{cc} but not of Map^{cc,ps}. Without FULL-inv the kernel can mention such a morphism only through a context. With FULL-inv it is a cell of an object.

**Evidence.** FULL-inv is the smallest change that makes S64(c) fully recovered rather than "context only". It is sound and decidable, and it adds no definitional equality. Theorem 1 shows that no kernel limit of a diagram built from Y gives it (other formers, such as residuals and μ, are outside its scope). The full-image route is strictly heavier for the same uses. Adoption means adding §6.8 to the spec and encoding the former in the Agda kernel (standard 9). Both are listed as S64(c″).

## 3. (e1): fibrewise hom- and iso-objects over a set base

Let I be a set (`trunc 0`) and p : E → I, q : E′ → I families.

- *Fibrewise hom.* R-cot⁺ over the set base (spec §9.7, proved) gives [p, E′] → I, whose maps from W over I are the maps W ×_I E → E′. Postcomposition with q gives [p, E′] → [p, I] over I. The diagonal I → [p, I], the transpose of the projection I ×_I E → I, picks "the map to i at index i". Set Hom_I(E, E′) := [p, E′] ×_{[p, I]} I. Its maps from W over I are the maps W ×_I E → E′ over I, that is, maps of families over W. This is a finite limit. Its cells over I are trivial, since I is a set, and in the fibres they are the lax transformations.
- *Fibrewise composition.* Hom_I(E′, E″) ×_I Hom_I(E, E′) → Hom_I(E, E″), from the universal property, with W the fibre product and evaluation twice.
- *Fibrewise iso-object.* Iso_I(E, E′) is the finite limit of Hom_I(E, E′) ×_I Hom_I(E′, E) with the two composites identified with identity sections by invertible cells. These are the same finite limits as Aut(F) in `universe-classifiers.md` §1.1, now taken over I.

Every input is derived: R-cot⁺ (closed-structure hom, DESC over a set by Lemma G0 and Prop. U, INIT for decidable equality on I) and finite limits. This also supplies the "fibrewise residuals over a set" that `truncation-descent-r2` lists for TD(n). That item is not otherwise touched here.

## 4. (e2): the action of object expressions on isos

**Claim (sketch).** For every object expression G(X₁, …, X_k), there is a map Iso_I(E, E′) → Iso_I(G_I E, G_I E′) over I, natural in I under pullback, where G_I is G computed fibrewise over I.

*By induction on G.* At each former, use its universal property with the parameter object W := Iso_I(E, E′), so that the generic iso φ is a variable. This is how the kernel already runs recursion with parameters (BREP's Λ with W over Γ; `add` in spec §9.3).
- *Finite limits, lax and marked.* The fibrewise limit is a pullback over I. A natural iso of diagrams induces a map of limits in each direction by the universal property, and the round trips are identities by uniqueness.
- *Residuals.* For fibrewise residuals (§3) the action is pre- and post-composition: φ ↦ (ψ ↦ φ′ ∘ ψ ∘ φ⁻¹). The contravariant argument uses φ⁻¹, which the Iso data carries. So mixed variance needs nothing more than the Iso object.
- *⊗ and the closed structure.* Functoriality maps of chapter 8, fibrewise by R-cot⁺.
- *μ (INIT, also over a base).* rec in each direction with the parameter φ. Every parameter occurrence, of either variance, is transported by φ or φ⁻¹ through the cases above. The round trips are identities by J2.
- *‖–‖_n.* A truncation is an INIT instance.
- *DESC.* Transport the descent data along φ by the cases above. The two glued families are then isomorphic by DESC-uni.
- *FULL-inv (if adopted).* Isos preserve `inv` at points, so the action restricts.

Each case is a construction from the former's own universal property, so the induction is uniform. None of the steps uses a universe.

## 5. (REC-core) uniqueness is derivable (sketch)

Let E, E′ → ℕ both satisfy E₀ ≅ A and suc^*E ≅ G_ℕ(E), and likewise for E′. Put P := Iso_ℕ(E, E′) → ℕ (§3). The two zero isos give a point of P₀. The step is P_n → Iso(G E_n, G E′_n) → Iso(E_{n+1}, E′_{n+1}) = P_{n+1}, by (e2) followed by conjugation with the two step isos. As a map over ℕ, it is a model structure on the total space P lying over (ℕ, zero, suc). INIT's rec gives a model morphism ℕ → P, and J2 makes its composite with P → ℕ invertibly equal to the identity. That is a section of P up to invertible cell, so E ≅ E′ over ℕ.

For a finitary INIT set W, the same argument goes through with W's constructors. The step at c(w₁, …, w_k, a) takes the k isos and returns one through G_c. Infinitary arities use a family over the arity set B, through Hom_B and Iso_B from §3.

## 6. (e3): existence is not derivable

### 6.1 The countermodel

Let 𝒦_{<ℶ_ω} be the full sub-Gray-category of the Cat_ω model on the ω-categories whose set of cells has cardinality < ℶ_ω = sup_n ℶ_n.

**Claim (sketch).** 𝒦_{<ℶ_ω} is closed under every kernel former, so it is a model of the kernel. Universal properties are inherited because the sub-model is full: every test object W of 𝒦_{<ℶ_ω} is a test object of Cat_ω. Write κ for the largest input size, with κ ≤ ℶ_k.
- finite contexts and ⟦Γ⟧: countable;
- finite lax, marked and weighted limits: sub-objects of finite products of cotensors [Dⁿ, vertex] over finite shapes, so ≤ κ;
- Gray tensor: ≤ κ;
- residuals Fun_lax(A, B): ≤ κ^κ ≤ ℶ_{k+1};
- R-cot⁺: a sub-object of a residual;
- finite colimits, truncations, localisations, colimits indexed by an object (spec §9.7): quotients of free constructions on inputs of size ≤ κ, so ≤ max(κ, ℵ₀);
- INIT, including over a base: a positive context's operations have finitely many sources, each built from X by finite limits, colimits, ⊗, × and cotensors [A, X] by fixed objects of size ≤ κ, so the arities are ≤ κ. The initial model is a quotient of well-founded κ-branching trees labelled by ≤ κ data, so it has ≤ (κ + 2)^κ ≤ ℶ_{k+1} cells. The marks `⋆^{≤n}` are localisations, and they do not raise the bound;
- BREP at a general cone target Φ: by the instance list of spec §9.3, it is lim_Θ[θ] evaluated at the initial model, a finite limit of the above;
- DESC: the total space is glued from fibres of size ≤ κ over a base of size ≤ κ;
- R-U and the other §9.7 constructions: finite limits and colimits of the above;
- FULL-inv: a sub-object.

Each former raises the bound by at most one exponential, so the bound stays below ℶ_ω. The constants (ℕ, Bool, ⟦Γ⟧ for finite Γ) are countable. No rule asserts an object independent of its inputs that is larger than that.

**The failing instance.** Take A = ℕ and G(X) = X\2, where 2 = ⊤ ⊔ ⊤. In any solution, E_n is discrete with |E_n| = ℶ_n, since 2^{E_n} = Fun_lax(E_n, 2) for discrete E_n. A total object E → ℕ would have at least ℶ_n cells for every n, so at least ℶ_ω, and it is not in 𝒦_{<ℶ_ω}. So (REC-core)'s existence clause fails in a model of the kernel and is not derivable.

This is the familiar independence of replacement from Zermelo set theory: V_{ω+ω} ⊨ Z, and the sequence ⟨P^n(ω)⟩ does not exist there.

### 6.2 What the countermodel does not exclude

- *Finite towers are derivable (sketch).* If A ≅ Fin(a) and G is built from ⊔, ×, residuals and finite limits, then G(Fin m) ≅ Fin(g(m)) for a function g defined by INIT, uniformly in m. Example: (Fin m)\2 ≅ Fin(2^m) by recursion on m, using (X ⊔ ⊤)\2 ≅ X\2 × 2. Set E_n := Fin(f(n)) with f(0) = a and f(n+1) = g(f(n)), as a family {(n, k) : k < f(n)} over ℕ. The fibrewise isos are a section of an Iso_ℕ (§3), built by induction as in §5. So the boundary is size, not variance.
- *Correction to `universe-cost.md` §2.2.* That section draws the line at variance: positive steps work and contravariant ones are lost. The countermodel also refutes covariant steps that are not strictly positive, such as G(X) = (X\2)\2 over A = ℕ, whose fibres also grow through every ℶ_n. So the precise line is "strictly positive steps (INIT over ℕ) or bounded size", not "covariant".

### 6.3 Consequence for the design

(REC-core) is sound in Cat_ω, its uniqueness half is derived (§5), and its existence half is independent. Adding it would be a replacement-strength axiom: it would assert that ℕ-indexed families of unbounded size exist. That is a decision about strength, not about soundness. No development in the project needs a contravariant tower (`universe-cost.md` §2.2, "Who needs it"). So the item closes as "independent; candidate rule available if needed", and no further in-house work is pending on it.

## 7. Open items and owners

| Item | Content | Owner |
|---|---|---|
| S64(c″) | Adopt FULL-inv into spec §6 (new §6.8) and encode it as a kernel head in Agda (`Binder/`), with a semantic check that Inv(Y) and Map^{cc} are instances | **done 2026-12-16**: spec §6.8; `Binder/Full`, `Binder/FullExamples`, `Descent/FullSemantic` |
| S64(c‴) | Complete the encoding: the premise needs the context's marks (a binder-interface change: `bside` receives Γ), ε/η on cells, the inverse laws, BinderLaws | this thread |
| S64(c′), (e1), (e2), (e3) | closed as above | — |
