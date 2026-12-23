# Transport and descent from algebras on the lax comma

> **Reading path:** This uses the older Fib(X) by an algebra. The sheet now has Fib(X) by lifts ([`fibrations-by-lifts.md`](fibrations-by-lifts.md)), and [`fib-two-forms-agree.md`](fib-two-forms-agree.md) shows that the two agree, so the proofs here still hold. The present form of descent is [`descent-is-effectivity.md`](descent-is-effectivity.md).

*2026-12-23, ledger S108 (a), (b). Second version: descent as two operations with fixed arities (§3.2), Fib with Inv(α·ρ) (§1). Thread "Settle the kernel mark judgment". Argument level, **unchecked**. This note builds on `cocart-as-comma-algebras.md`, which shows that the finite definition is the right notion (its §3 argues every dimension; it is being checked separately). This note asks what the kernel can do with that definition. It covers what is derived from the limit rules alone, what descent must add, and the smallest form of that addition. Every statement is judged by standard 14: an addition must give a result that we want, and it must not be a case of a rule we already have.*

## 0. Outcome

1. **A cocartesian fibration is a finite telescope of ordinary entries** (§1). It needs no new type, no certificate and no FULL. Maps of fibrations are maps with one invertible cell. The condition "including its naturality cells" from `cocart-as-comma-algebras.md` §2.6 holds automatically, because a cell of type ≡ between maps p ↓ X → E′ is invertible as a whole.
2. **Derived from limits and (coh), with no new rule** (§2). The connection min is used only as a map out of a free object:
   - base change;
   - composites;
   - the free fibration T(Y) on any map, so in particular a ↓ C → C. This was DJ-cocart_L;
   - transport along a lax cell, tr_c, with its universal property. This was (FIB-tr) with (tr-lift);
   - directed path induction. DJ-sec_L is α ∘ T(e), and DJ-uni_L is the free–forgetful adjunction, one cell long.

   So (FIB-tr), (tr-mark), (tr-lift), (tr-cc), the comma certificate and the base-change certificate are all theorems now.
3. **Descent is not derivable** (`descent-vs-init.md` §2–3: limits and INIT hold in Set with discrete homs, where ΩS¹ is the point). It is wanted, for ΩS¹ ≃ ℤ, disjoint coproducts, effective quotients, ℕ a set and the homs of a pushout (`wanted-results.md` §3, rows T). So it has to be an assumption.
4. **The smallest form (§3, revised).** Two operations, each with a fixed finite arity. Neither computes an arity from a context.
   - **(DESC-po)** glues over a pseudo pushout B ⊔_A C.
   - **(DESC-lax)** glues over a Gray cylinder S ⊗ ⟦D¹⟧, from any map between two fibrations over S.

   Each gives a fibration together with Inv of its restrictions. Each has its levels k ≥ 1, which glue maps and cells. The general row over colim^μ_Γ (first version, §3.2) should follow by attaching cells one at a time. Both are new assumptions, not universal properties of a former (§3.1).
5. **Costs and limits (§4):**
   - (DESC-lax) glues over a lax arrow from an arbitrary map. This is what `wanted-results.md` §2 asks of (obj), and what the suspension lemma of `pushout-homs-operation.md` §6.1 needs.
   - Its soundness is citation-level in Cat_ω, by straightening, and it is sketched only at partial μ.
   - Truncated families (DESC-tr) and fibrewise localisation remain separate questions.

## 1. The definition as a telescope

*The sheet defines Fib(X) by its lifts since 2026-12-23 (`fibrations-by-lifts.md`). That form agrees with the one of this section (`fib-two-forms-agree.md`), so §2 stands. The next lines are about an intermediate form.*

*Superseded in its entries, 2026-12-23:* the sheet now states Fib(X) with the unit u of α ⊣ η and i₁ : Inv(u ▹ η), i₂ : Inv(α ▹ u) in place of a, t and i : Inv(α · ρ), so that no connection is needed (`fib-as-adjunction.md` §0). a and the triangles are derived from u. Read ρ below as u, and i as i₂; the derivations of §2 go through with the lift ℓ_f := pr_E ∘ u (`fib-as-adjunction.md` §1).

Fix X : ⋆ and a map p : E → X.

- T E := p ↓ X = E ×_X [⟦D¹⟧, X] is the lax comma. It is a limit term, with the lax cotensor of chapter 6.
- Its map to X is cod := ev₁ ∘ pr₂.
- η_E : E → T E is ⟨1, the identity cell of p⟩.
- μ_E : T T E → T E composes the two arrows.

μ uses the cotensor of the walking composable pair and the coherence D¹ → D¹ ∨ D¹. Both are BREP terms (chapter 6 §6.5), so T, η and μ are terms with no new rule.

**Fib(X)** is the context

```
E : ⋆,   p : E → X,   α : T E → E,   o : p ∘ α ≡ cod,
a : α ∘ η ≡ 1_E,   t : p ▹ a ≡ (o ▹ η) · β,   i : Inv(α · ρ)
```

t says that a lies over X: its image under p is the cell that o gives at η, followed by the β-cell β : cod ∘ η ≡ p of the cotensor (`reviews/descent-from-algebras-second-reading-2026-12-23.md`, r1). It is not automatic. For p = 1 on a one-object groupoid with group ℤ, a can be any of ℤ many cells, so without t Fib(X) is again not a property (`reviews/descent-from-algebras-check-2026-12-23.md`, point 1).

ρ : 1_{TE} ⇒ η ∘ α is the cell T α applied to the connection square δ : T η ⇒ η T, corrected by a. α · ρ is its whisker, a cell α ⇒ α ∘ η ∘ α ≅ α.

- *Why not the associativity cell.* An earlier draft of this note had m : α ∘ T α ≡ α ∘ μ in place of i. That is extra data, not a property. Over X = ⊤, a one-object groupoid with group ℤ carries ℤ many such structures, although every map to ⊤ is a fibration. So Fib(⊤) would not be the objects, and gluing would fail (`reviews/cocart-as-comma-algebras-check-2026-12-23.md`, "Find unbiased rules for the kernel"). With i in its place, and with t, Fib(X) is a property of (E, p), and α is unique up to a unique cell. That argument is the reviewer's, and it is not yet read independently.
- *Over X.* o says that α lies over X up to an invertible cell, and t that a lies over X.
- *Associativity is derived.* α ∘ T α ≡ α ∘ μ follows from i (the review's lemma, not yet read by a second reader).
- *Every entry is ordinary:* ⋆, → between objects, ≡ between maps, and Inv of a cell. Fib(X) is an ordinary finite context. It can be the arity of an operation and the premise list of a rule.
- *No μ is needed* in the definition. μ is still used below, to build the free fibration.

A **map of fibrations** (E, p, α, …) → (E′, p′, α′, …) over b : X → X′ is the context

```
h : E → E′,   s : p′ ∘ h ≡ b ∘ p,   j : Inv(α′ · T_b h · ρ)
```

T_b h : T E → T E′ is h ×_b [⟦D¹⟧, b], formed with s. α′ · T_b h · ρ is the canonical comparison c : α′ ∘ T_b h ⇒ h ∘ α, up to a.

- *Why the canonical cell.* The comparison is given by the structure, and j says it is invertible, so being a map of fibrations is a property of h. A free cell h ∘ α ≡ α′ ∘ T_b h would again be data.
- *Naturality included.* `cocart-as-comma-algebras.md` §2.6 asks that the comparison be invertible *as a cell*, naturality cells included. Inv of a cell between maps T E → E′ is exactly that: its naturality components are invertible by whiskering (chapter 3 §3.3). The weaker condition, invertible at objects only, is not expressible here. So the mistake that section warns against cannot be made. This replaces DistPres.
- *Cells between maps of fibrations.* A k-cell between maps of fibrations E → E′ over the same map b : X → X′ is a map of fibrations E → V_k(E′) over X, where V_k(E′) := X′ ×_{[⟦Dᵏ⟧, X′]} [⟦Dᵏ⟧, E′] is the vertical cotensor: cells of E′ that lie over identity cells of X′, with α taken pointwise. The form [⟦Dᵏ⟧, E′] → [⟦Dᵏ⟧, X′] is not used, because α pointwise there would need two Gray orientations to agree (second reading, r2). A cell over a cell β of the base is a vertical cell composed with the transport of h along β (§2.2). So the condition is the same Inv as for maps. A free equation cell would be data, so it is not used. DJ-uni_L's uniqueness (§2.5) holds among these cells only.

## 2. What is derived

Each item below is a term built from limits (BREP), (coh), the map min out of the free square, and the calculus of ≡. The proofs are at argument level. Where the cell i is used, it is noted.

### 2.1 The free fibration

For any q : Y → X, T Y → X by cod is a fibration, with α := μ_Y and a := the left unit cell of composition in [⟦D¹⟧, X]. The element i of Inv(μ · ρ) comes from the right unit and associativity cells. All three cells are coherences of the cotensor (the cells of composition in a lax cotensor are (coh) applied to Λ-terms).

- *At q := a : ⊤ → C* this is a ↓ C → C, which was **DJ-cocart_L**.
- *Its cocartesian cells.* η_Y followed by the canonical cell (1, g, connection) : η(y) → (y, g) is a map κ : T Y → [⟦D¹⟧, T Y]. κ uses min only as a map D¹ ⊗ D¹ → D¹ out of a free object, which stays when (CONN) goes. Nothing in this note needs □_min to be invertible.

### 2.2 Transport along a lax cell (was (FIB-tr) with (tr-lift))

Let c : c₀ ⇒ c₁ be a cell between maps B → X, and let ĉ : B → [⟦D¹⟧, X] be its transpose.

- **The transport.** tr_c : c₀*E → c₁*E over B is (b, e) ↦ α(e, ĉ b), that is, α ∘ ⟨pr_E, ĉ ∘ pr_B⟩. It lands in c₁*E by o.
- **The lax lift.** λ_c : the cell from e to tr_c(e) over c. It is [⟦D¹⟧, α] ∘ κ ∘ ⟨pr_E, ĉ⟩, followed by a⁻¹ at its source. This is ℓ_f of `cocart-as-comma-algebras.md` §2.3 (i), uniformly in a family.
- **Its universal property (tr-lift).** Let u be a cell from s to T′ over h ∘ c, for s : W → c₀*E and T′ : W → c₁*E.
  - *Existence.* (u, h, 1) is a cell of T E. Applying α, then a, gives v : tr_c ∘ s ⇒ T′ over h.
  - *The comparison.* v ∘ λ_c ≅ u follows from functoriality of α, which is whiskering, and from a.
  - *Uniqueness at k = 1.* Two cells v, v′ with v λ_c ≅ v′ λ_c are joined. The argument of `cocart-as-comma-algebras.md` §2.3 (i), "Uniqueness", uses α(ρ) ≅ 1. That is i.
  - *Higher k.* The same argument at the cells of T E of the next level, with the cartesian hom clause of §2.3 (ii) there.
  So the rows of (tr-lift) at every k are terms: lift := α applied to a cell of T E, and cmp := a composite of a, i and (coh).
- **(tr-cc).** Two distinguished lifts are joined by the uniqueness just given.
- **(tr-mark).** "The transport cell is distinguished" was needed because distinguishedness was a type. It is now the statement that λ_c is the image under α of a cocartesian cell of T E. That is not a separate fact.

### 2.3 Base change

Let f : Y → X, and put f*E := Y ×_X E. Then T(f*E) = f*E ×_Y [⟦D¹⟧, Y] maps to T E by f, so that

```
α_f := ⟨ cod, α ∘ T_f ⟩ : T(f*E) → Y ×_X E
```

It is well defined by o. a_f is a whiskered with T_f, followed by the β-cells of the pullback (BREP at k = 1). ρ_f is ρ pulled back, so i_f comes from i by the same β-cells. The projection f*E → E is a map of fibrations over f: its comparison is a β-cell, invertible by `cmp`. This replaces the base-change certificate.

### 2.4 Composites

Let p : E → Y and q : Y → X be fibrations. A point of T_{qp} E is (e, g : q p e → x).

- Transport g in Y: y′ := α_q(p e, g), with the lift λ : p e → y′ over g (§2.2).
- Transport λ in E: α_{qp}(e, g) := α_p(e, λ).

As a term, α_{qp} := α_p ∘ ⟨pr_E, L ∘ (p ×_X 1)⟩, where L : T_q Y → [⟦D¹⟧, Y] is [⟦D¹⟧, α_q] ∘ κ, adjusted by a_q at its source.

- *a_{qp}.* From a_q, a_p, and L ∘ η ≅ (the identity arrow). The last cell is min on a degenerate square. Its composite is constant, so it is a coherence, and (CONN) is not needed.
- *i_{qp}.* α_{qp} · ρ_{qp} is a composite of α_p · ρ_p, of α_q · ρ_q transported along λ, and of the naturality of α_p at λ, which is whiskering. So it is invertible by (OP-inv), given i_p and i_q. This step is a sketch.

### 2.5 Directed path induction (was DJ_L)

Let r : E → C be a fibration and e : ⊤ → E over a.

- **DJ-sec_L.** h := α_r ∘ T(e) : a ↓ C = T(⊤) → T E → E. Then h ∘ η_⊤ ≅ α ∘ η ∘ e ≅ e, by naturality of η (coh) and a. h is a map of fibrations: its comparison α · T h · ρ_{T⊤} is α · ρ at T(e), up to (coh), which is invertible by i.
- **DJ-uni_L.** Let h′ : a ↓ C → E be any map of fibrations, and let c′ : α ∘ T h′ ≅ h′ ∘ μ_⊤ be its comparison, invertible by j. Then

  ```
  h′ ≅ h′ ∘ μ_⊤ ∘ T η_⊤   (unit cell of μ)
     ≅ α ∘ T h′ ∘ T η_⊤   (c′)
     = α ∘ T (h′ ∘ η_⊤)
  ```

  So h′ ≅ α ∘ T(h′ ι). Any cell ρ : h(ι) → h′(ι) over a therefore gives a cell h ⇒ h′ over C: it is α ∘ T ρ, conjugated by these cells. The cell is unique, because the same chain applies to cells.

  This is the free–forgetful adjunction of Gepner–Heine (arXiv:2607.18418, Theorem 1.7.3) at the object ⊤ → C, and its proof is these three cells.
- *Strongly cocartesian.* The hypothesis of DJ-uni_L, "h preserves cocartesian families along lax squares too", is now the comparison c′, which is part of being a map of fibrations.

### 2.6 What this removes

The comma certificate, the base-change certificate, the `dist`/`cc` closure facts, (tr-mark), (tr-lift), (tr-cc), DJ-cocart_L, DJ-sec_L and DJ-uni_L. Each was a primitive, a certificate or a lemma about one. Each is now a term over the telescope Fib.

## 3. Descent

### 3.1 Why it must be an assumption, and why it is wanted

Every rule kept so far holds in Set with discrete homs, and so do the constructions of §2. There the colimit of the loop is the point, so ΩS¹ is trivial (`descent-vs-init.md` §2–3). The rows marked T in `wanted-results.md` §3 need more:
- ΩS¹ ≃ ℤ;
- disjoint coproducts;
- effective quotients;
- ℕ is a set;
- the homs of a pushout, a suspension and a graph.

So descent passes standard 14: it gives results we want, and nothing else gives them.

### 3.2 Two operations with fixed arities

*First version, withdrawn as the stated form.* It was one row of (LIFT), R_μ : Fib(colim^μ_Γ[γ]) → Desc^μ(Γ; γ). There Desc^μ is the cylinder construction applied to Fib, over an arbitrary labelled context with a filler table. That computed arity was the least CaTT-like part ("Make the kernel uniform in CaTT style"). It also differed from the other rows of (LIFT). Those state the universal property of their own former. This one states a property of colimits that their universal property does not give. So descent should be stated as what it is: new operations, with the results that justify them.

**(DESC-po), gluing over a pushout.** Let S := B ⊔_A C be a pseudo pushout of j : A → B and k : A → C. The arity is the finite context

```
A, B, C : ⋆,  j : A → B,  k : A → C,
F_B : Fib(B),  F_C : Fib(C),  e : a map of fibrations j*E_B → k*E_C over A,  i_e : Inv(e)
```

Fib(–) and maps of fibrations are the telescopes of §1. The results are:
- glue : Fib(S);
- maps of fibrations ι_B* glue → F_B and ι_C* glue → F_C, each with an element of Inv;
- the cell that makes the two restrictions to A agree with e.

The pushouts needed are: ⊤ ⊔ ⊤ (coproducts); ⊤ ⊔_{⊤⊔⊤} I, with I identified to a point (the circle S¹ = coeq(1, 1) as ⊤ ⊔_{⊤ ⊔ ⊤} ⊤ along the two ends, and coequalisers in general); and the attaching maps ∂Dⁿ → Dⁿ.

**(DESC-lax), gluing along a lax arrow** (N1 of `universality-carry-over.md`). The arity is

```
S : ⋆,   F₀, F₁ : Fib(S),   h : E₀ → E₁ over S        (h arbitrary: no Inv of a comparison)
```

The results are:
- glue : Fib(S ⊗ ⟦D¹⟧);
- invertible maps of fibrations from its restrictions to the two ends to F₀ and F₁;
- the cell by which its transport along the generating arrow, restricted to the ends, is h.

**h is arbitrary.** By straightening, a fibration over S ⊗ ⟦D¹⟧ is a lax transformation between the two straightened functors, in the orientation of the Gray cylinder. Lax transformations correspond to arbitrary maps over S, with no condition on cocartesian cells (Gepner–Heine arXiv:2608.02592, the lax functoriality of the free fibration; Haugseng–Hebestreit–Linskens–Nuiten for (∞,1)). The orientation of ⊗ must be checked against that correspondence. This is item 1 of §4. `pushout-homs-operation.md` §6.1 needs an arbitrary h: it glues along the diagonal Y → Y × Y, which does not preserve lifts.

**Levels k ≥ 1, for both operations.** They hold for **any** two fibrations F, F′ over the glued base, not only glued ones (`reviews/homs-of-glued-objects-check-2026-12-23.md`, H1). A map F → F′ is given by maps of fibrations between the restrictions that commute with e (resp. with the transports along the generating arrow) up to an invertible cell. The invertible cell is required also for (DESC-lax), because of the counterexample in `dj-over-l.md` §11.4. Cells are glued in the same way, as maps into the vertical cotensor. Encode–decode for ΩS¹ ≃ ℤ maps the glued family to s ↓ C, which is not given as glued, so it needs this generality. That every fibration is the glue of its restrictions follows by lifting the identity.

**Cartesian fibrations (H6).** (COLL′) also uses descent for cartesian fibrations. The duality that reverses cells of every dimension keeps the order of the factors of ⊗. Its images (DESC-po)ᶜᵒ and (DESC-lax)ᶜᵒ, with T E := X ↓ p, are assumed with the same arities. Soundness carries over.

**The general row follows** [sketch]. colim^μ_Γ[γ] is built by attaching the variables of Γ in order. Attaching a labelled (pseudo) cell is a pushout along ∂Dⁿ × X → Dⁿ × X, which is (DESC-po). Attaching an unlabelled cell is a Gray cylinder followed by a pushout along its ends, which is (DESC-lax) then (DESC-po). So the old DESC₀ is iterated use of the two operations, and the old DESC_{k+1} is iterated use of their levels. The induction has to be written out. In particular, the compatibility at each attaching map must be the restriction of the data already glued.

**Relation to (coll)** (`pushout-homs-operation.md`, "Extend classifiers and fibration colimits"). (coll) gives the homs of a pushout along a cosieve as Inv of a comparison, and it mentions no fibration. The total space of (DESC-lax) at S and h is the collage of h, a pushout along the cosieve E₀ × {1}. Its homs from the E₀ side to the E₁ side are computed by transport: Hom((e₀, 0), (e₁, 1)) = Hom_{E₁}(h e₀, e₁) over S. Over S = ⊤ this is (coll) at A = E₀ × I and f = h. So (DESC-lax) should give (coll) for collages of maps over a base. Whether it gives (coll) for every cosieve pushout is open. If it does, only (DESC-lax) should be stated, and (coll) is a lemma. If (coll) gives (DESC-lax), the other way round.

### 3.2a Toward one assumption [open]

Three assumptions are on the table: (DESC-po), (DESC-lax) and (coll) of `pushout-homs-operation.md`. The question is whether they reduce to one.

**(DESC-po) from gluing along cylinders plus one localisation statement.** A pseudo pushout B ⊔_A C is the double mapping cylinder M := B ⊔_{A×{0}} (A ⊗ ⟦D¹⟧) ⊔_{A×{1}} C, localised at the arrows a ⊗ ⟦D¹⟧. M is the collage over the walking cospan of the two maps j and k. So two statements would suffice:
- **(DESC-span)** gluing over the lax double mapping cylinder M of the span B ← A → C. M maps to ⟦D¹⟧ with fibre B over 0 and C over 1, so it is the collage of the span. Its arity is F_B : Fib(B), F_C : Fib(C) and any map j*E_B → k*E_C over A. Straightening reads this as a lax transformation F_B j ⇒ F_C k, which is what a functor out of the lax pushout is. Two special cases: (DESC-lax) is A = B = C = S with j = k = 1, and the collage of one map j : A → B is C := B, k := j... read as the span A ← A → B. So one statement covers both cylinders, and no gluing along a sieve is needed.
- **(DESC-loc)** for a localisation Y → Y[W⁻¹] at a family W : V ⊗ ⟦D¹⟧ → Y, a fibration over Y whose transport along W is invertible comes from a fibration over Y[W⁻¹], uniquely.

(DESC-po) is then (DESC-span) with the map e, followed by (DESC-loc) at the arrows a ⊗ ⟦D¹⟧, along which the transport is e and so invertible. (DESC-loc) is true in Cat_ω: by straightening, Fun(Y[W⁻¹], Cat_ω) is the full subcategory of Fun(Y, Cat_ω) on the functors that invert W. It is not derivable from the universal property of Y[W⁻¹], which gives maps out of it into objects, while a fibration over it is not such a map (there is no universe). So (DESC-loc) is a genuine statement about descent, as "Make the kernel uniform in CaTT style" expected. So the candidate is two assumptions with fixed arities, (DESC-span) and (DESC-loc), in place of (DESC-po) and (DESC-lax). Still to check: that the localisation of M at those arrows is the pseudo pushout in the kernel's sense (a BREP colimit), and the levels k ≥ 1.

**(coll) against (DESC-lax): settled, (coll) is a lemma** (`reviews/coll-vs-desc-cyl-2026-12-23.md`, "Extend classifiers and fibration colimits"). (coll) follows from (DESC-lax) with N3, (gen) and (img), by way of (COLL′), which holds for every A → I. The converse fails, because homs give neither the algebra map α nor the descent equivalence. So (coll) is not stated. The candidate assumptions are (DESC-span) and (DESC-loc). If the span step fails, the fallback is (DESC-lax) with (DESC-po).

### 3.3 An equivalent form, and why it is not chosen

In an ∞-topos, descent is equivalent to two statements about colimits (Lurie, HTT 6.1.3.9 and 6.1.3.10, for groupoid fibres):

- **(U) universality:** for a fibration p : E → S, colim_x ι_x*E → E is invertible;
- **(E) effectiveness:** for an equifibred family of fibrations over γ, the colimit of the total spaces is a fibration over S whose restrictions are the given ones.

(U) is one invertibility statement, the witness `cmp` at a comparison map, which is in CaTT's style. (E) needs the α of the glued map. That α is not a colimit of the α_x: an arrow of S can leave every piece. So (E) has to construct α by a rule, which is the content of descent. That makes (U) + (E) no smaller than the row, and it adds a second shape of rule. So (U) + (E) is no smaller than (DESC-po) with (DESC-lax), and its (E) is not a CaTT operation either, since its arity is an arbitrary diagram.

### 3.4 The results it gives

The derivations are the old ones (chapter 9 §§9.2, 9.4, 9.5 before the removal, `git show ace1cb4a:spec/09-ordinary-math.md`), with DJ and transport taken from §2. Each needs to be redone at argument level; none is redone here.

- **ΩS¹ ≃ ℤ.** Glue the fibration ℤ → ⊤ over the loop, with transition succ at the labelled arrow, so that S = S¹. Then DJ-sec_L gives encode, INIT gives decode, and DJ-uni_L at the invertible ρ gives the two cancellations.
- **Disjoint coproducts.** Glue (⊤ over the first point, ∅ over the second) over ⊤ ⊔ ⊤. The pullback along the second leg is ∅.
- **Effective quotients.** Glue R(x, –) over coeq(r₀, r₁). The step down to ‖coeq‖₀ also needs descent along truncation (DESC-tr), which is not an instance of the row: ‖–‖₀ is an initial model, not a colimit over a finite context. This stays open.
- **The homs of a pushout, a suspension and a graph,** and **ℕ is a set**: encode–decode as before.
- **Gluing over a lax arrow** is (DESC-lax). `wanted-results.md` §2 says that (obj) may follow from it. With an arbitrary h it also gives "the arrows of ΣY from pole to pole form Y" (`pushout-homs-operation.md` §6.1, unchecked), which the wanted row "a pasting diagram of dimension n is an n-category" needs.

## 4. Status and what to check

- **Soundness in Cat_ω.**
  - *(DESC-po).* By straightening (Gepner–Heine arXiv:2608.02592, which 2607.18418 only announces; Loubaton arXiv:2406.05425 Thm 3.2.2.24), Fib(S) ≃ Fun(S, Cat_ω), and Fun(–, Cat_ω) sends pushouts to pullbacks. Citation level.
  - *(DESC-lax).* Fun(S ⊗ ⟦D¹⟧, Cat_ω) is the category of lax transformations, in one orientation, and these correspond to arbitrary maps over S between the unstraightened fibrations. Citation level for (∞,1); for (∞,ω) this rests on the lax functoriality of the free fibration and is a sketch.
  - *Levels k ≥ 1* take maps of fibrations that commute with e (resp. h) up to an invertible cell, which §3.2 requires because of the counterexample of `dj-over-l.md` §11.4.
- **Review** (`reviews/descent-from-algebras-check-2026-12-23.md`, of the first version): the plan works and §2 holds, with the entry t and the associativity lemma added. Its point 2 (an unlabelled arrow takes any map over γ f) is what (DESC-lax) now says. Its point 3 is the definition of cells above. The lemma and point 3 need a second reader. Its open question is whether the cylinder instance is derivable, which would leave only (DESC-po).
- **To check:**
  1. the orientation of [⟦D¹⟧, X] against Gepner–Heine's oriented pullback (`cocart-as-comma-algebras.md` §3, "What to check" 1);
  2. the definition with i in place of m (§1), and i_{qp} in §2.4;
  3. uniqueness at higher k in §2.2;
  4. *orientation, pinned down:* a map h : E₀ → E₁ over S gives, at s : x → y, the cell F₁(s) ∘ h_x ⇒ h_y ∘ F₀(s) (factor h of the lift of s through the lift of s at h e). The kernel's cells between maps are lax with naturality χ : (f◁θ);(s▷F₁) → (s▷F₀);(f′◁θ) (spec §2.1), which is F₁(s) ∘ θ_x ⇒ θ_y ∘ F₀(s) in functional order. These agree, so (DESC-lax) glues over S ⊗ ⟦D¹⟧ in the kernel's convention, with transport covariant in 2-cells of the base (§2.3 (ii) of `cocart-as-comma-algebras.md`). This rests on item 1 (the lax comma has the orientation φ : g f ⇒ f′ · p u). If item 1 comes out the other way, both conventions flip together;
  5. the induction from the two operations to the general row (§3.2);
  6. whether (DESC-lax) gives (coll), or (coll) gives (DESC-lax).
- **Open, not covered by the row:** (DESC-tr), descent along truncation, and fibrewise localisation (LOC-fib).
- **Not needed:** a test at points. No step above reads a term at a generic point.
