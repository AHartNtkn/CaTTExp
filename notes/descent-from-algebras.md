# Transport and descent from algebras on the lax comma

*2026-12-23, ledger S107 (a), (b). Thread "Settle the kernel mark judgment". Argument level, **unchecked**. This note builds on `cocart-as-comma-algebras.md`, which shows that the finite definition is the right notion (its §3 argues every dimension; it is being checked separately). This note asks what the kernel can do with that definition. It covers what is derived from the limit rules alone, what descent must add, and the smallest form of that addition. Every statement is judged by standard 14: an addition must give a result that we want, and it must not be a case of a rule we already have.*

## 0. Outcome

1. **A cocartesian fibration is a finite telescope of ordinary entries** (§1). It needs no new type, no certificate and no FULL. Maps of fibrations are maps with one invertible cell. The condition "including its naturality cells" from `cocart-as-comma-algebras.md` §2.6 holds automatically, because a cell of type ≡ between maps p ↓ X → E′ is invertible as a whole.
2. **Derived from limits, (coh) and (CONN), with no new rule** (§2):
   - base change;
   - composites;
   - the free fibration T(Y) on any map, so in particular a ↓ C → C. This was DJ-cocart_L;
   - transport along a lax cell, tr_c, with its universal property. This was (FIB-tr) with (tr-lift);
   - directed path induction. DJ-sec_L is α ∘ T(e), and DJ-uni_L is the free–forgetful adjunction, one cell long.

   So (FIB-tr), (tr-mark), (tr-lift), (tr-cc), the comma certificate and the base-change certificate are all theorems now.
3. **Descent is not derivable** (`descent-vs-init.md` §2–3: limits and INIT hold in Set with discrete homs, where ΩS¹ is the point). It is wanted, for ΩS¹ ≃ ℤ, disjoint coproducts, effective quotients, ℕ a set and the homs of a pushout (`wanted-results.md` §3, rows T). So it has to be an assumption.
4. **The smallest form (§3)** is one new row of the existing (LIFT) schema, (DESC):
   - Fib(S) → Desc^μ(Γ; γ) is an equivalence, for S := colim^μ_Γ[γ];
   - Fib(–) is the telescope of §1, and Desc^μ is the cylinder construction of chapter 5 applied to that telescope;
   - it adds no former, type or operation symbol. The glued fibration and its comparisons are the lift and cmp of the row, as for BREP.

   An equivalent form with two invertibility statements, universality and effectiveness, is in §3.3. The row is preferred, because it is a case of a rule we already have.
5. **Costs and limits (§4):**
   - (DESC) at a partial labelling μ glues over lax colimits, and so over a lax arrow. This is what `wanted-results.md` §2 asks of (obj).
   - Its soundness is citation-level in Cat_ω, by straightening, and it is sketched only at partial μ.
   - Truncated families (DESC-tr) and fibrewise localisation remain separate questions.

## 1. The definition as a telescope

Fix X : ⋆ and a map p : E → X.

- T E := p ↓ X = E ×_X [⟦D¹⟧, X] is the lax comma. It is a limit term, with the lax cotensor of chapter 6.
- Its map to X is cod := ev₁ ∘ pr₂.
- η_E : E → T E is ⟨1, the identity cell of p⟩.
- μ_E : T T E → T E composes the two arrows.

μ uses the cotensor of the walking composable pair and the coherence D¹ → D¹ ∨ D¹. Both are BREP terms (chapter 6 §6.5), so T, η and μ are terms with no new rule.

**Fib(X)** is the context

```
E : ⋆,   p : E → X,   α : T E → E,   o : p ∘ α ≡ cod,
a : α ∘ η ≡ 1_E,   i : Inv(α · ρ)
```

ρ : 1_{TE} ⇒ η ∘ α is the cell T α applied to the connection square δ : T η ⇒ η T, corrected by a. α · ρ is its whisker, a cell α ⇒ α ∘ η ∘ α ≅ α.

- *Why not the associativity cell.* An earlier draft of this note had m : α ∘ T α ≡ α ∘ μ in place of i. That is extra data, not a property. Over X = ⊤, a one-object groupoid with group ℤ carries ℤ many such structures, although every map to ⊤ is a fibration. So Fib(⊤) would not be the objects, and gluing would fail (`reviews/cocart-as-comma-algebras-check-2026-12-23.md`, "Find unbiased rules for the kernel"). With i in its place, Fib(X) is a property of (E, p), given α, o and a, and α is unique up to a unique cell. That argument is the reviewer's, and it is not yet read independently.
- *Over X.* o says that α lies over X up to an invertible cell. Then a is a cell over X: its whisker with p is joined to the identity by o, by (coh) and (CYL-ind).
- *Every entry is ordinary:* ⋆, → between objects, ≡ between maps, and Inv of a cell. Fib(X) is an ordinary finite context. It can be the arity of an operation and the premise list of a rule.
- *No μ is needed* in the definition. μ is still used below, to build the free fibration.

A **map of fibrations** (E, p, α, …) → (E′, p′, α′, …) over b : X → X′ is the context

```
h : E → E′,   s : p′ ∘ h ≡ b ∘ p,   j : Inv(α′ · T_b h · ρ)
```

T_b h : T E → T E′ is h ×_b [⟦D¹⟧, b], formed with s. α′ · T_b h · ρ is the canonical comparison c : α′ ∘ T_b h ⇒ h ∘ α, up to a.

- *Why the canonical cell.* The comparison is given by the structure, and j says it is invertible, so being a map of fibrations is a property of h. A free cell h ∘ α ≡ α′ ∘ T_b h would again be data.
- *Naturality included.* `cocart-as-comma-algebras.md` §2.6 asks that the comparison be invertible *as a cell*, naturality cells included. Inv of a cell between maps T E → E′ is exactly that: its naturality components are invertible by whiskering (chapter 3 §3.3). The weaker condition, invertible at objects only, is not expressible here. So the mistake that section warns against cannot be made. This replaces DistPres.
- *Cells between maps of fibrations.* A cell θ : h ⇒ h′ over a cell β : b ⇒ b′ of the base comes with an equation cell between the two composites of c, c′, θ ▹ α and α′ ▹ T θ. That equation is a ≡-cell between cells of maps. This is the cylinder construction of chapter 5 applied to the telescope above.

## 2. What is derived

Each item below is a term built from limits (BREP), (coh), (CONN) and the calculus of ≡. The proofs are at argument level. Where the cell i is used, it is noted.

### 2.1 The free fibration

For any q : Y → X, T Y → X by cod is a fibration, with α := μ_Y and a := the left unit cell of composition in [⟦D¹⟧, X]. The element i of Inv(μ · ρ) comes from the right unit and associativity cells. All three cells are coherences of the cotensor (the cells of composition in a lax cotensor are (coh) applied to Λ-terms).

- *At q := a : ⊤ → C* this is a ↓ C → C, which was **DJ-cocart_L**.
- *Its cocartesian cells.* η_Y followed by the canonical cell (1, g, connection) : η(y) → (y, g) is a map κ : T Y → [⟦D¹⟧, T Y]. κ is built with min of (CONN), chapter 8, so the connection is used here and nowhere else in this section.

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

- *a_{qp}.* From a_q, a_p, and L ∘ η ≅ (the identity arrow). The last cell is min of (CONN) on a degenerate square, the witness `const`.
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

### 3.2 The rule

Let Γ be a finite context, μ a labelling of its variables of positive dimension, γ a diagram over Γ, and S := colim^μ_Γ[γ] with cocone legs ι_x.

**Desc^μ(Γ; γ)** is the context computed from Γ by the cylinder construction of chapter 5, with the telescope Fib of §1 in place of a single object. It has:

- for each object variable x of Γ, an entry of Fib(γ x);
- for each arrow variable f : x → y, a map of fibrations E_x → E_y over γ f, with its entries s_f and j_f;
- at each labelled f, an element of Inv of the induced map E_x → (γ f)*E_y;
- for higher variables, cells between maps of fibrations over the cells of γ, with their equation cells, as in §1.

It is finite and ordinary. Its filler table is the one of (FIL), and it adds no entries for descent.

**The restriction.** R_μ : Fib(S) → Desc^μ(Γ; γ) takes (E, p, α, …) to the pullbacks ι_x*E, with the base-change structure of §2.3. Its maps are the projections between pullbacks.

```
(DESC)   the row R_μ of (LIFT)
```
- k = 0: lift θ := glue(θ), a fibration over S, and cmp θ : R_μ(glue θ) ≅ θ;
- k ≥ 1: maps and cells of fibrations over S are lifted from their restrictions, and the lift of an invertible θ is invertible by the witness `lift`.

*What it adds to the kernel:* one row of the table in `kernel-summary.md` §6, and nothing else. glue, its comparison and the lifts at k ≥ 1 are the row's lift and cmp. It needs no operation symbols, no fibration types and no `Desc` former. The context Desc^μ is computed, like Cone. The old DESC₀, DESC_{k+1} and DESC-univ are the levels k = 0, k ≥ 1, and the statement that R_μ is an equivalence, which (LIFT) says in every row.

### 3.3 An equivalent form, and why it is not chosen

In an ∞-topos, descent is equivalent to two statements about colimits (Lurie, HTT 6.1.3.9 and 6.1.3.10, for groupoid fibres):

- **(U) universality:** for a fibration p : E → S, colim_x ι_x*E → E is invertible;
- **(E) effectiveness:** for an equifibred family of fibrations over γ, the colimit of the total spaces is a fibration over S whose restrictions are the given ones.

(U) is one invertibility statement, the witness `cmp` at a comparison map, which is in CaTT's style. (E) needs the α of the glued map. That α is not a colimit of the α_x: an arrow of S can leave every piece. So (E) has to construct α by a rule, which is the content of descent. That makes (U) + (E) no smaller than the row, and it adds a second shape of rule. The row is a case of (LIFT), so it is preferred under standard 14.

### 3.4 The results it gives

The derivations are the old ones (chapter 9 §§9.2, 9.4, 9.5 before the removal, `git show ace1cb4a:spec/09-ordinary-math.md`), with DJ and transport taken from §2. Each needs to be redone at argument level; none is redone here.

- **ΩS¹ ≃ ℤ.** Glue the fibration ℤ → ⊤ over the loop, with transition succ at the labelled arrow, so that S = S¹. Then DJ-sec_L gives encode, INIT gives decode, and DJ-uni_L at the invertible ρ gives the two cancellations.
- **Disjoint coproducts.** Glue (⊤ over the first point, ∅ over the second) over ⊤ ⊔ ⊤. The pullback along the second leg is ∅.
- **Effective quotients.** Glue R(x, –) over coeq(r₀, r₁). The step down to ‖coeq‖₀ also needs descent along truncation (DESC-tr), which is not an instance of the row: ‖–‖₀ is an initial model, not a colimit over a finite context. This stays open.
- **The homs of a pushout, a suspension and a graph,** and **ℕ is a set**: encode–decode as before.
- **Gluing over a lax arrow** is the row at Γ = (f : x → y) with f unlabelled. It gives the collage E_x ⊔_{E_x × {0}} (E_x × ⟦D¹⟧) ⊔ E_y, in the cartesian form for fibrations (`dj-over-l.md` §11.4). `wanted-results.md` §2 says that (obj) may follow from this.

## 4. Status and what to check

- **Soundness of (DESC) in Cat_ω.**
  - *At μ = all.* By straightening (Gepner–Heine arXiv:2607.18418 for the oriented case; Loubaton arXiv:2406.05425 Thm 3.2.2.24), Fib(S) ≃ Fun(S, Cat_ω), and Fun(colim γ, –) ≃ lim Fun(γ, –). Citation level.
  - *At partial μ.* The colimit is lax, and Fib(lax colim γ) is the oplax limit, whose transitions are natural transformations F_x ⇒ (γ f)* F_y. Under straightening these are exactly the maps of fibrations over γ f. This is a sketch.
  - *The earlier counterexample* (`dj-over-l.md` §11.4: DESC_{k+1} is false for all maps at partial μ) is about maps that do not commute with α. Desc^μ here has only maps of fibrations, so that counterexample does not apply. Whether that restriction is the whole of the fix is open.
- **To check:**
  1. the orientation of [⟦D¹⟧, X] against Gepner–Heine's oriented pullback (`cocart-as-comma-algebras.md` §3, "What to check" 1);
  2. the definition with i in place of m (§1), and i_{qp} in §2.4;
  3. uniqueness at higher k in §2.2;
  4. that Desc^μ is the cylinder construction applied to Fib, with no entries beyond those listed;
  5. soundness at partial μ.
- **Open, not covered by the row:** (DESC-tr), descent along truncation, and fibrewise localisation (LOC-fib).
- **Not needed:** a test at points. No step above reads a term at a generic point.
