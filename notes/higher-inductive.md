# Higher and directed inductive objects from INIT

*Design notes, 2026-11-23. Owner: thread "Develop higher and directed inductive types via INIT" (HIT). Question asked: does the initiality construction (spec §9.3, INIT) cover analogs of higher inductive types (HITs) and of directed HITs? Companion to `spec/09-ordinary-math.md` §9.1–9.4, `notes/universe-free-principles.md` §4 and `notes/homotopy-polygraphs.md`. Open-issues rows F11–F11g.*

*Markers as in `universe-free-principles.md`. **[proved here]**: proof written out in this note. **[sketch]**: proof idea complete, details not written. **[recall]**: background knowledge, not re-checked this session. **[conj]**: unproved. **[paper]**: checked against the cited source at statement level.*

---

## 0. Answer

**Yes, with three qualifications.** INIT's grammar already admits cell constructors of every dimension, invertible or not, and the initial models are what one expects:

| Context (sketch) | μΔ | Reference |
|---|---|---|
| `(X, x, y : ⊤ → X, f : x → y)` | the directed interval ⟦D¹⟧ | Thm A |
| `(X, b : ⊤ → X, l : b → b)` | the **directed circle** BN: the free (∞,ω)-category on a loop, a 1-category | Thm A, T-graph |
| the same with `l inv`, or with `X : grpd` | the **circle** S¹ = BZ, the free ∞-groupoid on a loop | Thm A, Thm B |
| `(X, n, s : ⊤ → X, m : A → Hom_X(n, s))` | the Gray suspension ΣA (Hom(n, s) = A) | Thm A, R-A⁺ |
| the same with `X : grpd` | the homotopy suspension of \|A\| | Thm B |
| `(X : grpd, b, p, q : b → b, t : p;q ⇒ q;p)` | the torus K(ℤ², 1) | Thm B, §7.2 |
| `(X, b, p, q : b → b, t : p;q ⇒ q;p)` | the **directed torus**: the strict free 2-category on that computad, trunc 2 | Thm A, §7.3 |
| `(X, x : ⊤ → X, e : 1_x ⇒ 1_x)` | the directed 2-sphere D²/∂D²; **not** the strict B²ℕ | Thm A, §7.3 |
| `(X : grpd, g : A → X, sq : π₁ ⇒ π₂ : X × X → X)` | the propositional truncation ‖A‖₋₁ (recursive higher constructor) | Thm C |
| the same without `grpd`, A = ⊤ | **not** ⊤: the walking idempotent is a model that ⊤ does not map to | Prop C′ |

1. **Universal properties.** When no source mentions X ("cellular" Δ), maps μΔ → B are the same as models of Δ in B, as ω-categories (Lemma 0); for recursive Δ the universal property is initiality among models, as stated in §9.3. For non-recursive ("cellular") contexts, μΔ is a finite cell complex in Cat_ω, an iterated pushout of A ⊗ ∂Dᵏ → A ⊗ Dᵏ (Theorem A). The groupoidal HIT is its ∞-groupoid reflection (Theorem B), so HoTT's non-recursive HITs are the groupoidifications of directed ones.
2. **Dependent elimination** holds for **every** positive Δ and **every** family p : E → μΔ, by the Awodey–Gambino–Sojakova argument (Theorem D). Over a cocartesian family its data unfold to *directed* paths-over: a cell constructor l : x → y asks for a fibre map l_!(e_x) → e_y, which need not be invertible even over a groupoid base. Families over a cellular μΔ are built by DESC, given the cell-shaped edge cases G_k of §6, which are proved here only as a sketch.
3. **h-levels are not decidable** once cell constructors are allowed (Prop E1), so T-init cannot be extended to a complete clause. What can be said: directed cellular contexts are polygraph presentations, and μΔ is n-truncated when the polygraph is *homotopical* (the HPOL characterisation, B24). Bubbles (e.g. the directed 2-sphere) break this. In the groupoidal case there are decidable sound sufficient conditions (Lyndon; Gersten's weight test), proposed as T-init clauses in §7.

**Two findings about the spec**, independent of HITs:
- **(F11a) Which cotensor `Hom_X` is cut from.** The fibre of the *cartesian* cotensor `[⟦D¹⟧, X] → X × X` over (x, y) has only the *invertible* 2-cells of X as its 1-cells, so it is not Hom_X(x, y). Hom targets must be cut from the **lax** cotensor (§1.3). The same choice decides whether an "external" path constructor with a non-point source builds the suspension or collapses it (§2.3).
- **(F11b) R-U is not a positive context as written.** Its operation `p : X → Θ₀` has a constant target other than ⊤, which §9.3's target condition forbids. It is meant as multi-sorted INIT over the set Θ₀ (as §9.4's path example is), and a general version, **INIT over a base and with several sorts**, is sound by the same argument as INIT. It is also what higher inductive-*inductive* definitions need (§8).

---

## 1. Set-up

### 1.1 Representability (Lemma 0) [proved here]

Let Δ be **cellular** (no source mentions X). Then a map h : A → B carries a model σ on A to a model h_*σ on B (compose each operation S → T(A) with T(h); sources are constant), so `Mod_Δ(–)` is a functor and there is a restriction `η* : Hom(μΔ, B) → Mod_Δ(B)`, h ↦ h_*η. A model morphism μΔ → (B, σ) is a map h with invertible cells h_*η ≅ σ: a point of the fibre of η* over σ. INIT-J1 says the fibre is inhabited, INIT-J2 that any two points are connected, and the higher clause (cells between model morphisms are model morphisms into `[⟦Dᵏ⟧, B]`) says that the fibre is contractible at every level.

**Lemma 0.** For cellular Δ, INIT holds iff `η* : Hom(μΔ, B) → Mod_Δ(B)` is an equivalence of ω-categories, natural in B. The cells of `Mod_Δ(B)` are the pointwise ones, i.e. models in `[⟦Dᵏ⟧, B]`.

*Proof.* Contractible fibres at every level give an equivalence on k-cells for every k. Conversely, an equivalence has contractible fibres. ∎

For recursive Δ (a source mentions X) a map out of A does not transport models, and the universal property is only initiality among models. Theorem A below uses Lemma 0; Theorems C and D use only initiality.

### 1.2 Two kinds of cell constructor

A path constructor can be written in two ways that §9.3 both admits:
- **internal:** `c : A → Hom_X(u, v)`, with u, v : A → X earlier composites; the target is cut from a cotensor of X;
- **external:** `c : u ⇒ v`, a cell variable between the maps u, v : A → X (any dimension k + 1, between parallel k-cells).

For A = ⊤ the two agree: a cell between points ⊤ → X *is* a cell of X. For other sources they can differ (§2.3).

### 1.3 Targets are relative cotensors (Lemma 1) [proved here]

Every target admitted by §9.3 is obtained from X by ⊤, homs of earlier points, cotensors `[K, X]` (cartesian or lax) by fixed K, and finite limits of these. Cotensors turn colimits in K into limits, and iterated cotensors compose (`[K, [K′, X]] = [K ⊠ K′, X]`). Hence:

**Lemma 1.** An operation `c : A → T(X)` of Δ is the same as a map `A ⊠ K → X` that restricts on `A ⊠ K₀` to a map given by earlier operations, for a finite K₀ ↪ K read off T. Here ⊠ is × for a cartesian cotensor and the Gray tensor ⊗ for a lax one. Examples: `T = X` gives (∅ ↪ ⊤); `T = Hom_X(x, y)` gives (∂⟦D¹⟧ ↪ ⟦D¹⟧); a (k+1)-cell variable gives (∂⟦D^{k+1}⟧ ↪ ⟦D^{k+1}⟧).

**Which cotensor gives Hom (F11a).** In the cartesian `[⟦D¹⟧, X]`, a 1-cell between arrows u, u′ : x → y with identity ends is a map ⟦D¹⟧ × ⟦D¹⟧ → X, a square that commutes up to an *invertible* 2-cell. So the fibre over (x, y) has the invertible 2-cells u ≅ u′ as its 1-cells, and it is not Hom_X(x, y) unless X is a (∞, 1)-category. In the lax cotensor, 1-cells are lax squares, so the fibre's 1-cells are all 2-cells u ⇒ u′: this fibre **is** Hom_X(x, y). §9.3's sentence "Hom_X(x_v, x_w) is a pullback of [⟦D¹⟧, X]" must be read with the lax cotensor. That reading is also the one under which R-A⁺'s stated initial model (with the Gray suspension ΣB_e) is correct.

---

## 2. Cellular contexts (Theorem A)

Call Δ **cellular** if no operation's source mentions X (sources are fixed objects A_c; targets as in §9.3).

**Theorem A [proved here].** Let Δ be cellular, with operations c₁, …, c_m in order, c_i given (Lemma 1) by `A_i ⊠ K_{0,i} ↪ A_i ⊠ K_i` with boundary map ∂_i built from c₁, …, c_{i−1}. Then μΔ is the iterated pushout
```
M₀ = ∅,   M_i = M_{i−1} ⊔_{A_i ⊠ K_{0,i}} (A_i ⊠ K_i)      (attaching along ∂_i evaluated in M_{i−1}),
μΔ = M_m.
```
If Δ has a mark `inv` on some c_i, μΔ is the localisation of M_m at those cells. If it has a mark `⋆^{≤n}`, μΔ is ‖M_m‖_n. If it has a mark `grpd`, μΔ is \|M_m\| (Theorem B).

*Proof.* By induction on m, with Lemma 0. `Mod_{Δ, c}(B)` is the ω-category of pairs (σ ∈ Mod_Δ(B), an extension of ∂ σ along A ⊠ K₀ ↪ A ⊠ K): this is Lemma 1, applied pointwise. By induction `Mod_Δ(B) ≃ Hom(M, B)`, so `Mod_{Δ,c}(B) ≃ Hom(M, B) ×_{Hom(A ⊠ K₀, B)} Hom(A ⊠ K, B) = Hom(M ⊔_{A⊠K₀} A ⊠ K, B)`, naturally in B. The pullback is computed pointwise at every level, so the equivalence holds on cells as well, and Yoneda gives μ(Δ, c) ≃ M ⊔ (A ⊠ K). An `inv` mark adds the condition "c is invertible" to models; maps out of the localisation are exactly the maps that invert c. A reflective mark restricts B to the reflective class, and maps out of the reflection are maps out of M into that class. ∎

So **cellular INIT is the cell-complex construction of Cat_ω**, and every finite cell complex arises this way (one cell variable per cell). For A_i = ⊤ throughout, the data are a **polygraph** (computad) Γ_Δ, and μΔ = Free(Γ_Δ), the free (∞,ω)-category on Γ_Δ (`homotopy-polygraphs.md`).

### 2.1 Examples, directed

- `(X, x, y, f : x → y)`: ⊤ ⊔ ⊤ ⊔_{∂D¹} D¹ = ⟦D¹⟧.
- **Directed circle.** `(X, b, l : b → b)`: ⊤ ⊔_{∂D¹} D¹ with both ends at b. This is ⟦L⟧, the free (∞,ω)-category on a loop, which is the 1-category BN (T-graph: trunc 1; Hom(b, b) ≃ ℕ by encode–decode, §9.4). Its universal property: maps BN → B are pairs (object, endomorphism) of B, at every level.
- **Walking isomorphism.** `(X, x, y, f : x → y inv)`: the localisation of ⟦D¹⟧ at f, contractible.
- **Directed spheres.** `(X, x, y, f, g : x → y)` is ∂⟦D²⟧; adding `α : f ⇒ g` gives ⟦D²⟧. Iterating gives the globes ⟦Dᵏ⟧ and their boundaries, as the globular sum construction of chapter 1 expects.
- **Directed 2-sphere** `(X, x, e : 1_x ⇒ 1_x)`: D²/∂D². Not the strict B²ℕ: §7.3.
- **Suspension.** `(X, n, s, m : A → Hom_X(n, s))`, with Hom cut from the lax cotensor: ⊤ ⊔ (A ⊗ ⟦D¹⟧) ⊔ ⊤ along A ⊗ ∂⟦D¹⟧, which is the Gray suspension ΣA, with Hom(n, s) ≃ A. This is R-A⁺ for one edge.

### 2.2 Examples, groupoidal (HoTT's HITs)

Add `X : grpd` (§3), or mark every operation `inv`. Then μΔ = \|M_m\|, and since \|−\| preserves pushouts, \|A ⊠ K\| ≃ \|A\| × \|K\| (Campion's (OBJ-1) for ⊗, sifted-colimit commutation for ×), \|⟦Dᵏ⟧\| ≃ * and \|∂⟦Dᵏ⟧\| ≃ S^{k−1}, the result is the CW complex with one cell \|A_i\| × D^{k_i} per cell variable. That is the standard semantics of non-recursive HITs in spaces (Lumsdaine–Shulman's cell monads, "Semantics of higher inductive types", 2020) **[recall]**:
- circle S¹ = \|BN\| = BZ (the classifying space of the free monoid on one generator is S¹);
- spheres S^k, the torus, suspensions Σ\|A\|, pushouts, finite CW complexes.

So in the system **HoTT's non-recursive HITs are the groupoid reflections of directed ones**, and the directed object is the more general one (standard 4).

### 2.3 Internal vs external constructors under P (F11a) [proved here]

Take the external form of the suspension, `(X, n, s : ⊤ → X, m : n ∘ ! ⇒ s ∘ ! : A → X)`. Under L the cell lives in the lax cotensor and Theorem A attaches A ⊗ ⟦D¹⟧: the same ΣA as the internal form. Under P (cells between maps A → X are pseudo-natural) it attaches A × ⟦D¹⟧, and the result is different:

*Example.* A = ⟦D¹⟧. Then A × ⟦D¹⟧ is the commutative square, and collapsing its ends {0} × A and {1} × A is the localisation at those two edges (collapsing an edge Δ¹ → Δ⁰ is a localisation, and pushouts of localisations are localisations). The commutative square with both horizontal edges inverted is ⟦D¹⟧, so Hom(n, s) ≃ ⊤, not A = ⟦D¹⟧. The arrow of A has been identified away, not turned into a 2-cell.

So a directed path constructor family must be written internally (or externally under L). For groupoid A, or A = ⊤, the forms agree.

---

## 3. Groupoidal marks (Theorem B) [proved here]

∞-groupoids form a reflective and coreflective subcategory of Cat_ω (reflector \|−\|, coreflector the core), closed under all limits and colimits. So `X : grpd` is a mark of the kind §9.3 allows ("restricts X to a reflective class closed under limits and filtered colimits"). The same holds for `grpd_k` ((∞, k−1)-categories, reflector the localisation at all cells of dimension ≥ k).

**Theorem B.** Let R be a mark's reflective class with reflector ρ. If ρ commutes (by the canonical comparison) with every source functor of Δ, then μ(X : R, Δ) ≃ ρ(μΔ).

*Proof.* ρ(μΔ) carries a model (apply ρ to the operations, using ρS(X) ≃ S(ρX) on sources and the unit on targets, which are limit-preserving and so preserve R). For B in R, maps ρ(μΔ) → B are maps μΔ → B, which are models in B by Lemma 0, and a model on an R-object is the same in both contexts. ∎

\|−\| commutes with coproducts, colimits, ⊗ and × with fixed objects. It does not commute with pullbacks or cotensors. Example: `S(X) = X ×_{X×X} X = [S¹, X]` (S¹ = ⊤ ⊔_{⊤⊔⊤} ⊤ = BZ in Cat_ω). For X = ⟦D¹⟧, maps BZ → ⟦D¹⟧ land in the core {0, 1}, so \|S(X)\| is two points, while S(\|X\|) = S(∗) = ∗. So Theorem B covers every cellular context and every recursive context whose sources are built from colimits, products and Gray tensors. For sources with pullbacks, μ(X : grpd, Δ) is still an INIT instance, just not computed by Theorem B.

---

## 4. Recursive higher constructors

### 4.1 Propositional truncation by a squash constructor (Theorem C) [proved here]

Δ_sq(A) := `(X : grpd, g : A → X, sq : π₁ ⇒ π₂)`, with π₁, π₂ : X × X → X (source X × X: positive; target the cotensor [⟦D¹⟧, X]: limit-preserving).

**Theorem C.** μΔ_sq(A) ≃ ‖A‖₋₁.

*Proof.* A model is an ∞-groupoid B with a map A → B and a natural transformation α : π₁ ⇒ π₂. Claim: B carries such an α iff B is empty or contractible, and then α is unique. If B is contractible, the space of transformations is contractible. If x ∈ B, restrict α to {x} × B: a transformation const_x ⇒ id_B, i.e. a section of the path fibration (x ↓ B) → B. That total space is contractible, so id_B factors through a contractible space and B is contractible. So the models are the (−1)-truncated groupoids under A, whose initial object is ‖A‖₋₁ (INIT-J1/J2 for the mark ⋆^{≤−1}). ∎

So the HoTT definition of ‖A‖₋₁ by a recursive path constructor is an INIT instance, and it agrees with the truncation by mark.

### 4.2 The directed squash is not a truncation (Prop C′) [proved here]

Drop `grpd`: Δ⃗_sq := `(X, g : ⊤ → X, sq : π₁ ⇒ π₂)`.

**Prop C′.** ⊤ is not the initial model of Δ⃗_sq.

*Proof.* Let Idem be the 1-category with one object ∗ and endomorphisms {1, e}, e ∘ e = e. Put g = ∗ and sq_{(∗,∗)} = e. Every naturality square (along pairs from {1, e}²) reads `e ∘ e = e ∘ e` or `e = e ∘ e`, so sq is natural: (Idem, ∗, e) is a model (strict naturality is in particular pseudo and lax). A strong model morphism ⊤ → Idem would need an invertible cell h(sq_⊤) ≅ sq_Idem, i.e. 1_∗ ≅ e, and e is not invertible. Since there is a model morphism Idem → ⊤, the initial model maps to Idem, so it is not ⊤. ∎

**Two readings of `sq`.** A cell variable's filler is an operation out of its source tensored with a globe (spec §9.3), so in the ambient Cat_ω the cell `sq` is a **lax** transformation π₁ ⇒ π₂ (Gray reading). The question as first posed (row F11e) was about the **pseudo** reading, where `sq` is a natural transformation with invertible naturality cells. The answers differ.

*Reformulation (2026-11-23).* A transformation α : π₁ ⇒ π₂ of functors B × B → B is a point of the end ∫_{(x,y) ∈ B×B} Hom_B(x, y) (a limit over the twisted arrow category, not over B × B). Naturality along (f, 1) and (1, g) says that α_{–,y} is a cocone over id_B with vertex y, and that α_{x,–} is a cone over id_B with vertex x. So Mod(B) ≃ B^≃ × ∫ Hom_B. For B = Idem this space is discrete and equal to {e}: Fun(Idem × Idem, Idem) is a 1-category, because functor ∞-categories into a 1-category are 1-categories.

**Theorem S (pseudo reading) [proved here, relative to the recalled facts named in the proof].** With `sq` pseudo-natural, (Idem, ∗, e) is the initial model of Δ⃗_sq in Cat_ω, Idem being the nerve of the 1-category (Lurie's walking idempotent).

*Proof.* Let M = (B, b, α) be a model. We show that the space Map_Mod(Idem, M) of strong morphisms is contractible.

1. *Reduction to (∞,1).* Idem is an (∞,1)-category, so maps Idem → B factor uniquely through ι₁B, the (∞,1)-category obtained by discarding the non-invertible cells of dimension ≥ 2 (the right adjoint of Cat_(∞,1) ⊂ Cat_ω) **[recall]**. α has invertible naturality cells and ι₁ preserves products, so α restricts to a natural transformation on ι₁B, and the invertible modification of a strong morphism lives in ι₁ as well. So Map_Mod(Idem, M) ≃ Map_Mod(Idem, ι₁M), and B may be taken to be an (∞,1)-category.
2. *Reduction to one object.* Let B_b ⊂ B be the full subcategory on the objects equivalent to b. Components α_{x,y} : x → y between objects of B_b lie in B_b, and Fun(B_b × B_b, B_b) → Fun(B_b × B_b, B) is fully faithful, so α restricts to M_b = (B_b, b, α|) and the inclusion is a strong morphism. A strong morphism out of Idem sends ∗ to an object equivalent to b, so it factors uniquely through M_b. So B may be taken to be B E, the one-object ∞-category of the E₁-monoid E = End_B(b) in spaces. Pointed functors B M → B E are E₁-maps M → E **[recall]**; write M₀ = {1, e} for the monoid of Idem.
3. *Model structures are coherent zeros.* For E₁-maps f, g : K → E, Nat(Bf, Bg) is the end over Tw(BK), i.e. the space of K-bimodule maps K → E with E acted on by g on the left and f on the right **[recall]**. For f = p₁, g = p₂ : E × E → E the two actions come from different factors, so

   Z(E) := Nat(p₁, p₂) ≃ ( Map_{LMod_E}(∗, E) )^{h E}

   (homotopy fixed points of left multiplication, then of the residual right multiplication). A point a of Z(E) is a coherent two-sided zero of E.
4. **Lemma Z.** Z(E) is empty or contractible. *Proof.* Let a ∈ Z(E) and F_L := Map_{LMod_E}(∗, E). The left-module map φ_a : ∗ → E underlying a exhibits ∗ as a retract of E in LMod_E (∗ → E → ∗ is the identity). Applying Map_{LMod_E}(–, E) and Map_{LMod_E}(E, E) ≃ E (evaluation at 1), F_L is a retract of E, and the composite idempotent on E is y ↦ a·y. The right-absorption part of a gives a homotopy from y ↦ a·y to the constant map at a. A retract of a space by an idempotent homotopic to a constant is contractible (id = r s = r (s r) s ≃ r ∘ const ∘ s). So F_L ≃ ∗, and Z(E) = F_L^{hE} ≃ ∗. ∎
5. *The mapping space.* A strong morphism Idem → (B E, a) is an E₁-map c : M₀ → E with a path, in N_c := Nat(c p₁, c p₂) (functors B(M₀ × M₀) → B E), from the whiskering of e to the restriction of a. By step 3, N_c is the homotopy fixed points of M₀ × M₀^op acting on E through c on both sides. B M₀ = Idem, and a limit over Idem of spaces is the splitting of the idempotent **[recall, HTT §4.4.5]**, so N_c ≃ cEc, the splitting of x ↦ c x c. Both endpoints lie in cEc: c(e) is its unit and a is a coherent zero of it. If they are connected, unit ≃ zero in the monoid cEc, so cEc ≃ ∗ (x ≃ x·1 ≃ x·a ≃ a), and the path space is contractible. So Map_Mod(Idem, M) is the union J of those components of Map_{E₁}(M₀, E) on which c ≃ a in cEc.
6. *J is contractible.* Coherent idempotents on the object of B E are retract diagrams (Y, i : Y → ∗, r : ∗ → Y, r i ≃ 1) in the idempotent completion of B E **[recall, HTT §4.4.5: Fun(Idem, C) ≃ Fun(Idem⁺, C) ≃ Fun(Ret, C) for idempotent complete C]**. For the idempotent a, Y_a is the terminal right E-module ∗ in PSh(B E) = RMod_E, which is a retract of the representable E because a is right-absorbing. End(Y_c) ≃ cEc, Hom(Y_c, ∗) ≃ Ec and Hom(∗, Y_c) ≃ cE. For c ∈ J all three are contractible (c ≃ a and a absorbs), and likewise for a. Two such objects are equivalent through ∗, by an equivalence unique up to a contractible choice. So the retract diagrams with Y ≃ Y_a form the space Σ_{Y ≃ Y_a} Hom(Y, ∗) × Hom(∗, Y) × Path(r i, 1), which is contractible since BAut(Y_a) ⊂ End(Y_a) ≃ ∗. This space is J. ∎

So the directed squash of ⊤, read pseudo-naturally, is the walking idempotent. Its truncation level is 1 (a 1-category), so it is a directed recursive constructor whose initial model is computed exactly. 1-truncated shadow (existence and uniqueness of the strong morphism into every model, in 1-categories): **[agda]** `CaTTExp.HIT.DirectedSquash` (`idem-rec`, `idem-uni`).

**Prop C″ (lax reading) [proved here].** With `sq` a lax transformation, Idem is **not** initial.

*Proof.* Let B be the one-object bicategory with hom the monoidal category (Set_∗, ∨) of pointed sets under wedge. Put b = ∗, sq_{∗,∗} = s := S⁰, and for 1-cells (f, g) of B × B let the lax naturality cell α_{f,g} : g ∨ s → s ∨ f collapse g to the base point and include s. It is natural in pointed maps of f and g, α_{1,1} is the identity, and pasting α_{f,g} then α_{f′,g′} gives α_{f′∨f, g′∨g} (both collapse g′ and g and include s), so this is a lax model (the other orientation, s ∨ f → g ∨ s, works the same way). A strong morphism F : Idem → (B, ∗, s) must have F(e) ≅ s and, F being a functor, F(e) ∨ F(e) ≅ F(e ∘ e) = F(e). But S⁰ ∨ S⁰ has three points and S⁰ two. So there is no strong morphism, and Idem is not initial. ∎

The obstruction is that α_{1,s} : s ∨ s → s is not invertible; strong morphisms out of Idem require exactly these naturality cells, at the image of e, to be invertible.

**Theorem S′ (lax reading, every projection signature) [researcher, verified 2026-12-14] (F11e(c)).** For a lax projection signature Σ (each cell α_j : π_{s_j} ⇒ π_{t_j} on X^{k_j}, plus m point constants) the initial model μΣ in Cat_(∞,2) exists and is built by the transfinite cell-attachment X_{n+1} = X_n ⊔ C(X_n), C(X) = ⊔_j [1] ⊗ X^{k_j}. Then:
1. μΣ is an (∞,1)-category, equivalently a 1-category, **iff m = 0 or r = 0** (r the number of cells). The pointed-wedge model above generalizes to every arity and index pair, including s_j = t_j.
2. Homs between distinct named points are empty for all-diagonal signatures; otherwise every hom between named points has a non-identity 2-endomorphism.
3. For α : π₁ ⇒ π₁ on X² the homs have **unbounded** truncation level (detected in Dold–Kan models).
4. The pseudo initial model is the localization M_pseudo ≃ M_lax[W⁻¹] at the naturality 2-cells, with no strong map M_pseudo → M_lax when m, r > 0. For Δ⃗_sq this says: **Idem is the localization of the lax initial model at its naturality 2-cells.**
5. For Δ⃗_sq the homotopy 2-category truncation τ₂ of End(∗) is the strict monoidal category presented by δ : a → a², μ : a² → a with five equations, with explicit hom-set counts by normal forms.

Whether the components of the coherent binary hom are contractible (so End(∗) is a 1-category up to 2-cells) is left open; nothing in the kernel depends on it, so it has no follow-up. Source and check: `conjectures/answered/lax-squash-initial-model-2026-12-14.md`, evidence `tools/researcher-checks/lax-squash-initial-model-evidence.zip`. Row F11e.

---

## 5. Dependent elimination (Theorem D) [proved here]

There are no universes, so a family over μΔ is a map p : E → μΔ, and a section is s : μΔ → E with s ; p ≅ 1 (§9.4).

**Theorem D.** Let Δ be positive and p : E → μΔ any map. A **dependent model** over η is a model σ_E of Δ on E with a model-morphism structure on p : (E, σ_E) → (μΔ, η). For every dependent model there is a section s with s ; p ≅ 1 and s ∘ η ≅ σ_E *over* η. Any two such sections are connected by an invertible cell over μΔ, at every level.

*Proof.* (Awodey–Gambino–Sojakova; Sojakova's "HITs as homotopy-initial algebras", arXiv:1402.0761, for W-suspensions in HoTT.) Let s := rec_{σ_E}, a model morphism by INIT-J1. Then p ∘ s and 1 are both model morphisms η → η, and INIT-J2 gives p ∘ s ≅ 1 *as model morphisms*, so the computation cell s ∘ η ≅ σ_E lies over η. Uniqueness: two sections over η are model morphisms into E over μΔ, so INIT-J2 in the slice (equivalently, in the cotensor for the higher clause) connects them. ∎

This needs no condition on Δ (recursive constructors, marks and cells included) and none on p. It is the general dependent eliminator, with propositional computation rules as invertible cells, which is the CaTT style.

**Fibrewise reading.** When p is a cocartesian fibration, a cell of E over a 1-cell constructor l : x → y of the base is the same as a fibre map `l_!(e_x) → e_y` (factor through the cocartesian lift). So the dependent datum for a path constructor is a **directed path-over**. It need not be invertible even when l is: over S¹ with fibres non-groupoidal, the datum is a fibre endomorphism l_!(e) → e, not an automorphism. For groupoid fibres it is HoTT's path-over. For k-cell constructors the datum is a k-cell in E over the constructor, which straightening (Loubaton Thm 4.1.4.2, already cited in §9.2) turns into a cell between transported fibre data. The fibrewise form is a reading of Theorem D, not a separate rule.

---

## 6. Families over cellular μΔ (descent) [proved here, relative to B6]

*Rewritten 2026-12-14 (UFREE, ledger F11c) for the one-schema DESC of spec §9.2 (`universe-free-principles.md` §3.4). The earlier sketch inducted on k through DESC-glue over Σ and DESC-or along the Gray cylinder. With DESC stated over a computed shape Desc^μ(Γ; γ) for every finite Γ, no induction is needed.*

**The tensor as a colimit.** The rules have no Gray-tensor former. As the lax cotensor is lim_{Θ°}(const X) (spec §6.5), put

  A ⊠ ⟦Θ⟧ := colim^lax_Θ[const A]        (Θ a finite context, every variable unmarked).

**Lemma T (orientation) [proved here].** Up to unit coherences, Cocone(Θ; X)[const A] is a Θ-shaped diagram in Hom(A, X), and Cone(Θ°; A)[const X] is one too. So maps A ⊠ ⟦Θ⟧ → X and maps A → [⟦Θ⟧, X] carry the same data, which is the form in which Lemma 1 uses ⊠.
*Proof.* For a constant diagram every positive generator goes to an identity, so the cone cell over t : σt → τt (Def. 2.1 of `specified-cones.md`) becomes, after whiskering units, p_t : p_{τt} → p_{σt}: every direction is reversed, so Cone(Θ°)[const] is a Θ-diagram. The cocone is O(Cone(OΘ)) (Def. 3.1 there). A generator t of Hom-dimension m (ambient dimension m + 1) is reversed once by the cone, once more if m is odd (by OΘ), and once more if m + 1 is odd (by the outer O): two reversals in total, so Cocone(Θ)[const] is a Θ-diagram, in t's own direction. In dimension 1 this is spec §6.3's q_f : q_x → f ∗ q_y. ∎

Turning "up to unit coherences" into an equivalence of contexts is the step B6 makes for A = ⊤ (free object = lax colimit of the point, `specified-cones.md` §6: proved for dim Θ ≤ 1, B20 for dim 2, open above). B6's maps φ, ψ use only that the constant diagram sends positive generators to identities, so they apply verbatim with ⊤ replaced by any A; the relative form is the same item.

*Revision 2026-12-22 (ledger F11c, reopened; `dj-over-l.md` §11.4, §11.6).* DESC_{≥1} at a partially lax μ holds only for cocartesian maps, since for all maps with Gray comparison cells it is false in Cat_ω (the Gray square). So the equivalence below holds on objects (DESC₀, and uniqueness of gluing) and on cocartesian maps with their cells, not on all maps. The same applies to the one-step straightening over free objects below: Fib(⟦Γ_Δ⟧) matches lax Γ_Δ-diagrams on objects and cocartesian maps. Its 2-cells are oplax at citation level (Gepner–Heine Cor. 1.8.4); the lax orientation is S59(a)(B). The examples (ℕ, ℤ, set fibres) are unaffected.

**Prop G_k (cocartesian fibrations over A ⊠ ⟦Dᵏ⟧) [proved here, relative to B6 at Dᵏ].** For every k ≥ 0 and every object A, restriction gives an equivalence, with the LIFT clauses at every level,

  Fib(A ⊠ ⟦Dᵏ⟧)  ≃  Desc^∅(Dᵏ; const A).

Unfolded, a point of the right side is: cocartesian fibrations E_{x⁻}, E_{x⁺} → A over the two ends; for each pair of parallel generators e⁻, e⁺ of dimension j < k, maps (j = 1) or j-cells E_{e⁻}, E_{e⁺} between the data one level down, each lying over the identity of A by an invertible cylinder cell; and a k-cell E_c : E_{c⁻} → E_{c⁺} over the identity. The pair of parallel transport (k−1)-cells and the k-cell between them are the data the old statement named.
*Proof.* A ⊠ ⟦Dᵏ⟧ is colim^∅_{Dᵏ}[const A] by definition, so DESC₀ and DESC_{≥1} at Γ = Dᵏ, μ = ∅, γ = const A are the claim. Every map into ⊤ is cocartesian, and over the identity of A the cylinder cells are the "lies over" cells, so Desc^∅ unfolds as stated. The identification with the ⟦Dᵏ⟧ of Lemma 1 and Theorem A is Lemma T plus B6 at Dᵏ. ∎

So **G₁ is fully derived** (B6 is proved for graphs), G₂ rests on B20 (whose φψ ≃ id is proved on paper), and G_k for k ≥ 3 on B6 in dimension k. All three are LSF's rows; F11c itself has no other open step.

**Families over a free object in one step.** For A_i = ⊤ throughout, μΔ = ⟦Γ_Δ⟧ for the polygraph Γ_Δ (Theorem A), and the same argument with Γ = Γ_Δ instead of Dᵏ gives

  Fib(⟦Γ_Δ⟧)  ≃  Desc^∅(Γ_Δ; ⊤)  =  lax Γ_Δ-shaped diagrams of objects,

with no iteration over the cells. This is straightening over free objects, as one instance of DESC (relative to B6 at Γ_Δ). For general sources A_i, μΔ is the iterated pushout of Theorem A, and DESC with μ = all over each pushout reduces families over μΔ to families over the pieces A_i ⊠ ⟦K_i⟧ and A_i ⊠ ⟦K_{0,i}⟧, which are instances of the displayed equivalence at Θ = K_i, K_{0,i} (disks and spheres; DESC needs no pasting condition on Θ).

*Examples.* Over the directed circle ⟦L⟧, L = (x, s : x → x), Desc^∅(L; ⊤) is a fibre F with an endomap φ : F → F. For F = ℕ, φ = succ, encode–decode gives Hom_{⟦L⟧}(x, x) ≃ ℕ, i.e. T-graph's computation. Over S¹ (s marked `inv`, so μ = {s} and the comparison over s is invertible) a family is F with an automorphism, and F = ℤ, φ = succ gives ΩS¹ ≃ ℤ (§9.5).

Recursive μΔ (§4) are not finite colimits, so DESC does not build families over them directly. Theorem D still eliminates into any given family. Families *defined by induction* over a base need INIT over a base (§8).

---

## 7. h-levels

### 7.1 No complete clause (Prop E1) [proved here]

**Prop E1.** No decidable rule is sound and complete for `μΔ trunc 0` over cellular Δ with a `grpd` mark, already for one point, 1-cells and 2-cells, with mark ⋆^{≤1}.

*Proof.* For a finite presentation ⟨g_1..g_r | w_1..w_s⟩ take `(X : grpd, X : ⋆^{≤1}, b, g_i : b → b, ρ_j : w_j ⇒ 1_b)`. By Theorems A and B, μΔ = ‖P‖₁ = BG with P the presentation complex. BG is trunc 0 iff G is trivial, which is undecidable (Adian–Rabin). ∎

This is why T-init excludes cell variables, and it settles that **no extension of T-init can be complete**. Extensions must be sound sufficient conditions.

### 7.2 Groupoidal: decidable sufficient conditions [paper; recall for the theorems cited]

For one-object 2-dimensional groupoidal Δ (a presentation complex P), P aspherical gives μΔ = K(G, 1), trunc 1. Two decidable sufficient conditions:
- **Lyndon**: one relator, not a proper power ⇒ P aspherical **[recall]**. The torus `⟨p, q | pqp⁻¹q⁻¹⟩` is covered: μ = K(ℤ², 1).
- **Gersten's weight test** (decidable) ⇒ diagrammatically reducible ⇒ aspherical **[recall; see Gersten 1987, and arXiv:1601.00604 for a recent test]**.

Proposed clause **T-init-asph** (row F11d): groupoidal cellular Δ of dimension ≤ 2 whose 2-cells pass the weight test ⇒ μΔ trunc 1. Sound by the cited theorems; decidable.

### 7.3 Directed: the polygraph question (B24) [proved here, relative to HPOL]

For cellular Δ with all sources ⊤ and no marks, μΔ = Free(Γ_Δ). If Γ_Δ is **homotopical** (Free(Γ) → F(Γ), the strict free ω-category, is an equivalence) and has dimension ≤ n, then μΔ is a strict n-category, so trunc n (cells above n are identities, so every parallel pair above n is filled by an identity). Hence:
- **directed torus**: the computad (b; p, q; t : pq ⇒ qp) is 2-dimensional and bubble-free, so homotopical (dimension-2 theorem, `homotopy-polygraphs.md`), and μΔ is the strict free 2-category, trunc 2;
- **directed 2-sphere** (x; e : 1_x ⇒ 1_x): e is a bubble, so Γ is not homotopical (Theorem N), and μΔ ≠ B²ℕ. Its End(1_x) is expected to be the free E₂-monoid on a point (configuration spaces of the plane), so μΔ has non-trivial 3-cells (the Eckmann–Hilton braiding) **[conj]**;
- dimension-1 Γ (graphs) is always homotopical, which is T-graph.

The exact characterisation of homotopical polygraphs in every dimension is open and owned by HPOL (B24); its answer becomes a T-init clause directly. Proposed clause **T-init-pol** (row F11d): cellular, ⊤-sourced, unmarked Δ of dimension ≤ n whose polygraph is positive-to-one (r2 Response 1 Thm 2, a decidable sufficient condition) ⇒ μΔ trunc n.

---

## 8. INIT over a base and with several sorts (F11b) [proposal; soundness sketch]

**The finding.** R-U (`universe-free-principles.md` §4.3; spec §9.7) writes `Δ = (X : ⋆, p : X → Θ₀, a : Φ_p(X) → X over Θ₀)`. The target Θ₀ of p is a constant other than ⊤, which §9.3 forbids, and rightly so for that grammar: the forgetful functor to Cat_ω does not create limits (the product of two models over Θ₀ is a pullback over Θ₀). §9.4's path example uses the same pattern, "read over the finite set V by DESC-grpd".

**Proposal (INIT_B, multi-sorted).** Allow finitely many distinguished variables X₁, …, X_m, each over a fixed base object B_i (B_i = ⊤ by default). Operations are maps over the bases; targets are limit-preserving in the slices `Cat_ω/B_i` (with B_i in place of ⊤); sources are accessible covariant in all X_j.

*Soundness [proved, relative to the verified researcher answer].* The verified INIT answer (`conjectures/answered/universe-free-descent-and-initial-models-2026-11-21.md`, "Maximal uniform target class") proves existence of initial models for any presentable category of carriers, explicitly including a slice. `∏_i Cat_ω/B_i` is presentable (slices and finite products of presentable categories are), and its terminal object is (B_i)_i, so the same argument applies, with the same maximal target class. Adopted into spec §9.3 (2026-11-23). **Correction (2026-12-22):** this covers operations over the bases without marks. With marks, the terminal object (B_i)_i must itself be a model, which is spec §9.3's rule (BASE); without it the rule is unsound (`reviews/semistrict-surface-r4-check-2026-12-22.md`).

*What it gives.*
- R-U and §9.4's path family as stated, without the DESC-grpd detour, and over non-discrete bases;
- **inductive families over any base**, e.g. a universal cover over S¹ defined inductively rather than glued;
- **higher inductive-inductive definitions**: a sort R with p : R → X × X (target limit-preserving in (X, R)) declared together with X, as the Cauchy reals and partiality QIITs need.

Row F11b (closed). Not derivable from single-sort INIT in an obvious way; non-derivability is not claimed.

---

## 9. What INIT does not cover

- Constructors with X in a contravariant position (excluded already for ordinary inductive types).
- Final models / coinductive objects (unsound in general, §9.3).
- The directed analogue of a *specific* HoTT recursive HIT need not be its directed truncation (Prop C′): one has to pick the constructor that means what is wanted.

---

## 10. Open items (all rows in `open-issues.md`)

| Row | Item | Owner |
|---|---|---|
| F11 | HITs and directed HITs as INIT instances: this note; spec §9.3 examples | HIT (this thread) |
| F11a | Spec: Hom targets are cut from the lax cotensor; external constructors under P | HIT |
| F11b | INIT over a base and multi-sorted (R-U as written violates §9.3) | HIT; spec change after review |
| F11c | G_k: an instance of DESC at (Dᵏ, ∅, const A), §6; relative to B6 at Dᵏ (G₁ fully derived) | UFREE (closed; B6/B20 with LSF) |
| F11d | T-init-asph and T-init-pol as h-level clauses; directed case waits on B24 (HPOL) | HIT |
| F11e | Directed squash: the walking idempotent is initial in the pseudo reading (Theorem S); not in the lax reading (Prop C″); the lax initial model is computed for every projection signature, and Idem is its localization (Theorem S′, F11e(c) answered 2026-12-14) | UFREE |
| F11f | Agda: Theorem D over an abstract category of models (`CaTTExp.HIT.DependentElim`); Prop C′ and the §2.3 collapse (`CaTTExp.HIT.DirectedSquash`); 1-truncated; honesty review passed, merged (PR #503) | HIT (done) |
