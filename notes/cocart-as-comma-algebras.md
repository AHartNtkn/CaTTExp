# Are cocartesian fibrations the algebras for the lax comma?

*2026-12-23, thread "Check kernel derivations and research answers", at the coordinator's request. It answers the semantic question that is left when the fibration types are removed. Argument level, unchecked. Results marked [sketch] have a step that is only indicated. §3, every dimension, was added later the same day.*

**Question.** Let p : E → X be a map of ω-categories. T(E) := p ↓ X = E ×_X [⟦D¹⟧, X] is the lax comma, with the codomain map to X. η : E → p ↓ X is e ↦ (e, 1_{pe}), and μ composes. Is p a cocartesian fibration in the full sense, with (CF-1), (CF-hom) and (CF-wh) at every level, exactly when there is α : p ↓ X → E over X with α ∘ η ≅ 1 and α ∘ Tα ≅ α ∘ μ? Is α unique? Is "preserves transport" the right notion of map?

## 0. Answer

1. **Dimension 1 (categories): yes.** This is Street's theorem. Here the lax comma is the comma, and the monad is lax-idempotent (KZ). So α ⊣ η with α η ≅ 1, the structure is unique up to unique isomorphism, and the pseudo-morphisms are exactly the maps that preserve cocartesian arrows.
2. **Dimension 2 (2-categories): yes, but the reason is different.**
   - The lax comma monad is **not** lax-idempotent in the sense that would give α ⊣ η. This fails already for p = 1_X when X has a non-invertible 2-cell (§2.2). So "algebra = left adjoint to η" cannot be used.
   - Directly, though: an algebra makes p a cocartesian fibration in the full sense, with **cartesian** fibrations on homs and (CF-wh) (§2.3). This is the variance of the sheet's (CF-hom), for the orientation of the lax square fixed in §2.1.
   - Conversely every such fibration has an algebra (§2.4), and the algebra is unique up to a unique invertible cell (§2.5). So it is still a property.
   - The hom clause is not extra. It comes from α acting on the cells of p ↓ X whose bottom is a non-invertible 2-cell.
3. **Maps (§2.6).** Every map over X between algebras has a canonical comparison h α ⇒ α′ T h. The right notion is **pseudo-morphism**: the comparison is invertible *as a cell*, including its naturality cells. That is equivalent to preserving cocartesian 1-cells **and** cartesian 2-cells, which is the sheet's DistPres. Invertibility only at objects means preserving cocartesian 1-cells, and it is strictly weaker [sketch of an example in §2.6].
4. **Every dimension: yes, given one published adjunction (§3, argument level).**
   - *Fibration ⇒ algebra.* Gepner–Heine (arXiv:2607.18418, Theorem 1.7.3 = 5.1.17) prove that the free fibration on X → S is the oriented pullback, the lax comma here, and that it is left adjoint to the inclusion of fibrations. The counit at a fibration is α, and the triangle identities give the two isomorphisms.
   - *Algebra ⇒ fibration.* α restricts to an algebra on each hom map, for the comma of the opposite variance. By induction, or by coinduction for the (∞,∞) case, the hom maps are fibrations at every level. That is the level-by-level characterization of Gepner–Heine, Theorem 4.4.3 (= 1.7.1(3)).
   - *Uniqueness.* α preserves the cocartesian cells of the free fibration, so α = U(β) with β ∘ η ≅ 1, and the adjunction makes β ≅ ε.
   - The variance alternates from level to level, as in the sheet (Cart on homs of Cocart, and so on).
5. **For the kernel (§4).** α is the transport along the universal lax cell of p ↓ X. So the algebra form gives (FIB-tr) as well as (CF-1), (CF-hom) and (CF-wh). The sheet says that (FIB-tr) is not derivable from the three clauses. That is a statement about syntax, and it does not contradict §2.4. Semantically α always exists, but building it as one term needs exactly the transport rule.

## 1. Dimension 1

For p : E → X a functor, the comma monad on Cat/X is lax-idempotent (Kock–Zöberlein), and its pseudo-algebras are the opfibrations, the cocartesian fibrations (Street, "Fibrations and Yoneda's lemma in a 2-category", 1974; see the nLab page "fibration in a 2-category").

- For a KZ monad, α is a pseudo-algebra iff α ⊣ η with invertible counit α η ≅ 1.
- Any two structures are uniquely isomorphic.
- Every map of the underlying objects is canonically a lax morphism, and it is a pseudo-morphism iff it preserves cocartesian arrows.
- The coherence of a pseudo-algebra is automatic. Existence of α η ≅ 1 and α Tα ≅ α μ is enough.

## 2. Dimension 2

### 2.1 Setting

Here X and E are 2-categories, p is a 2-functor, and p ↓ X is the lax comma:

- objects (e, f : pe → x);
- 1-cells (u, g, φ) : (e, f) → (e′, f′), with u : e → e′, g : x → x′ and φ : g f ⇒ f′ · p u (this fixes the orientation);
- 2-cells (θ, γ) : (u, g, φ) ⇒ (u′, g′, φ′), with θ : u ⇒ u′, γ : g ⇒ g′ and φ′ · (γ f) = (f′ · pθ) · φ.

T is a 2-monad on 2-Cat/X, the slice with maps over X. With the opposite orientation of φ, read "cartesian" as "cocartesian" in (ii) below.

**Fibrations.** p is a *(0,1)-fibration* if:

- (i) for each e and each f : pe → x there is ℓ_f : e → f_!e over f, cocartesian in the 2-dimensional sense: composition with ℓ_f is an equivalence Hom_E(f_!e, e″)_h ≃ Hom_E(e, e″)_{h f} of the hom-categories over each h;
- (ii) each Hom_E(e, e″) → Hom_X(pe, pe″) is a cartesian fibration of categories;
- (iii) whiskering by 1-cells preserves cartesian 2-cells.

These are the sheet's (CF-1), (CF-hom) and (CF-wh) in dimension 2. Abellán–Haugseng–Martini ("Free fibrations, lax colimits and Kan extensions for (∞,2)-categories", arXiv:2602.07604) treat this variance for (∞,2)-categories. Their Theorem D says that the free (0,1)-fibration on F : A → B is A ×_B Ar^oplax(B), the comma monad of the question, up to their name for the orientation.

### 2.2 The KZ argument fails

Take p = 1_X. Then α = target is an algebra. Fix x, and consider the fibres over x.

- The fibre of E over x is the terminal 2-category.
- In the fibre of p ↓ X over x, the hom-category from (y, f) to η(x) = (x, 1) is {u : y → x, φ : f ⇒ u}. This is the coslice under f in Hom_X(y, x).

If α ⊣ η held in 2-Cat/X, then evaluating at the point x would make that coslice equivalent to the terminal category. But a coslice with a non-invertible φ has two non-isomorphic objects, (f, 1) and (u, φ). So there is no such adjunction.

The KZ cell δ : Tη ⇒ ηT exists, and so does the would-be unit ρ := Tα · δ : 1 ⇒ ηα. Only the triangle that would make ρ a unit fails. The universal property is lax: the transposition is a reflection of hom-categories, not an equivalence.

### 2.3 An algebra gives a (0,1)-fibration

Let α be an algebra, with a : α η ≅ 1.

**(i)** Put ℓ_f := α(1_e, f, 1) ∘ a⁻¹ : e → α(e, f) =: f_!e. It lies over f.

- *Existence of factorizations.* For u : e → e″ with pu = h f, the 1-cell (u, h, 1) : (e, f) → η(e″) gives v := a ∘ α(u, h, 1) : f_!e → e″ over h. Functoriality gives v ℓ_f ≅ a α(u, h f, 1) a⁻¹ = a α(η u) a⁻¹ ≅ u.
- *Uniqueness.* α(ρ_{(e,f)}) ≅ 1. This is the one place where the associativity α Tα ≅ α μ is used, at the object ((e, f), 1). So every v : f_!e → e″ over h satisfies v ≅ a α(η v ∘ ρ) = a α(v ℓ_f, h, 1). Hence v is determined by v ℓ_f.
- *2-cells.* The same argument at 2-cells of p ↓ X with γ an identity.

**(ii)** Let u : e → e″ and ψ : h ⇒ pu be a 2-cell of X.

- (u, h, ψ) : η(e) → η(e″) is a 1-cell of p ↓ X, and (1_u, ψ) : (u, h, ψ) ⇒ η(u) is a 2-cell.
- Applying α and conjugating by a gives ũ : e → e″ over h and κ : ũ ⇒ u over ψ.
- *κ is cartesian.* Let ω : w ⇒ u lie over ψ · χ, with χ : pw ⇒ h. Then (ω, χ) : η(w) ⇒ (u, h, ψ) is a 2-cell of p ↓ X. α of it gives ω′ : w ⇒ ũ over χ, with κ ω′ ≅ ω by functoriality.
- Uniqueness of ω′ [sketch]: every ω″ with κ ω″ = ω is α of (ω″, χ) after ρ, by the naturality cell of ρ at (u, h, ψ). That naturality cell is κ itself.

**(iii)** α is a 2-functor, so it preserves horizontal composites of 2-cells of p ↓ X. A whisker of a cartesian κ is α of the whisker of (1_u, ψ), and that is again a cell of the same form. So it is cartesian by (ii).

### 2.4 A (0,1)-fibration gives an algebra

- *Objects.* α(e, f) := f_!e.
- *1-cells.* For (u, g, φ), take the cartesian lift of φ : g f ⇒ f′ · pu at ℓ_{f′} u, by (ii). It is w ⇒ ℓ_{f′} u with w over g f. Factor w = v ℓ_f by (i), with v over g, and put α(u, g, φ) := v.
- *2-cells.* Use the universal property of the cartesian lifts and (i) at 2-cells.
- *Functoriality.* α of a composite is the composite of the α's up to a unique invertible cell. This needs (iii): a whisker of a cartesian lift by ℓ must again be cartesian, so that the composite of two lifts is a lift.
- *Algebra axioms.* α η ≅ 1 because ℓ_{1} ≅ 1. α Tα ≅ α μ because cocartesian 1-cells compose.

### 2.5 Uniqueness

By §2.3, any algebra α has α(e, f) ≅ f_!e through a cocartesian ℓ_f, and these are unique up to unique isomorphism. On 1-cells, α(u, g, φ) is the factor through ℓ_f of a cartesian lift of φ, and that is unique up to unique invertible cell. So two algebras on p are joined by a unique invertible cell over X, compatible with η and μ. Existence of the two isomorphisms in the question is then enough, with no coherence axioms, as in dimension 1.

### 2.6 Maps

Let h : E → E′ be a map over X between (0,1)-fibrations.

- *The comparison.* For each (e, f), the map h ℓ_f : he → h(f_!e) lies over f, so it factors through ℓ′_f : he → f_!(he). The factor is c_{(e,f)} : f_!(he) → h(f_!e). The c's assemble into a cell c : α′ ∘ Th ⇒ h ∘ α over X. h is a lax morphism, canonically.
- *Pseudo-morphisms.* c is invertible as a cell iff (a) its components are invertible, which means h preserves cocartesian 1-cells, and (b) its naturality cells are invertible. At (u, g, φ), the naturality cell compares h of a cartesian lift of φ with a cartesian lift in E′. So (b) means that h preserves cartesian 2-cells.
- *(a) without (b)* [sketch]. Take X the walking 2-cell, two arrows f, g : 0 → 1 and a 2-cell φ : f ⇒ g.
  - A (0,1)-fibration over X amounts to categories E₀, E₁, functors f_!, g_! : E₀ → E₁, and a natural transformation τ between them, read off the cartesian lifts of φ.
  - Let E have E₀ = E₁ = ⊤ and τ = 1.
  - Let E′ have E′₀ = ⊤, E′₁ the monoid {1, e} with e idempotent, and τ′ = e.
  - Let h be the map that sends the 2-cell over φ to 1.
  - Then h preserves the cocartesian 1-cells, but it sends the cartesian 2-cell to 1 ≠ e, which is not cartesian.

So "preserves transport" has to mean the pseudo-morphism condition, at every level. That is DistPres, not only preservation at objects.

## 3. Every dimension

**Literature.** Gepner–Heine, *Fibrations in oriented category theory* (arXiv:2607.18418), work with (∞,∞)-categories and Gray-enriched oriented categories. Two results are used here.

- **Theorem 4.4.3 (stated as 1.7.1).** p is a cartesian fibration iff it has cartesian lifts of 1-arrows, every hom map p_{s,t} : Mor(s, t) → Mor(ps, pt) is a cocartesian fibration, and the maps p_{s,t} → p_{s′,t′} induced by arrows are morphisms of cocartesian fibrations. The variance alternates, and the last clause is (CF-wh).
- **Theorem 1.7.3 (= 5.1.17).** The inclusion of the cartesian fibrations, with maps that preserve cartesian cells, into ∞Cat_{/X} has a left adjoint F. Its value at Y → X is the oriented pullback, the free fibration. In the cocartesian case this is the lax comma p ↓ X of this note, up to the name of the orientation. (Abellán–Haugseng–Martini, Theorem D, is the case n = 2.)

Let U be the inclusion, so that T = UF.

**Theorem [argued].** Let p : E → X be a map of (∞,∞)-categories. The following are equivalent:

- (a) p is a cocartesian fibration, in the sense of Theorem 4.4.3 dualized;
- (b) there is α : p ↓ X → E over X with α η ≅ 1 and α Tα ≅ α μ.

Moreover:

- α is unique up to a unique invertible cell;
- a map over X between such p is a pseudo-morphism iff it preserves the cocartesian cells at every level.

**(a) ⇒ (b).** Take α := U(ε_E), where ε is the counit of F ⊣ U at E. The triangle identity gives α η ≅ 1. The naturality of ε, with μ = U ε F, gives α Tα ≅ α μ.

**(b) ⇒ (a).** By the recursion of Theorem 4.4.3.

1. *Cocartesian 1-cells.* ℓ_f := α(1, f, 1) a⁻¹ is cocartesian. This is §2.3 (i), with every hom-category read as a hom ∞-category. The argument uses α as a functor on cells of every level, and nothing else.
2. *The homs.* Fix e, e′. Then Hom_{p↓X}(η e, η e′) = {u : e → e′, g : pe → pe′, φ : g ⇒ pu}. This is the comma of the opposite variance for the hom map p_{e,e′} : Hom_E(e, e′) → H := Hom_X(pe, pe′): the free *cartesian* fibration on it. The restriction α_{e,e′} : (u, g, φ) ↦ a α(u, g, φ) a⁻¹ lies over H, through g.
   - *Unit.* α_{e,e′} η ≅ 1 is α η ≅ 1 on 1-cells.
   - *Associativity.* Both sides send (χ : g′ ⇒ g, (u, g, φ)) to a lift of φ · χ. By §2.3 (ii), read one level up, they are cartesian lifts, so they are joined by a unique invertible cell.

   So α_{e,e′} is an algebra of the dual kind. By the same theorem one dimension down, or by coinduction in the (∞,∞) case, p_{e,e′} is a cartesian fibration at every level.
3. *Whiskering.* α is a functor, so for an arrow e′ → e″ the whisker map commutes with the α_{e,–} up to invertible cells. It is a pseudo-morphism of hom algebras, so it preserves cartesian cells, by the statement about maps one dimension down. This is the third clause.

**Uniqueness.** The cocartesian cells of the free fibration p ↓ X are the (u, g, φ) with u and φ invertible, and their analogues at every level.

- α sends them to cocartesian cells. At level 1, α(1, g, 1) is ℓ_g at α(e, f), by α Tα ≅ α μ at ((e, f), g) and step 1. At higher levels this follows from step 2 and uniqueness one dimension down.
- So α = U(β) for a map of fibrations β : F E → E. By the adjunction, β is determined by β η = α η ≅ 1, so β ≅ ε.
- The two isomorphisms in (b) are therefore enough. No higher coherence is needed, because the structure is unique.

**Maps.** This is §2.6, by the same induction. A pseudo-morphism is a map whose comparison h α ⇒ α′ T h is invertible at every level, which means it preserves cocartesian cells at every level. That is DistPres.

**What to check.**

1. *The orientation.* The kernel's lax cotensor [⟦D¹⟧, X] must give Gepner–Heine's oriented pullback for the cocartesian case and not the antioriented one. If it gives the other, (a) holds for the other variance pattern.
2. *Step 2, associativity.* It uses the uniqueness of hom-level lifts, which is §2.3 (ii) at every level. Its uniqueness half is a sketch in §2.3.
3. *Gepner–Heine's setting* is (∞,∞)-categories. For the inductive (∞,ω)-categories the same recursion runs on finite levels, and both theorems are expected to restrict. That should be confirmed.
4. *Theorem 1.7.3* is used as stated in the paper's introduction. Its maps are those that preserve cartesian cells.

## 4. For the kernel

- *Transport from α.* For a lax cell c : c₀ ⇒ c₁ between maps B → X, the map c₀*E → p ↓ X, (b, e) ↦ (e, c_b), followed by α, is tr_c. The cell λ_c comes from α on the universal cell of p ↓ X. So an algebra gives (FIB-tr) with (tr-mark).
- *Why this is not a contradiction.* The sheet says that (FIB-tr) is not derivable from (CF-1), (CF-hom) and (CF-wh), which lift only families that factor through B × ⟦D¹⟧. §2.4 builds α semantically, by choosing lifts at each object and 1-cell. In syntax, that choice is one term out of p ↓ X, and that term is exactly the transport. So the algebra form packages (CF-1), (CF-hom), (CF-wh) and (FIB-tr) as one finite datum.
- *Maps and cells.* A map of fibrations is a map over X with an invertible comparison as in §2.6. A cell of Fib(X) is a cell over X compatible with the comparisons, which is CC.
- *Open for the kernel side* ("Settle the kernel mark judgment"):
  - whether α η ≅ 1 and α Tα ≅ α μ, as two cells of type ≡, suffice in the kernel, or whether the uniqueness of §2.5 must be a rule;
  - how (tr-lift), the universal property of transport, follows from α.

## 5. Sources

- R. Street, *Fibrations and Yoneda's lemma in a 2-category*, LNM 420, 1974; and *Fibrations in bicategories*, 1980.
- nLab, "fibration in a 2-category": <https://ncatlab.org/nlab/show/fibration+in+a+2-category>.
- M. Buckley, *Fibred 2-categories and bicategories*, arXiv:1212.6283. The definition of 2-fibration, and its variances.
- F. Abellán, R. Haugseng, L. Martini, *Free fibrations, lax colimits and Kan extensions for (∞,2)-categories*, arXiv:2602.07604, Theorems A and D.
- D. Gepner, H. Heine, *Fibrations in oriented category theory*, arXiv:2607.18418, Theorems 1.7.1 = 4.4.3 and 1.7.3 = 5.1.17.
- F. Loubaton, *Categorical theory of (∞,ω)-categories*, arXiv:2406.05425, Ch. 3 and Theorem 4.1.4.2. Left and right cartesian fibrations, and the lax Grothendieck construction.
- A. Gagna, Y. Harpaz, E. Lanari, *Fibrations and lax limits of (∞,2)-categories*, arXiv:2012.04537. The four variances.
