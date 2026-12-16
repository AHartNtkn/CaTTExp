# What "no universes" costs, and what the kernel recovers without one (2026-12-16, ledger S64)

*Thread "Revisit trust policy, split_F and the universe cost". Prompted by point 5 of the external review Anthony forwarded on 2026-12-16: without a universe the system cannot form presheaf categories, the Yoneda embedding, or Set and Grpd as objects, and families defined by recursion on ℕ must go through DESC and fibrations. No universe is proposed here: "no universes, ever" is project standard 5. This note measures the trade-off so it can be judged on evidence. Background: spec §0.2, chapter 8, chapter 9; `universe-free-principles.md` (what a universe does, and the two rules that replace its jobs).*

## 0. Result

A universe 𝒰 does three jobs (`universe-free-principles.md` §1): families by recursion, descent, and impredicative constructions. INIT/BREP and DESC replace the jobs. What they cannot replace is the **object** 𝒰 itself, and everything whose statement needs a point of that object. Sorted by how much is recovered:

| Construction | With a universe | Universe-free status | How | Section |
|---|---|---|---|---|
| Families over a base B, maps of families, sections | maps B → 𝒰 | **recovered, as objects over B** | a family is p : E → B; cocartesian ones glue by DESC | §1 |
| Families over a finite shape (circle, graph, ⟦Γ⟧) given fibre by fibre | recursion into 𝒰 | **recovered** | DESC₀ on the shape's colimit presentation | §1 |
| ℕ-indexed (or W-type-indexed) families whose step is covariant: Aⁿ, A^{⊗n}\B, Ωⁿ(X, x), lists of length n | recursion into 𝒰 | **recovered** | INIT with a sort over the base, fibres by Lambek + DESC over a set | §2.1 |
| ℕ-indexed families whose step uses the previous fibre contravariantly: Tₙ₊₁ = Tₙ\Tₙ, Dₙ₊₁ = Dₙ\B | recursion into 𝒰 | **lost** (large elimination) | no rule; a candidate rule is sketched, not proposed | §2.2 |
| The Yoneda lemma | Hom(y a, F) ≃ F(a) | **recovered, fibrational form** | DJ_L (covariant); contravariant form by the duality D_{2,3,…} over two-tier L (`two-tier-redecisions.md` §1.5) | §3.1 |
| The hom functor as one object | Hom : C^op × C → Set | **recovered, as a fibration** | the lax cotensor [⟦D¹⟧, C] → C × C | §3.2 |
| Yoneda fully faithful | y : C → [C^op, Set] f.f. | **recovered, fibrational form** | maps of fibrations b ↓ C → a ↓ C over C are Hom(a, b), from DJ_L | §3.2 |
| The Yoneda embedding as a map, presheaf categories as objects | y : C → P(C), P(C) : ⋆ | **lost** | P(C) is large; no object of sets | §3.3 |
| Small classifiers: the groupoid of finite sets, of n-element sets | (subobject of 𝒰) | **recovered as objects**, and they classify (sketch, `universe-classifiers.md` §1) | ∐ₙ BΣₙ by INIT with cells under `grpd` | §4 |
| Set, Grpd, Grp, Cat_n as objects | 𝒰 and structured variants | **lost** | by definition of "no universe" | §5 |
| Quantifying over all sets / groups in a statement | Π over 𝒰 | **recovered as context variables**; inside an object former only through BREP's positive binder | (G : ⋆^{grpd_1}, b : ⊤ → G, conn.) as hypotheses; ∀Δ.Φ | §5 |
| Constructions on groups (free group, free product, Hom of groups) | in Grp | **recovered** (on carriers) | INIT, colimits, limits on BG | §5 |
| Impredicative encodings (truncations, quotients, W-types) | with impredicative 𝒰 | **recovered** | INIT = ∀Δ.X with naturality | universe-free-principles §4 |
| Subobject classifier Ω, power objects | Ω ⊂ 𝒰 | **lost** | Ω classifies (−1)-truncated families, so §0.2 excludes it as a rule | §5 |

In short: every **construction** a universe is used for in ordinary mathematics has a universe-free replacement, except recursion with a contravariant step. Every **statement** about families has a fibrational form. What is lost is the ability to treat a large collection (sets, groups, presheaves on C) as an object, map into it, and take limits and colimits *in* it as an object. The cost is that such statements are written about fibrations over a base, which is longer and needs DESC and DJ_L where a universe would give them for free.

## 1. Families

**With a universe.** A family over B is a map B → 𝒰; a map of families is a cell; recursion into 𝒰 defines families.

**Without.** A family over B is a map p : E → B, a section is s : B → E with s ; p ≅ 1, and a map of families is a map over B (spec §9.4). Families that glue are cocartesian fibrations (CF-L, spec §9.2). Over a finite shape given as a colimit, DESC₀ builds a family from fibres and transports, and DESC_{≥1} builds maps between families from maps of fibres.

*Worked example (the universal cover of the circle).* With 𝒰, define code : S¹ → 𝒰 by code(base) := ℤ, ap_code(loop) := ua(succ). Without 𝒰: S¹ = μ(X : grpd, b : ⊤ → X, l : b → b) (spec §9.3), and a family over S¹ is descent data over the colimit presentation: an object F with an autoequivalence. DESC₀ applied to (ℤ, succ) gives E → S¹ with fibre ℤ over b. This is how spec §9.4's encode–decode works, and the derivation is the same length as HoTT's, with DESC₀ in place of ua.

**Cost.** Nothing at finite shapes. Over a base that is not a finite colimit (ℕ, an INIT object with recursive constructors), families must be built by INIT over the base (§2).

## 2. Families by recursion over ℕ

### 2.1 Covariant steps: recovered by INIT over a base

**With a universe.** E : ℕ → 𝒰, E(0) := A, E(n + 1) := Φ(E(n)).

**Without.** Take one sort X over the base ℕ (spec §9.3, "Several sorts, over bases") and the positive context

  Δ_Φ := (X over ℕ, z : A → X over 0, s : Φ(X) → X over suc),

where Φ(X) is fibrewise and X occurs in it only under source-allowed operations: finite limits, colimits, ⊗ and × with fixed objects, and cotensors and residuals by fixed objects. E := μΔ_Φ. Lambek's lemma (the structure map of an initial model is invertible) and DESC over the set ℕ (Prop. U, spec §9.2) give the fibres: E₀ ≃ A and E_{n+1} ≃ Φ(E_n). Recursion and induction over E are INIT-J1/J2. This is the shape of R-U (spec §9.7), which recurses over rose trees the same way.

*Worked examples.*
- *Powers.* Φ(X) = X × A gives E_n ≃ Aⁿ, the family of n-fold products, with E = List(A) as total space and length as p.
- *n-ary function objects.* Φ(X) = A\X (a residual with fixed A; covariant in X) gives E_n ≃ A\(A\(…\B)), with z : B → X over 0.
- *Iterated loop objects.* For a pointed X, Φ(Y) = Hom_Y(y, y) (a finite limit of Y) gives E_n ≃ Ωⁿ(X, x). Each fibre carries its base point from the generic model.

**Cost.** The definition is an INIT context instead of a two-line recursion, and the fibre equations are theorems (Lambek + DESC), not computation rules. That is the same overhead every definition in this system has, since there is no definitional equality anywhere.

### 2.2 Contravariant steps: lost

**With a universe.** T₀ := B, T_{n+1} := T_n → T_n (iterated function spaces); D_{n+1} := D_n → B (iterated duals). These are ordinary recursions into 𝒰.

**Without.** T_{n+1} = T_n\T_n has the previous fibre in the first argument of a residual, which is contravariant. That is not a positive context, so it is not an INIT instance, and INIT's maximality result shows that no wider uniform class of contexts can have initial models for every source (spec §9.3: limit-preserving targets are the largest uniform class). DESC does not help: a family over ℕ from DESC needs descent data over a finite colimit presentation of ℕ, and ℕ is not a finite colimit of points. Presenting the family over the circle and restricting to ℤ ⊃ ℕ needs a shift autoequivalence of ∐ₙ T_n, which presupposes the family.

*Update 2026-12-16 (`full-subobjects.md` §6).* The boundary is size, not variance. Existence is independent of the kernel (a model bounded below ℶ_ω), finite towers are derivable, and non-strictly-positive covariant steps such as T_{n+1} = (T_n\B)\B are lost too. (REC-core)'s uniqueness clause is derivable (§5 there).

This is the known boundary in type theory: without a universe, families defined by recursion with arbitrary variance are "large elimination", which needs a universe or induction–recursion. Inductive families (positive steps) do not.

**Who needs it.** Iterated function spaces and Church-numeral types (the type of n-ary operations on T, for varying n, as one family) appear in logical relations, in normalization proofs and in the semantics of System T. In category theory, towers with contravariant steps are rare: the iterated duals of a vector space, the tower of iterated mapping objects used to build a final coalgebra of X ↦ B\X (which chapter 9 obtains differently, as SnocList(E)\A, spec §9.3).

**A candidate rule (sketched, not proposed).** A universe-free rule that would recover this:

  (REC-core)  A : ⋆,  X : ⋆ ⊢ G(X) : ⋆   ⟹   E → ℕ, with invertible cells E₀ ≅ A and suc^*E ≅ G(E) over ℕ, unique up to invertible cell over ℕ.

G is any object expression in X, of any variance. It is sound in Cat_ω over a set base: define the fibres by recursion in the metatheory, using only that every object former acts on equivalences, and take the coproduct. It binds an object variable in a premise and characterises its result by cells, so it is a binder of the kind §0.2 allows, and it does not make ⋆ a term. But it is a new rule outside DESC and INIT, its uniqueness clause would have to be checked against every former's action on equivalences, and it generalises to inductive bases other than ℕ only with more work (bases with cells need coherent action of G on the base's cells, which is DESC's job). Standard 1 says unknown soundness is not a reason against it: if a development needs contravariant towers, the next step is a soundness proof for (REC-core) over every INIT set base. No development has needed it so far.

## 3. Yoneda

### 3.1 The Yoneda lemma

**With a universe.** For F : C → Set and a : C, Nat(Hom(a, –), F) ≃ F(a).

**Without.** F is a cocartesian fibration q : E → C with set fibres, and Hom(a, –) is the comma π_a : a ↓ C → C. DJ_L (spec §9.4): cocartesian-preserving maps a ↓ C → E over C correspond to points of the fibre E_a, by DJ-sec_L (existence) and DJ-uni_L (uniqueness up to invertible cell, extending a cell ρ in the fibre). Over P this is Riehl–Verity's fibrational Yoneda lemma; over uniform L it holds in the form DJ_L, given CF-L (sketch, ledger S58).

*Worked example.* For F = Hom(b, –), represented by π_b : b ↓ C → C, the lemma says that cocartesian-preserving maps a ↓ C → b ↓ C over C are the points of the fibre (b ↓ C)_a = Hom_C(b, a). That is Yoneda's full faithfulness, contravariant in the representing object (§3.2).

**Contravariant form.** Presheaves C^op → Set are cartesian fibrations. Chapter 9 states CF-L and DESC only for cocartesian fibrations, and duality does not supply the other side over uniform L: the only duality that preserves uniform-L derivations is the identity (spec §2.7, Theorem D4). The cartesian definition is finite data over limits like CF-L (with the comma C ↓ a and a right adjoint), so it can be stated, and Riehl–Verity's proof of the contravariant Yoneda lemma should run on it, but neither is written over L (S64(b)). In the `ord` fragment op is a symmetry and both forms follow from one.

### 3.2 The hom functor and full faithfulness

The whole hom functor Hom : C^op × C → Set is one object over C × C: the lax cotensor [⟦D¹⟧, C] with its two evaluations, whose fibre over (a, b) is Hom_C(a, b) (spec ch. 9, Notation). This is the two-sided fibration that Hom corresponds to under Grothendieck, and it is a limit, so the kernel has it for every C.

Full faithfulness of Yoneda in fibrational form is §3.1's worked example. The object of all maps over C between two fibrations E, E′ exists (the equaliser of the two maps E\E′ ⇉ E\C, postcomposition with p′ and the constant p); the subobject of cocartesian-preserving ones would need a residual marked by the cocartesian cells, which is not stated (S64(c)).

### 3.3 What is lost: the embedding as a map

y : C → P(C) needs P(C) as an object, and P(C) is large: it contains a copy of Set for every point of C. In 𝒦 every object is a small ω-category, so P(C) is not an object of the reference model at all, universe or not, unless the model has a size hierarchy. What is lost concretely:
- composing y with other maps into P(C), or maps out of P(C) (for example the realization functor P(C) → D of a cocontinuous extension, as a map);
- limits and colimits *in* P(C) as limits and colimits of an object. Pointwise, they are fibrewise limits and colimits of fibrations, which DESC handles for colimits along a base (gluing) but which are not object-level limits;
- the density theorem as a colimit in an object: "every presheaf is a colimit of representables" has to be stated as a colimit in the judgment-level collection Fib(C), and chapter 9 has no colimit rule for Fib(C) beyond DESC's gluing along colimits of the base (S64(d)).

Left Kan extension along f : C → D, the main use of the presheaf construction in practice, is available fibrewise: "a left Kan extension is a comma object followed by a localisation" (spec §9.7).

## 4. Small classifiers are objects

A universe of **all** sets cannot exist, but the groupoid of finite sets is small, and the kernel can build it as an ordinary object. BΣ_n, the delooping of the symmetric group, is a higher inductive object: μ(X : grpd₁, b : ⊤ → X, g_σ : b → b for σ ∈ Σ_n, r : relations) with the group's presentation as cell constructors (spec §9.3, "cell constructors"; `higher-inductive.md` Thm B). Then FinGrpd := ∐_n BΣ_n is an object, built by INIT and coproducts. Over it, DESC over each BΣ_n (a groupoid, so every map is cocartesian, Lemma G0) glues the family with fibre [n] and the evident Σ_n action, giving the universal finite-set family El → FinGrpd.

*Claim (classification), not yet proved in the kernel.* For a groupoid I, maps I → FinGrpd correspond, up to invertible cell, to families E → I with finite-set fibres, by pullback of El. Semantically this is the classical fact that BΣ_n classifies n-sheeted covers. In the kernel it would follow from DESC along a colimit presentation of I if I is a finite colimit, and needs more for general I (S64(a)).

**Why this does not breach §0.2.** §0.2 forbids a **rule** that makes a classifier (an object former whose points are objects, or a judgment turned into a term). FinGrpd is an instance of existing rules, and that it classifies finite sets is a theorem about it. The same goes for any small classifier the existing rules can build: the groupoid of n-element sets, of finite groups up to isomorphism (∐ BAut(G) over isomorphism classes, when they are given as a finite or INIT-enumerable list), of finite types of bounded size. What cannot be built is a classifier for an unbounded class such as all sets, because no rule produces it.

## 5. Set, Grp and other large categories

**With a universe.** Set := 𝒰₀, Grp := Σ(G : 𝒰) group structure, and so on. Maps into them are families of structures; theorems quantify over them.

**Without.**
- *A single set, group or category* is an object: a set is an object marked `trunc 0` (`⋆^{≤0}`), a group is a pointed connected groupoid BG (`grpd_1`, with b : ⊤ → BG), a homomorphism is a pointed map BG → BH.
- *Hom-objects between two structures* are objects: pointed maps BG → BH are a fibre of the closed structure's BG\BH over the base point, a limit.
- *Constructions on structures* that are universal on carriers are object formers: the free group on a set S is B(F_S) = μ(X : grpd₁, b, l : S → Hom_X(b, b)) (a wedge of circles); the free product is the wedge BG ∨ BH (a pushout in pointed groupoids); abelianization and quotients are INIT instances with cell constructors.
- *"For every group G"* is a context variable with its marks, so every theorem about all groups is stated, as in any CaTT development. Inside an object former, quantification over all models of a positive context is BREP's binder: ∀(X : ⋆^{≤0}, a : A → X). X is the free set on A, a product over all sets receiving A, with naturality.
- **Lost:** Set, Grp, Grpd, Cat_n as objects; a map I → Grp (an I-indexed family of groups, which is instead a family of pointed connected groupoids over I, §1); limits and colimits computed in Grp as an object (instead: on carriers, where universal; for example the product of groups is the product of BG's); the subobject classifier Ω and power objects (Ω classifies (−1)-truncated families, so a rule giving it is excluded by §0.2; P(A) := A\Ω is lost with it, while each particular subobject is a mono into A and each family of subobjects is a mono over the index).

**Cost for a category theorist.** The everyday operations (forming hom-objects, functor objects A\B for arbitrary A and B, limits, colimits, free and quotient structures, Kan extensions fibrewise, the Yoneda lemma) are available. The operations that treat a large category as a single object (y : C → P(C), the 2-category of categories as an object, "the functor Set → Set, X ↦ X × X" as a map) are not. Statements about them become statements about fibrations over a base, about context variables, or about BREP binders, which is longer and needs DESC and DJ_L where a universe would give them directly.

## 6. Open items

*Update 2026-12-16, over two-tier L (now the kernel): (a), (c), (d), (e) are worked out in `universe-classifiers.md`; (b) is in `two-tier-redecisions.md` §1.5.*

- (a) The classification property of FinGrpd (§4): **recovered for every groupoid base (sketch)**, in the general form "BAut(F) classifies families merely fibrewise isomorphic to a set F", through the new lemma EX-G (effective groupoid quotients, by EX's proof). Open: F an n-type, n ≥ 1 (S64(a′)).
- (b) Cartesian fibrations, the contravariant Yoneda lemma and their descent: over two-tier L they follow by the duality D_{2,3,…} (`two-tier-redecisions.md` §1.5, S64(b′)). The duality argument of §3.1 above applied to uniform L only.
- (c) The object of cocartesian maps: with pseudo cells it is a marked limit (derived); with all oplax cells it is a full sub-object on a property of points, which the marked limit is not (Agda-checked, `Descent/FullSubInvArrows`). Whether it is any limit is S64(c′) (outbox); candidate former (LIM-pt). Not needed over groupoid bases or between right fibrations.
- (d) Density: **recovered for right fibrations (sketch)**, as E ≃ Loc_W((C ↓ E)^♮) and Map_C(E, F) ≃ Sect_E(q^*F). Open: colimits in Fib(C) with category fibres (S64(d′)).
- (e) (REC-core): sound in Cat_ω over INIT set bases (sketch); uniqueness reduces to fibrewise iso-objects over sets and internal equivalence invariance (S64(e1), (e2)); derivability of existence open (S64(e3)).

None of these adds a universe.
