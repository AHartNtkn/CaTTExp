# Universe-free classifiers, maps of fibrations, density and contravariant recursion over two-tier L (ledger S64(a), (c)–(e))

*Thread "Recover universe-free classifiers and Yoneda" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gb4oMmByx1CiKmnuEddugE3U`), 2026-12-16. Follows `universe-cost.md` (S64), which listed five open items. The kernel is now two-tier L (thread "Switch the kernel to two-tier L"): every object is `ord`, interchange inside an object is an equation, and interchange across objects stays directed. Item (b) (cartesian fibrations and contravariant Yoneda by the duality D_{2,3,…}) is owned by thread "Revisit decisions forced by uniform L" and argued in `two-tier-redecisions.md` §1.5. This note uses that result and does not redo it. No universe is proposed (standard 5). Agda: `archive/agda/src/CaTTExp/Descent/FullSubInvArrows.agda`.*

## 0. Results

| Item | Over two-tier L | Status |
|---|---|---|
| (a) FinGrpd classifies finite families | **Recovered for every groupoid base, in a general form.** For any set F, BAut(F) classifies families whose fibres are merely isomorphic to F. More generally, for any set-group G, BG classifies G-torsors, and ∐ₖ BAut(Fₖ) classifies families merely fibrewise isomorphic to some Fₖ. FinGrpd is the case Fₙ = [n]. The proof goes through one new lemma, EX-G (groupoid quotients of set-actions are effective). EX-G is proved by EX's argument (§1.3). | sketch; F an n-type with n ≥ 1: reduced to univalence, `universe-classifiers-higher.md` §1 (a′); EX-G Agda-checked 1-truncated |
| (b) cartesian fibrations, contravariant Yoneda | by duality (`two-tier-redecisions.md` §1.5). One addition here: the semantic soundness of the dual of DESC (§2.4) | owned elsewhere |
| (c) the object of cocartesian maps | **Two objects, not one.** With pseudo cells it is a marked limit, so it is derived. With all lax cells (Gepner–Heine's Fun^{oplax,cocart}), it is a *full* sub-object cut out by a property of points. That is not the marked limit (**Agda-checked**, §3.2). It needs a candidate former, the point-marked cotensor (LIM-pt). Over groupoid bases, and between right fibrations, every map is cocartesian, so neither object is needed | derived (pseudo); candidate rule (lax) |
| (d) density | **Recovered for presheaves of groupoids (right fibrations)**, in hom-object form and as a localisation: E ≃ Loc_W((C ↓ E)^♮) over C, and Map_C(E, F) ≃ Sect_E(q^*F). A general colimit in Fib(C) with category fibres needs the localised total space to be a fibration again (d′) | sketch; (d′): closed over groupoid bases, general C reduced to (H), `universe-classifiers-higher.md` §2 |
| (e) (REC-core) | *Update 2026-12-16 (`full-subobjects.md` §3–§6): (e1), (e2) derived, so uniqueness is derivable; existence is independent (a < ℶ_ω countermodel).* **Sound in Cat_ω over every INIT set base with finitary constructors (sketch).** The uniqueness clause is derivable from two lemmas: fibrewise iso-objects over a set base (e1), and the internal action of object expressions on iso-objects (e2). The existence clause is the large-elimination boundary. Whether it is derivable is open (e3). The kernel switch changes nothing here | sketch; (e1)–(e3) open |

Two-tier L matters in two places. In (c), lax cells across objects are still directed, so the full and the pseudo objects differ, exactly as over uniform L. In (b), two-tier L brings back the dualities. For (a), (d) and (e), every object involved is a groupoid, a set, or lies over a set base. There lax = pseudo (spec §9.0), so the uniform-to-two-tier switch changes no statement. It only makes `ord` automatic.

## 1. (a) Small classifiers classify

### 1.1 The objects

- *BG for a set-group G.* G is a set (`trunc 0`) with multiplication, unit and inverse maps satisfying the group laws up to invertible cells. Set
  BG := μ(X : grpd₁, b : ⊤ → X, l : G → Hom_X(b, b), m : l(g) ; l(h) ≅ l(gh) over G × G, e : l(1) ≅ 1_b).
  This is INIT with cell constructors indexed by objects, the same shape as the free group B(F_S) of `universe-cost.md` §5. The mark `grpd₁` makes it a 1-truncated groupoid (spec §9.1, (O-init-g)). When G is finitely presented, the finite presentation gives an equivalent finite context.
- *EG → BG, the universal G-torsor.* DESC₀ along BG's presentation, with fibre G over b and transport along l(g) given by right multiplication. The cells m and e hold strictly in G. Every map into the groupoid BG is cocartesian (Lemma G0), and the result descends along BG's 1-truncation by DESC-tr (n = 0). This is the same construction as the universal cover of S¹ (`universe-cost.md` §1).
- *El_F → BAut(F).* Aut(F) is the iso-object of F, a finite limit of F\F, and it is a set when F is. Set BAut(F) := B(Aut(F)), and let El_F be the family with fibre F, glued the same way from the evaluation action.
- *Coproducts over a set.* For a family of sets F → K over a set K, ∐ₖ BAut(Fₖ) is one INIT with a sort over K (spec §9.3, "Several sorts, over bases"), with constructors indexed by Aut_K(F) → K. Its fibre over k is BAut(Fₖ), by Lambek and DESC over the set K (Prop. U). FinGrpd is the case K = ℕ, F = Fin → ℕ, so it is ∐ₙ BΣₙ with El its universal family.

### 1.2 The statement

Fix a groupoid I (any h-level, read off `grpd` marks). A **family merely fibrewise isomorphic to F** is q : E → I with set fibres whose frame object Fr(E) := Iso_I(I × F, E) → I is (−1)-connected. That is, the fibrewise (−1)-truncation of Fr(E) over I is invertible over I. Fibrewise truncation is INIT with a sort over I. The iso-object over I is a finite limit of residuals: maps over I form the equaliser of `universe-cost.md` §3.2. Over a groupoid base every map is cocartesian, so the restriction to cocartesian maps that item (c) is about does not arise.

**Theorem A (classification).** Pullback of El_F gives a correspondence, up to invertible cells, between maps I → BAut(F) and families over I that are merely fibrewise isomorphic to F. The same holds for ∐ₖ BAut(Fₖ) and families equipped with a map I → K, merely fibrewise isomorphic to F at that index. For FinGrpd: maps I → FinGrpd correspond to finite-set families over I with a cardinality map I → ℕ.

The fibre condition is stated internally, through fibrewise truncation over I, and not through global points of I. So the theorem is the one that holds in every ∞-topos. There ∐ BΣₙ, as a colimit, is the stack of locally constant finite families.

### 1.3 Proof (sketch)

1. *Reduce to a 1-truncated I.* Set families descend uniquely along I → ‖I‖₁ (DESC-tr, n = 0). Maps into the 1-groupoid BAut(F) factor uniquely through ‖I‖₁ (the universal property of truncation).
2. *Forward direction.* f ↦ f^*El_F is a pullback. Its frame object is f^*EG, which is (−1)-connected because EG → BG is: BG is connected, with ‖b‖ surjective by INIT induction into a proposition.
3. *Lemma EX-G (effective groupoid quotients).* Let G act on a set P over I, and let Q := ‖colim_{Γ_G}[P]‖₁ be the quotient. Here colim_{Γ_G} is the colimit over BG's presentation context, built by BREP at Φ = X with the action as the diagram. Then for p, p′ in P, Hom_Q(qp, qp′) ≅ {g ∈ G : p·g = p′}.
   *Proof.* This is EX's proof (spec §9.5) with the equivalence relation replaced by the action graph:
   - DESC₀ glues the family over P × colim_{Γ_G}[P] whose fibre over (p, p′) is {g : p·g = p′}, with transport along the generator cells given by right multiplication. Every map into a groupoid is cocartesian (G0), so DESC₀ applies.
   - Its fibres are sets, so DESC-tr (n = 0) descends it to P × Q.
   - Encode: transport along a path qp ≅ qp′ gives an element of the fibre.
   - Decode: g ↦ the generator cell l(g) at p.
   - The two are inverse by DJ over a groupoid base. There every lax cell is invertible, so the P form of DJ holds and S58's open point does not arise (`dj-over-l.md` §0, "groupoid homs in C").
4. *Torsor ⇒ map.* Take E merely fibrewise isomorphic to F, and let P := Fr(E), a set over I with a free, transitive Aut(F)-action that is (−1)-connected over I. By EX-G, the canonical map c : Q → I has Q ×_I Q ≅ Q, so c is a monomorphism (fibres are propositions). It is (−1)-connected because P → I is and P → Q is surjective. A map that is both is invertible: its fibrewise truncation is itself and, by hypothesis, also I. The map Q → ‖colim_{Γ_G}[⊤]‖₁ = BAut(F) induced by P → ⊤ (INIT's universal property) gives f : I ≅ Q → BAut(F).
5. *f^*El_F ≅ E.* DESC-univ (base change along the cocartesian map f, μ = all) computes the total space of f^*El_F as the quotient of P × F by the diagonal action. By EX-G again that is E, through the evaluation P × F → E.
6. *Uniqueness.* If f^*El_F ≅ g^*El_F over I, the frame objects agree. Step 4 identifies I with the quotient of that one frame object, and f, g are both the induced map out of the quotient. So they agree up to an invertible cell by INIT's uniqueness (J2).
7. *Over K.* A map I → ∐ₖ BAut(Fₖ) gives I → K, so I ≅ ∐ₖ Iₖ by universality of coproducts over a set (Prop. U). Then apply steps 1–6 fibrewise.

*Status.* Sketch. Its inputs are DESC₀, DESC-tr, DESC-univ, Lemma G0, Prop. U, INIT with sorts over a base and with cell constructors, and DJ over groupoid bases. All are rules or derived results at sketch level or better (spec §9.2–§9.5). EX-G is new here, and its proof is EX's. Agda for EX-G would extend the open item F10f part 3 (Agda for the derivations from DESC).

### 1.4 What remains (a′)

F an n-type with n ≥ 1, so that Aut(F) is a higher group. Delooping an n-truncated group needs cell constructors up to dimension n + 2 for its coherence: a truncated bar construction, finite for each n. The proof of EX-G needs the matching higher encode–decode. Each fixed n looks like the same proof one level up. The general n is the question.

## 2. (b) Remarks for the owner of S64(b′)

`two-tier-redecisions.md` §1.5 leaves open (ii), DESC's gluing. One input for it is the semantic side, which is short:

- **Soundness of the dual rule.** In Cat_ω, the total dual (–)^∘ (reverse every dimension) satisfies (A ⊗ B)^∘ ≅ A^∘ ⊗ B^∘. That follows from Ara–Maltsiniotis's (A ⊗ B)^op ≅ B^op ⊗ A^op and (A ⊗ B)^co ≅ B^co ⊗ A^co. So Fun_lax(A^∘, B^∘) ≅ Fun_lax(A, B)^∘, and (–)^∘ is an isomorphism of Gray-enriched categories 𝒦 ≅ 𝒦^{hom-∘}. Any rule sound in 𝒦 therefore has its D_{2,3,…}-dual sound in 𝒦, and that includes DESC.
- **What follows.** DESC^∘ (gluing cartesian fibrations along colimits of the base) is sound, whether or not it turns out to be derivable. Over groupoid bases it is DESC itself, because cartesian = cocartesian there (G0 and its dual). That is all that §1 and §4 use.
- **Right fibrations.** For fibrations with groupoid fibres, the ∘-cartesian notion agrees with the op-cartesian one. Functors C^∘ → Grpd and C^op → Grpd both factor through the groupoidification of C's homs, and |A^∘| ≃ |A^co| ≃ |A|.

## 3. (c) The object of cocartesian maps

### 3.1 Two candidates

Let p : E → C and p′ : E′ → C be CF-L fibrations, and let Map_C(E, E′) be the object of maps over C (`universe-cost.md` §3.2). For a point i, the comparison κ_i : ℓ′ ∘ (i ↓ C) ⇒ [D¹, i] ∘ ℓ is the mate of the two adjunctions. As i varies it is one cell κ between two maps Map_C(E, E′) → (p ↓ C)\[D¹, E′], obtained by currying the generic i. The map i is cocartesian iff κ_i is `inv` (`dj-over-l.md` §9.3).

- **Map^{cc,ps}_C(E, E′)**: the pullback of κ, read as a map into the lax cotensor [⟦D¹⟧, –], along the marked cotensor [⟦D¹⟧^♮, –] → [⟦D¹⟧, –]. Equivalently, the pullback along the cotensor by the walking isomorphism J. Its points are the cocartesian maps. Its cells are the Gray cylinders whose square against κ is pseudo. This is a finite limit, so it is **derived**.
- **Map^{cc}_C(E, E′)**: the *full* sub-object of Map_C(E, E′) on the cocartesian maps, with every Gray cylinder over C as a cell. This is Gepner–Heine's Fun^{oplax,cocart}_S (arXiv:2608.02592 Cor. 1.8.4). It is what `dj-over-l.md` §9.3 recommends DESC_{k+1} be stated over.

### 3.2 They differ, and the marked limit gives only the pseudo one

The cells of [J, Y] restrict to pseudo squares: lax naturality at an invertible arrow is invertible. The full sub-object of [D¹, Y] on invertible arrows contains lax squares with non-invertible fillers. Agda (`Descent/FullSubInvArrows.agda`, no postulates):
- `Restrict.restrict-pseudo`: in every locally posetal antisymmetric 2-category Y, a lax transformation between functors J → Y restricts along u to a square with invertible filler;
- `full-has-lax`, `not-from-J`, `nu-ok`: in the walking 2-cell f ⇒ g : 0 → 1, the square (u, ū, Σ) = (f, g, 1₁ ∘ f ⇒ g ∘ 1₀) from 1₀ to 1₁ joins two invertible arrows, has a non-invertible filler, and is not the restriction of any 1-cell of [J, Y]. Lax naturality at u alone allows it (`nu-ok`); the cell at the inverse v excludes it. One orientation is used throughout the module, the naturality orientation of lax transformations.

So in two-tier L, as in uniform L, the marked limit is Map^{cc,ps}. Under P the two coincide.

**Is the full one a limit at all?** It is a sub-object cut out by a property of points. Maps W → Map^{cc} are maps W → Map whose κ is `inv` after whiskering by every point of W. By an argument not checked in Agda: every invertible arrow is isomorphic, by pseudo squares, to an identity, so the full sub-object of [D¹, Y] on invertible arrows is equivalent to the "icon" object (pairs of maps that agree on objects, with a lax transformation whose components are identities). Its universal property mentions the points of W, which no kernel limit does. *Update 2026-12-16:* no kernel limit gives it (`full-subobjects.md` §1, Theorem 1, Agda-checked). The outbox prompt was withdrawn unsent. For context, Lack–Shulman's enhanced 2-categories (arXiv:1104.2111) treat limits that respect a tight/loose distinction among morphisms. That is the shape of chapter 6's marking, but they do not address full sub-objects on a property of points.

### 3.3 Candidate former (LIM-pt)

The candidate is a third marking flavour on chapter 6's partially lax limits. A positive-dimensional diagram variable may be marked `pt`. A cone then has its cell at that variable `inv` *after whiskering by each point of the apex*, and cone morphisms are unrestricted:

```
(LIM-pt)   Γ, w : ⊤ → W ⊢ (q_v ∘ w) inv     for each `pt`-marked v
           ⟹  the cone factors through lim^{pt}_Γ[γ]
```

The premise binds a generic point. That is a hypothetical judgment in an extended context, the same kind of binder as BREP's. Then [⟦D¹⟧^{pt}, Y] is the full sub-object of invertible arrows, and Map^{cc} := Map ×_{[D¹, –]} [D¹^{pt}, –].

- *Soundness in Cat_ω (sketch).* Full sub-ω-categories exist. Points of W ⊗ Dᵏ are pairs of a point of W and a vertex of Dᵏ, so the universal property holds at every level through the cotensor [Dᵏ, –]. That makes the result full on cells.
- *§0.2 check.* It is a comprehension of a fixed judgment (`inv` at points). It gives no object whose points are judgments or objects, so it is not a classifier. It has the same character as the marked residual A\ᵐC, which also restricts by marks (spec §8.2). The difference is that it restricts points only.
- *Update 2026-12-16.* S64(c′) is answered negatively, so a former is needed for the object. It is written up in its general form FULL-inv in `full-subobjects.md` §2. In the meantime, everything chapter 9 does with maps of fibrations uses either groupoid bases, where Map^{cc} = Map, or the cocartesian-map subcontext as a context rather than as an object (DESC_{k+1}, `dj-over-l.md` §9.3 recommendation). Neither needs the object.

### 3.4 Where it does not matter

- Over a groupoid base, every map is cocartesian, so Map^{cc} = Map^{cc,ps} = Map_C. Every lax cell into a groupoid is invertible.
- Between right fibrations (groupoid fibres), every arrow of the total space is (co)cartesian, so every map over C preserves them. Map_C is again the answer. That is the case §4 uses.

## 4. (d) Density

**Theorem D (density, fibrational form; sketch).** Let q : E → C be a right fibration: the D_{2,3,…}-dual of CF-L (§2, `two-tier-redecisions.md` §1.5), with groupoid fibres. Let (C ↓ E)^♮ := C ×_C [⟦D¹⟧, C]^♮ ×_C E be the marked comma, whose points are (c, x, f : c → q x) and whose cells are pseudo squares. Let t : (C ↓ E)^♮ → E be the cartesian transport (c, x, f) ↦ f^*x, and s : E → (C ↓ E)^♮ the section y ↦ (q y, y, 1). Then:
1. s ⊣ t with invertible unit. The adjunction is pseudo (marked unit and counit), because the factorisation through cartesian lifts is against pseudo squares, the dual of CF-L's (♮) clause.
2. Hence t is the localisation of (C ↓ E)^♮ at W, the arrows t inverts: E ≃ Loc_W((C ↓ E)^♮) over C. Proof: a map g inverting W gives g ≅ g s t through the counit, whose components lie in W, and whose naturality cells are invertible because the adjunction is marked. Uniqueness comes from INIT's universal property of the localisation (spec §7.3). This is §9.7's "colimit indexed by an object, as a comma followed by a localisation", applied to the diagram x ↦ C ↓ q x of representables over the category of elements E. So **E is the colimit of the representables over its category of elements.**
3. *Hom-object form.* For any right fibration F → C, Map_C(E, F) ≅ Sect_E(q^*F), the object of sections over E of the pullback. Both sides are finite limits. By (2), maps over C out of E are maps out of (C ↓ E)^♮ inverting W. By contravariant DJ (the dual of DJ_L) applied fibrewise to the representables C ↓ q x, those are sections of q^*F. By §3.4, Map_C is already the object of cartesian maps here.

*Why the marked comma.* With the lax comma C ↓ E, the adjunction s ⊣ t would be lax. Its counit components would be invertible, but its naturality cells would not, so g ≅ g s t would fail to be an invertible cell. This is the same failure as `dj-over-l.md` §2, and the same repair.

**Open (d′).** Colimits in Fib(C) of diagrams of fibrations with category fibres: show that the localised total space (§9.7 over C) is again a (co)cartesian fibration, and that it has the universal property among cocartesian maps. Theorem D avoids this because its colimit is E, already known to be a fibration. Semantically it holds by straightening (colimits in Fun(C, Cat_ω) are pointwise). In the kernel, the likely route is DESC-univ plus (c)'s object. Owner: unowned, thread requested.

## 5. (e) (REC-core) over INIT set bases

Recall (`universe-cost.md` §2.2): from A : ⋆ and X : ⋆ ⊢ G(X) : ⋆ of any variance, get E → ℕ with E₀ ≅ A and E_{n+1} ≅ G(E_n) fibrewise, unique up to invertible cell over ℕ. The fibrewise form of the step is: suc^*E ≅ G_ℕ(E), where G_ℕ is G computed in the slice over the set ℕ.

**General form.** Let W be an INIT set with finitary constructors c : X^{k_c} × P_c → X, each with a parameter set P_c, so that W is a set (by `trunc 0`). For each c let G_c(Y₁, …, Y_{k_c}) be an object expression over P_c in k_c object variables. A solution is E → W with E_{c(w⃗, a)} ≅ G_c(E_{w₁}, …, E_{w_k})(a).

**Soundness in Cat_ω (sketch).**
- Every former of chapters 6–9 is characterised by a universal property up to invertible cells, so each object expression acts on equivalences. Concretely: an equivalence of inputs gives an equivalence of outputs, contravariant positions using the inverse, compatibly with composition up to invertible cells.
- Define the fibres by well-founded recursion on W in the metatheory. W is a set whose elements are uniquely constructor applications (Lambek; W is a set).
- Take E := ∐_{w ∈ W} E_w. Over a set, families are coproducts of fibres (Prop. U), so the fibre equations hold.
- Uniqueness: two solutions are fibrewise equivalent by the same recursion, using the action of G_c on the inductively given equivalences. The coproduct assembles these into one equivalence over W.
- Infinitary arities (constructors with a set B of recursive arguments) need G_c to take a family over B instead of k variables. The recursion is the same.
- Two-tier L changes nothing, since Cat_ω is the model either way.

**Uniqueness inside the kernel (reduction).** Let E, E′ be two solutions over ℕ. The fibrewise iso-object Iso_ℕ(E, E′) → ℕ is (e1) below. A section of it over ℕ is built by ℕ-induction (INIT's dependent eliminator), with step Iso(E_n, E′_n) → Iso(G(E_n), G(E′_n)) → Iso(E_{n+1}, E′_{n+1}). That step is (e2): the internal action of the object expression G on iso-objects. For example, G(X) = X\X acts by φ ↦ (ψ ↦ φ ; ψ ; φ⁻¹), using the inverse that is part of the Iso data.
- (e1) Iso-objects over a set base: the family n ↦ Iso(E_n, E′_n) as one object over ℕ. This needs fibrewise residuals over a set (local cartesian closure over sets), which are not yet derived. It is the same input `truncation-descent-r2` needs for TD(n).
- (e2) Internal equivalence invariance: for every object expression G(X), a map Iso(X, X′) → Iso(G X, G X′), by induction on formers. Limits, residuals and positive μ look routine; DESC's glue needs its descent data transported.

**Existence (e3).** Is the existence clause derivable from INIT, DESC and the other rules? `universe-cost.md` §2.2 argues no: it is not an INIT instance, and DESC needs a finite colimit presentation of the base. That argument shows only that the known routes fail, so it is not a proof. A proof needs a model of the kernel in which a contravariant tower has no total family. Every model the project uses (Cat_ω, oriented (∞,ω)-categories) satisfies (REC-core), so the countermodel would have to be new. Standard 1 applies: this is analysed, not dismissed, and since no development needs a contravariant tower, (e1)–(e3) are listed as open with no urgency attached.

## 6. Open items and owners

| Item | Content | Owner |
|---|---|---|
| S64(a′) | Theorem A for F an n-type with n ≥ 1. **2026-12-16:** reduced for every n to a univalent F-family, constructed by the finite join construction modulo (J1), (J2) (`universe-classifiers-higher.md` §1) | answered `universe-free-deloopings` (2026-12-22); (J1)/(J2) in-house: unowned, thread requested |
| S64(a-agda) | Agda for EX-G in a 1-truncated model. **Done 2026-12-16** (`Descent/EffectiveGroupoidQuotient`, honesty review passed); Theorem A's steps 4–7 over a base not encoded | closed (thread "Extend classifiers and fibration colimits") |
| S64(b′) | duality for chapters 6–9 (§2 adds the soundness of DESC^∘) | thread "Revisit decisions forced by uniform L" |
| S64(c′) | is the full sub-object of invertible arrows of the lax arrow object a (partially lax, marked) limit? If not, propose (LIM-pt) | **closed 2026-12-16: no** (`full-subobjects.md` §1, Agda-checked); (LIM-pt) written up as FULL-inv (§2); adoption is S64(c″) |
| S64(d′) | colimits in Fib(C) with category fibres. **2026-12-16:** closed over groupoid bases; general C reduced to the fibrewise localisation lemma (H) (`universe-classifiers-higher.md` §2); (H) reopened 2026-12-22 at CF-hom (§11 there), then closed 2026-12-22 by adopting (LOC-fib) (§14 there) | thread "Extend classifiers and fibration colimits" |
| S64(e1)–(e3) | (REC-core) uniqueness lemmas and the non-derivability of existence | **closed 2026-12-16** (`full-subobjects.md` §3–§6): uniqueness derived, existence independent |
