# Is (DESC-univ) derivable? C2 over ⟦D¹⟧ from the kernel's rules

*2026-12-23, thread "Extend classifiers and fibration colimits". Ledger E32 (3), (8), S59. By hand, at argument level, **unchecked**. Asked by the coordinator after the check of `lemma-l-all-dimensions.md` (check P4). The goal was to derive C2(⟦D¹⟧) over an arbitrary base from the rules, or to give a model that separates it from them.*

## 0. Result

- **The derivation reduces to one statement, and I have not derived it.** In rule set A of `kernel-shortcuts.md` §4 (descent for all maps at μ = all, no (DESC-univ)), (DESC-univ) at every index dimension follows from C2(⟦D¹⟧) over a *variable* base B. This uses the induction of check P3: globes as pushouts, with (DESC-univ) at index dimension ≤ 1 derived by §3 there. C2(⟦D¹⟧) over a variable B is equivalent to **all-map descent at the one-arrow lax colimit B ⊗ ⟦D¹⟧ of 1_B, with Gray comparisons that invert the vertical mixed cells** (§1).
- **No present rule gives maps out of a glued total space at a partial μ** into a target that is not a fibration over the base. That is the obstacle (§2). All-map descent is a rule only at μ = all. At the lax cylinder the only map principle is (DESC_{k+1}) for cocartesian θ, and a map of total spaces into Z is not of that form.
- **No separating model has been found.** The candidate structure is in §3.
- **Outbox:** `conjectures/answered/universality-from-descent-prompt-2026-12-23.md` asks the general question: does universality of the lax cylinder along fibrations follow from descent axioms that compute only maps over the base, or is there a model in which it fails? The in-house attempt continues.

So the decision of `kernel-shortcuts.md` §4 stands: **B is the rule set to adopt, with (DESC-univ) primitive.** A would drop (DESC-univ) only if the outbox question is answered positively.

## 1. The reduction

Let p : E → B be cocartesian, with B a variable, and put P := (B ⊗ ⟦D¹⟧) ×_B E.
- *By DESC₀ at the one-arrow lax colimit of 1_B*, P is the glued fibration of (E, E, 1_E).
- *C2(⟦D¹⟧)* says that maps P → Z are the maps E ⊗ ⟦D¹⟧ → Z that invert the vertical mixed cells w ⊗ i.
- *Read through the gluing*, a map P → Z is a map of total spaces over B ⊗ ⟦D¹⟧ into the trivial fibration (B ⊗ ⟦D¹⟧) × Z. Its restriction to the pieces is two maps E → Z with a Gray comparison E ⊗ ⟦D¹⟧ → Z.
- So C2(⟦D¹⟧) over B is exactly all-map descent at that colimit, with Gray comparisons restricted to those that invert the vertical mixed cells.

Without the restriction the statement is false: the universal Gray cocone of 1_I over D¹ (spec §9.2, `dj-over-l.md` §11.4). With the restriction it is true in C and D, by `lemma-l-all-dimensions.md`.

*Why the base cannot be reduced to globes in the kernel.* The model proof of C2(⟦D¹⟧) (§16.5 of `dj-over-l.md`) writes B as a colimit of globes and uses exponentiability. A variable B has no such presentation in the kernel, since index contexts are finite and B is not a colimit term. So a derivation has to be uniform in B, and must use only fibration structure, transport and descent.

## 2. What the rules give, and where they stop

- *(DESC_{k+1}) at the lax cylinder:* cells between cocartesian maps of fibrations, with comparisons `inv` along the unmarked variable. A map P → (B ⊗ ⟦D¹⟧) × Z is cocartesian only if it inverts everything over the cylinder direction. So this gives the maps that factor through E × ⟦D¹⟧ → E, and not all of them.
- *All-map descent at μ = all (form A):* B ⊗ ⟦D¹⟧ is not a pseudo colimit, so it does not apply. Writing B ⊗ ⟦D¹⟧ as a pseudo pushout of pieces needs pieces of the form B ⊗ (something), and that is the same problem one dimension down.
- *(FIB-tr) and (tr-lift):* they compute maps *into* c₁*E over B, not maps out of a total space.
- *(LOC-fib), derived from (DESC-univ)^− at index dimension 0* (`localisation-from-descent.md`): it localises a fibration at vertical arrows. E ⊗ ⟦D¹⟧ → B ⊗ ⟦D¹⟧ is not a fibration (§16.5). Its free fibration Env(E ⊗ ⟦D¹⟧) is one, and its localisation at the arrows that the comparison to P inverts is P, by (LOC-fib) (c) fibrewise. But maps out of Env(E ⊗ ⟦D¹⟧) that invert those arrows are not, by any rule, the maps out of E ⊗ ⟦D¹⟧ that invert V. Extending g : E ⊗ ⟦D¹⟧ → Z to Env needs a value at (x, f), which is transport of x along f in a target that has none.
- *(C1′):* the case B = ⊤. It is a primitive (witness `const`), so C2(⟦D¹⟧) over ⊤ holds.

The pattern is the same each time: the rules compute maps over a base into fibrations, and C2 is about maps out of a total space into an arbitrary object. Exponentiability is the principle that converts one into the other.

## 3. A candidate for a separating model

A model would satisfy every rule of A and fail C2(⟦D¹⟧) at some B. A natural candidate keeps the ambient and changes the class of fibrations to a smaller class 𝔉 that is closed under the formers and satisfies descent along pseudo colimits, but whose members over B ⊗ ⟦D¹⟧ are not all exponentiable. Base change along a non-exponentiable map does not preserve colimits, so C2 could fail there. Two things block this as it stands.
- (CF-1)–(CF-wh) fix the class as Gepner–Heine's cocartesian fibrations, which are all exponentiable (GHC Thm 4.7.3).
- The kernel's fibration types are defined by their clauses, not chosen.

So a separating model has to change the ambient, for instance a non-complete or non-presentable one where exponentiability of cocartesian fibrations fails. Whether such an ambient can satisfy the rest of the kernel is the content of the outbox question.

## 4. Items

| Item | Owner |
|---|---|
| The outbox question (`conjectures/answered/universality-from-descent-prompt-2026-12-23.md`), to send | Anthony |
| In-house attempt: a uniform derivation, or a separating ambient (§3) | this thread |
| Rule set: adopt B with (DESC-univ) primitive. The check of §4.1 passed (spec §9.2) | "Rewrite the kernel summary sheet" |

## 5. Finite bases from descent alone (2026-12-23, after the cold read of the outbox prompt)

All-map descent at μ = all, applied to maps E → Z × S over S, gives that base change along a cocartesian fibration preserves every *finite* pseudo colimit. Here "finite" means of index dimension ≤ 1, the colimits of 𝒜 as an (∞,1)-category. This is §3 of `kernel-shortcuts.md` at index dimension ≤ 1. So for a base that is a finite colimit term, the reduction of `dj-over-l.md` §16.5 runs inside the kernel.
- *Finite B reduces to globes.* Write B as a finite cellular colimit of globes. C2(⟦D¹⟧) over B follows from C2(⟦D¹⟧) over each Dᵏ, by steps 1–3 of §16.5 with G1 of its check.
- *Globes reduce to cylinders.* Dᵏ⁺¹ is the pushout of Dᵏ ⊗ I ← Dᵏ ⊗ ∂I → ∂I, which is a finite colimit. So C2 over Dᵏ⁺¹ follows from C2 over Dᵏ ⊗ I. Iterating, everything reduces to C2 over the Gray cubes ◻ⁿ.
- *The base case B = I is within reach.* Fibrations over I are cartesian collages (X₀ × I) ⊔_{X₀ × {1}} X₁ (`dj-over-l.md` §15, in house). Base change preserves that pushout. So P = (X₀ × (I ⊗ I)) ⊔ (X₁ × I), while E ⊗ I = ((X₀ × I) ⊗ I) ⊔ (X₁ ⊗ I). C2 over I is then (X₀ × I) ⊗ I [A-mixed⁻¹] ≃ X₀ × (I ⊗ I). That is Loubaton Prop. 3.1.3.2 at K = [1], and `dj-over-l.md` §16.6 sketches it from (C1′) modulo (L-inv).
- *Higher cubes* need the total-space formula over ◻ⁿ (the cone collage, G3 of the §16.5 check), which S59 records as reducing to the cosieve-pushout hom lemma. That lemma is not derivable from the present rules.

**What remains for the kernel.** A *variable* base B has no presentation by globes in the kernel. So even with all finite cases derived, C2 over a variable B needs a principle that is uniform in B. The outbox question (revised after the cold read) asks this in general, with the finite case as its fallback.

## 6. B = I, the cubes, and whether (ind) gives the uniform principle (2026-12-23)

### 6.1 C2 over I (argued, in house)

Let p : E → I be cocartesian, with fibres X₀ and X₁ and transport t : X₀ → X₁.
1. *Total space.* E ≃ (X₀ × I) ⊔_{X₀ × {1}} X₁, glued along t (`dj-over-l.md` §15, G-tot over ⟦D¹⟧).
2. *P.* Base change along the projection I ⊗ I → I preserves this pushout (§5, finite descent). Its pieces are X₀ × (I ⊗ I) and X₁ × ({1} ⊗ I) = X₁ × I. So P = (X₀ × (I ⊗ I)) ⊔_{X₀ × I} (X₁ × I).
3. *E ⊗ I.* – ⊗ I preserves pushouts, so E ⊗ I = ((X₀ × I) ⊗ I) ⊔_{X₀ ⊗ I} (X₁ ⊗ I).
4. *Vertical mixed cells.* E's fibres are E_0 = X₀ × {0} and E_1 = X₁, with X₀ × {1} mapping into E_1 by t. So the vertical mixed cells are generated by:
   - the cells (α, k) ⊗ i of (X₀ × I) ⊗ I, with α positive and k ∈ {0, 1};
   - the cells β ⊗ i of X₁ ⊗ I.

   The first family is exactly the set I₂ of (P-cart) at A = X₀ and K = W = I (`dj-over-l.md` §16.6). The gluing map (X₀ × {1}) ⊗ I sends α ⊗ i to (α, 1) ⊗ i ∈ I₂, and t ⊗ I sends α ⊗ i to the vertical cell t(α) ⊗ i.
5. *Localise piecewise.* Localisation is a pushout, so the localisation of a pushout at a union of sets is the pushout of the localisations.
   - (P-cart) gives (X₀ × I) ⊗ I [I₂⁻¹] ≃ X₀ × (I ⊗ I).
   - (C1′) gives X₁ ⊗ I [mixed⁻¹] ≃ X₁ × I and X₀ ⊗ I [mixed⁻¹] ≃ X₀ × I.

   The result is P from step 2, and the induced map is κ. ∎

*Uses:* §15 (in house); (P-cart), which needs the reduction to globes (H1) only for K and W, both I here, so it is uniform in the variable objects X₀ and X₁; (L-inv) (§16.8, modulo Lemma A for Dʲ, same proof); (C1′); finite descent. Nothing about the fibres is assumed, so this covers (∞,ω)-categorical fibres and supersedes the (∞,1) bimodule case.

### 6.2 Higher cubes: where the cone collage stands

Dᵏ = (Dᵏ⁻¹ ⊗ I) ⊔_{Dᵏ⁻¹ ⊗ ∂I} ∂I. By pseudo descent, a fibration over Dᵏ is a fibration over Dᵏ⁻¹ ⊗ I whose two ends are constant, Xᵢ × Dᵏ⁻¹. By Axiom 3 it is a triple (X₀ × Dᵏ⁻¹, X₁ × Dᵏ⁻¹, t), with t : X₀ × Dᵏ⁻¹ → X₁ a family. Pushing the candidate C := (X₀ × (Dᵏ⁻¹ ⊗ I)) ⊔_{X₀ × Dᵏ⁻¹} (X₁ × Dᵏ⁻¹) out along the collapse of the ends gives Cone(t) of §16.9. Here the cone is (Dᵏ⁻¹ ⊗ I) ⊔_{Dᵏ⁻¹ ⊗ {0}} ⊤ with the Gray orientation ∂(w ⊗ i) = ∂w ⊗ i + (−1)ᵏ(w ⊗ 1 − w ⊗ 0), which is Loubaton's ⊤ ⋆^co Dᵏ⁻¹ = (⊤ ⋆ (Dᵏ⁻¹)^co)^co, not the ordinary join. *Checked against the second cold read (2026-12-23):* this note uses no density of globes (§5 only uses finite cellular colimits), and `lemma-l-all-dimensions.md` Step 4 uses density of *cubes* (Campion), which holds. Neither note states the mixed-cell orientation anywhere else. So **the cone collage over Dᵏ is the constant-ends case of G-tot over a cylinder B ⊗ I with B = Dᵏ⁻¹**. This is a correct reduction, and it replaces the circular step 4 of §16.9: no collage over the cone is needed.

What is still missing is G-tot over B ⊗ I for constant ends. The map C → E exists: on X₀ × (B ⊗ I) it is cocartesian transport of the constant section along the cylinder, using lifts against B ⊗ {0} → B ⊗ I, which (FIB-tr) gives; on X₁ × B it is the inclusion of the end. Both have fibres X₀ and X₁. To conclude C ≃ E we need C → B ⊗ I to be cocartesian, or C's homs, and that is the cosieve-pushout hom lemma (S59) in the case of a product cosieve X₀ × B × {1} ↪ X₀ × (B ⊗ I). Axiom 3 describes Fib_cc(B ⊗ I) but not total spaces, and pseudo descent does not apply, because the base pushout B ⊗ I ⊔_B B identifies the end along a map, not an equivalence. **Status:** reduced to one lemma. The cubes then follow by §5.

### 6.3 Does (ind) give induction on the base?

**No.** (ind) eliminates ≡, the type of coherent invertible cells c : a ≡ b, out of the contractible pair (b, c). It is J for equivalences. What it gives here:
- C2 transports along an equivalence of bases B ≡ B′ and along an equivalence of fibrations, with their Cocart evidence moved by the §3.1 clause of `kernel-without-marks-rules.md`;
- for a fixed base, C2 needs to be checked at one Cocart element only (fibration types are properties).

It gives no elimination of a variable object B into its cells. No kernel rule does: objects are eliminated only through universal properties (INIT, colimit terms) and the formers. So for a base that is a colimit *term*, C2 follows by §5 and §6.1–6.2. A variable B stays out of reach. The other uniform route I tried restates C2 rather than proving it. Transposing through Π_p, C2 says that Π_p carries Z's fibrewise-pseudo lax arrows to fibrewise lax arrows of Π_p Z over B. That is equivalent, but it is the same statement.

So the uniform principle would be a rule of a new kind: cellular induction on objects. It does not fit the aesthetic (it is an elimination for the ambient, not for a type of the kernel). The cleaner options are (a) keep (DESC-univ) primitive, as set B does, or (b) a C2 rule stated over a variable base. Option (a) is what is adopted. The outbox question decides whether (b) can be derived from axioms stated without the kernel.

### 6.4 The product-cosieve hom lemma (attempt, 2026-12-23)

**Target.** Let K = Dᵏ⁻¹ and t : X₀ × K → X₁. Then Cone(t) = (X₀ × (⊤ ⋆^co K)) ⊔_{X₀ × K} X₁ → Dᵏ is cocartesian, with fibres X₀ and X₁ and transport t. Equivalently, by §6.2, the same holds for the constant-ends cylinder collage over K ⊗ I. With §6.1 and §5 this would give C2 over every finite base.

**First, a dead end: the reduction goes round in a circle.** Cut Dᵏ⁻¹ ⊗ I into its top cell Dᵏ and the lower cylinders ∂Dᵏ⁻¹ ⊗ I ∪ Dᵏ⁻¹ ⊗ ∂I. Base change preserves this finite pushout (§5), so the total space over Dᵏ⁻¹ ⊗ I is the pushout of the total spaces over the pieces. The lower pieces are covered by induction. The top piece, though, is Dᵏ, which is the case we started from. So the lemma has to be proved over Dᵏ directly.

**Reduction over Dᵏ.** By the representables and freeness of §16.9 (steps 1–3, which are not circular), the only thing left to prove is that Cone(t) has the homs of the fibration. Those homs are:
- between objects over the same end, the products of the fibre homs with the base homs, which is clear for the two pieces;
- from (e, apex) to x₁, the Grothendieck construction over K of δ ↦ X₁(t(e, δ), x₁), which is H3's comma K ×_{X₁} X₁/x₁.

For the pushout along the cosieve X₀ × K ↪ X₀ × (⊤ ⋆^co K) this needs two things.
- **(i) Collage homs.** A pushout A ⊔_{A₁} Y along a cosieve A₁ ⊂ A is the collage of the bimodule M(a, y) = ∫^{a₁ ∈ A₁} A(a, a₁) × Y(f a₁, y). This is an enriched coend in Cat_ω with ×, and there are no other new homs. This is the general cosieve-pushout hom lemma (S59) at a product cosieve.
- **(ii) Lax co-Yoneda.** Here A(⟨e, apex⟩, ⟨e′, δ⟩) = X₀(e, e′) × W(δ), where W := Hom_{⊤ ⋆^co K}(apex, –)|_K. The variable e′ collapses by ordinary enriched Yoneda. What is left is ∫^δ W(δ) × X₁(t(e, δ), x₁). W is not representable: at K = D¹ it is pt → D¹, while K(s, –) is constant pt. Instead W is the weight for lax colimits over K, because ⊤ ⋆^co K is the lax cone. So the coend is the lax colimit of the presheaf, which is its Grothendieck construction. In the model this is the identification of lax colimits with unstraightening (Gepner–Heine, arXiv:2608.02592, §2.3). In the kernel it is a definition: (FIB-tr) and the lax cotensor give the lax weight.

**Status.**
- (ii) holds in house given (i).
- (i) holds in the model, by the collage description of pushouts along cosieves (Loubaton arXiv:2406.05425 §4.2, as used in Ex. 4.2.3.12).
- (i) is **not derivable** from the present kernel rules. No rule computes the homs of a pushout term. Colimit terms have only their universal property for maps *out*. This is the same obstruction as in §2, maps out of a glued total space, now seen on homs.

So the finite case closes in house exactly when the kernel gets a collage-hom rule for pushouts along cosieves. Without that, finite bases stay with the outbox question (its Q3).

**Possible rule (CS-hom).** For a pushout term along a cosieve, the hom from a to y is the coend term, as a cell-level comparison that is `inv`. It is a computation rule for one colimit shape, like (A1) and (C1′). Whether it fits the aesthetic, and whether it can be derived from (DESC₀) applied to the hom fibration (Lemma A over the collage), is the next step here.

## 7. (CS-hom) from (DESC₀) on the hom fibration, and (CS-hom) against (DESC-univ) (2026-12-23)

**Setting.** C = A ⊔_{A₁} Y, where j : A₁ ↪ A is a cosieve, f : A₁ → Y is a map, and a is an object of A outside A₁. (CS-hom) says that Hom_C(a, y) is the coend M(a, y) = ∫^{a₁} A(a, a₁) × Y(f a₁, y).

### 7.1 The derivation attempt

1. *The hom fibration is free.* By DJ_L, Hom_C(a, –) is the fibre family of H := a ↓ C → C, which is the free cocartesian fibration on a: Fib_C(H, Q) ≃ Q_a.
2. *Descent.* All-map (DESC₀) over the pushout gives Fib(C) ≃ Fib(A) ×_{Fib(A₁)} Fib(Y). So H corresponds to the free object on a in that pullback of categories.
3. *Its Y-component.* Put f_! := the left adjoint of f* on fibrations. In the kernel it is the free fibration on the map, Z ×_Y (Y ↓), localised at the cocartesian cells of Z. Its fibre at y *is* the coend M(a, y), read as a localised Grothendieck construction. The free object of step 2, if it exists, is (H_A, f_! j*(a ↓ A), φ), where H_A is a ↓ A on A ∖ A₁ and f* f_! j*(a ↓ A) on A₁, with the unit as the transport between them. Maps out of this triple are points of Q_A at a: the A₁-part is forced by the Y-part, and the Y-part by adjunction. So H|_Y ≃ f_! j*(a ↓ A), which is (CS-hom).
4. *The gap: does H_A exist?* H_A is a fibration over A glued along the base cosieve A₁. Concretely, it is the pushout a ↓ A ⊔_{j_! j*(a ↓ A)} j_! f* f_! j*(a ↓ A). Showing that this is a fibration over A is the same cosieve-gluing problem, one level down. What would settle it is **(LD-cos), lax descent along a cosieve**: Fib(A) ≃ {(F₀ over A ∖ A₁, F₁ over A₁, a transport along the bimodule A(–, –)|_{(A∖A₁) × A₁})}. Axiom 3 of the outbox prompt is the case A = B ⊗ I. In the kernel, (DESC_{k+1}) gives (LD-cos) only when the collage A is a lax colimit, that is, when the bimodule is representable in the cocartesian direction. For the product cosieve X₀ × K ⊂ X₀ × (⊤ ⋆^co K) of §6.4, the bimodule is X₀(e, e′) × W(δ) with W the lax weight. That collage is the *cartesian* collage of K → ⊤. So (LD-cos) there would come from (DESC_{k+1}) at sign −, combined with the sign + structure along X₀. I have not written that combination, so it is not checked.

**Status.** (CS-hom) is derived from DJ_L, all-map (DESC₀) and f_!, *given* (LD-cos) for A. That moves the problem rather than removing it: from homs of a pushout of total spaces to fibrations over a base glued along a cosieve. For the product cosieve, (LD-cos) might come from (DESC_{k+1})^− over the cartesian cone. That is the next step, and it is argued nowhere yet.

### 7.2 Comparison with (DESC-univ)

- **(CS-hom) ⇒ (DESC-univ): no, as far as the reductions go.** (CS-hom) gives the cone collage (§6.4), hence C2 over every base that is a finite colimit term (§§5, 6.1, 6.2). (DESC-univ) at index dimension ≥ 2 needs C2 over the *variable* objects γ(x) of the index diagram (§1), and (CS-hom) says nothing about a variable base. One more route was tried: (CS-hom) for the cosieve B ⊗ {1} ⊂ B ⊗ I with B variable gives G-tot over every cylinder. But C2 is about maps out of P = (B ⊗ I) ×_B E, whose triple is (E, E, 1). G-tot only returns P = P for it. The §6.1 argument needs a collage presentation of E over B, which a variable B lacks.
- **(DESC-univ) ⇒ (CS-hom): not shown either.** (DESC-univ) computes the total space of a glued fibration as the colimit of its restrictions. (CS-hom) needs a fibration over a base glued along a cosieve, which is (LD-cos), and (DESC-univ) does not produce one. Both directions meet at (LD-cos).
- **Is (CS-hom) a narrower primitive?** It is narrower in shape, since it is one colimit shape with a computation as an `inv` comparison, like (A1) and (C1′). But it is **not a replacement**. Without a variable-base principle, (DESC-univ) at index dimension ≥ 2 still needs C2 over variable objects. Adding (CS-hom) would close the finite-term cases while keeping (DESC-univ), which is one more rule, not one fewer. So set B with (DESC-univ) primitive stays the better kernel.

  (CS-hom) would be worth adopting only if it also gave C2 over a variable base. The outbox question asks for exactly that uniform principle (Q1, Q2).
- **Smallest common primitive.** (LD-cos) implies (CS-hom) (§7.1). It also generalises Axiom 3, which is the cylinder case of the outbox prompt. Whether (LD-cos) implies C2 over a variable base is the same open question in another form. If it did, (LD-cos), lax descent along cosieves, would be a primitive closer in style to the existing descent rules than (DESC-univ), and might replace it.
