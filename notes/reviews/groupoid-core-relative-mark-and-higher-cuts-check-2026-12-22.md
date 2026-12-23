# Check: the relative mark on t, and the higher cuts of the low cores

*2026-12-22, thread "Check the strict inner interchange proof", at the coordinator's request. The objects are `groupoid-core.md` §1.18 (PR 2071), and the corrected higher-cut sketch in `conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md` (PR 2076). By hand, argument level. §§4–6 are new.*

> **Second reading 2026-12-22** (`groupoid-core-higher-cuts-second-reading-2026-12-22.md`): §§4–6 are correct, given DESC^∘. Two repairs of wording: in §§6.1–6.2 the test on a cover must include the hypothesis (R1), and h is restricted to stage points first (R2). §2's repair is correct; the one by L₁(1_T) is the one to keep.

## 1. Verdict

| Object | Verdict |
|---|---|
| Relative mark on t, typing and coverage | **Correct.** The two cases are the (GLB-Σ) parameters, and they are enough. |
| Relative mark on t, case 1 | **Gap, repaired (§2).** The inverse crossing starts at a point that is not a stage point, so h_{XT}⁻¹ does not apply to it. Case 2 uses case 1 and is correct after the repair. |
| Table of kernel rules for cut one | The rules named are right. Three entries are missing or incomplete (§3). |
| Higher cuts, encode–decode | **Correct with the offsets of PR 2076,** and it holds with the whole stage as source (§4). §1.18 still has the uncorrected version. |
| Higher cuts, base change (iii) | **Proved [sketch],** for every shape and every graded sequence, from the inputs already used at cut one (§5.1). |
| Higher cuts, the comparisons | **[sketch] (b) holds for every graded sequence, and all comparisons for the term T hold at every cut d ≥ 2,** if items 7 and 8 are also granted for cartesian fibrations (§§5–6). |

So the request's main question appears to be answered. What stays open is (a) for general sequences, and the k-cores.

## 2. The relative mark on t

**Typing.** (GRPD-intro-rel) at p := t, k := 1 asks for inverse data for α in the telescope (α, β, γ). T and Y do not mention the parameter. By (GLB-Σ) the parameter ranges over U and U ⊗ ΣA, with U `grpd_1` and A generic. These contain every globe, and A := 𝔻_m gives the (GLB) form by one case split on ℕ. So the generic premise is covered. (The parameter is called X in the rule and in §1.18, where X is also the stage object. Rename one of them.)

**Case 1, the gap.** α : f ⇒ g is a U-family of arrows of T. §1.18 composes α with e : q x ⇒ f, and then takes h_{XT}⁻¹ of the inverse crossing "from g to q x". But h_{XT} compares arrows whose *source* is a stage point, and g is not one.

*The listed inputs do not suffice.* Take Y = X = ⊤, T = D¹ and q = 0.
- D(q, 1_T) = 0 ↓ D¹ ≃ D¹ and D^e(a, t) = X × T = D¹, so h_{XT} is an equivalence.
- Every point of Y is hit by X.
- The arrow 0 → 1 lies over an identity and is not invertible.

So the proof has to use that T is Q(X).

*Repair.* What is needed is:

> (E) for z : U → T and x : U → X with c : a x ≅ t z, the lift e : q x ⇒ z of c is `inv`.

1. *Stage targets.* An arrow q x ⇒ q y over an `inv` crossing is `inv`: here the inverse crossing does start at a stage point, and h_{XT} reflects the two inverse laws.
2. *A point of T.* For a point variable z : ⊤ → T, SUB-uni puts t z through Core(Y), the evaluation gives x_z, and h_{XT}⁻¹ gives e_z : q x_z ⇒ z. Let F := Full(T; z. e_z inv).
3. *F is all of T.* q factors through F by 1. The cocone path lifts by (FULL-lift). So the coequaliser gives s : T → F with ι ∘ s ≅ 1. FULL-mark gives e_{ι s z} `inv`, and transport along ι s z ≅ z gives e_z `inv`.
4. *A groupoid parameter, any x.* At a point u of U, e and e_{z u} differ by an arrow between stage points over an `inv` crossing, so e is `inv` at u by 1. e is `ps`, since U is `grpd_1`. So (INV-pt) gives (E).

Then choose e_f : q x ⇒ f and e_g : q y ⇒ g by (E). The arrow e_f ; α ; e_g⁻ : q x ⇒ q y lies over an `inv` crossing, so it is `inv` by 1, and so is α.

One can instead cite L₁(1_T) (`-absorption` §1), as `globe-tests-check` §6 does. The repair above needs only FULL, SUB, the coequaliser's rule and (INV-pt).

**Case 2: correct, given (E).**
- α : f ⇒ g over U ⊗ ΣA is the triple (α_s, α_t, α̃), with α̃ a 1-cell in 𝒦(U ⊗ A, Hom_T(f_s, g_t)) from f̂ ; α_t to α_s ; ĝ. This is the presentation of ΣA ⊗ D¹. No transport along the pole cells is needed to form it.
- α_s and α_t are `inv` by case 1, and f_s ≃ q x by (E).
- By h_{XT}, Hom_T(q x, –) is a FULL in Hom_Y(t q x, t –), over U. FULL lifts cells over an arbitrary parameter, so a generic A is allowed.
- α̃ ▹ t is a component of α ▹ t, so it is `inv` by (INV-fac). Then α̃ is `inv` by (LIFT-inv) for FULL, which is shorter than lifting the inverse data by hand.
- Then α is `inv` by (LAM-inv) at the presentation of ΣA. This uses that α is, up to an `inv` cell, the Λ of its components (BREP's uniqueness). Say so.

§6.1 below has a second proof with no case split and no h_{XT}.

**The request.** Its cut-one outline says of the same step "at U it is the arrow case of h_{XT}". That has the same gap. Add: "every groupoid-parametrised point of T is joined to some q x by an invertible arrow".

## 3. The table of kernel rules for cut one

The entries INIT and ℕ-recursion, DESC, DJ_L for a general map, (LOC-fib) with its base change for p : P → T, (INV-pt), and (GRPD-intro-rel) with the relative (OBJ-k) are the right rules for their steps. To complete the table:
1. *L₁(t)* is given as "§1.16". Its proof uses FULL on ℕ, ℕ-recursion and DESC (closure of L₁ under finite pseudo colimits). Name them.
2. *h_{XT} itself* has no row. It uses the arrow constructor (INIT), DESC₁ to glue the section in the target, and DJ-uni_L for the other composite.
3. *c_X* has no row. It uses the grid lemma and the split-pair lemma: FULL, ℕ-recursion and coproducts.

(E) of §2 needs the row "FULL, SUB-uni, (INV-pt)". The last row (points-only gluing) uses DESC and (INV-pt).

## 4. Encode–decode

Setting: X → N with a shift i over the successor, and T := Q(X, i) with q : X → T. A base Y plays no part. Write |x| for the grade, D(u, v) for the lax comma, and

    D_n := { x, y, φ : i^{n+|y|} x → i^{n+|x|} y }   over X_s × X_t  (source, target).

**Proposition 1 [sketch].** Q_n(D_n) ≃ D(q, q) over X_s × X_t. Here x ranges over the whole stage object, not only over points.

*Proof.*
1. The iterates depend on the grades only, and N is groupoidal. So D_n → X_t is a cocartesian fibration, by the variable-source comma. The maps D_n → D_{n+1} preserve universal cells. By (LOC-fib) their colimit C_X is formed in Fib(X_t), and its total object is the ordinary coequaliser.
2. Replacing y by i y sends D_n to D_{n+1}. So C_X ≃ i*C_X, and DESC₀ glues a fibration C → T.
3. *Encode.* L(q) → C is the preserving map that sends the identity at x to [id]. It exists by DJ_L for the map q.
4. *Decode.* The maps φ ↦ q φ preserve universal cells and are compatible with both shifts. So they glue to C → L(q) by DESC₁.
5. On L(q) the composite is 1 by DJ-uni_L.
6. On C, "transport of id along g is g" is needed uniformly in the parameter. D_n is the pullback along an iterate of i of the *free* fibration L_X(i^a) on X. Two preserving maps out of a free fibration that agree on identities agree, by a contractible choice. The homotopies for different n, and along i, are compared by maps out of the same free fibrations, so they are coherent. ∎

This closes the item "not checked" in the request.

## 5. The boundary comparison (b)

### 5.1 The base change (iii)

For an object K, let E_K := [ΣK, T], with its two poles E_K → T_s × T_t. For K = ∂D^{d−1} it is [∂Dᵈ, T]. A subscript X means pullback along q.

**Proposition 2 [sketch].** For every K and every graded sequence, Q_r Q_s((E_K)_{X,X}) ≃ E_K, where r and s advance the two poles independently.

*Proof.*
- *Target.* E_K → T_t is a cocartesian fibration: lifts postcompose with the arrow and fix the source. This is a relative cotensor of the lax comma. DESC-univ gives Q_s((E_K)_{T,X}) ≃ E_K.
- *Source.* Let E := (E_K)_{T,X} → T_s. For u : U → T, the map U ×_T E → L(u) ×_T E that inserts identities has a retraction: send (w, g : u w → z, κ : ΣK → T from z) to (w, κ precomposed with g). It is defined for all parameters, by the map ΣK → D¹ ∨ ΣK, and it is natural in u over T. So the comparison for q and 1_T is a retract of Q(L(q) ×_T E) → L(1_T) ×_T E, which is an equivalence by DJ_L and (LOC-fib)'s base change along E → T. ∎

This is the argument of `-localisation` §1. There it needed L₁(t), because the crossing in Y had to stay invertible. Here there is no crossing, so **no passing hypothesis is used.** It does not go through absorption, so the remark in §1.18 that (iii) "has the shape of c_X, which cut one gets only from the single-arrow constructor" is too pessimistic.

### 5.2 Globes: no further input

**Theorem A [sketch].** For every graded sequence and every k ≥ 0, Q([Dᵏ, X]) ≃ [Dᵏ, Q(X)].

*Proof.* k = 1: by Propositions 1 and 2 at K = ⊤, [D¹, T] ≃ Q_r Q_s Q_n(D_n). The map D_n → [D¹, X] that sends (x, y, φ) to φ at grade n + |x| + |y|, and the map φ ↦ (φ at n = 0), interleave the two systems up to iterates of i. With the grid lemma this gives Q([D¹, X]). k + 1: Dᵏ⁺¹ is a retract of Dᵏ ⊗ D¹, by its principal cell and the collapse, naturally in X. And [Dᵏ ⊗ D¹, T] ≃ [Dᵏ, Q([D¹, X])], to which the case k applies. ∎

### 5.3 Spheres

What is left is (ii) in a family over X_s × X_t: whether Q_n commutes with the relative cotensor by K. Two detection principles reduce it to groupoid points:
- **(Det)** a preserving map of cocartesian fibrations is an equivalence if it is one over groupoid points. This is Proposition 2′ of `truncation-from-homs.md`, from (INV-pt).
- **(Det°)** the same for cartesian fibrations, and **(Loc°)** colimits of cartesian fibrations along preserving maps are computed on totals. These are the coop mirrors.

**Theorem B [sketch, given (Det°) and (Loc°)].** For every graded sequence and every d ≥ 2, Q([∂Dᵈ, X], [∂Dᵈ, i]) ≃ [∂Dᵈ, Q(X, i)].

*Proof.* Induction on d, for all sequences over a groupoid base. Let K := ∂D^{d−1}.
1. By Proposition 2 it is enough to compute (E_K)_{X,X}, which is the relative cotensor [K, Q_n D_n] over X_s × X_t. Compare Q_n [K, D_n] with it.
2. Both sides are cocartesian over X_t, and the comparison preserves universal cells. By (Det), restrict to y : U → X_t. Then both sides are cartesian over X_s, by (Loc°), and by (Det°) one may restrict to x : U′ → X_s.
3. Now the base is a groupoid. The claim is Q_n [K, H_n] ≃ [K, Q_n H_n] for H_n = Hom_X(i^• x, i^• y). For d = 2, K is two points, and this is the grid lemma with base change over a groupoid. For d ≥ 3 it is the case d − 1.
4. Interleave as in Theorem A. ∎

*Consistency.* For d = 1 the same recombination, with K empty, gives Q of the pairs of points *at a common grade*, namely T × T. This agrees with the request's remark that independent grades give the wrong answer.

## 6. The comparisons for the term T at every cut

T is the term at cut d, with t : T → Y passing L_d (known, given the cuts below).

### 6.1 t is `grpd_1` relatively, at every cut

Let α be a 1-cell of 𝒦(U ⊗ 𝔻_n, T) with α ▹ t `inv`. It is a map U → [𝔻_n ⊗ D¹, T]. By Theorem A it is a map into Q([𝔻_n ⊗ D¹, X]), and by the cover property of a coequaliser it lifts to a stage cell φ after a cover of U. Being `inv` is tested on such a cover, by FULL. The image of φ in Y is collapsed. So φ and its collapse have the same grade and the same image, and the kernel-pair constructor identifies them one stage later. So q φ is `inv`. This works for every n at once, it uses no constructor other than the kernel-pair one, and (GRPD-intro-rel) with (GLB) concludes. (For generic n, Theorem A is applied to the sequences [𝔻_n, X] by ℕ-induction.)

### 6.2 t is monic, so (C-ker), c_X and c_T hold

Induction on d, for all sequences X → N × Y that have the kernel-pair and d-cell constructors after a bounded shift, over a groupoid base, with t passing L_d. The homs H_n → M := Hom_Y(a x, a y) of such a sequence are one for d − 1. The constructors restrict to the homs. For the kernel pair, the two end paths are corrected by one more shift, as in `-absorption` §3.
- *d = 1.* This is the cut-one argument. It uses the evaluation A₀ only to lift points of T, and the cover property replaces that.
- *d ≥ 2, homs.* By induction H → M is monic, for H := Q_n H_n. So h : [D¹, T] → D(t, t) is monic: its diagonal is a preserving map over T_t and over T_s, so (Det) and (Det°) reduce it to groupoid points.
- *d ≥ 2, points.* Let P := T ×_Y T, and Δ : T → P.
  - Δ is monic, by pulling h back along the constant arrows of Y and using 6.1.
  - Every groupoid point of P lifts through Δ, by the kernel-pair constructor.
  - *(CF-1).* Let (k, k′) be a pseudo family K × D¹ → P that starts in T. t k is `inv` at points by L₁(t), so it is `inv` by (INV-pt), and k is `inv` by 6.1. The same holds for k′. So the end lies in T.
  - *(CF-hom).* The hom of T maps to the hom of P by the diagonal of h, which is an equivalence.
  - So Δ is a monic cocartesian fibration that contains the points, and the points-only gluing lemma makes it an equivalence.

Hence t is monic. Then T ×_Y T ≃ T and X ×_Y T ≃ X. With the telescope Q(X ×_Y X, 1 × i) ≃ X, valid at every cut, c_X, c_T and (C-ker) follow.

### 6.3 (C-bd)

Claim: Q(B_N(X)) ≃ B(t) for every graded sequence with t passing L_d. Induction on d. No constructor is used.
- *d = 1.* c_{T ×_{Y₀} V} is DESC-univ, and (4) is `-localisation`. Both use only L₁(t).
- *d ≥ 2, poles.* B(t) consists of κ : ΣK → T with a passing filler in Y. The proof of Proposition 2 applies. Lifts and retractions also whisker the filler by t of an arrow, which is invertible at points by L₁(t), so the filler stays in V.
- *d ≥ 2, homs.* Over X_s × X_t, (Det) and (Det°) reduce the claim to groupoid points x, y. There it is the claim for d − 1 and the sequence H_n → M. The condition of V on the arrows at the poles holds by L₁(t).

So the base change along V → [∂Dᵈ, Y] and the comparison e hold together. With the reduction already stated in the request, **every p-low core has its lifting rule with the finite term T.**

## 7. What to look at hardest

1. *(Det°) and (Loc°).* They are the only inputs beyond those of cut one. In the ambient they hold, because coop is an automorphism that keeps the order of ⊗. The request grants the dual only for free fibrations. In presentable structures (Det°) follows from the source-variable answer §5. In our kernel, DESC and (LOC-fib) are stated for cocartesian fibrations only, although D_{2,3,…} is a symmetry of L (spec §2.7). Spec §9.2 says that descent along cartesian fibrations "has no consumer". It has one now. Both are parts of the rule DESC^∘ of `kernel-duality.md` §5 (PR 2084, the same day), which argues that it is sound and that it closes the kernel under D_{2,3,…}. That note finds no derivation of the gluing part and of (LOC-fib)^∘. Base change alone is derivable, by the retract used in 5.1.
2. *Interleaving in Theorem A.* It is an argument about internal sequences with coherent iterates of i. It should be written with the slice monoid of `-absorption` §1.
3. *Constructors on homs, 6.2.* The bounded shift must be uniform in the parameter.
4. *Relative cotensors* of variable-source commas are fibrations with the expected universal cells.
5. *Agreement with the known countermodels.* In the countable structure (a) fails, and it also fails item 7's lax clause, on which DJ_L and (Det) rest. So there is no conflict. The proof does not give (a) for a general Z: 6.2 and 6.3 use L₁(t).

## 8. What to change in the request

- Add to item 8: "Items 7 and 8 also hold for cartesian fibrations, with all cells reversed. This reversal keeps the order of ⊗."
- Move encode–decode, (b), and the comparisons for T at d ≥ 2 to "Known", once this note has been read by a second thread.
- Lead with what is left: (a) for every graded sequence, or a structure where it fails; and the k-cores.
- Repair the cut-one outline as in §2.

## 9. Owners

- Second reading of §§4–6: to be assigned by the coordinator.
- §2's repair, the table, the old higher-cut sketch in §1.18, and the request: "Get the groupoid core by comprehension".
- DESC^∘ as a rule: "Extend classifiers and fibration colimits" (`kernel-duality.md`). §§5–6 here are a second use of it.
