# The low cores at every cut: the finite term T and its comparisons

*Record (2026-12-23): no live rule or spec text rests on this note. The k-cores are T_k (`k-core-theorem.md`, which uses only §1's iterates), and `linv_p` reads the FULL datum over V_d. The (Det) and (Det°) uses in §§4–5 are therefore not uses of (G-abs) that the kernel needs (`reviews/inner-gap-4-1-check-2026-12-23.md` §2).*

*SUB is no longer a rule (spec PR 2294, kernel K_A). This note's uses of SUB are a record of the kernel of its time; the replacements are in `groupoid-core.md` §1.30 and `kernel-soundness.md` §50.*

*2026-12-22, S64(c⁗)(ix), thread "Get the groupoid core by comprehension". This is the write-up asked for by the second reading. The proof is by "Check the strict inner interchange proof" (`reviews/groupoid-core-relative-mark-and-higher-cuts-check-2026-12-22.md`, PR 2087, §§4–6). Its second reading by "Verify the repaired inner interchange proof" is `reviews/groupoid-core-higher-cuts-second-reading-2026-12-22.md` (PR 2104). This note puts the two together, with the second reading's repairs R1 and R2 applied and the interleaving written with the slice monoid. Argument level, sketch. It depends on DESC^v at v = − (spec §9.2, PR 2095).*

## 0. Statement and dependencies

**Theorem.** For every object Y and every cut d ≥ 1, the p-low core of Y (p = d + 1), whose test is that every cell at levels 1, …, d is invertible, has the finite term T of the cores line, `groupoid-core.md` §1.16, with its lifting rule.

| Input | Where | Used in |
|---|---|---|
| INIT (the stage signature over N × Y), ℕ-recursion, FULL on ℕ | spec | §§1, 5 |
| DESC at v = + : gluing, the map clause, DESC-univ | spec §9.2 | §§2–5 |
| DJ_L, DJ-uni_L for a general map | derived, sketch (`universe-classifiers-higher.md` §2.3) | §§2, 3 |
| (LOC-fib) with its base change along an arbitrary map | spec | §§2, 3 |
| (LOC-fib)^−, DESC^− (colimits of cartesian fibrations over a fixed base along preserving maps, computed on totals) | spec §9.2, DESC^v at v = − (PR 2095) | §4 only |
| (Det): a preserving map of cocartesian fibrations is an equivalence if it is one over groupoid points; (Det°) its mirror | `truncation-from-homs.md` Prop. 2′, from (INV-pt); mirror by DESC^− | §§4, 5 |
| (INV-pt), (GRPD-intro-rel) with (GLB), the relative (OBJ-k) | spec | §5 |
| the grid lemma, the split-pair lemma | `conjectures/answered/invertibility-cores-definability-r5-{grid,internal}-2026-12-22.md` | §§1, 5 |
| the points-only gluing lemma | `reviews/truncation-from-homs-points-only-check-2026-12-22.md` §5 | §5 |
| cut one: L₁(1_T), h_{XT}, the four comparisons | `groupoid-core.md` §1.18 | base case |

Only §4 (Theorem B) and the steps of §5 that use it need the cartesian half. The relative mark (§5.1), Propositions 1 and 2, and Theorem A do not. The cartesian descent used is over a **fixed** base (fibrewise colimits and detection over X_s). Cartesian descent over a lax colimit with the transitions along the cocone cells is not used; DESC^− does not give it (the 1 ∈ J statement).

## 1. Setting and the interleaving

Let X → N carry a shift i over the successor, and put T := Q(X, i), with q : X → T. Write |x| for the grade.

**The slice monoid.** By `-absorption` §1, the endomorphisms of X in the slice over T, with their paths to q, form a monoid M_q under composition. Recursion from the unit by left multiplication by i gives iⁿ with a coherent path q iⁿ ≃ q. Right multiplication by i and precomposition with the successor are both recursions of the same kind, so uniqueness gives iⁿ i ≃ i iⁿ in M_q, with its paths. Grades are additive by the same recursion, with the grade endomorphism of N recorded alongside. All identities of iterates below are taken in M_q, so their paths to q are part of the data and are coherent.

**Interleaving.** Two N-indexed systems E_•, F_• over a common target *interleave* when there are maps E_n → F_{n+a}, F_n → E_{n+b}, for fixed offsets a, b given by grades, whose two composites are the structure maps E_n → E_{n+a+b} and F_n → F_{n+a+b} in M_q. Then Q(E) ≃ Q(F). Proof: both composites are cofinal shifts. A shift by a fixed offset induces an equivalence on Q, by the split-pair lemma of `-r5-internal` §6. The offsets here depend on the grades of the variables, which are maps to N. So the statement is used in its parametrised form: offsets are maps W → N, and the shift by a W-indexed offset is an equivalence by the same lemma over W. This is where the slice monoid is needed: the two composites agree with the structure maps as maps over T, not only over N.

## 2. Homs of T (Proposition 1)

Put D(u, v) for the lax comma, and

    D_n := { x, y, φ : i^{n+|y|} x → i^{n+|x|} y }   over X_s × X_t.

Both ends of φ have grade n + |x| + |y|. This offset is the one the cold read corrected; without it the hom at i y is empty.

**Proposition 1.** Q_n(D_n) ≃ D(q, q) over X_s × X_t, for x ranging over the whole stage object.

*Proof.*
1. D_n → X_t is a cocartesian fibration, by the variable-source comma: the iterates depend only on the grades, and N is groupoidal. The maps D_n → D_{n+1} given by i preserve universal cells. By (LOC-fib) their colimit C_X is formed in fibrations over X_t, and its total object is the ordinary coequaliser.
2. Replacing y by i y sends D_n to D_{n+1}, so C_X ≃ i*C_X. DESC₀ glues a fibration C over T.
3. Encode: L(q) → C, the preserving map that sends the identity at x to [id], by DJ_L for the map q.
4. Decode: φ ↦ q φ preserves universal cells and is compatible with both shifts, so it glues to C → L(q) by DESC₁.
5. L(q) → C → L(q) is 1, by DJ-uni_L.
6. On C the composite is 1 on each D_n. D_n is the pullback, along an iterate of i, of the free fibration L_X(i^a) on X. Two preserving maps out of a free fibration that agree on identities agree, up to a contractible choice. The homotopies for different n, and along i, are compared by maps out of the same free fibrations, so they are coherent. ∎

Checked on 266 finite posets with endomaps (second reading, script `tools/researcher-checks/higher-cuts-second-reading-2026-12-22/check.py`): the formula holds in 11,673 cases, and in 6,358 of them the version without offsets is empty.

## 3. Poles and globes

For an object K put E_K := [ΣK, T] with its two poles E_K → T_s × T_t. A subscript X means pullback along q.

**Proposition 2 (base change at the poles).** For every K and every graded sequence, Q_r Q_s((E_K)_{X,X}) ≃ E_K, where r and s advance the two poles independently. No passing hypothesis is used.

*Proof.*
- *Target.* E_K → T_t is a cocartesian fibration: lifts postcompose with the arrow and fix the source. DESC-univ gives Q_s((E_K)_{T,X}) ≃ E_K.
- *Source.* Put E := (E_K)_{T,X} → T_s. For u : U → T, the map U ×_T E → L(u) ×_T E that inserts identities has a retraction. It sends (w, g : u w → z, κ : ΣK → T from z) to (w, κ precomposed with g), by the map ΣK → D¹ ∨ ΣK, which exists for every K, the empty one included. It is natural in u over T, and inserting an identity and then composing is the identity. So the comparison for q and 1_T is a retract of Q(L(q) ×_T E) → L(1_T) ×_T E. That is an equivalence by DJ_L and (LOC-fib)'s base change along E → T. ∎

This is the argument of `-localisation` §1. There a crossing in Y had to stay invertible, which needed L₁(t). Here there is no crossing.

**Theorem A (globes).** For every graded sequence and every k ≥ 0, Q([Dᵏ, X]) ≃ [Dᵏ, Q(X)].

*Proof.* k = 0 is trivial. k = 1: by Propositions 1 and 2 at K = ⊤, [D¹, T] ≃ Q_r Q_s Q_n(D_n). D_n → [D¹, X], sending (x, y, φ) to φ at grade n + |x| + |y|, and [D¹, X] → D_0, sending φ to (source, target, φ), interleave the two systems (§1). With the grid lemma this gives Q([D¹, X]).

k + 1: Dᵏ⁺¹ is a retract of Dᵏ ⊗ D¹, naturally in X. The section is the principal cell. The retraction is the collapse e_i ⊗ e₁ ↦ e_{i+1}, e_i ⊗ e₀ ↦ 0 for i ≥ 1. And [Dᵏ ⊗ D¹, T] ≃ [Dᵏ, [D¹, T]] ≃ [Dᵏ, Q([D¹, X])]. The case k applies to the sequence [D¹, X], which is again graded, since N is a set. ∎

## 4. Spheres (Theorem B)

**Theorem B.** For every graded sequence and every d ≥ 2, Q([∂Dᵈ, X], [∂Dᵈ, i]) ≃ [∂Dᵈ, Q(X, i)].

*Proof.* Induction on d, for all graded sequences over a groupoid base. Put K := ∂D^{d−1}.
1. By Proposition 2 it is enough to compute (E_K)_{X,X}. It is the relative cotensor [K, Q_n D_n] over X_s × X_t. Compare Q_n [K, D_n] with it.
2. The reduction to points needs both variances. D_n → X_s × X_t is covariant in the target and contravariant in the source, so no single descent rule applies to it.
   - Over X_t both sides are cocartesian, and the comparison preserves universal cells. By (Det), restrict to a groupoid point y : U → X_t.
   - The same total object is then a colimit of cartesian fibrations over X_s, computed on totals by (LOC-fib)^−. By (Det°), restrict to a groupoid point x : U′ → X_s.
3. Over groupoid points the relative cotensors are ordinary ones, and the claim is Q_n [K, H_n] ≃ [K, Q_n H_n] for H_n := Hom_X(i^{n+|y|} x, i^{n+|x|} y).
   - For d = 2, K is two points. This is the grid lemma with base change over a groupoid.
   - For d ≥ 3, K is connected, and the sequence of homs is graded over the groupoid base. So it is the case d − 1.
4. Interleave as in Theorem A. ∎

At d = 1 the same recombination, with K empty, gives Q of pairs of points at a *common* grade, namely T × T. Pairs at independent grades would give the wrong answer (Q(N × N, s × s) ≃ ℤ), as the request says.

## 5. The comparisons for the term T

Now T is the term at cut d. t : T → Y passes L_d, given the cuts below.

### 5.1 t is grpd_1 relatively, at every cut

Let α be a 1-cell of 𝒦(U ⊗ 𝔻_n, T) with α ▹ t inv. It is a map U → [𝔻_n ⊗ D¹, T].

**With R1.** Let Inv(α) be the fibre over α of the mono that sends a map to its degenerate 1-cell. Consider the test "Inv(α) → Inv(α ▹ t) is an equivalence" on points of [𝔻_n ⊗ D¹, T]. It is a (−2)-test, so FULL forms its full sub-object F.
- By Theorem A, [𝔻_n ⊗ D¹, T] ≃ Q([𝔻_n ⊗ D¹, X]).
- At a stage point φ, the test holds. If φ ▹ t is collapsed, then φ and its collapse have the same grade and the same image, and the kernel-pair constructor identifies them one stage later. So q φ is inv.
- So F receives the stages and the cocone path (FULL-lift). The coequaliser makes F all of [𝔻_n ⊗ D¹, T].

So α is inv whenever α ▹ t is. This works for every n at once, by ℕ-induction on the sequences [𝔻_n, X]. It uses no constructor other than the kernel-pair one. (GRPD-intro-rel) with (GLB) concludes. It needs no cartesian descent.

The first version said "lifts to a stage after a cover, and being inv is tested on a cover by FULL". That is conditional: the sub-object where α ▹ t is inv is a base change, not known to be covered by stages. R1 puts the hypothesis into the test.

At cut one, §1.18's two-case term is a second proof. Its case 1 uses L₁(1_T): q passes L₁, and L₁ is closed under finite pseudo colimits over T. That is the repair the second reading keeps.

### 5.2 t is monic: (C-ker), c_X and c_T

Induction on d. The class is: all sequences X → N × Y over a groupoid base that have the kernel-pair and d-cell constructors after a bounded shift, uniform in the parameter, with t passing L_d. The homs H_n → M := Hom_Y(a x, a y) of such a sequence are in the class for d − 1.
- The constructors restrict to the homs. A d-boundary with stage poles is a (d − 1)-boundary in H_n. The two poles of a new cell are strictly the shifted ones.
- For the kernel pair, the two end paths are corrected by one more shift, as in `-absorption` §3.
- The condition of V on arrows holds because the stages pass L₁.

*d = 1.* This is cut one, `groupoid-core.md` §1.18. It uses A₀ only to lift points of T, and L₁(1_T) replaces that where no A₀ is available (the hom sequences).

*d ≥ 2, homs (with R2).* Let h : [D¹, T] → D(t, t). Over the colimit T, a map of fibrations is an equivalence when its restriction to X is, by DESC. So first pull h back to X_s × X_t, where its homs are known: they are the colimits of the stage homs (Proposition 1). By induction, Q_n H_n → M is monic. So the diagonal of h, a preserving map over T_t and over T_s, is an equivalence. (Det) and (Det°) over X reduce this to groupoid points. So h is monic over T × T.

The first version reduced h to groupoid points of T directly. Its homs are known only between stage points. R2 restricts to stage points first.

*d ≥ 2, points.* Let P := T ×_Y T and Δ : T → P.
- Δ is monic: pull h back along the constant arrows of Y, and use §5.1.
- *(R1 again.)* "Every groupoid point of P lifts through Δ" is not used as stated, because T ×_Y T is not known to be covered by pairs of stage points; that would be (C-ker) itself. Test over T × T instead: the invertible arrows z → z′ of T map equivalently to the arrows from t z to t z′ that are invertible at points. T × T is Q(X × X) in each variable, by Proposition 2 at K = ∅ and the grid lemma. At stage points, bring the grades together by shifts. The map is monic, since the homs are. The kernel-pair constructor makes it surjective. So the test holds at stage points, its full sub-object receives the coequaliser, and it holds everywhere. Hence every point of P is in the image of Δ.
- *(CF-1).* Let (k, k′) be a pseudo family K × D¹ → P that starts in T, with K arbitrary. t k is inv at points by L₁(t), so it is inv by (INV-pt). Then k is inv by §5.1. The same holds for k′. So the end lies in T.
- *(CF-hom).* The hom of T maps to the hom of P by the diagonal of h, which is an equivalence for arbitrary parameters.
- So Δ is a monic cocartesian fibration through which every groupoid point of P factors. The points-only gluing lemma makes it an equivalence.

Hence t is monic. Then T ×_Y T ≃ T and X ×_Y T ≃ X. With the telescope Q(X ×_Y X, 1 × i) ≃ X (`-absorption` §6, valid at every cut), c_X, c_T and (C-ker) follow.

No density of globes is used. The decorated interval I → I⁺ (monic, every globe lifts, not an equivalence) shows why. It fails (CF-1), since min : I⁺ × D¹ → I⁺ starts in I and ends outside it. A proof that checked only globes would have accepted it.

### 5.3 (C-bd)

**Claim.** Q(B_N(X)) ≃ B(t) for every sequence in the class of §5.2. Induction on d. No constructor is used.
- *d = 1.* c_{T ×_{Y₀} V} is DESC-univ, and (4) is `-localisation`. Both use only L₁(t).
- *d ≥ 2, poles.* B(t) consists of κ : ΣK → T with a passing filler in Y. The proof of Proposition 2 applies. Lifts and retractions also whisker the filler by t of an arrow. That arrow is invertible at points by L₁(t), so the filler stays in V.
- *d ≥ 2, homs.* Over X_s × X_t, (Det) and (Det°) reduce the claim to groupoid points x, y. There it is the claim for d − 1 and the sequence H_n → Hom_Y(a x, a y).

So the base change along V → [∂Dᵈ, Y] and the comparison e hold together. With the reduction of §1.16, every p-low core has its lifting rule with the finite term T, inductively on the cut. ∎

## 6. What this does and does not give

- **The finite term with its lifting rule.** Every p-low core, d ≥ 1, at sketch level and given DESC^v. These are the profiles Sub(L; [inv], …, [inv]; ∅) of spec §6.9.
- **(b) for every graded sequence** (Theorem B), and Theorem A. These are not limited to the term T.
- **Not (a) for a general Z → Y.** §§5.2–5.3 use L₁(t). The countable closure structure refutes (a) for a general sequence, but it fails item 7's lax restriction clause, so it is not a model of the inputs. Theorem A holds there (second reading §5, test 4).
- **Not the k-cores.** Their route is `groupoid-core.md` §1.20, under check.
- **No kernel term written.** The lifting rule's term is described, not written. The coherence of the interleaving rests on the slice monoid of §1. The bounded shift of §5.2 has to be uniform in the parameter.

## 7. Owners

- This note, its second reading as a whole, and the request: "Get the groupoid core by comprehension" (S64(c⁗)(ix)).
- DESC^v at v = −: "Extend classifiers and fibration colimits" (S64(b′)). It is in the spec (PR 2095), and its soundness check passed.
