# Collapse audit of the primitive rules of the spec

*Thread "Verify coherence for homwise Steiner diagrams", 2026-12-22, at the coordinator's request (ledger S82). Subject: `spec/` on main at d5173a0d. By hand, argument level; no Agda or checker run supports a verdict here. DESC₀, DESC_{k+1}, DESC-univ, DESC-tr and DESC-cc are not covered: they are with "Settle the kernel mark judgment" and its checker.*

**Tests.** For each rule, alone and then with the others:
- (a) try to derive a point of ∅, a filler between arbitrary parallel cells, and `inv` on an arbitrary cell;
- (b) compute one object from two presentations and compare the data;
- (c) run unmarked, marked and mixed cells in dimensions 1, 2 and 3;
- (d) name the model argument;
- (e) *(added 2026-12-22)* for each pair of chosen comparison cells, ask whether a triangle relates them. Two that are unrelated are free data. One inverse law is contractible; both laws, or both triangles, without a relation are not. One triangle is contractible only when the map is known to be an adjoint. Results for all rules: `comparison-triangles-check-2026-12-22.md` §2. Failing: η of FULL, SUB and BREP, and the primitive inverses. The Fib data failed and was repaired (PR 1644). *D1 re-read 2026-12-22 (PR 1639): correct; the chapter's Notation paragraph still had the old gloss, fixed with this change.*

## 1. Result

Four defects. D1 makes the spec's text inconsistent, and so does D3 where it is read literally. D2 is a false derived clause. D4 is a missing clause.

| | Where | Defect | Owner |
|---|---|---|---|
| **D1** | §9.2 CF-1, ch. 9 Notation, kernel summary §7; used by (LOC-fib) | The marked cotensor [⟦D¹⟧, E]^♮ is defined as chapter 6's limit with the generating cell marked. That limit is E itself. Every map is then a cocartesian fibration, and ∅ ≃ ⊤ follows | "Settle the kernel mark judgment" |
| **D2** | §9.3 (PW), kernel summary §6 | The escape "is an `inv` cell" is false for sources such as [K, X] | "Encode BREP at general diagrams" (S81), §9.3 text with "Check the strict inner interchange proof" |
| **D3** | §9.1 (O-init), §3.2 | It concludes the absolute mark for a sort over a base, where only the relative one holds | §9.3's owner, "Check the strict inner interchange proof" |
| **D4** | §9.3 **Marks** | `linv_p` carriers are used as a BREP-mark but have no clause, and the text forbids marks without one | same |

Every other rule passed the tests. That means no collapse was found, not that consistency is proved.

## 2. The defects

### D1. The marked cotensor

*The text.* "(–)^♮ is the partially lax limit of chapter 6 with the generating cell of ⟦D¹⟧ marked, so its cells between maps are the pseudo squares."

*What chapter 6 gives.* A marked diagram variable gets an **invertible cone cell** (§6.1). Over the constant diagram E with f : x → y marked, a cone is p_x, p_y : W → E with an invertible cell between them. So the limit is E, as §6.1's own example says for a marked arrow. Its points are the invertible arrows of E, not all arrows. `universe-classifiers-higher.md` §8 already separates the two objects: [⟦J⟧, Z] is this limit, and [⟦D¹⟧, Z]^♮ has maps W × ⟦D¹⟧ → Z.

*The collapse.*
1. Likewise (p ↓ X)^♮, with every leg marked, is E ×_X X ≃ E. So r^♮ is an equivalence for every p : E → X. Its inverse is a left adjoint with invertible unit and counit, and (CF-1) holds.
2. The same holds, dually, at every level of (CF-hom). The distinguished cells are then the invertible ones, which whiskering preserves, so (CF-wh) holds. Every map is a cocartesian fibration.
3. Apply DESC-univ to f : [1] → [2], b0 ↦ a0, b1 ↦ a2, over the pushout [2] = {a0<a1} ⊔ {a1<a2}. This is §9.2's own example of why all maps cannot be allowed. It gives {b0} ⊔ {b1} ≃ [1].
4. So ⊤ ⊔ ⊤ has an arrow between its two points. It is a set, so the points are equal, and disjointness gives a point of ∅.

*Repair.* Define (–)^♮ by its maps: a map W → [⟦D¹⟧, E]^♮ is a map W × ⟦D¹⟧ → E. In the kernel that is the marked residual ⟦D¹⟧\ᵐE (§8.2), the cartesian Fun(⟦D¹⟧, E). Then (p ↓ X)^♮ := E ×_X [⟦D¹⟧, X]^♮, a pseudo pullback. An equivalent form is a cone cell marked `ps` instead of `inv`, but §6.1 has no `ps` marks on diagram variables. The same change is needed in the chapter's Notation paragraph and in kernel summary §7. `dj-over-l.md` line 32 has the same wrong gloss; its arguments use the right object.

*Reach.* Notes and proofs use the intended object. The r4 cores prompt defines it correctly (maps X × K → Z), and the r5 heads prompt says "pseudo cotensor". So neither prompt has this defect.

### D2. (PW) at `inv` cells

*The clause.* The pointwise model on A/⟦Dᵏ⟧ exists when every operation whose source mentions X "is an `inv` **cell**, or …".

*Counterexample.* Write X/K for the object with maps W → X/K the maps W ⊗ K → X. Take K = BN, D = ⟦D¹⟧ and
Δ = (X, p : ⊤ → X, r : const_p ⇒ const_p : X/K → X, `inv`).
- *The model.* A := (K ⊗ D) ⊔ BZ, with p the point of BZ. An `inv` cell r is a function from the connected components of A/K to Aut(p) = ℤ. Arrows of A/K are maps D¹ ⊗ K → A.
- *Two components.* Let i₀, i₁ : K → K ⊗ D be the two ends, with loops l₀, l₁ and the arrow h. The 2-cells of K ⊗ D are generated by h ; l₁ ⇒ l₀ ; h. An arrow from i₀ to i₁ in A/K is some f = l₀ʲ ; h ; l₁ⁱ with a cell l₀ ; f ⇒ f ; l₁, which lowers the number of l₀'s. The generators only raise it. The same count excludes every arrow between i₀ and any other object. So i₀ is alone in its component, and we may set r(i₀) = 0 and r(i₁) = 1.
- *No pointwise model.* The inclusion w : K ⊗ D → A is a point of (A/D)/K. A pointwise r′ at w is an automorphism of the constant arrow at p, so its two ends agree in ℤ. The faces A/D → A are model morphisms, so the ends are r(i₀) = 0 and r(i₁) = 1. ∎

*Why the old argument fails.* It said the mismatched naturality cells are invertible, so the opposite filler is the inverse. But r is natural only along the squares that are arrows of A/K. The path from i₀ to i₁ in A/D is a square of the other orientation, and r has no cell there. The earlier check tried ev₀ ≅ ev₁ with K = ⟦D¹⟧, where every arrow is connected to an identity, so the problem does not show.

*Repair.* An `inv` cell r : u ⇒ v : S → T is allowed when S and T are right-strong. Then r at A/D is wanted as a path between two maps S(A/D) ⊗ D → T(A), and precomposing r_A with S(A/D) ⊗ D → S(A) gives it, because invertible cells are paths in mapping spaces. This needs u and v at A/D to be the transposes of u and v at A, so the objects they pass through should be right-strong too. The image's r : π₁ ⇒ π₂ out of X ×_B X still qualifies.

*Two smaller points in the same clause.*
- "Limits" must read "pseudo limits". Chapter 9 uses "finite limits (lax, partially lax, pseudo)" for `lim`, and Hom_X is a lax limit, which the next sentence excludes.
- `grpd` covers only ‖A‖_n with n ≤ 0. For n ≥ 1 the carrier is `grpd_{n+1}`, and sq's source P_{n+2}(X) is an excluded shape. The clause holds there for another reason: the datum is a property, and A/⟦Dᵏ⟧ has it by (T-exp). So the entries that an object mark unfolds to should be exempt.

*Effect.* No primitive rule reads (PW), so nothing collapses. The derived directed clause and (INIT-lax) are unsupported for contexts admitted only by the old escape.

### D3. (O-init) over a base

(O-init) reads "X carries the object mark m in Δ ⟹ μΔ m". For Δ = (X over ⟦D¹⟧ marked `grpd_1`, s : ⟦D¹⟧ → X over the identity), the base part is the identity, so Δ is a signature by §9.3. Its initial model is ⟦D¹⟧. Read literally, the clause makes ⟦D¹⟧ `grpd_1`, so its arrow is `inv`, and every arrow of every object is `inv`. §9.3 says that the absolute mark may be concluded only when the base carries it, but §9.1 and §3.2 state the clause without this.
*Repair.* In both places: "for an unbased sort, or one whose base carries m; otherwise the mark of μΔ → B is relative (§9.3)". The native checker has no based sorts, so it is not affected.

### D4. `linv_p` on a carrier

§3.2, §9.3 ("The carrier datum") and (BREP-mark) treat (X : ⋆)^{linv_p} as a primitive mark. The list of clauses under **Marks** has none for it and says that any other mark is not allowed.
*Clause.* `linv_p` on a sort X over B: no premise; read relative to B: a cell of X of dimension d, 1 ≤ d < p, is `inv` as soon as its image in B is. It is sound by form (M3): X → B is right orthogonal to the maps from Dᵈ to its localisation at the top cell, for 1 ≤ d < p. As in D3, the absolute mark follows only when B is `linv_p`.

## 3. Which rules can fail test (b)

A former defined by *representing* a functor W ↦ {data on W}, natural in W, cannot fail (b). Two presentations of a diagram may give different objects, but nothing equates them. This covers (lim), (ucone), `uni`, BREP at every Φ, the rows of chapter 8, and FULL and SUB as mapping-in properties. The rules at risk are those that compute the data or marks of an object that already exists: DESC, (LOC-fib), the mark clauses, the h-level clauses, (SLOT-coh)'s side condition and (PW). Those got the closest reading.

## 4. Verdicts

"Cat_ω" below is the coinductively complete reference model. (INV-clock) holds only there, so it fixes the model for the whole kernel.

### Rules with clauses on cells

| Rule | Tests | Verdict | Model argument |
|---|---|---|---|
| (SORT), (OP), (CELL) with base parts (replaces (BASE)) | a base point, `inv` on a base cell, D² by one 2-cell and as a quotient of J ⊗ D¹, cells with source A against operations out of A ⊗ Dᵏ, iterated Hom against (CELL) at level 2 | pass | t_Δ is a terminal model; `lim` preserves limits (`signatures-by-construction`, checked) |
| `inv`, `ps` on (CELL); `mix` on a multimap (OP) | k = 1, 2, 3; S = X ⊗ X | pass | (M1), localisation natural in S |
| `inv` on a unary (OP) | X → X, X × X → X, A × X → X, [K, X] → X, K = ∅ | pass | (M2) |
| `grpd_k` on a sort or an (OP), `⋆^{≤n}` | bases ⊤, D¹, D²; generalised cells W ⊗ Dʲ | pass, with D3 for (O-init) | (M3) |
| `linv_p` on a sort | | **D4** | (M3), once the clause is added |
| (PAR) | marks inside Δ′, sorts in terms | pass | accessibility of μΔ′ (checked) |
| (BREP) form, leg, cone, intro, β, η, higher, mark | Φ with multimap entries, marks and list apices; bodies through X\X | pass | initial models (Adámek–Rosický); β at open bodies by Theorem R [sketch] |
| (PW), (INIT-lax) (derived) | `inv`, `grpd` and right-strong cases, both orientations | **D2** | none for the old `inv` case |
| (LOC-fib) | glue then localise against localise the pieces; W a point and not a point; base change along any map; two markings in either order | pass, given D1's repair | Theorem LOC and the Θ-space proof (both checked) |
| (FULL-form/mark/uni/higher/η), (FULL-inv) | every mark, maps and objects as c, iterated FULL, W ⊗ Dᵏ | pass | Prop. G of `full-any-mark.md` |
| (SUB-form/mark/tail/uni/higher/η/cons) | profiles with a gap such as ([], [inv]; ∅), iterated SUB, levels 1–3 | pass | Prop. W of `groupoid-core.md`; `marks-soundness.md` §10 |
| (SLOT-coh), bare and `inv`-cell forms | scalars, nullary nodes, loops, two cells on one node | pass | the free planar operad is discrete [argument] |
| (SLOT-coh), directed form | side branches, cells deeper on the spine, two spine nodes | pass | L's argument on the spine |
| (SLOT-coh), rewriting form | rules f ∘ f ⇒ 1 and f ⇒ 1, two rules on one source, self-overlap | pass; the bad cases are refused by (R2), (R3) | no critical branchings, so discrete [argument; the planar case is an adaptation] |

The form of (SLOT-coh) that mixes `inv` cells and directed cells is described in `slot-coherence.md` §2.3 but not in spec §8.1. It is not a defect. Owner: S40.

### Chapters 1–3

| Rule | Tests | Verdict | Model argument |
|---|---|---|---|
| (coh) with the two-tier condition | operation and coherence cases, heads, constants | pass | `pseudo-vs-gray.md` Thm 2 |
| sealed definitions | marks read from a body | pass | unfolding |
| (DES), (DES-inv), (COH-inv), (OP-inv), (INV-fac), (INV-obj) | hom-dimensions 0–2, mixed factors | pass | Lemmas 2.1, 2.3 |
| (OP-ps), (PS-fac), (INV⇒PS) | hom-dimension 0 excluded; later factor only | pass | Prop. 2.4, Theorem 2.2′ |
| (OBJ-k), (OBJ-seg) | any gap; k = 1, 2 | pass | exponential ideal (Campion Thm 3.14) |
| (LAM-inv), (LIFT-inv) for BREP, FULL, SUB | Θ with cells; SUB mono | pass | `marks-soundness.md` §§4, 11 |
| evidence: inv-intro, `can`, `rel`, `conj` | | pass | Theorem M |
| (INV-clock) | | pass, only in the coinductive model | clock criterion |
| schemes, (S-coh′), (GRPD-intro), (TRUNC-intro) | one level against all levels | pass | Theorem 9.5; Lemma L |
| object-mark entailments | n = −2, −1, 0 | pass | locality classes |

### Chapters 6–8

| Rule | Tests | Verdict | Model argument |
|---|---|---|---|
| (lim), (ucone), (J1), (J2) | D², J ⊗ D¹ and marked arrows as diagram shapes | pass (§3) | Theorem A (strict); B17 [argument] in general |
| colimits, free objects, attaching | as INIT | pass | INIT |
| rows, (GB-cut), (GB-dcut) | every row with a time slot in each gap | pass (§3) | Response 2 (verified) |
| A1, C1′, (a′) | W ⊗ Dⁿ against W × Dⁿ; n = 1, 2, 3 | pass | Campion |
| gap-mark clauses, (MIX-intro), evidence | (p, q) = (1, 1), (1, 2), (∞, q); cuts inside larger multimaps | pass | locality-classes answer; Lemma L |
| (SUB-tail), (OBJ-k) at any gap | | pass | exponential ideal for both homs |

### Chapter 9, h-levels

| Rule | Tests | Verdict | Model argument |
|---|---|---|---|
| (T-lim), (T-hom), (T-hom⁻), (T-exp), (T-unit) | n = −2 to 1; lax limits of sets | pass; T-hom⁻'s exclusion of n = 0 is needed | locality; exponential ideal |
| (T-init) | operations X × X → X marked `inv`, alone and with X³ → X | **fails** for n ≥ 1 with two `inv` operations, one of several inputs (corrected 2026-12-22; first recorded as a pass) | `../t-init-inv-operations.md` |
| (O-init) | sorts over D¹ | **D3** | the mark's locality class |
| (O-colim), (O-init-g) | unmarked index cells excluded | pass | Cat_{k−1} is reflective and coreflective |
| (O-pd) | generalised cells | pass | ⟦Γ′⟧ is gaunt |

## 5. Combinations tried

- D1's text with DESC-univ and coproduct disjointness: collapse (§2).
- (O-init) over a base with (OBJ-k): collapse as literally written (D3).
- FULL and SUB inside BREP targets: SUB is in the `lim` list, FULL is not, and neither gives anything new.
- `rel` evidence with relative marks: no absolute mark is reached except through D3.
- A1 with (SLOT-coh): no relation between different maps into ⊤ is read by the side condition.
- `linv_p` with the target clause of `mix`: fine once D4's clause fixes the reading.
- (INV-clock) with the rules proved in the inductive model first: consistent if everything is read in the coinductive one. C1′ and (LOC-fib) have transfers.
- (LOC-fib) after DESC₀, and before it: the same fibration.

## 6. Open

| Item | Owner |
|---|---|
| D1: new text for (–)^♮ in §9.2, Notation, kernel summary §7, `dj-over-l.md` | "Settle the kernel mark judgment" |
| D2: (PW)'s `inv` case, "pseudo limits", exempt mark data; same change in `marked-init.md` | "Encode BREP at general diagrams" |
| D3, D4: spec §9.1, §3.2, §9.3 | "Check the strict inner interchange proof" |
| (T-init) with several `inv` operations: done, false as stated, restricted in the spec (`../t-init-inv-operations.md`); independent check of the counterexample | asked of the coordinator |
| Re-read of D1–D4's repairs once merged | this thread |

## 7. (T-init) with `inv` operations of several inputs [argument, not yet checked by anyone else]

**Withdrawn 2026-12-22.** The claim below is false for n ≥ 1 with two `inv` operations, one of them with several inputs. The second reading (`archive/reviews/t-init-several-inputs-check-2026-12-22.md`) found the gap in Step 2, and `../t-init-inv-operations.md` has a counterexample and proofs of the cases that hold. The audit's verdict on (T-init) was therefore wrong: it is a fifth defect. Step 1 (sets) stands.

*Why it needs a proof.* The spec says that an `inv` mark is a reflective condition closed under n-types. That shows that n-truncated models are closed under what is needed, not that the initial model among all models is n-truncated. A stage of the localisation can leave the n-types: with X² ≃ X and X³ ≃ X over a parameter A, one stage contains A² ⊔_A A³ along the diagonals. For A = K(ℤ, 2) its fourth homology has rank 3 + 6 − 1 = 8, while a 2-type with the same second homology ℤ⁴ would have rank 10. So that stage is not 2-truncated.

**Claim.** Under (T-init)'s side condition with n ≥ 0, μΔ is `trunc n`.

*Reductions.* By (O-init-g), μΔ is an ∞-groupoid, so work in spaces. The base part of an `inv` operation S → X is S[⊤] ≃ ⊤, so S is X^r up to a contractible parameter. If some r = 0, then X ≃ ⊤ in every model, and μΔ = ⊤. Otherwise let T be the theory of the `inv` operations alone: d_j : X^{r_j} ≃ X, with inverse components c_{j,i}. Let L(A) be the free T-model on a space A, and let S′(X) be the sum of the sources of the other operations. Then μΔ is the colimit of X₀ = L(∅), X_{k+1} = L(S′(X_k)). S′ preserves n-types, also for nested sources, by induction on nesting. n-types are closed under filtered colimits. So it is enough that **L preserves n-types**.

*Step 1: L of a set is a set.* Let M be a set with operations d_j, all injective, and x ∈ M outside the image of d_j. Adjoin y₁, …, y_r with d_j(y) = x. This is the free completion of a partial algebra. It is built by pushouts of sets along injections, so the pushout in spaces is a set. M embeds in it, and every d_k stays injective. Start from the free algebra, where the d_j are injective, and iterate until every element is split. The result is a set where every d_j is a bijection, so it is the localisation.

*Step 2: normal forms and a faithful family of models.* Terms of T have the rules c_{j,i} d_j(p) → p_i and d_j(c_{j,1} p, …, c_{j,r} p) → p. They terminate and are confluent. Let K be a set with bijections K ≅ r_j × K. For a set Z, Z^K is a T-model in which each output coordinate of a term t copies one coordinate of one variable. Such models separate normal forms.
- If t = d_j(p) and t′ agree in all of them, then so do p_i and c_{j,i} t′. By induction on the number of d's in the two terms, p_i = c_{j,i} t′, so t reduces to t′.
- If neither term contains a d, they are words in the c's applied to variables. A K built from the free monoid on the c's, completed as in Step 1, separates them.

So every t ∈ T(n) has a well-defined support, the set of variables it copies. If identifying some variables makes t independent of them, t did not depend on them before.

*Step 3: filtered colimits.* L(A) is the colimit of Aⁿ over pairs (n, t ∈ T(n)), with a map (n, t) → (m, s) for f : n → m with f_* t = s, acting by A^m → Aⁿ. Fix a component s of A and take the part of L(A) over the generator x_s. By Step 2, the variables in the support of such a t all have label s, and t(a, …, a) = a. This index category is cofiltered:
- *Two objects t, t′.* Restrict to supports and take t(t′(a₁₁, a₁₂, …), t′(a₂₁, …), …). Identifying along rows gives t, and along columns gives t′.
- *Two parallel maps f, g out of t.* If f_* t = g_* t, then f = g on the support, and the restriction of t to its support equalises them.

So the part over x_s is a filtered colimit of powers of A_s, which is an n-type.

*Step 4: the other parts.* For u ∈ T(π₀A), the part over d_j(u₁, …, u_r) is the product of the parts over the u_i. The part over u is likewise the product of the parts over c_{j,1} u, …, c_{j,r} u, which are non-empty, so each of those is a retract of the part over u. Every u is reached from generators this way, and n-types are closed under products and retracts. ∎

*Check against the example.* A² ⊔_A A³ is a stage only. The refinement d(e(…), e(…)) of Step 3 is adjoined later and fills it.
