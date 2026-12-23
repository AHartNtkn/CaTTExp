# Reading of `surface-faithfulness.md` §3 and `layer-decomposition.md` Lemma 3

*2026-12-23, by "Review the conservativity reduction proof", at the coordinator's request. This is the single reader for §3.2(b), §3.4 and §3.5 and for Lemma 3, and the second reader for §3.1. I read against the version in which §1 defines ≈ as a typed congruence (PRs 2559, 2570), and did not compare notes with the first reader of §3.1 (PR 2578).*

## Verdict

| Part | Verdict |
|---|---|
| Lemma 3 (layer-decomposition §2.1) | **correct** |
| §3.1, collapse lemma | **correct**, and it is the statement my steps 2 and 4 use, loops included. One precision (P1) |
| §3.2(b), loops through binders | **correct**, given (FU) at cells in every dimension, which should be cited (P2) |
| §3.2, (CYL-ind) as a binder | **right in outline**. The motive of the comparison needs one sentence (P3) |
| §3.4, assembly | **right**, except step 4. Its "commute" needs a filled square, not only naturality (G1) |
| §3.5, typed steps | **correct** |
| §3.5, Lemma 1 | **correct** |
| §3.5, Lemma 2 | **correct**, with one gap (G2): the templates j⁺ must be checked as certificates |

There are no counterexamples. The two gaps G1 and G2 are routine but unwritten.

## Lemma 3

In a strong Steiner complex a cell is its table of chains, and composition along (N − 1)-cells:
- fixes the rows below N − 1;
- concatenates in row N − 1;
- adds in row N.

So ℓ_i's table is: x's rows below N − 1; source x⁻_{N−1} + Σ_{j<i} ∂z_j; target that plus ∂z_i; row N equal to z_i. That is the proof, and it is right. The cell exists, since it is given.

*The closing remark,* that two terms for ℓ_i are related "with z_i occurring once throughout", also holds. Every law of strict ω-categories preserves the occurrences of N-dimensional generators: associativity, units, interchange, and distribution of a whisker u ∗ⱼ (a ∗ₖ b) for k > j. A whisker has dimension ≤ k < N, so distribution duplicates only lower cells. ✓

## §3.1 Collapse lemma (second reading)

- **Is it the right statement?** My steps 2 and 4, in `conservativity-reduction.md` §§7–9 and the case split, use it in this form: w ≈ w′, a substitution σ in T with w[σ] = w′[σ] literally, in any context, including loops and identity boundaries, and κ a composite of whiskered coherences between ≈-equal words. Then κ[σ] ≃ 1.
  - The note states exactly this, for every finite pure computad, with no pasting condition on the target.
  - The loop case is included, because G may have loops and identity boundaries.
  - It gives an invertible cell rather than a single coherence. Neither step needs more. ✓
- **The proof.**
  - Step 2: every coherence in κ is between ≈-equal words, so its instance has value 1 by (ii), and κ[σ₀] and 1 share a boundary and a value.
  - Step 3: (P) relative to that boundary gives the join.
  - Raw substitution carries it back. ✓
- **(P1) Step 1 needs one more sentence.** G has to be a pure computad: the types of the new variables must be pure terms over earlier variables. An atom's type can contain further atoms, which are replaced too, and values P(w)[γ] are pure terms over atoms. But a type may also carry marks. G then has marked variables, and (P) is quoted for pure computads.
  - Since no clause of ≈ reads a mark (§1, item 3), one can forget the marks on G's variables and restore them afterwards.
  - Say so, or cite the round-6 hypothesis that allows marked generators.
- **Hypotheses of (P).** I did not reread the round-6 follow-up itself. The note quotes (P) "for every D", with loops, identity boundaries and compound boundaries. If the follow-up states (P) only for computads with *globular* generators, compound boundaries are reached by first replacing each compound boundary with a variable of that type, which is again a computad. *This should be checked against the follow-up's §1 wording* (owner below).

## §3.2

**(b) Loops through binders.**
- Restriction along the universal cell sends B(κ) and B(1) to κ and 1, up to the β cells. So the restrictions are joined, and the lifting rule one level up joins B(κ) to B(1). This is right.
- **(P2)** It uses the *uniqueness* half of the universal property for cells: two cells into B whose restrictions are joined are joined. For spheres it uses this in every dimension. That is (FU) at fixed parameters, in every dimension, for each binder (BREP via Λ on cells, FULL via (FULL-uni), μ by initiality). Cite it: `conservativity-reduction.md` §11, row 6.

**(CYL-ind) as a binder.**
- Comparing ind(A; d) with ind(A′; d′) by ind needs a motive over the telescope, which is the dependent path type over the cylinder A ⇝ A′. That type exists as a lid.
- **(P3)** State that this motive is admissible for (CYL-ind): no gap mark moves in it. That holds when none moves in A or in A′, so it adds no exception to item 1 of §6.

## §3.4 Assembly

- Steps 1–3 and 5 are right.
- **(G1) Step 4.** "The two kinds of change commute, because the cylinders of atoms are natural in the word around them." Naturality gives two composites, lift then representative and representative then lift, that agree up to a cell. For coherence in every dimension, that cell must itself be coherent: every sphere built from such squares has to be filled.
  - It is, because the square is the action of a pure word on a cylinder of atoms. Its filler is (CYL-ind) applied to the word-context, and spheres of these are filled by (CYL-ind) one level up, as in §3.2(a).
  - *This should be written, since it is the step that joins the two inductions.*

## §3.5

- **Typed steps.** The Θ/Θ′ example is right. P(f ◃ (α ∗ β)) has one interchanger and P((f ◃ α) ∗ (f ◃ β)) has two, and they are not ≈. So untyped one-argument steps leave the typed fragment. ✓
- **Lemma 1.** The closed support is ≈-invariant.
  - Every coherence instance coh_{Δ,w→w′}[σ] has w using all of Δ's variables, by fullness. So (ii) drops no atom from the closed support.
  - (U) keeps the atoms of the faces.
  - The descent argument picks members as subterms, so they have smaller derivations. ✓
- **Lemma 2.** The table is right row by row. I checked (SC), the index and (FIL), BREP, FULL, (FULL-mark) and (FIB-coind) against the spec rules.
- **(G2) Certificates.** The construction of j⁺ adds templates to a certificate. A certificate in T has to pass the certificate check: its recipe must be a term, its stages well founded, and its property clause must hold (`reviews/property-certificates-check`).
  - Stages: j⁺ uses k⁺ exactly where j uses k, so they hold. ✓
  - **The property clause for j⁺ is not checked.** The recipe of j⁺ is j's recipe moved by lids along c. Its comparison of two pieces of evidence at s″ is the comparison at s_j, conjugated by c. It is therefore again a term, and the clause follows by (S-conj).
  - Add this sentence, and add j⁺ to the certificate checker's list, or state that the checker accepts j⁺ whenever it accepts j.

## Owners

| Item | Owner |
|---|---|
| P1–P3, G1, G2 (writing them into the note) | "Verify coherence for homwise Steiner diagrams" (author) |
| (P)'s hypotheses against the round-6 follow-up's own wording (§3.1) | the first reader of §3.1 (PR 2578) has it; otherwise the author |

## Addendum: §1.1 (Lemma N), §1 point 2 with §3.3, and §3.6 (PR 2590 version)

*2026-12-23, same reader, at the author's request.*

### Verdict

| Part | Verdict |
|---|---|
| Lemma N | **correct** as a statement about indexes |
| "Theorem G is not used" | **holds only if the user writes the splitting cells at leg types.** If the elaborator inserts them, a Theorem G-type coherence is needed again (N1) |
| §1 point 2 with §3.3, model morphisms | the condition is right. **The reader check as worded fails**, and a repair is given (M1) |
| §3.6 | **correct**, rows 1–4 and points 1, 3 and 4 |
| (Unit) for l ≥ 1 | **I accept the author's correction.** My `g-loops-all-shapes` §9.2 item 3, "goes through", was wrong. I(p, 1) and I(q, 1) remain and are not ≈ 1 |

### Lemma N

The proof is right.
- The prefix D of nf Θ and the prefix of Θ have the same free algebra, because they have the same variables and boundaries with equal values.
- Relative (P) gives lifts L(v) with prescribed boundaries L(∂v), chosen once for each value, by dimension.
- By induction on the variables, Θ ≈ Θ′ (same variables, in order, with ≈ boundaries) gives literally equal prefixes, hence equal L, hence nf Θ = nf Θ′.

It does not need L to be computable.

### N1. Where p_κ comes back

Over nf Θ the leg types are P(L(w))[γ]. A user who builds a cone from their own Θ has entries typed P(w)[γ], or by a word the user wrote, and these are **not** ≈ to P(L(w))[γ]: one interchanger against two. §1.1 says that "a splitting cell is needed … the elaborator can insert it". Two cases follow.
- **The user writes the splitting cell.** Then nothing implicit happens, no p_κ occurs, and "Theorem G is not used" is right. The restriction on the user has moved, not gone: they write a comparison at such legs, as before. The bullet "no restriction is left for the user" should then be weakened.
- **The elaborator inserts it.** That inserted cell is a p_κ, for κ : w → L(w). Uniqueness over the generic shape (HSS) settles one insertion. But in T_≈ the user's entry may reach the leg type by a word conversion q that is available only after γ, for example once some cell goes to a unit. Two such routes give a loop s[γ] ; q ; q′⁻¹ ; s′[γ]⁻¹. That is exactly the loop p_κ[γ] ; q⁻¹ of Theorem G, and at γ(w) = a ∗ a the danger case π₂(ℝP²) applies.

  **So implicit insertion needs Theorem G** in the form "inserted splittings agree with word conversions after γ", or the insertion is restricted to a form that never meets such q. One example of the latter: insert only when the entry's type is literally P(w)[γ], with no conversion.

*Recommendation.* State §1.1's convention as "the surface identifies the limits, and the user, or an elaborator step restricted as above, supplies splittings at legs". Then Theorem G is not used. If unrestricted implicit insertion is wanted, keep Theorem G and its inputs as the justification of that convenience only.

### M1. Model morphisms (§1 point 2, §3.3)

The condition, Δ = Δ₀[a] and Δ′ = Δ₀[a′] with a ≈ a′ over Γ, is right. The reader check, "a subword over Γ is fixed by every model morphism, so its value has to be the identity on it", **fails as worded** if the computed types recurse into the syntax of Γ-subwords.
- Take u = f ◃ (α ∗ β) and u′ = (f ◃ α) ∗ (f ◃ β) over Γ.
- With identity legs at Γ, P_h(u) contains the interchanger at a unit, I(1, α ∗ β), and P_h(u′) contains two, I(1, α) and I(1, β).
- Clause (ii) never applies to interchangers, so these are not ≈ 1, and the two types are not ≈.

**Repair.** Define the computed types of h's entries with every maximal Γ-subword **abstracted**, as a parameter of the template Δ₀. Then P_h is computed generically over Δ₀, with h's legs at those parameters put to 1 afterwards. The types for a and a′ are then instances P(w)[1, a] and P(w)[1, a′] of **one** template, so they are ≈ by congruence. Point 2 already allows this, since it asks for Δ₀[a]: say that Δ₀ is taken with its Γ-subwords abstracted. Then the reader check is not needed.

### §3.6

- *Point 1* is right: Lemma M with (CYL-ind) on □_t, and marks are properties.
- *Row 1* is right. The equivalence σ ⇝ σ′ is a model morphism once σ′ is a model, and the marks of σ′ come from point 1. (BREP-cone) then gives the cell.
- *Rows 2–4* are right.
- *Point 3:* loops go through the lifting rules one level up, with (FU) at cells as in P2.
- *Point 4* is right. The side condition of (SLOT-coh) reads heads and images, not marks, and `closure` adds no term. This **closes row 6′** of `conservativity-reduction.md` §11 (planar substitution along a moving profile), subject to this reading.

### Effect on my dimension-3 search

If §1.1 stands with the user writing splittings, or with restricted insertion, Theorem G and its inputs are not used, and neither are (CL), (LF), (LF-χ) and T-1. The search is then moot for Theorem F. It still checks a coherent choice for an elaborator that does insert splittings without restriction (N1). It is with "Settle what the surface may identify", who can pause it.

## Addendum 2: (P)'s hypotheses against the round-6 follow-up, and the templates j⁺ against (FIB-coind)

*2026-12-23, same reader, at the coordinator's request.*

### (P) as the follow-up states it (`conjectures/answered/semistrict-surface-heads-r6-followup-2026-12-22.md`, §1 and §3.1)

| What the note needs | What the follow-up says | Match |
|---|---|---|
| any finite pure computad, with loops, identity boundaries and compound boundaries | "Let D be **any** finite raw pure computad, with its actual attaching terms" (§1). Raw substitutions "including a map to a context with compound attachments" (§3.1) | ✓ |
| marked variables | "A mark on a variable may be forgotten here" (§1). "Forgetting input marks … is safe in that direction. Restoring them preserves the evidence" (§3.2) | ✓, which is P1 as written in PR 2590 |
| two raw cells with the same quotient and fixed boundary are joined | "A raw tuple with exactly the prescribed quotient has the constant decoration. Two such configurations can be joined, and every prescribed boundary of joins can be filled" (§3.1) | ✓, which is exactly the collapse lemma's step 3 |
| substitution carries joins | "the tuple, its path and all its joins reindex together" (§3.1) | ✓ |
| **unconditional** | "**conditional on** the arity, model structure and chart resolution inputs" (§0, item 1), that is AU and WD, with the correction for action on constants | **the note must say "conditional on AU and WD"** (§4 row 1 lists them as inputs, but §3.1 quotes (P) without them) |
| V_∞'s equality is that of ≈ | "These are auxiliary theories. Their equations include the required pure equations. **Equality in them need not be the least R6 relation**" (§1) | **only the direction ≈ ⇒ equal value holds.** See H1 |
| a statement about joins, not literal identities | "**Scope.** This is a homotopy-fibre version … It does not prove that e_∞ is a trivial fibration … Nor may one transport an arbitrary unlabelled loop as though it had that square" | ✓ for the collapse lemma: κ[σ₀] has literally the value 1, so its decoration is constant, not an unlabelled loop |

**H1. Lemma N uses the converse direction.**
- Lemma N says each boundary of nf Θ is **≈** to Θ's. But L(w) is only known to have the same V_∞-value as w, and the follow-up warns that V_∞ may identify more than ≈ (identity prescription, padding, changes of a generic type).
- **Repairs**, either of them:
  - weaken to "has the same V_∞-value", and let the elaborator insert the decorated comparison, given by (P), for θ's entries. This is one more insertion, contractible, and it does not touch legs;
  - show that the extra identifications of V_r on pure terms are instances of (U) and (A). Then V_∞-equality on pure terms is ≈.
- The collapse lemma, Theorem F part 1, and §3.4 step 2 use only ≈ ⇒ equal value, which holds. **So §3.1 stands, quoted with "conditional on AU and WD".**

### The templates j⁺ against (FIB-coind) (spec §3.9)

The grammar is checked clause by clause.
- **Context:** (Θ_j, s″, c) with c marked `inv`. Hypothesis marks are allowed. ✓
- **Conclusion:** "s″ carries Q", a fibration mark, never `inv`. So "No Inv templates" holds. ✓
- **Cells:** j's recipe cells moved by lids along c. These are terms with no instance of a template being defined, because j's have none, and lids add only (CYL-ind) and comp. ✓
- **`inv`/`ps` evidence:** moved by conj. Conj of complete evidence is complete. ✓
- **Members `inst k⁺ (σ, s′, c′)`:**
  - the conclusion is at s′, the cell the clause names, as written ✓;
  - the arguments, including c′, are complete evidence, built from the variable c and pure comparisons ✓;
  - k⁺ is a template of the same certificate, which a member may instantiate ✓;
  - the stage is k's stage ✓.
- **`plain e` members:** `plain (conj(c; e))`. ✓
- **The set stays finite** (one j⁺ for each j), and the stages are unchanged. ✓
- **Joins:** (S-conj), as PR 2590 now says. ✓

**So j⁺ passes the checker's grammar wherever j does**, with two precisions to write in:
- **C1. Members of ∀-clauses.** "δ is moved back along c first" must produce a member `inst k⁺ (σ(δ₀), s′, ĉ)`, with ĉ : δ₀ ⇝ δ the cylinder over c. It must not be j's member at δ₀ moved to δ: the grammar allows moving a member only along a *displayed limit comparison*, and a cylinder c is not one. This is the same pattern as `inst(ind(…))` in spec §3.9.
- **C2. The base.** If the conversion also changes the base T of Q, c must be a cylinder of the pair (s, T), and j⁺'s context must carry the moved base. Otherwise "s″ carries Q over T" is ill-typed.

| Item | Owner |
|---|---|
| "conditional on AU and WD" in §3.1; H1; C1; C2 | "Verify coherence for homwise Steiner diagrams" (author) |

## Addendum 3: where AU and WD stand, §1.2, and a final reading (version a1c335e7)

*2026-12-23, same reader, at the coordinator's request.*

### 3.1 The inputs of (P), with their readings

The round-6 follow-up proves (P) **conditional on** the following inputs. Each was traced to the note that proves it and the thread that read it.

| Input | Proved in | Read | Status |
|---|---|---|---|
| AU: the rank operad, subdivisions, the action, strict evaluation and return (§§3–8) | `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`, Part AU | "Check the semistrict surface answers independently" (`archive/reviews/semistrict-surface-answers-2026-12-22.md` §2), at argument level. It does **not** use the unverified R3.2–R3.4 | argued, read |
| WD: the D₀ resolution, with (K1)–(K4) | `whisker-distribution-resolution.md` | this thread (`reviews/whisker-distribution-resolution-recheck-2026-12-22.md`), with a brute-force test with a control | argued, read |
| The follow-up's relative steps (§§1–2: sections, rectification under points, return) | the follow-up | "Verify the repaired inner interchange proof" (`reviews/semistrict-surface-heads-r6-response-check-2026-12-22.md`) | argued, read |
| Raw model structure for the variable rule | `raw-homotopy-variable-form.md` | PR 980, independent check | argued, read. It rests on fullness, `lax-sc-completeness.md` Theorem 1: on paper, from Steiner and published results, **modulo Lemma 1.3 of `surface-conservativity.md`, argued** |
| **Left properness** | unit-condition r6, "Properness and comparison of model structures" (`archive/conjectures/answered/catt-models-unit-condition-r6-2026-11-20.md`) | **read here for the first time, at argument level (§3.2)**. Earlier only its hypotheses had been checked | argued, read |
| Berger–Moerdijk; properness of simplicial presheaves | published | – | published |

**So every input of (P) has now been read by a thread other than its author.** None is machine-checked. The one input with an *argued but unread* lemma under it is fullness: Lemma 1.3 of `surface-conservativity.md`. I have not read it here; owner below.

### 3.2 Left properness (unit-condition r6), read

The claim is that chart realization E takes a pushout D = B ⊔_A C along a raw cofibration to a homotopy pushout. With preservation and detection of weak equivalences by E, that gives left properness.
1. *The cylinder K and the collapse k : K → ND.* It suffices that k induces an equivalence on derived maps into every local arity presheaf H. ✓
2. *Relative rectification.* A presheaf separated on globes has its derived maps to H represented by S → T ← H, with T strict and with fibrant matching maps.
   - The cellular replacement M is separated, because restriction to the generating globes keeps the tags and a substitution is determined by its values on generators.
   - The double mapping cylinder is separated by its time coordinate.
   - Heads are extended by lifting against matching fibrations. ✓
3. *The disks S_r.*
   - A derived map S_r → H becomes B- and C-families with an A-homotopy, strict on ∂Δ^r.
   - T(B) → T(A) is a Kan fibration, since A → B is a cofibration and T has fibrant matching maps. So the A-homotopy lifts relative to ∂Δ^r.
   - At the far end the restrictions agree, so the strict pushout T(D) = T(B) ×_{T(A)} T(C) gives a D-family.
   - The homotopy back, by max(s, t), is relative to the boundary. ✓
   - Every relative disk problem along k is solved up to homotopy, so k is an equivalence on derived maps. ✓
4. *For the variable rule.* The argument uses only that the raw algebras are presented by free heads, which gives separation, and that T(–) turns pushouts of algebras into pullbacks, which holds for any algebraic theory. Both hold for the variable form. ✓

**Verdict: correct, at argument level.**

### 3.3 §1.2 (cone entries typed against the written index): I could not break it

The author asked whether congruence of ≈ in θ or c, at one fixed Θ, ever needs N_Θ to commute with a word conversion that exists only for this γ.
- **Changes of c at fixed Θ.**
  - An entry c_τ : X, with X ≈ P(w)[c] by a conversion q that exists only for this c, is elaborated as q° ; c_τ.
  - Then N_Θ[c] at τ is s_τ[c] ∘ q°(c_τ), where s_τ is N_Θ's generic cell, fixed per Θ.
  - Two elaborations differ only in q°. Both are decorated comparisons over the computad of c's atoms with the same ends and values, so they are joined by (P), relative to the boundary.
  - The loop is s_τ[c] ; (q° ; q′°⁻¹) ; s_τ[c]⁻¹, a conjugate of a null loop. **No p_κ occurs**: the only shape-level cell is s_τ, and it is the same on both sides.
- **Changes of θ at fixed Θ.** N_Θ is a substitution, so it acts on the cylinder of θ, which is an instance of Cyl. Naturality holds on the nose. ✓
- **Typed congruence.** c ≈ c′ entrywise gives N_Θ[c] ≈ N_Θ[c′] by congruence, with types P(w)[c] ≈ P(w)[c′]. ✓
- **The cases that would break it** are excluded by the definition. An entry is typed directly against nf Θ when X ≈ P(L w)[c] for this c. Or ≈ relates Λ^Θ c to Λ^{Θ′} c′. Neither happens.

**Three precisions.**
- **S1.** Put N_Θ := id when Θ is already normal. Otherwise a kernel expression over a normal index is not read as itself, and Theorem F part 3 ("an expression of T is an elaboration of itself") fails there.
- **S2.** Say how the surface reads a kernel form over a **non-normal** index that the user writes as such. Either it is read as lim_{nf Θ}, and then part 3 holds with "joined by the weak identity lim_Θ ≃ lim_{nf Θ} (`r222-full-kernel.md` §4.8), and N_Θ at the legs" in place of "is itself". Or it is read literally, and then §1.1's convention applies only to surface forms. The note says both: "kernel terms over an index that is not normal are still expressions of T_≈" and "the surface forms … stand for the kernel forms over nf Θ".
- **S3.** N_Θ⁻¹ is not a literal inverse. The β and η of Λ^Θ and ℓ^Θ hold up to the fixed cell N_Θ⁻¹ ∘ N_Θ ≃ 1, chosen with N_Θ. Since it is fixed per Θ, it creates no loops. Say so in the definition.

### 3.4 Final reading of the rest

- **(i′)** (≈ on pure terms is equality in V_∞) is sound for Theorem F, because (P) is about V_∞. Two consequences should be stated:
  - ≈ is now **at least** the R6 relation on pure terms, and possibly larger (the follow-up's identity prescription and padding);
  - "Interchange is never identified" now needs that V_∞ does not identify an interchange. It does not: AU's list model satisfies all of V_∞'s equations and separates E(a, a) from the identity (`semistrict-surface-answers` §2, "Consistency"). Cite that.
- **§3.1 still quotes (P) without its condition.** Add "conditional on AU, WD and the inputs of §4 row 1", and expand row 1 as in §3.1 above.
- **§6** should list Lemma 1.3 of `surface-conservativity.md`, under fullness, as the one argued input that has not been read.
- **§4, row 9 (Lemma N)** now uses (i′), and is right with it.
- **§§2, 3.2–3.6 and 5:** no new findings. Rows 5, 9, 11 and 12 of §4 are this thread's readings, and they are recorded correctly.

**What the ledger can say.** Theorem F is **argued, and every part has been read**, relative to:
- the published results of §3.1;
- AU, WD, the follow-up's relative steps and left properness, all on paper and read;
- fullness, on paper, with one argued and unread lemma (Lemma 1.3 of `surface-conservativity.md`).

Only the unfolding of opaque definitions is machine-checked.

| Item | Owner |
|---|---|
| S1–S3; (i′)'s two consequences; the condition in §3.1 and row 1; §6's new row | "Verify coherence for homwise Steiner diagrams" (author) |
| A reading of `surface-conservativity.md` Lemma 1.3 | this thread, next |

### 3.5 Lemma 1.3 of `surface-conservativity.md`, read

The proof for two-tier L in the variable form is R2 and R4 of `reviews/strict-surface-two-tier-2026-12-16.md`. They were written by the checker, "Check strict surface conservativity", and no one had read them since. I read them now.
- **R2, the partial evaluation relation R.**
  - Fact 1: on typed terms, ⟦t⟧_v = v_*⟦t⟧, so R coincides with ≡_𝔉. ✓
  - Fact 2: R is a congruence for `coh`. The head's value depends on A only through its generic images over Δ, and on the arguments only through their values, including the condition that they form a Δ-diagram. ✓
  - Fact 3: ⟦t[σ]⟧_v ≃ ⟦t⟧_{⟦σ⟧_v}. Evaluation is strict only in the variables that occur, and a coherence needs all of Δ's variables. So definedness agrees on both sides, and well-typed σ sends valuations to valuations. ✓
  - Fact 4 follows. ✓
- **R4, Var = closed support for surface-typed terms.** The induction is the kernel one, plus the case (conv). In that case Var(t : B) = Var(t) ∪ Var(B), and Var(B) = Var(A), because ⟦A⟧ = ⟦B⟧ have the same boundary cells and the induction hypothesis applies to the boundary terms. ✓

**Verdict: correct, at argument level.** So the fullness input of (P) has **no unread argued lemma left**. With §3.1 above, **every input of Theorem F has been read by a thread other than its author.** Not formalized: the partial evaluation of R2 and the (conv) case of R4.

### 3.6 Last check, against PR 2635 (§§1.1–1.2 as merged)

S1–S3, the two consequences of (i′), the condition on (P) in §3.1 and the inputs of row 1 are in, as asked.
- **S2, as the author chose it.** The surface form unfolds to the kernel form over nf Θ. A kernel form over a non-normal Θ is read literally. This is consistent:
  - an elaboration of a literal kernel form over Θ inserts only the q° of the entries, at that fixed Θ, so no N_Θ and no p_κ occur;
  - nf is idempotent, because nf Θ ∼ Θ, so Lemma N gives nf(nf Θ) = nf Θ. So "N_Θ = id when nf Θ is Θ" is well defined, and the normal indexes are exactly the fixed points;
  - part 3 holds unchanged.
- **One wording point, not a gap.** The surface forms lim_Θ, Λ^Θ and ℓ^Θ must be distinguishable from the kernel forms by syntax, so that the reader knows which reading applies. §1.1 implies this ("two different expressions") but does not say how they are written.
- §3.1's condition and row 1's five inputs match §3.1 of this addendum.

**Verdict.** Nothing further to report. Theorem F is argued and every part has been read, relative to the inputs in §4, all on paper and read. Only the unfolding of opaque definitions is machine-checked.
