# Attack on the three simplifications (`three-simplifications.md`)

*2026-12-28, ledger S149. Thread "Check kernel derivations and decidability", at the request of the coordinator. The note answers an outside report that Anthony passed on. The report is input, not instructions. The note was read at PR 4223, before it was merged. I read it against the sheet, `lax-sc-completeness.md`, `one-contraction-rule.md` with its review, and `archive/design-decisions.md` §§5.9 and 5.10. I also reran its probe, `tools/gray/chain_witness.py`. The coordinator asked three things:*
- *Is the note right?*
- *Should each change exist, by standards 5 and 14?*
- *Can the kernel compute w itself?*

*The coordinator also asked me to try to build a term that the witness rule accepts and today's rule cannot derive.*

## 0. Verdict

| | Right? | Should it exist? |
|---|---|---|
| **1.** w in the term | Right over pasting contexts with one input. Over contexts with cells of type ≡, and over trees, the translation is not proved (W-1, W-2) | **Not in this form.** The kernel can compute w where it is unique, and that rule is better by standards 5 and 14 (W-3) |
| **2.** (con) beside (coh) | Right. The worry about the later entries Φ is unfounded (W-5) | **Yes.** It makes the sheet's own derived (ind) primitive, and removes the pattern machinery that existed only to derive it (W-6) |
| **3.** (prod) at 0 and 2 | Right | Yes |

**No counterexample.** Over a pasting context without cells of type ≡, every type that the witness rule inhabits is inhabited today. This is Theorem 1 of `lax-sc-completeness.md` (fullness, read), and Proposition 1 of the note is that theorem used head by head. The same argument was already made once, for (D-gen), in Theorem 6.4 there. A search over small contexts would only test Theorem 1 again. The search worth doing is where Theorem 1 does not reach, which is W-1 and W-2. My probe rerun is in §1.3.

## 1. The witness rule

### W-1. Contexts with cells of type ≡: the translation has to stay operation-free

Proposition 1 has to send a head to a term that can itself stand in the type of a later head. So t\* must be built from variables and coherences only. Derived (ind) or (coh′) will not do, since neither may occur in a pattern (sheet §4). The sketch in §1.3 of the note goes the right way, but two steps are missing.

1. **Moving v₀ to Θ.** v₀ is over Θ₀. There need not be a variable substitution Θ ⊢ ε : Θ₀. Take Θ = (w, x, f : w → x, y, c : x ≡ y, z, g : y → z). Then ε(x) would have to be x for f and y for g. There is an operation-free ε that sends each variable of Θ₀ to itself moved along the contracted cells, for example g ↦ |c| ; g. It is a whiskering by |c| in each dimension. Each value is an operation-case head over a ⊢ct sub-context whose contraction is a disk. With it, ⟦ε(v)⟧ = v. *This should be written in, with the induction on dimension.*
2. **Correcting the boundary.** v₀[ε] has type t\*[κ][ε] → u\*[κ][ε]. This has the right values, but it is not literally the type t\* → u\*. KC over Θ needs EL over Θ. EL needs Lemma 4.2 over ⊢ct: Var(t[κ]) is a pasting sub-context of Θ₀, and *its preimage in Θ, together with the cells of type ≡ that join it, is a ⊢ct sub-context*, plus strengthening there. The second half of this is not proved anywhere. It is the actual gap.

*Owner:* "Consider three simplifications to the checker's rules". The two steps above are the route. A machine search would fit here: build ε and the corrections for every ⊢ct context with at most two cells of type ≡ over a pasting context of dimension ≤ 2. If a type is found that the witness rule inhabits and no operation-free term does, it is the counterexample the coordinator asked for.

### W-2. Trees and the gap clause

These are not covered, as the note says.
- **The gap clause** (§1.4 of the note) restricts w to generators whose positive-dimensional entries sit at vertices with their shape in gap g. In my reading, this sub-complex is closed under ∂, so the boundary equation makes sense in it. It is the part of the Gray tensor of the shapes in word order that today's τ_T lies in.
- **Proposition 1 needs Theorem 1 for trees.** Currying (`one-pasting-rule.md` §3) is the right tool, but it carries *types* across, and Proposition 1 needs it to carry *values*, so that w is sent to the cell of the curried context. That is one lemma to state and prove.

*Owner:* same thread.

### W-3. The kernel can compute w where it is unique. That rule is the better one

The note (§1.1) shows that w is not determined by the type in general. It concludes that w must be displayed. But there is a third rule between today's and the note's.

> **(coh!)**  SC(Δ, t →_A u) holds iff 𝔉(Δ) has **exactly one** cell from ⟦t⟧ to ⟦u⟧ (in the gap of A). For t ≡ u it must also be an identity, that is, ⟦t⟧ = ⟦u⟧.

1. **It contains both of today's cases.**
   - *Coherence case:* w = ∅ is a witness. Any other witness w′ would be a nonempty positive chain with ∂w′ = 0. Loop-free bases have none. The probe found "closed nonzero 0" in all 12 homs.
   - *Operation case:* τ_Δ has the top dimension of its hom, since dim λΘ = dim Θ and dimensions add under ⊗. So every witness w lies among the top generators, w ⊆ τ. Then τ − w is a positive cycle, so it is 0.
2. **A cheap test for uniqueness.** Two witnesses w ≠ w′ give a cycle w − w′ of degree n + 1. The complex λΘ₁ ⊗ … ⊗ λΘₖ has the homology of a point, since each λΘ does, so by Künneth the cycle is ∂z for some z of degree n + 2. So **if the hom, restricted to the gap, has no generators of degree n + 2, then w is unique.** This test alone covers today's operation case. The probe agrees: in all 12 homs, every pair in the top dimension has exactly one witness, and every pair with two or more witnesses is below the top.
3. **What it accepts beyond today.**
   - Coherences with unused variables (w = ∅).
   - Heads with a unique witness that is not total: in the note's count, 18 of the 21 refused types that have another witness.
   - It inhabits no new type, since it is contained in the witness rule, which Proposition 1 covers.
4. **By standard 5,** the term stays coh_{Δ,A}[σ]. "Δ and A determine the head" is kept, in Rocq too. The principle is CaTT's own: *a coherence exists where the space of fillers in the free model is contractible*. 𝔉 has discrete spaces of cells, so contractible means exactly one. Today's two cases are two syntactic sufficient conditions for this. (coh!) states the condition itself.
5. **By standard 14,** the note's rule adds a datum to every coherence term, and makes a coherence no longer a function of its type. The reason given is that the checker then does no search. That is a fact about the checker, not about the mathematics. (coh!) removes the same things from the sheet: the two cases, Var and the variable condition. It adds no datum. Its cost is the uniqueness check.
   - When w = ∅, or the test of point 2 applies, the check is immediate.
   - Otherwise it is a finite search over 0/1 solutions of ∂w = d. Its complexity is open, and by standard 1 that is no reason against.
   - The elaborator may pass w as a hint, outside the term, so that the checker only has to rule out a second witness.
6. **Completeness** is no longer true by definition, as it is for the note's rule. For a type with two witnesses the term is a composite, as today, by Theorem 1.

*Recommendation:* develop (coh!) in place of the displayed w, and keep displayed w as the fallback if the uniqueness check turns out to be expensive in practice. *Owner:* "Consider three simplifications to the checker's rules". It should measure, on the vignettes' 3,743 questions, how often the cheap test of point 2 decides.

### W-4. Smaller points on §1 of the note

- **Is the sheet shorter? Less than the note says.** τ stays on the sheet in any case: (arrow)'s c[i], (tensor)'s a₁ ⊗ … ⊗ aₙ, τ_T for trees, and the pseudo criterion. So the total cell does not leave the sheet. Only its role in SC does. The note's own rule removes Var and the split, and adds displayed chains. That is about even. (coh!) is strictly fewer ideas.
- **t ≡ t\* is one head in the new system.** The note (§1.6) says that canonicity needs t ≡ t\* besides Proposition 1. In either new rule this is a single head of the coherence case: equal values, w = ∅, with unused variables allowed. So the relative canonicity reduction gets simpler, and the general OP-inv of §1.4 follows from today's OP-inv, (COMP) and (S-conj) through it. Write this in.
- **0/1 coefficients.** The probe confirms it, with max coeff 1 in all 12 homs. The note should cite it for cells and not only for supports: Steiner 2004, for loop-free unital bases.

### 1.3 The probe, rerun

I ran `chain_witness.py` from PR 4223 as it stands. It takes 2 s. In all 12 homs the cells by the rule are the composites of generators, no positive cycle exists, and the max coefficient is 1. The counts of pairs with k witnesses, by dimension, satisfy W-3 points 1 and 2:
- D²⊗D² has dimension 4: 1 pair with 1 witness, and in dimension 3 one pair with 2.
- vert2⊗D¹ has top 3: all 5 pairs with 1 witness.
- (a;b)⊗(c;d) has top 2: all 30 pairs with 1 witness.

## 2. One contraction rule

### W-5. Later entries are not a problem

Step 2 of `one-contraction-rule.md` §4 already uses (con) only with nothing after E:
1. Move φ back along e with Φ empty, to get φ₀ := back(φ) : Φ[δ].
2. Work over Γ, z₀ : Φ[δ], E, which has E last, and get a term of C(e, fwd(z₀)).
3. Replace fwd(z₀) by a new variable z along w : fwd(z₀) ≡ z. This is again (con) with E′ = (z, w) last, and u = fwd(z₀) does not mention z.
4. Only at the end substitute z₀ := back(φ), z := φ, w := the derived cell. This is an ordinary substitution from Γ, E, Φ.

What makes it work is that z₀ is kept a variable until the end. If back(φ) were put in at once, u would mention z and the (≡) form would not apply. The note should say this in one sentence, since the old step 2 leaves it implicit. Entries of Φ of sort ⋆ do not depend on E. So point 4 of §5 of the note holds.

### W-6. Should it exist? Yes, and the sheet already almost says so

- The sheet's derived (ind) (§11, "One instance of (coh′), and of (coh-β)") is exactly (con) at (≡) with p arbitrary.
- The sheet's §6 already says that (nat) and (unit) "have the form of (coh′) and (coh-β)".
- The pattern machinery of the general (coh′) is the set C, ρ and the comparison A[κ] = A₀[ρ]. It is there only so that (ind) can be derived from a rule whose term is a pattern instance.

By the last clause of standard 14, that earlier choice is the one to question, and the mixed system does: the principle "to give a cell over something contractible, give it at the point" becomes the rule, and patterns go. The two objections of `one-contraction-rule.md` are answered as §2.1 of the note says. K-1 does not arise, since (coh)'s types stay coherence-only.

On point 5 of §5 of the note: the general (coh′) is iterated (con) by `one-contraction-rule.md` §4, and that argument needs only W-5. I find nothing in (coh′) beyond it.

*One check left:* where the sheet relies on the specific term of (coh′) to state a later rule:
- (nat) carrying a (coh′) term in a signature (§4, last bullet);
- Theorem R's rows for (coh′) and (coh-β).

The text must be reread with con there. *Owner:* "Consider three simplifications to the checker's rules", with the sheet text.

## 3. (prod)

It holds. `what-could-still-go.md` §3a (read) derives n ≥ 3 from 2 and n = 1 formally. A grep of `spec/` finds P(A₁, …, Aₙ) only at the rule itself, and the n = 0 use in "What rests on what" is kept. It is a special case removed by standard 14. Nothing to add.

## Open items

| Item | Owner |
|---|---|
| W-1: the operation-free ε, and Lemma 4.2 with strengthening over ⊢ct, with a machine search over small ⊢ct contexts | "Consider three simplifications to the checker's rules" |
| W-2: Theorem 1 for trees through currying of values; the gap clause stated as a sub-complex | same |
| W-3: (coh!) in place of the displayed w; measure the cheap test on the vignettes; the complexity of uniqueness | same |
| W-4, W-5: sentences to write in | same |
| W-6: reread the sheet where the term of (coh′) is named | same, with the sheet text |

## Update, 2026-12-28: second look at the repaired note (PR 4228)

The note now takes (coh!) in place of a displayed w, and adds Lemmas 1 and 2, Proposition 1 over ⊢ct, Proposition 2 for trees, the decision steps with measurements, and the text for the sheet. **All of it holds.** Two sentences should be added.

- **Lemma 1 holds.** The crucial step is "c not in Θ_S implies y not in Θ_S". It is right: κ(c) = refl_{κ(y)}, and its type, mention the same variables as κ(y) and its type. A cell c of Θ_S that the full run removes as the y of a higher cell c′ is also handled, since then c′ is in Θ_S by the same step. The variables left in Θ_S are exactly those of S.
- **Lemma 2 holds.** The new case uses that τ(c), being a term of type ≡ over a context without cells of type ≡, is a coherence of the coherence case, so Var-full over its Φ₀. *Add that reason in one clause.* The recursion on ρ is on smaller terms.
- **Proposition 1 holds.**
  - EL is today's coherence case over Θ_S ⊢ct S, with Var read over S.
  - KC is Theorem B, whose whiskering heads by |c| are operation-case heads over ⊢ct contexts that contract to disks.
  - ε comes from KC one variable at a time, as stated.
  
  This closes W-1.
- **Proposition 2 holds,** including level 0 with an object input contracted. Let c : X ≡ X′ be contracted. Moving s : (…, X, … ▸ Z) to the type with X′ needs a map X′ → X in that input, so it uses |c⁻¹|, or |c| when the type goes the other way. c⁻¹ is the coherence of type X′ ≡ X over (X, X′, c), whose contraction is a point. Plugging it in is an operation-case head over a tree with two vertices. *Say which of |c| and |c⁻¹| is used at an input and which after the output.* The summands by fixed 0-cells are right, and parallel terms lie in one summand. This closes W-2.
- **§1.5** is right, including the 3,693 questions that the quick steps settle. The faster step 3 is marked unproved and nothing depends on it.
- **§4, the sheet text and the reread for W-6,** is consistent with the sheet. The contraction text drops the old clause "unless it is itself an entry of C that has not been contracted yet". That is right now that C is all the entries of type ≡, contracted from the highest dimension. Theorem R and canonicity for (coh!) and (con) remain to be read, as §5 of the note says.

**Left:** the two sentences above, and §5 of the note. Owner: "Consider three simplifications to the checker's rules".

## Update 2, 2026-12-28: §5 of the note (Theorem R, canonicity, Lemma P_𝒞)

The note's four questions are answered in order, with one gap (G-1) and one point to state (G-2).

1. **Termination in two stages: right,** also when A or σ contain refused heads. The recursion on T calls itself at σ and at the ends t, u of A, which are subterms. It calls the first stage at v and at t\*, u\*, which have no refused head. So the measure is (stage, size of T). *Condition:* see G-2.
2. **Critical pairs.** No pair is missing among those that involve e and a map. But there is a gap in where e applies:
   - **G-1.** "A coherence that today's rule refuses" has to mean: **a head that is not literally a term of today's system.** That covers two kinds. (a) Heads whose (Δ, A\*) today's rule refuses. (b) Heads that today's rule accepts at A\*, but whose A ≠ A\* because the ends contain refused heads.
   - For kind (b) there is today no clause, since the present clause 2 is for terms of today's system. If (b) were read by values as accepted, both e and the present clause would apply, and the Var check would give different answers for t and t\* (a new term may mention variables that its value does not use).
   - *Repair:* e applies to every head that is not a term of today's system, with v := coh_{Δ,A\*} in kind (b). Then there is no overlap, and L1 holds as stated.
3. **(con) at (≡): right.** p is a subterm, so L1 at p is the induction hypothesis. The leg is built uniformly from (E, C, p, e), so it commutes with substitution literally. At e = (u, refl_u) it is (con-β).
4. **Theorem R, P1: right.** The step from E_A to R_A attaches h with its boundary already present, together with an identification with an existing cell of the free object on Δ₀. That is a trivial cofibration whatever the cell is. So P1 needs only that some cell exists. Uniqueness, totality and Var are not used.

- **G-2 (to state).** In clause 2, the ends of v[σ] are moved to the ends of T. This must be done by cells that are already defined: the squares ⟦t⟧ (second stage, a subterm) and ⟦t\*⟧ (first stage), joined at their normal cells by NF-coh. Joins t ≡ t\* written as new coherences would themselves be heads of kind (b) and need the clause again. That recursion terminates too, since t\* has no refused head, but then the measure has to say so. The simplest is to state the first reading.

Canonicity (step 4, with t̂ := t\* moved and t ≡ t̂ one coherence) and the algorithm (evaluate t\* and compose with the join) hold.

**Left:** G-1 and G-2, owner "Consider three simplifications to the checker's rules". With them, §5 holds, and the text of §4 can go on the sheet.
