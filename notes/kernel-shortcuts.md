# Rules that the kernel does not need

*2026-12-22, ledger E32. By the thread that keeps `spec/kernel-summary.md`. A kernel should have no rule, judgment or evidence form that the others already give. This note lists every such item found in the sheet and in spec chapters 0–9, where its derivation is, whether anyone has checked it, what else uses it, and what removing it takes.*

A derived rule that is removed is still available: the elaborator writes out the term or the evidence, and the checker checks it. The one reason accepted here for keeping a derivable rule is that checking would stop being decidable. Shorter terms and faster checking are not reasons.

Reviews are in `reviews/`.

## 1. Removed from the kernel

These have a checked derivation, or are only a second name, and no kernel rule has them as a premise. They are now in §11 of the sheet, "Derived rules and definitions (not part of the kernel)", or are gone.

| Item | Derivation | Checked |
|---|---|---|
| (INV-pt) | from (EQ-pt), `collage-rule.md` §5 | `collage-rule-check` §6 |
| (CYL-ind) on telescopes | from (CYL-ind) at one entry, `cylinder-induction.md` §1.1 | `cylinder-induction-prop0-second-check`, `object-mark-certificates-check` §8 |
| `conj` evidence for `ps` and for schemes, (S-conj) | an instance of ind, spec §3.9 | PR 1741, `kernel-soundness-39-7-check` |
| Core(Y) with (CORE-…), T_k(Y) with its lifting rule | terms, `groupoid-core.md`, `k-core-theorem.md` | `core-without-sub-check`, `k-core-theorem-check`, `k-core-inputs-check` |
| (DESC-tr) read as a rule by the checkers | `truncation-descent-derivation.md` | `truncation-descent-derivation-check` |
| (DJ-cocart_L) | the comma certificate at T := ⊤, `former-certificates.md` §5 | `former-certificates-check` |
| (OBJ-k) in any gap, (GRPD-intro) with a restricted premise | GT′, `globe-test-gt-check` §§2–3 | `gt-prime-second-reading` |
| the test `⊢hpol` in the trusted checker | none needed: it changed what is computed, never what is accepted | no base rule was ever enabled, since the theorem each one needed is not formalized |
| the rewriting form of (SLOT-coh) | never in the kernel; it was listed among its rules | |
| (mark), (DES), dλ, dρ, (LAM-inv), (FULL-inv), (GLB-Σ) | second names: (S-mark), (S-proj) at `inv`, its evidence, (LIFT-inv) at two rows, (GLB) at one X | by definition (spec §§3.3, 3.9) |

(DES) keeps its operation symbols t⁻ˡ, t⁻ʳ, λ_t, ρ_t. They are the projections of `inv` at a variable or at `!`, which are new terms.

## 2. Derivable, and still in the kernel

| # | Item | Derivation, and is it checked | Used as a premise by | Removing it takes | Lost |
|---|---|---|---|---|---|
| 1 | (T-init), (T-hom-pt), with `trinit_Δ` and `trhom_C` | `truncation-of-initial-models.md`, `rule-replacements.md` Part B. Both checked | (O-pd), and `trunc n` of any μΔ | elaborator: build the two fillers | nothing |
| 2 | The judgment Γ ⊢ C m for object marks, its entailments, (OBJ-k), (OBJ-seg), (GRPD-intro), (GRPD-intro-rel), `rel` | from the datum, `object-marks-as-data.md`. Being checked. (target) at higher (p, q) is the one part not derived there | (COH), (G-abs), (target), (source), certificates | elaborator: write the data and the evidence. `can` must also accept evidence for a top generator of a coherence | nothing |
| 3 | (DESC-univ) | §3 below, from (DESC_{k+1}) at μ = all. **New, unchecked** | (DESC-tr), disjoint coproducts, both variances | nothing once checked | nothing |
| 4 | At v = −: (DESC-univ), and (DESC_{k+1}) at μ = all | `truncation-from-homs.md` §8.4, spec §9.2. Argued; `kernel-duality-check` F3 | nothing | a definition: restrict the block at v = − to (DESC₀), (FIB-tr), (LOC-fib) and (DESC_{k+1}) at partial μ | the rule text is no longer one statement for both v |
| 5 | Gap marks `mix(P\|Q)`, with (MIX-intro), (source), (closure), `intro`, `conj`, `cut` | t mix(P\|Q) iff the one square □_t is `inv`: Lemma M, `object-mark-certificates.md` §5. Checked | A\ᵐC, (C1′), the marked cotensor of ch. 9 | a definition mix(t) := □_t inv, and a way to declare that a given term is `inv`. BREP entries and hypotheses can now mark only a new variable. (C1′) must then be restated with □ | nothing, if (target) at (p, q) ≠ (1, 1) is kept or derived |
| 6 | (a′) | κ_n has explicit inverse data by (CEN), `residual-beta-gap.md` §§3, 3.3. (CEN) was repaired after `cen-check`, and the repair is unchecked | no derivation uses the mark | the recheck of (CEN), then elaborator work: write inv(κ_n; …) where a user term needs it | the short mark `!` on user terms with κ_n. The evidence is accepted wherever `inv` is asked for |
| 7 | `!` and `can`, `inv(e)`, `dinv` | the same clauses twice, once as a judgment and once at evidence: `can` with every argument `!` is (OP-inv), (INV-fac), …; `inv(e)` is (INV⇒PS); `dinv(e)` is (DES-inv) | everything that asks for a mark | a definition: one judgment "t P by e", each clause stated once with evidence for its arguments, and `!` as notation for the evidence that a search over subterms finds | nothing. The search is syntax-directed, so either form is decidable |
| 8 | (OP-inv), (INV-fac), (INV-obj) | by cylinder induction on the `inv` cells, `cylinder-induction.md` §6. One paragraph, unchecked | (CYL-ind) itself: its cylinders have to be `inv` by some rule | a proof that is not circular in (CYL-ind) | the decidable judgment on composites |
| 9 | (DES-inv), and t⁻ˡ, t⁻ʳ, λ_t, ρ_t as symbols | from (CYL-ind), `cylinder-induction.md` §6. The derivation is short; the change of model is unchecked (`kernel-soundness.md` §46.3) | almost every derivation, and the exception in (coh) | a definition by ind. The exception in (coh) would then be about ind | the ambient model C, where the present rules are sound at infinite towers of evidence and ind is not |
| 10 | (SLOT-coh) beside (SLOT-coh⊗) | the case J = pt, `slot-coherence.md` §2.8. Stated there in one line; the two side conditions have not been compared clause by clause | all of ch. 8 | a definition: state one rule over Π ⊗ J with J = pt allowed | nothing |

**Recommendations.**
- **1, 2: remove.** The change for 2 is drafted in `object-marks-as-data.md` §5 and waits for its check. No open question is left for 1, only the elaborator's terms.
- **3: remove** after a second reading. It is then a derived rule in the sheet's §11.
- **4: remove** with 3. The sheet should then list at v = − only what is primitive.
- **5: remove as a judgment of its own.** `mix` becomes notation, and three evidence forms and three rules go. The work is to let a declaration mark a term.
- **6: remove** once (CEN) has been rechecked. The reason given for keeping it was shorter user terms, which is not a reason for a kernel rule.
- **7: merge.** This is the largest saving in what the checker implements, and it needs no new mathematics.
- **8: keep.** These rules say when a composite is `inv`, and (CYL-ind) reads them. Without them the mark judgment on composites would not be decidable.
- **10: merge** into one rule, once the side conditions at J = pt have been compared.
- **9: keep for now.** Removing it changes which models the kernel has, so it is more than a shortcut. The model question decides it.

**Not known to be derivable, and worth settling.** Each may turn out to be a shortcut.
- **(tr-cc)** and **(DESC-cc)**: §4 below has a route for (tr-cc) from (EQ-pt).
- **`clock`**: **argued derivable 2026-12-22** (`coh1-and-clock.md` §2, unchecked), from a cyclic certificate for Inv. The prefix stays in the finite list, and the growing degree is absorbed by replacing the generic target b with [⟦D¹⟧, b]. The format must allow a transposed member.
- **(S-coh₁)**: **argued derivable 2026-12-22** (`coh1-and-clock.md` §1, unchecked), from (CYL-ind) and two templates per scheme. Only the rule restricted to schemes without ∀-clauses with parameters comes out.

**Checked and primitive:** (coh), (COH-inv), (OP-ps), (PS-fac), (INV⇒PS), (LIFT-inv), (S-mark), (S-intro), (S-proj), (S-∀), certificates and (PROP), (EQ-pt), (CYL-ind) at one entry, the five rows of (LIFT) with their objects, legs and marks, (BREP-cone), (FIB-tr), (tr-mark), (LOC-fib) (derivable only over a finite pasting base, spec §9.2), planar substitution, (SLOT-coh⊗), (A1), (C1′). "Primitive" here means that no derivation is known, or that a countermodel is cited in the chapter.

**Kept by decision:** opaque definitions. They add nothing derivable, and they let a large definition be checked once and used by name.

## 3. (DESC-univ) from (DESC_{k+1})

`dj-over-l.md` §9.6 derives descent for all maps at μ = all from (DESC-univ). The converse holds too, so one of the two is redundant. (DESC_{k+1}) is a row of (LIFT), and (DESC-univ) is a clause of its own, so (DESC-univ) is the one to drop.

**Claim.** Let μ mark every variable of positive dimension, S := colim_Γ[γ], e : Desc(Γ; γ), G := glue(e) with p := gp(e). Then the comparison c : colim_Γ[E] → G is `inv`, by evidence.

*Proof.* Write C := colim_Γ[E], with cocone q_x : E_x → C, and i_x : E_x → G for the restricted cocone, so c ∘ q_x ≅ i_x. For any Z, the projection S × Z → S is `cocart`, by the comma certificate at B = ⊤, and its restriction to the piece x is γ(x) × Z → γ(x).

1. *Maps out of G.* At μ = all, (DESC₁) admits every θ, with no cocartesian condition. A map R(G) → R(S × Z) is a family E_x → γ(x) × Z over γ(x), compatible along Γ by `inv` cells, that is, a pseudo cocone under E with apex Z. So a cocone r under E with apex Z gives v : G → S × Z over S, and f := π₂ ∘ v : G → Z with f ∘ i_x ≅ r_x, compatibly.
2. *The inverse.* Take Z := C and r := q. This gives f : G → C with f ∘ i_x ≅ q_x.
3. *f ∘ c ≅ 1.* Both sides restrict to q along q, by `inv` cells of cocones, so the uniqueness of maps out of C (INIT) joins them by an `inv` cell.
4. *c ∘ f ≅ 1.* Take Z := G. The maps (p, c ∘ f) and (p, 1) from G to S × G over S have the restrictions (p_x, c ∘ f ∘ i_x) and (p_x, i_x), and c ∘ f ∘ i_x ≅ c ∘ q_x ≅ i_x, by `inv` cells compatible along Γ. This is an `inv` θ between their images under R. (DESC₂) gives a cell (p, c ∘ f) ⇒ (p, 1), which is `inv` by (LIFT-inv). Its second component is an `inv` cell c ∘ f ⇒ 1.
5. So inv(c; f, f, l, r; …) is evidence for c. ∎

*What a reader should check.* Step 1 reads a map of descent data into S × Z as a cocone under the total spaces, at variables of every dimension. It is the comparison that already gives (DESC-univ) its statement, where the restricted data are a cocone on G. The model still has to satisfy (DESC_{k+1}) at every θ when μ = all. Its soundness proof may use the fact that pseudo colimits are universal along cocartesian fibrations (Loubaton Thm 3.2.3.15), as `dj-over-l.md` §9.6 does. That is a theorem about the model, not a use of the rule (DESC-univ). `truncation-descent-derivation.md` uses the three rules together, so it is unaffected.

## 4. A route to (tr-cc)

*Sketch.* Let θ : pr₀ ∘ s ⇒ pr₁ ∘ T be distinguished and v : tr_c ∘ s ⇒ T its filler. Let J → W be the pullback of the degenerate cells of c₁*E along the transpose of v, so that a map h : V → W lifts to J exactly when v at h is `inv`. By (EQ-pt) it is enough that J → W is fully faithful and that a generic point of W lifts.
- *Points.* At w, both λ_c and θ are distinguished arrows of E over the same arrow of X, with the same source, and v_w lies over an identity. So v_w is `inv`, by (CF-1).
- *Arrows.* The naturality cell of v at an arrow a of W compares the naturality cells of λ_c and θ at a. Both are distinguished in the hom fibration, because a distinguished family is asked to have this property, so the same argument applies in (CF-hom).
- *Missing.* The second step gives the statement at generic arrows. Full faithfulness asks for it at the generic cell of [⟦D¹⟧, W], so the step has to be repeated at each level, and it is not shown that finitely many repetitions are enough.

The same route may apply to (DESC-cc) at μ = all. At a partial μ, (DESC-cc) says only that v is a cell of Fib(S), and there it can be part of the type of v.

## 5. Who does what

| Item | Owner |
|---|---|
| 1, 2 | "Derive groupoid marks from the core" |
| 3, 4, (tr-cc), (DESC-cc) | "Rewrite the kernel summary sheet" (this note); second reading of §3 requested from "Verify the repaired inner interchange proof" |
| 5, 7 | requested from "Settle the kernel mark judgment" |
| `clock`, (S-coh₁) | "Find unbiased rules for the kernel" (`coh1-and-clock.md`); needs a check |
| 6, 10 | requested from "Settle chapter 8's multimap judgment" (the recheck of (CEN) is already its item) |
| 8, 9 | "Find unbiased rules for the kernel" |
