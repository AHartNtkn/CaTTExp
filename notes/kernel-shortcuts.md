# Rules that the kernel does not need

*2026-12-22, ledger E32. By the thread that keeps `spec/kernel-summary.md`. A kernel should have no rule, judgment or evidence form that the others already give. This note lists every such item found in the sheet and in spec chapters 0–9, where its derivation is, whether anyone has checked it, what else uses it, and what removing it takes.*

A derived rule that is removed is still available: the elaborator writes out the term or the evidence, and the checker checks it. The one reason accepted here for keeping a derivable rule is that checking would stop being decidable. Shorter terms and faster checking are not reasons.

Reviews are in `reviews/`.

## 1. Removed from the kernel

These have a checked derivation, or are only a second name, and no kernel rule has them as a premise. They are now in §11 of the sheet, "Derived rules and definitions (not part of the kernel)", or are gone.

| Item | Derivation | Checked |
|---|---|---|
| (EQ-pt), with `eqpt` evidence | `conjectures/outbox/invertibility-cores-exactness-r6-eq-pt.md`. It uses (GLB) in (MIX-intro), (FIB-tr) and (tr-cc), which therefore carry its strength | `eq-pt-derivation-check-first-reader`, `eq-pt-derivation-check-a` |
| (INV-pt) | from (EQ-pt), `collage-rule.md` §5 | `collage-rule-check` §6 |
| (CYL-ind) on telescopes | from (CYL-ind) at one entry, `cylinder-induction.md` §1.1 | `cylinder-induction-prop0-second-check`, `object-mark-certificates-check` §8 |
| `conj` evidence for `ps` and for schemes, (S-conj) | an instance of ind, spec §3.9 | PR 1741, `kernel-soundness-39-7-check` |
| Core(Y) with (CORE-…), T_k(Y) with its lifting rule | terms, `groupoid-core.md`, `k-core-theorem.md` | `core-without-sub-check`, `k-core-theorem-check`, `k-core-inputs-check` |
| (DESC-tr) read as a rule by the checkers | `truncation-descent-derivation.md` | `truncation-descent-derivation-check` |
| (T-init), (T-hom-pt), with the symbols `trinit_Δ` and `trhom_C` | `truncation-of-initial-models.md`, `rule-replacements.md` Part B | Theorem T twice, `t-hom-pt-lemma-check` |
| (DJ-cocart_L) | the comma certificate at T := ⊤, `former-certificates.md` §5 | `former-certificates-check` |
| (OBJ-k) in any gap, (GRPD-intro) with a restricted premise | GT′, `globe-test-gt-check` §§2–3 | `gt-prime-second-reading` |
| the test `⊢hpol` in the trusted checker | none needed: it changed what is computed, never what is accepted | no base rule was ever enabled, since the theorem each one needed is not formalized |
| the rewriting form of (SLOT-coh) | never in the kernel; it was listed among its rules | |
| (mark), (DES), dλ, dρ, (LAM-inv), (FULL-inv), (GLB-Σ) | second names: (S-mark), (S-proj) at `inv`, its evidence, (LIFT-inv) at two rows, (GLB) at one X | by definition (spec §§3.3, 3.9) |

The elaborator does not build the terms of (T-init) and (T-hom-pt) yet. The native checker (`checker/`) still has (T-init) as a clause, so on this point it accepts more than the kernel.

(DES) keeps its operation symbols t⁻ˡ, t⁻ʳ, λ_t, ρ_t. They are the projections of `inv` at a variable or at `!`, which are new terms.

## 2. Derivable, and still in the kernel

| # | Item | Derivation, and is it checked | Used as a premise by | Removing it takes | Lost |
|---|---|---|---|---|---|
| 2 | The judgment Γ ⊢ C m for object marks, its entailments, (OBJ-k), (OBJ-seg), (GRPD-intro), (GRPD-intro-rel), `rel` | from the datum, `object-marks-as-data.md`. Being checked. (target) at higher (p, q) is the one part not derived there | (COH), (G-abs), (target), (source), certificates | elaborator: write the data and the evidence. `can` must also accept evidence for a top generator of a coherence | nothing |
| 3 | (DESC-univ) | §3 below, from (DESC_{k+1}) at μ = all. **New, unchecked** | (DESC-tr), disjoint coproducts, both variances | nothing once checked | nothing |
| 4 | At v = −: (DESC-univ), and (DESC_{k+1}) at μ = all | `truncation-from-homs.md` §8.4, spec §9.2. Argued; `kernel-duality-check` F3 | nothing | a definition: restrict the block at v = − to (DESC₀), (FIB-tr), (LOC-fib) and (DESC_{k+1}) at partial μ | the rule text is no longer one statement for both v |
| 5 | Gap marks `mix(P\|Q)`, with (MIX-intro), (source), (closure), `intro`, `conj`, `cut` | t mix(P\|Q) iff the one square □_t is `inv`: Lemma M, `object-mark-certificates.md` §5. Checked | A\ᵐC, (C1′), the marked cotensor of ch. 9 | a definition mix(t) := □_t inv, and a way to declare that a given term is `inv`. BREP entries and hypotheses can now mark only a new variable. (C1′) must then be restated with □ | nothing, if (target) at (p, q) ≠ (1, 1) is kept or derived |
| 6 | (a′) | κ_n has explicit inverse data by (CEN), `residual-beta-gap.md` §§3, 3.3. (CEN) was repaired after `cen-check`, and the repair is unchecked | no derivation uses the mark | the recheck of (CEN), then elaborator work: write inv(κ_n; …) where a user term needs it | the short mark `!` on user terms with κ_n. The evidence is accepted wherever `inv` is asked for |
| 7 | `!` and `can`, `inv(e)`, `dinv` | the same clauses twice, once as a judgment and once at evidence: `can` with every argument `!` is (OP-inv), (INV-fac), …; `inv(e)` is (INV⇒PS); `dinv(e)` is (DES-inv) | everything that asks for a mark | a definition: one judgment "t P by e", each clause stated once with evidence for its arguments, and `!` as notation for the evidence that a search over subterms finds | nothing. The search is syntax-directed, so either form is decidable |
| 8 | (OP-inv), (INV-fac), (INV-obj), at evidence | §5 below, from (CYL-ind) and (COH-inv). **New, unchecked** | the bare judgment `!` on composites, and `can` | elaborator: write the evidence of §5 in place of `!` or `can` | see §5: nothing that the whole kernel has |
| 9 | (DES-inv), and `dinv` | §5 below. **New, unchecked** | the bare judgment `!` on t⁻ˡ, t⁻ʳ | the same | the same |
| 10 | (SLOT-coh) beside (SLOT-coh⊗) | the case J = pt, `slot-coherence.md` §2.8. Stated there in one line; the two side conditions have not been compared clause by clause | all of ch. 8 | a definition: state one rule over Π ⊗ J with J = pt allowed | nothing |

**Recommendations.**
- **2: remove.** The change is drafted in `object-marks-as-data.md` §5 and waits for its check.
- **3: one of two clauses goes** (§4): either (DESC-univ), or descent for all maps together with (DESC-cc). I recommend the second. Both derivations need a reading.
- **4: remove** with 3, whichever way 3 goes. The sheet should then list at v = − only what is primitive.
- **5: remove as a judgment of its own.** `mix` becomes notation, and three evidence forms and three rules go. The work is to let a declaration mark a term.
- **6: remove** once (CEN) has been rechecked. The reason given for keeping it was shorter user terms, which is not a reason for a kernel rule.
- **7: merge.** This is the largest saving in what the checker implements, and it needs no new mathematics.
- **8, 9: remove** if §5 passes its check. No reason to keep them is left (§5, "What breaks without them"). The inverses t⁻ˡ, t⁻ʳ, λ_t, ρ_t stay: they are the projections that every scheme has, by (S-proj).
- **10: merge** into one rule, once the side conditions at J = pt have been compared.

**Not known to be derivable, and worth settling.** Each may turn out to be a shortcut.
<<<<<<< HEAD
- **(tr-cc)** and **(DESC-cc)**: §4 below. (EQ-pt) gives (tr-cc) at points and arrows, but not at every level.
- **`clock`**: **argued derivable 2026-12-22** (`coh1-and-clock.md` §2, unchecked), from a cyclic certificate for Inv. The prefix stays in the finite list, and the growing degree is absorbed by replacing the generic target b with [⟦D¹⟧, b]. The format must allow a transposed member.
- **(S-coh₁)**: **argued derivable 2026-12-22** (`coh1-and-clock.md` §1, unchecked), from (CYL-ind) and two templates per scheme. Only the rule restricted to schemes without ∀-clauses with parameters comes out.
=======
- **(tr-cc)** and **(DESC-cc)**: §4 below. No derivation is known, but each can be absorbed into the rule beside it. (EQ-pt) cannot be used, because its own derivation uses (tr-cc).
- **`clock`**: a certificate for an infinite tower of inverses. Certificates of schemes are read as greatest fixed points too, so it may be an instance of a cyclic certificate. In `clock` the prefix grows at each step, and a certificate has finitely many templates, so the template needs a generic cell for the prefix.
- **(S-coh₁)**: a certificate with one template per globe, provided that certificates may use coherences for clause cells without appealing to (S-coh₁) themselves.
>>>>>>> origin/main

**Checked and primitive:** (coh), (COH-inv), (OP-ps), (PS-fac), (INV⇒PS), (LIFT-inv), (S-mark), (S-intro), (S-proj), (S-∀), certificates and (PROP), (CYL-ind) at one entry, the five rows of (LIFT) with their objects, legs and marks, (BREP-cone), (FIB-tr), (tr-mark), (LOC-fib) (derivable only over a finite pasting base, spec §9.2), planar substitution, (SLOT-coh⊗), (A1), (C1′). "Primitive" here means that no derivation is known, or that a countermodel is cited in the chapter.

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

## 4. (tr-cc) and (DESC-cc)

**No derivation through (EQ-pt).** (EQ-pt) is a derived rule, and its derivation uses (tr-cc), (FIB-tr) and (GLB). So no argument for (tr-cc) or (DESC-cc) may use (EQ-pt) or anything derived from it, such as (INV-pt). This rules out testing the filler v at points and at arrows of W and then concluding that v is `inv`. What (CF-1) gives at a generic point w is only that v_w is `inv`. Passing from there to the family is what (EQ-pt) does, and it is part of the content of (tr-cc).

**(tr-cc) can be absorbed into (tr-lift).** (tr-lift) states the lifting property of the one distinguished cell λ_c. State it for all of them:
```
(tr-lift′)  θ : pr₀ ∘ s ⇒ pr₁ ∘ T over c ▹ (π ∘ s), distinguished,   T′ : W → c₁*E over B:   (LIFT) for
                R_{θ,T′} := (pr₁ ▹ –) ∘ θ :  cells T ⇒ T′ over B  →  2-cells pr₀ ∘ s ⇒ pr₁ ∘ T′ over c ▹ (π ∘ s)
```
In words: a distinguished family is cocartesian, as a family.

> **Claim.** Given (FIB-tr) and (tr-mark), (tr-lift′) is equivalent to (tr-lift) with (tr-cc).

*Proof.* Write λ for λ_c ▹ s. It is distinguished by (tr-mark), since a restriction of a distinguished family is distinguished.
- *(⇒)* (tr-lift) is the case θ = λ. For (tr-cc), let θ be distinguished and let v : tr_c ∘ s ⇒ T be its filler, so v ∘ λ ≅ θ. The lift of λ through θ is a cell v′ : T ⇒ tr_c ∘ s over B with v′ ∘ θ ≅ λ. Then (v ∘ v′) ∘ θ ≅ v ∘ λ ≅ θ, so the lift at k = 1 for θ gives a cell v ∘ v′ ⇒ 1, `inv` by (LIFT-inv). In the same way (v′ ∘ v) ∘ λ ≅ λ gives an `inv` cell v′ ∘ v ⇒ 1. So v is `inv`, by evidence.
- *(⇐)* Let v be the filler of θ, which is `inv` by (tr-cc). Then R_{θ,T′} is, up to `inv` cells, precomposition with v followed by R_{λ,T′}. The first is an equivalence, because v is `inv`, and the second has the lifting property. So R_{θ,T′} has it. ∎

This removes a clause and no strength: that a family is recognised as cocartesian from its points and naturality cells is now said openly, in one place. The premise of the row in the table of (LIFT) changes from "λ_c" to "a distinguished θ". Whether this principle follows from (CF-1), (CF-hom), (CF-wh) and transport is open. *New, unread.*

**(DESC-cc) can be absorbed into (DESC_{k+1}).** The rule now has two regimes: at a partial μ it admits only cocartesian θ, and at μ = all it admits every θ, with (DESC-cc) added for the cocartesian ones. A uniform statement is
```
(DESC_{k+1}′)  u, u′ parallel k-cells of Fib(S),  θ : R_μ u → R_μ u′ cocartesian   ⟹   v : u → u′ a cell of Fib(S),   R_μ v ≅ θ
```
at every μ. "v a cell of Fib(S)" includes that v carries `cc`, which is what (DESC-cc) says. This is the statement that R_μ is an equivalence from Fib(S) to the cocartesian part of Desc^μ, as its soundness proof has it. What it no longer gives is descent for all maps at μ = all. `dj-over-l.md` §9.6 derives that from (DESC-univ).

So there are two ways to state descent with one clause fewer, and they exclude each other:

| | Clauses | Derived | Open |
|---|---|---|---|
| A | (DESC₀), (DESC_{k+1}) for all θ at μ = all and cocartesian θ otherwise, (DESC-cc) | (DESC-univ), by §3 | whether (DESC-cc) at μ = all is derivable |
| B | (DESC₀), (DESC_{k+1}′), (DESC-univ) | (DESC-cc), by the type of v; descent for all maps at μ = all, by `dj-over-l.md` §9.6 | whether (DESC-univ) is derivable. §3 does not apply, because its θ is not cocartesian |

*Recommendation: B.* It has one regime instead of two, and its clauses say what is meant: descent is an equivalence, and pseudo colimits are universal along cocartesian fibrations. Under B, item 3 of §2 changes: (DESC-univ) stays, and the all-maps case of (DESC_{k+1}) with (DESC-cc) goes. It needs a check of `dj-over-l.md` §9.6, which is a sketch.

## 5. Marks on composites and inverses, from (CYL-ind)

The first version of this note kept (OP-inv), (INV-fac), (INV-obj) and (DES-inv), for two reasons: (CYL-ind) reads them, and marks on composites would otherwise not be decidable. Both reasons were wrong.

- *(CYL-ind) does not read them.* At one entry its premise is that one cell c is `inv`, by whatever evidence. The cylinders used below consist of given `inv` cells and coherences of the coherence case.
- *Decidability is not at stake.* Evidence is a finite term, and checking it is type checking. The saturation theorem (spec §3.7) concerns a judgment without evidence.

**Claim.** Let coh_{Δ,A}[γ] be of the operation case, and let every top generator g of 𝔉(Δ) have g[γ] `inv` by evidence. Then coh[γ] is `inv` by evidence that uses only (CYL-ind), (COH-inv) and the given evidence. So do (INV-fac) and (INV-obj).

*Proof.* First let each top g contain a variable x with x[γ] `inv` and of positive dimension in its hom, or let all its variables be 1-cells, each `inv`. This covers (INV-fac) and (INV-obj), where the coherence is the generator itself.
1. *Contract.* Let X be a set of such variables, one for each top g (all of them, in the second case). Each x : s → t in X has maximal dimension in its factor, so no variable has x in its type. Deleting x and identifying t with s gives a pasting context Δ′. Let r : Δ′ ⊢ Δ send x to 1_s and t to s. Let j : Δ ⊢ Δ′ send y : t → w to x ; y and whisker the variables above y, and be the identity elsewhere.
2. *The base.* The total cell of 𝔉(Δ′) has lower dimension than that of 𝔉(Δ), so both ends of A[r] name it. Hence there is a coherence k over Δ′ at the type A[r], of the coherence case, and a coherence κ : k ⇒ coh_{Δ,A}[r], also of the coherence case. Both are `inv` by (COH-inv). By (CYL-ind) along κ, coh_{Δ,A}[r] is `inv`.
3. *Back to Δ.* There is a cylinder from r ∘ j to the identity of Δ. Its cells are the x in X and coherences of the coherence case. By cylinder induction on telescopes at the type "coh_{Δ,A} is `inv`", with step 2 at j as base, coh_{Δ,A} is `inv` over Δ with the variables of X marked. Substitute γ.

In general, a coherence of the coherence case joins coh_{Δ,A} to a pasting of whiskered top generators, each of them a single cell. Apply the first case to that pasting, with the g[γ] as its `inv` cells, and move the result along the coherence. ∎

**Claim.** If t : u → v is `inv` by evidence, so are t⁻ˡ and t⁻ʳ.

*Proof.* Induction on (v, t) from (u, 1_u) gives i : v → u with cells i ; t → 1_v and t ; i → 1_u. All three are `inv`, because ind carries the marks of its base. Then t⁻ˡ ≅ t⁻ˡ ; (t ; i) ≅ (t⁻ˡ ; t) ; i ≅ i by whiskers of λ_t and of the cell t ; i → 1_u with coherences, `inv` by the first claim. Move the mark of i along this cell. The case of t⁻ʳ is symmetric. ∎

This also answers the objection in spec §3.3 that a proof of (DES-inv) by inv-intro never ends: here the mark of i comes from ind and not from a tower.

**What breaks without them.**
- *The bare judgment `!`* no longer covers composites, interchangers and inverses. Each use must carry the evidence above. That is longer terms, written by the elaborator.
- *Soundness in the ambient model C at infinite towers of evidence.* These four rules are sound there, and ind is not (`kernel-soundness.md` §46.2). The kernel already contains ind, so as a whole it is already interpreted only in the coinductively complete model and in the marked gluing over C. Nothing is lost for the whole kernel. What is lost is the statement that the fragment without ind, with these rules, is sound in C.
- *Certificates.* A member of a cyclic certificate may not pass through ind, so a certificate that now takes a composite of members by (OP-inv) would need another recipe. The format in the sheet allows no such member. A reader should confirm that no existing certificate uses one.

(OP-ps), (PS-fac) and (INV⇒PS) are not covered. `ps` has no introduction from data, so there is no base from which to start.

*What a reader should check.* Step 1, that Δ′ is a pasting context when several x are contracted at once. Step 2, that k and κ satisfy the condition on variables. Step 3, that the cylinder has no other cells.

## 6. Who does what

| Item | Owner |
|---|---|
| the terms of (T-init) and (T-hom-pt) in the elaborator | "Build a runnable kernel checker and dogfood proofs", requested |
| 2 | "Derive groupoid marks from the core" |
| 3, 4, (tr-cc), (DESC-cc) | "Rewrite the kernel summary sheet" (this note). Second reading of §3: "Extend classifiers and fibration colimits" |
| 5, 7 | "Settle the kernel mark judgment" |
| `clock`, (S-coh₁) | "Find unbiased rules for the kernel" |
| 6, 10 | "Settle chapter 8's multimap judgment" |
| 8, 9 | "Rewrite the kernel summary sheet"; a reader for §5 requested |
