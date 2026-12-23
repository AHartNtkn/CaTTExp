# Rules that the kernel does not need

*2026-12-22, ledger E32. By the thread that keeps `spec/kernel-summary.md`. A kernel should have no rule, judgment or evidence form that the others already give. This note lists every such item found in the sheet and in spec chapters 0–9, where its derivation is, whether anyone has checked it, what else uses it, and what removing it takes.*

A derived rule that is removed is still available: the elaborator writes out the term or the evidence, and the checker checks it. The one reason accepted here for keeping a derivable rule is that checking would stop being decidable. Shorter terms and faster checking are not reasons.

Reviews are in `reviews/`.

## 1. Removed from the kernel

These have a checked derivation, or are only a second name, and no kernel rule has them as a premise. They are now in §11 of the sheet, "Derived rules and definitions (not part of the kernel)", or are gone.

| Item | Derivation | Checked |
|---|---|---|
| (EQ-pt), with `eqpt` evidence | `eq-pt-derivation.md` (from `conjectures/answered/invertibility-cores-exactness-r6-eq-pt-2026-12-22.md`). It uses (GLB) in (MIX-intro), (FIB-tr) and (tr-cc), which therefore carry its strength | `eq-pt-derivation-check-first-reader`, `eq-pt-derivation-check-a` |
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
| the judgment Γ ⊢ C m for object marks, its entailments, (OBJ-k), (OBJ-seg), (GRPD-intro), (GRPD-intro-rel), `rel`, (source) | from the datum, `object-marks-as-data.md` | `object-marks-as-data-check` |
| (tr-cc) | from (tr-lift) at every distinguished cell, §4 | `detection-rules-check` |
| fillers computed by the kernel | nothing to derive: they are supplied in filler tables, `displayed-fillers.md` | `displayed-fillers-check`, `displayed-fillers-second-reading` |
| (DESC-cc), and (DESC_{k+1}) for all maps at μ = all | from (DESC_{k+1}) at cocartesian θ and (DESC-univ), §4.1 | `descent-rule-set-b-check` |
| `tgt` evidence, the graded target clause of gap marks | `components-test.md` Theorem C, `inner-gap-without-globes.md`; it uses (EQ-pt), so the two marks (CONN) stay primitive | `components-test-check`, `inner-gap-and-cart-check` |
| (GLB) at a generic numeral, on both parameters, with 𝔻 → ℕ | `inner-gap-without-globes.md`. (GLB) is now the two premises X := U and X := U ⊗ ΣA | `inner-gap-and-cart-check` |
| (mark), (DES), dλ, dρ, (LAM-inv), (FULL-inv), (GLB-Σ) | second names: (S-mark), (S-proj) at `inv`, its evidence, (LIFT-inv) at two rows, (GLB) at one X | by definition (spec §§3.3, 3.9) |

The elaborator does not build the terms of (T-init) and (T-hom-pt) yet. The native checker (`checker/`) still has (T-init) as a clause, so on this point it accepts more than the kernel.

(DES) keeps its operation symbols t⁻ˡ, t⁻ʳ, λ_t, ρ_t. They are the projections of `inv` at a variable or at `!`, which are new terms.

## 2. Derivable, and still in the kernel

| # | Item | Derivation, and is it checked | Used as a premise by | Removing it takes | Lost |
|---|---|---|---|---|---|
| 3 | (LOC-fib), at both variances | `localisation-from-descent.md`, from (DESC-univ) at the other variance, (FIB-tr) and a certificate. **Unchecked** | nothing | nothing once checked: it becomes a derived rule of the sheet's §11 | nothing |
| 4 | At v = −: (DESC-univ) | `truncation-from-homs.md` §8.4, spec §9.2. Argued; `kernel-duality-check` F3. It uses (LOC-fib), so it excludes 3 | nothing | – | kept if 3 passes its check: one of the two is needed |
| 5 | Gap marks `mix(P\|Q)`, with (MIX-intro), (source), (closure), `intro`, `conj`, `cut` | t mix(P\|Q) iff the one square □_t is `inv`: Lemma M, `object-mark-certificates.md` §5. Checked | A\ᵐC, (C1′), the marked cotensor of ch. 9 | a definition mix(t) := □_t inv, and a way to declare that a given term is `inv`. BREP entries and hypotheses can now mark only a new variable. (C1′) must then be restated with □ | nothing, if (target) at (p, q) ≠ (1, 1) is kept or derived |
| 6 | (a′) | κ_n has explicit inverse data by (CEN), `residual-beta-gap.md` §§3, 3.3. (CEN) was repaired after `cen-check`. The repair was reread by its author on 2026-12-23 (§3.4 there: it matches the check's repair, and two points are added). An independent reading is pending. §3.4 also derives κ_n's *mark* by inv-intro evidence | no derivation uses the mark | the recheck of (CEN), then elaborator work: write inv(κ_n; …) where a user term needs it | the short mark `!` on user terms with κ_n. The evidence is accepted wherever `inv` is asked for | **Done 2026-12-23:** (CEN) adopted, (a′) removed (spec §8.0 item 3). Agda's `Binder/BrepGBMark` still encodes (a′) and is now historical.
| 7 | `!` and `can`, `inv(e)`, `dinv` | the same clauses twice, once as a judgment and once at evidence: `can` with every argument `!` is (OP-inv), (INV-fac), …; `inv(e)` is (INV⇒PS); `dinv(e)` is (DES-inv) | everything that asks for a mark | a definition: one judgment "t P by e", each clause stated once with evidence for its arguments, and `!` as notation for the evidence that a search over subterms finds | nothing. The search is syntax-directed, so either form is decidable |
| 8 | (OP-inv), (INV-fac), (INV-obj), at evidence | §5 below, from (CYL-ind) and (COH-inv). First proof circular; repaired | the bare judgment `!` on composites, and `can` | elaborator: write the evidence of §5 in place of `!` or `can` | see §5: nothing that the whole kernel has |
| 9 | (DES-inv), and `dinv` | §5 below, repaired | the bare judgment `!` on t⁻ˡ, t⁻ʳ | the same | the same |
| 10 | (SLOT-coh) beside (SLOT-coh⊗) | the case J = pt, `slot-coherence.md` §2.8. Stated there in one line; the two side conditions have not been compared clause by clause | all of ch. 8 | a definition: state one rule over Π ⊗ J with J = pt allowed | nothing | **Settled 2026-12-23:** (SLOT-coh⊗) is removed. Its only use, the (HR) cells, is built from the kernel forms (`hr-without-a-rule.md`, S96).

**Recommendations.**
- **3: remove** once checked. Then (DESC-univ) at v = − is primitive (4).
- *Descent* is in its form B since 2026-12-23 (§4): (DESC₀), (DESC_{k+1}) at cocartesian θ, (DESC-univ).
- **5: remove as a judgment of its own.** `mix` becomes notation, and three evidence forms and three rules go. The work is to let a declaration mark a term.
- **6: remove** once (CEN) has been rechecked. The reason given for keeping it was shorter user terms, which is not a reason for a kernel rule.
- **7: merge.** This is the largest saving in what the checker implements, and it needs no new mathematics.
- **8, 9: remove** if §5 passes its check. No reason to keep them is left (§5, "What breaks without them"). The inverses t⁻ˡ, t⁻ʳ, λ_t, ρ_t stay: they are the projections that every scheme has, by (S-proj).
- **10: merge** into one rule, once the side conditions at J = pt have been compared.

**Not known to be derivable, and worth settling.** Each may turn out to be a shortcut.
- **The principle in (tr-lift)**, that a family is recognised as cocartesian from its points and naturality cells: §4 below. (EQ-pt) cannot be used, because its own derivation uses it.
- **`clock`**: **removed 2026-12-23** (S95). No derivation uses it (`inv-certificates-uses.md`).
- **(S-coh₁)**: **argued derivable 2026-12-22**, from (CYL-ind) and two templates per scheme. The derivation is in `coh1-and-clock.md` §1.1 (not in `cylinder-induction.md`, which derives other things from (S-coh₁)). It gives only the rule restricted to schemes without ∀-clauses with parameters. Until it is checked, the rule stays in the kernel.

**Checked and primitive:** (coh), (COH-inv), (OP-ps), (PS-fac), (INV⇒PS), (LIFT-inv), (S-mark), (S-intro), (S-proj), (S-∀), certificates and (PROP), (CYL-ind) at one entry, the five rows of (LIFT) with their objects, legs and marks, (BREP-cone), (FIB-tr), (tr-mark), (tr-lift), (DESC₀), (DESC_{k+1}), (DESC-univ), (CONN), planar substitution, (SLOT-coh⊗), (A1), (C1′), (MIX-intro), (closure), `conj`. "Primitive" here means that no derivation is known, or that a countermodel is cited in the chapter.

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

*Checked 2026-12-23* (`reviews/kernel-shortcuts-desc-marks-check-2026-12-23.md` §1): **correct when every variable of Γ has dimension ≤ 1.** At higher variables, steps 1 and 4 need (L) of §4.1.

*What a reader should check.* Step 1 reads a map of descent data into S × Z as a cocone under the total spaces, at variables of every dimension. It is the comparison that already gives (DESC-univ) its statement, where the restricted data are a cocone on G. The model still has to satisfy (DESC_{k+1}) at every θ when μ = all. Its soundness proof may use the fact that pseudo colimits are universal along cocartesian fibrations (Loubaton Thm 3.2.3.15), as `dj-over-l.md` §9.6 does. That is a theorem about the model, not a use of the rule (DESC-univ). `truncation-descent-derivation.md` uses the three rules together, so it is unaffected.

## 4. (tr-cc) and (DESC-cc)

**No derivation through (EQ-pt).** (EQ-pt) is a derived rule, and its derivation uses (tr-cc), (FIB-tr) and (GLB). So no argument for (tr-cc) or (DESC-cc) may use (EQ-pt) or anything derived from it, such as (INV-pt). This rules out testing the filler v at points and at arrows of W and then concluding that v is `inv`. What (CF-1) gives at a generic point w is only that v_w is `inv`. Passing from there to the family is what (EQ-pt) does, and it is part of the content of (tr-cc).

**(tr-cc) is absorbed into (tr-lift)** (adopted 2026-12-23, spec §9.2; checked in `reviews/small-certificates-collage-tr-lift-check-2026-12-23.md` §3). In this section (tr-lift) is the earlier rule, the lifting property of the one distinguished cell λ_c. The adopted rule states it for all of them:
```
(tr-lift′)  θ : pr₀ ∘ s ⇒ pr₁ ∘ T over c ▹ (π ∘ s), distinguished,   T′ : W → c₁*E over B:   (LIFT) for
                R_{θ,T′} := (pr₁ ▹ –) ∘ θ :  cells T ⇒ T′ over B  →  2-cells pr₀ ∘ s ⇒ pr₁ ∘ T′ over c ▹ (π ∘ s)
```
In words: a distinguished family is cocartesian, as a family.

> **Claim.** Given (FIB-tr) and (tr-mark), (tr-lift′) is equivalent to (tr-lift) with (tr-cc).

*Proof.* Write λ for λ_c ▹ s. It is distinguished by (tr-mark), since a restriction of a distinguished family is distinguished.
- *(⇒)* (tr-lift) is the case θ = λ. For (tr-cc), let θ be distinguished and let v : tr_c ∘ s ⇒ T be its filler, so v ∘ λ ≅ θ. The lift of λ through θ is a cell v′ : T ⇒ tr_c ∘ s over B with v′ ∘ θ ≅ λ. Then (v ∘ v′) ∘ θ ≅ v ∘ λ ≅ θ, so the lift at k = 1 for θ gives a cell v ∘ v′ ⇒ 1, `inv` by (LIFT-inv). In the same way (v′ ∘ v) ∘ λ ≅ λ gives an `inv` cell v′ ∘ v ⇒ 1. So v is `inv`, by evidence.
- *(⇐)* Let v be the filler of θ, which is `inv` by (tr-cc). Then R_{θ,T′} is, up to `inv` cells, precomposition with v followed by R_{λ,T′}. The first is an equivalence, because v is `inv`, and the second has the lifting property. So R_{θ,T′} has it. ∎

This removes a clause and no strength: that a family is recognised as cocartesian from its points and naturality cells is now said openly, in one place. The premise of the row in the table of (LIFT) changes from "λ_c" to "a distinguished θ". The principle does not follow from (CF-1), (CF-hom), (CF-wh) and transport over the base ⊤ (same review §3, modules over (ℤ, ≤)). Whether transport over other bases gives it is open.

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

### 4.1 B is equivalent to the present rules, at every index dimension [2026-12-23, argued, checked]

*Checked 2026-12-23* (`reviews/descent-rule-set-b-check-2026-12-23.md`): **correct, with precisions.** c_v does not occur, and no step uses an unmarked variable. Three facts used silently: E_v is an equivalence at μ = all; the naturality filler of (tr-map) is `inv` there for every map, by contracting ι_v; and the filler of an `inv` θ is `inv` by (LIFT-inv) at BREP.

`reviews/kernel-shortcuts-desc-marks-check-2026-12-23.md` checked §3 and `dj-over-l.md` §9.6. Both are right when every variable of the index Γ has dimension ≤ 1. At a variable v of dimension d ≥ 2 both have a gap. Descent data at v live on P_v := B_v ×_{γ(x)} E_x, with B_v = γ(x) ⊗ Dᵈ⁻¹, and a cocone under Γ lives on E_x ⊗ Dᵈ⁻¹. To pass from the second to the first one needs

> **(L)** Restriction along c_v : E_x ⊗ Dᵈ⁻¹ → P_v is fully faithful.

**The gap can be avoided for B.** The colimit over Γ need not be taken in one step. It is an iterated pushout, and the pieces of that pushout are the B_v themselves, over which E restricts to P_v. So c_v never occurs.

> **Proposition.** (DESC₀), (DESC_{k+1}′) and (DESC-univ) at index contexts of dimension ≤ 1 give descent for all maps at μ = all, for every finite Γ.

*Proof.* By induction on the number of variables of Γ. Let v be the last one, of dimension d ≥ 1, and let Γ′ be the rest, with S′ := colim_{Γ′}[γ]. If Γ has object variables only, the index has dimension 0 and §9.6 applies.
1. *S is a pushout.* A cocone at v is an `inv` cell ι_x ∘ π_v ⇒ ι_y ∘ γ(v) between maps B_v → Z, with its restriction to ∂B_v := γ(x) ⊗ ∂Dᵈ⁻¹ given by the lower variables. Its lower faces are `inv` because μ = all, so the mark on v says that the whole cell is `inv`. Let K := B_v ⊔_{∂B_v} B_v, the pseudo pushout. The two maps and the lower cells give K → S′. So the cocones under Γ are those under S′ ← K → B_v, and S ≃ S′ ⊔_K B_v, by the uniqueness of universal objects (INIT). Both pushouts have an index of dimension 1.
2. *Total spaces.* Let E and E′ be fibrations over S. Over the piece B_v, along ι_x ∘ π_v, E restricts to π_v*E_x = P_v. Over the other copy of B_v it restricts to γ(v)*E_y. Over ∂B_v it restricts to ∂P_v := ∂B_v ×_{γ(x)} E_x.
3. *Maps over S.* By §9.6 at the two pushouts, a map E → E′ over S is
   - a map u′ : E|_{S′} → E′|_{S′} over S′;
   - a map w : P_v → P′_v over B_v;
   - an `inv` cell over K between their restrictions. That is an `inv` cell from w to π_v*u_x, an `inv` cell from w to γ(v)*u_y, read through E_v and E′_v, and their agreement over ∂B_v.

   Contracting w onto π_v*u_x leaves one `inv` cell between maps out of P_v, from E′_v ∘ π_v*u_x to u_y ∘ E_v, relative to ∂P_v. That is the component at v of a 1-cell of Desc^μ(Γ; γ).
4. *Induction.* Maps over S′ are the 1-cells of Desc over Γ′. So maps over S are the 1-cells of Desc over Γ.
5. *The three facts used silently* (check R1–R3).
   - E_v : P_v → γ(v)*E_y is `inv` at μ = all, because it is the transport along the `inv` cell ι_v. Step 3 uses this to read a cell over the second copy of B_v as a cell out of P_v.
   - The naturality filler of (tr-map) along ι_v is `inv` for every map u, cocartesian or not, by contracting ι_v with (CYL-ind). So R(u) is a cell of Desc^μ.
   - The filler of an `inv` θ is `inv`. It is a lift out of a pushout, so (LIFT-inv) at BREP applies.
6. *Higher cells.* The same with E ⊗ Dᵏ for E, since – ⊗ Dᵏ preserves pushouts, relative to the boundary. This gives existence and uniqueness of the fillers at every level. ∎

**So B is equivalent to the present rules.** B gives (DESC-cc) at a partial μ by the type of v. At μ = all, a cocartesian θ has a filler in Fib(S) by (DESC_{k+1}′), and it is joined by an `inv` cell to the one of the Proposition, so that one carries `cc` too. (DESC-univ) is in B unchanged. The converse is clear.

**A falls short by (L), as far as is known.**
- The same induction, with §3 at each pushout, shows from A that glue(e) is the iterated pushout of the E_x and the P_v. That is universality at every index dimension, stated with the pieces P_v.
- (DESC-univ) as stated uses the cells E_v ∘ c_v out of E_x ⊗ Dᵈ⁻¹. Given A, it holds at Γ if a cocone cell at each v of dimension ≥ 2 extends along c_v, and that is the case of (L) for maps into a fixed object.
- So (DESC-univ) at index dimension ≥ 2 contains a case of (L), and A gives it only if (L) can be derived. In B it stays, as part of the rule.

*A smaller set still.* If (DESC-univ) is stated only at index dimension ≤ 1, everything above remains except this case of (L). Every use found so far has index dimension ≤ 1. Whether (L) should be a rule, a theorem or neither is a separate question, with "Extend classifiers and fibration colimits" (C2 of `dj-over-l.md` §16.5).

*What a reader was asked to check (both hold).* Step 1, that the mark on v makes the whole cell out of B_v `inv`, at every d, with chapter 8's reading of cells at a shape input. Step 3, that the contraction of w gives the component of Desc^μ in the form of spec §9.2, faces included.

*B is the form of the spec and the sheet since 2026-12-23.* It has one regime instead of two, it is equivalent to the present rules, and its clauses say what is meant: descent is an equivalence, and pseudo colimits are universal along cocartesian fibrations. The all-maps case of (DESC_{k+1}) is gone, with (DESC-cc), and (DESC-univ) stays. The same holds at v = −, by D.

## 5. Marks on composites and inverses, from (CYL-ind)

The first version of this note kept (OP-inv), (INV-fac), (INV-obj) and (DES-inv), for two reasons: (CYL-ind) reads them, and marks on composites would otherwise not be decidable. Both reasons were wrong.

- *(CYL-ind) does not read them.* At one entry its premise is that one cell c is `inv`, by whatever evidence. The cylinders used below consist of given `inv` cells and coherences of the coherence case.
- *Decidability is not at stake.* Evidence is a finite term, and checking it is type checking. The saturation theorem (spec §3.7) concerns a judgment without evidence.

*Rewritten 2026-12-23.* The first proof used cylinder induction on telescopes, whose own derivation uses (OP-inv) (`cylinder-induction.md` §1.1, step 6), so it was circular. It also contracted several variables at once, which leaves a composite as a component of the cylinder. Both were found, with the repair below, in `reviews/kernel-shortcuts-desc-marks-check-2026-12-23.md` §4. The proof now uses only the one-entry rule. The order is: (CYL-ind) at one entry, then the four rules, then cylinder induction on telescopes.

**(S-conj) at one cell.** If θ : t ⇒ t′ is `inv` and t is `inv` by evidence, then so is t′. This is (CYL-ind) at the entry (t′, θ), with A := "t′ is `inv`".

**Claim 1, (INV-fac) and (INV-obj).** Let g = x₁ ⊗ … ⊗ xₙ be a generator, with context Δ_g. If some xᵢ[γ] with dᵢ ≥ 1 is `inv`, or if all dᵢ = 0 and every xᵢ[γ] is `inv`, then g[γ] is `inv` by evidence.

*Proof.* Take a variable x : s → t of Δ_g as follows: x := xᵢ in the first case, and the last 1-cell in the second.
1. *One entry.* No variable of Δ_g except x mentions t. So (t, x) is the generic point of the based path space at s, over the rest of Δ_g, and (CYL-ind) applies at one entry with A := "g is `inv`".
2. *The base,* at (s, 1_s), first case. Both ends of g's type then name the same cell, and each contains every remaining variable. For n ≥ 2 this holds because each other factor occurs in the boundary next to an end of xᵢ. So there are a coherence k of the coherence case at that type, and a coherence κ : k ⇒ g[s, 1_s] of the coherence case. Both are `inv` by (COH-inv), and (S-conj) along κ moves the mark from k to g[s, 1_s].
3. *The base, second case.* At n = 1, g is x itself, which is `inv`. At n ≥ 2, contracting one 1-cell makes the type of g degenerate, and step 2 applies. ∎

**Claim 2, (OP-inv).** Let coh_{Δ,A}[γ] be of the operation case, and let g[γ] be `inv` by evidence for every top generator g of 𝔉(Δ). Then coh_{Δ,A}[γ] is `inv` by evidence.

*Proof.*
1. *Binary composites.* Let a : u → v and b : v → w be `inv`. Apply (CYL-ind) at the entry (w, b), with A := "a ; b is `inv`". The base is a ; 1_v, which a unitor joins to a.
2. *Whiskers* of an `inv` cell are `inv`, by the argument of Claim 1: contract the `inv` cell.
3. *In general,* a coherence of the coherence case joins coh_{Δ,A} to an iterated binary composite of whiskered top generators. By steps 1 and 2 that composite is `inv` at γ. Move the mark along the coherence by (S-conj). ∎

**Claim 3, (DES-inv).** If t : u → v is `inv` by evidence, then so are t⁻ˡ and t⁻ʳ.

*Proof.*
1. (CYL-ind) at the entry (v, t) gives i : v → u with `inv` cells i ; t ⇒ 1_v and η : 1_u ⇒ t ; i, each from a unitor at t = 1_u. i is `inv`, because ind carries the marks of its base 1_u. The direction of η matters: the proof may not reverse λ_t, since that would use (DES-inv).
2. The cells t⁻ˡ ⇒ t⁻ˡ ; 1_u ⇒ t⁻ˡ ; (t ; i) ⇒ (t⁻ˡ ; t) ; i ⇒ 1_v ; i ⇒ i are coherences and whiskers of η and λ_t. Their composite θ : t⁻ˡ ⇒ i is `inv` by Claim 2.
3. (CYL-ind) at the entry (i, θ) over t⁻ˡ, with A := "a cell i ⇒ t⁻ˡ", gives a cell θ′ : i ⇒ t⁻ˡ from the base 1. It is `inv`, because ind carries the marks of its base.
4. (S-conj) along θ′ moves the mark from i to t⁻ˡ. The case of t⁻ʳ is symmetric, with ρ_t. ∎

This also answers the objection in spec §3.3 that a proof of (DES-inv) by inv-intro never ends: here the mark of i comes from ind and not from a tower.

**What breaks without them.**
- *The bare judgment `!`* no longer covers composites, interchangers and inverses. Each use must carry the evidence above. That is longer terms, written by the elaborator.
- *Soundness in the ambient model C at infinite towers of evidence.* These four rules are sound there, and ind is not (`kernel-soundness.md` §46.2). The kernel already contains ind, so as a whole it is already interpreted only in the coinductively complete model and in the marked gluing over C. Nothing is lost for the whole kernel. What is lost is the statement that the fragment without ind, with these rules, is sound in C.
- *Certificates.* A member of a cyclic certificate may not pass through ind, so a certificate that now takes a composite of members by (OP-inv) would need another recipe. The review found one: `object-mark-certificates.md` §1 takes members from (INV-fac), (OP-inv) and (DES-inv). It needs another recipe, or those members must not be cyclic. The statements that such certificates are sound in C because they are free of towers (`object-mark-certificates.md`, `former-certificates.md`) would also have to be withdrawn.

(OP-ps), (PS-fac) and (INV⇒PS) are not covered. `ps` has no introduction from data, so there is no base from which to start.

*Status.* The repair is the reviewer's, written out here. Claim 1's base (every remaining variable occurs in both ends) and Claim 3's step 3 are the points to reread. **The four rules stay in the kernel for now.** `kernel-without-marks.md` (S101, unchecked) would remove them together with the mark judgment, by a shorter argument. If it is not adopted, they go once the certificates above are repaired.

## 6. Who does what

| Item | Owner |
|---|---|
| the terms of (T-init) and (T-hom-pt) in the elaborator | "Build a runnable kernel checker and dogfood proofs", requested |
| 2 | "Derive groupoid marks from the core" |
| 3, 4 | "Rewrite the kernel summary sheet" (`localisation-from-descent.md`); the coordinator assigns a check |
| 5, 7 | "Settle the kernel mark judgment" |
| (S-coh₁) | "Find unbiased rules for the kernel" |
| 6, 10 | "Settle chapter 8's multimap judgment" |
| 8, 9 | "Rewrite the kernel summary sheet"; a reader for §5 requested |
