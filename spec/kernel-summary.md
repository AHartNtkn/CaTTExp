# Kernel summary

The whole kernel on one page. Each section names the chapter that states it with examples, semantics and status; that chapter is authoritative, and a disagreement between it and this page is a bug, recorded in `notes/open-issues.md` section S. The last section lists where the kernel does not fit cleanly into this page.

## 1. Syntax and judgments (ch. 1)

```
Γ, Δ ::= ε | Γ, x : A^m                      (m: finitely many marks, §4)
A, B ::= ⋆ | t →_A u
t, u ::= x | coh_{Δ,A}[σ] | h[σ]             (h a head, §5; a constant is a head of empty arity)
       | ∀(β; Φ) | π_g(β; Φ; A, σ) | Λ(β; Φ; W, c) | β_σ, η_f, cone_h and inverses     (BREP, §6)
       | Full(L; x. c ms) | ι | ⟨h⟩ | ε_h, η_f and inverses                            (FULL, §6)
       | Sub(L; π) | ι | ⟨h⟩ | ε_h, η_f and inverses                                   (SUB, §6.9)
σ    ::= ⟨⟩ | ⟨σ, x ↦ t⟩          β ::= X₁ … X_m. Δ          Φ ::= (Θ, θ)
```
Judgments: `Γ ⊢`, `Γ ⊢ A`, `Γ ⊢ t : A`, `Δ ⊢ σ : Γ`, `Γ ⊢ps`; the mark judgments `Γ ⊢ t m` (cells) and `Γ ⊢ D m` (object terms); the multimap judgment `Γ ⊢ t : (X₁, …, Xₙ ▸ Z)` (§8). Equality of terms is syntactic identity after substitution. There is no β, η or other definitional equality; every universal property is a cell (ch. 0, §0.3). Bound variables are locally nameless, free ones de Bruijn levels.

**Structural rules (§1.2, §1.3).** (ε), (ext), (⋆), (→), (var), (op) with decidable `Valid(h)`, (⟨⟩), (ext-sub); a substitution must preserve marks. Pasting contexts: (pss), (pse), (psd), (ps), decided by a deterministic parser. Admissible, Agda-checked: substitution, weakening, decidability by a certified complete checker, suspension (constant-free), conservativity of binders.

## 2. The coherence rule (ch. 1 §1.4, ch. 2)

```
Δ ⊢ps     Δ ⊢ t →_A u     Δ, t →_A u head-free     SC_𝔉(Δ, t →_A u)     Γ ⊢ σ : Δ
───────────────────────────────────────────────────────────────────────────────── (coh)
                 Γ ⊢ coh_{Δ, t →_A u}[σ] : (t →_A u)[σ]
```
- **Head-free.** No head of positive arity and no binder former occurs in Δ or in t →_A u, at any depth; heads may occur in σ (S69).
- **Device.** 𝔉(Δ), the free Gray-enriched category on Δ: homs are Gray tensors of Steiner complexes, 𝔉(Δ)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ). Interchange is directed across objects and an equation inside each hom ("two-tier L"). Plain CaTT is the same rule with ν(λΔ) in place of 𝔉(Δ).
- **SC.** *Coherence:* ⟦t⟧ = ⟦u⟧ and Var(t : A) = Var(u : A) = Var(Δ). *Operation:* ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ, with τ_Δ the total cell (Lemma 2.2.1).
- **Decision.** Symbolic Steiner supports and an exact cover check (`Gray/Fast` ≡ `Gray/Pure`), about n⁶ on n-fold wedges, proved for the implemented `graySide` only, which uses a stronger coherence clause that derives the same types. Rule, checker and strict soundness Agda-checked for `graySide`. For the variable form above (the integrated kernel's `SupportG.sideG` at `ccV`) the decision is by explicit, exponential supports; the fast form and its equivalence proof are open (ledger S77(t)).

## 3. Contexts as bases (ch. 4)

Only `coh` requires `⊢ps`. Every other diagram is a substitution out of an arbitrary well-formed Γ, read as a functor out of the free weak ω-category on Γ; no homotopicality check. `⊢hpol` is a checker optimisation, not a rule.

## 4. Marks (ch. 3)

- **Cell marks** `inv`, `ps`, declared on variables, read by (mark). `ps*` is a definition over `ps`.
- **Object atoms** `grpd_k`, `linv_p` (and `trunc n`): since S74 and S78 all three are notation for telescopes. `(C : ⋆)^{grpd_k}` is `C, s_C : C → C^{≃k}, (ε_C : ι ∘ s_C ⇒ 1_C)^{inv}` over SUB's k-core (`linv_p` over the p-low core), and the atom is a decidable shortcut whose rules compute the datum (`notes/grpd-datum.md`). BREP's `grpd_k` carriers unfold to the datum too (S78(a3), adopted 2026-12-22); the only primitive uses left are `linv_p` carriers and marks on based sorts. The shortcut is one syntax-directed judgment on object terms, one clause per object former, closed under `trunc n ⇒ trunc n′ (n ≤ n′), grpd_{n+1}`; `grpd_k ⇒ grpd_{k′} (k ≤ k′)`; `grpd_1 ⇒ linv_p`; `linv_p ⇒ linv_{p′} (p′ ≤ p)`. Objects are ordinary ω-categories already (two-tier), so there are no equational object marks, and no mark enters SC.
- **(DES)** for `t inv`: t⁻ˡ, t⁻ʳ, λ_t, ρ_t with λ_t, ρ_t `inv`; **(DES-inv)**: t⁻ˡ, t⁻ʳ `inv`.
- **(COH)**, one rule: a coherence has mark m iff its value has m in F(Δ, μ_γ), which is 𝔉(Δ) with inverses adjoined for `inv` arguments and cells into `grpd_k` objects inverted. Its decidable clauses: (COH-inv), (OP-inv), (OP-ps), (INV-fac), (INV-obj), (PS-fac), (INV⇒PS), (OBJ-k), (OBJ-seg), exact for L by the top-row test. Clauses for formers: (LAM-inv) for Λ on cells, (FULL-mark) for FULL, the head marks of BREP's comparison cells, and chapter 8's comparisons A1, C1′, (a′) (§8).
- **Evidence layer (§3.7).** `Γ ⊢ t inv by e`, with e built from `!`, inv-intro, `can` and (INV-clock); checked structurally. It exists because `inv` is not saturated.
- **Schemes (§3.9).** Inv and Ps are built-in schemes (finite marked extensions over a generic cell, read coinductively), with generic rules (S-mark), (S-proj), (S-intro), (S-∀), (S-sub), (S-coh′). Grpd_k is defined from SUB (S78): (GRPD-intro) is SUB-uni at 1_C and (OBJ-k) is admissible from the datum. Trunc_n is defined (§9 below), and (TRUNC-intro) is a substitution into its definition. A user scheme gets closure or entailment only from a checked certificate.

## 5. Heads (ch. 1 §1.6)

| From | Heads |
|---|---|
| ch. 3 | the projections of Inv (DES) |
| ch. 9 | the witnesses of (T-init) and (O-pd), `trinit_Δ`, `trpd_{Γ′}` |
| ch. 6 | `colim_Γ`, cocone components, `couni` (BREP terms once the review behind S37(e′) passes) |
| ch. 9 | `glue^μ_Γ`, `gp^μ_Γ` with cocartesian structure, the DESC_k fillers |

The signature is closed to assumptions: users assume things only as context variables. A user adds a head only as a **sealed definition** (ch. 1 §1.6). That is a head whose arity, type and marks M_o are those of a body checked once. Its rules are (op) and (opq-mark), o[σ] m for m ∈ M_o, and no rule reads the body. It is eliminable by unfolding, which is conservative (Agda-checked given mark stability, S76).

## 6. Binding formers (ch. 9 §9.3, ch. 6 §6.8)

**BREP.** Δ is **positive**: built from (SORT) X over a fixed base B (⊤ by default), (OP) d : S → T and (CELL) r : u ⇒ v, with S `acc`, T `lim` (two syntactic judgments, §9.3), together with its base model t_Δ over Γ. An entry lies over its base part d♭ : S[t] → T[t] (omitted when T[t] = ⊤), and a mark on an entry must be carried by its base part; an operation marked `inv` also needs S `lim`. Object marks on sorts are relative to the base; `grpd_k` may also mark an operation between `lim` objects. μΔ′ with sorts of Δ only in its sources is `acc` ((PAR), §9.3), so nested types such as List(X) → X are allowed, and (T-init), (O-init-g) extend to them. A **cone target** Φ = (Θ, θ) has `lim` objects. Both are syntax-directed checks.
```
(BREP-form)  ∀Δ.Φ : ⋆         (BREP-leg)  σ : Δ[A/X] ⟹ π_σ : Φ(∀Δ.Φ)[A/X, σ]
(BREP-cone)  h : σ → τ strong ⟹ Φ(h)·π_σ ≅ π_τ        (BREP-intro)  Γ, Δ ⊢ c : Φ(W), W over Γ ⟹ Λ_Δ c : W → ∀Δ.Φ
(BREP-β)     π_σ ∘ Λ_Δ c ≅ c[A/X, σ]                   (BREP-η)      derived: Λ on cells of β at π_{X,Δ} ∘ f
(higher)     Λ on cells via W ⊗ Dᵏ; clauses (C1)–(C4)   (BREP-mark)   at Φ = X_i, the generic model carries Δ's operation marks and the non-unfolded object marks (`linv_p`, based sorts)
```
(C2) and (C4) are rules at invertible levels and hold for every positive Δ. Read at directed levels, and likewise INIT's derived lax-level clause and INIT-lax, they need the side condition (PW) of §9.3. (PW) says: every operation whose source mentions X is `inv`, or has a `grpd` carrier, or has a right-strong source and target. No rule here needs (PW).

Read in the multimap judgment, the apex may be a list (E1) and Δ may have multimap entries (E2). Instances: Δ empty gives the limit rules of ch. 6 (`lim`, universal cone, `uni` in horn form); Φ = X gives μΔ, from which INIT is derived (Prop. B.1); colim_Γ[γ] := μ(Cocone(Γ; X)[γ]), ⟦Γ⟧ := μ(Δ_Γ), U ⊗ V := μ(X, m : (U, V ▸ X)), A\C := ∀().(e : (A, Φ ▸ C)) (ch. 6, 7, 8).

**FULL.** For Γ ⊢ L : ⋆, a term c(x) over Γ, x : ⊤ → L (a cell, a map or an object term) and a finite list ms of marks: (FULL-form) Full(L; x. c ms) : ⋆ with ι into L; (FULL-mark) c(p) ms for points p : ⊤ → L factoring through ι; (FULL-uni) from h : W → L with c(w ; h) ms over a fresh point w, ⟨h⟩ with invertible ε_h; (FULL-lift) for parallel cells u, u′ into Full and any α : ι·u ⇒ ι·u′, a lift ᾱ : u ⇒ u′ with `inv` ι·ᾱ ≅ α, no premise. η_f is derived as the lift of ε_{ι∘f}, so it comes with its triangle, and inverses are (DES)'s. A primitive η breaks surface conservativity (S66(c)). Sound for every mark with a sound reading; FULL-inv is ms = [inv].

**SUB.** For Γ ⊢ L : ⋆ and an invertibility profile π = (ms₁, …, ms_n; τ), each ms_j and τ in {∅, inv} (narrowed 2026-12-22 from arbitrary closed marks, S64(c⁗)(ix)): (SUB-form) Sub(L; π) : ⋆ with ι into L, the wide sub-object on cells carrying ms_j at level j and, if τ = inv, invertible above n; (SUB-mark) at cells of 𝒦(⊤, Sub); (SUB-tail) cells of 𝒦(W, Sub) of level > n are `inv` when τ = inv (replacing SUB-grpd, S78); (SUB-uni) from h : W → L with (h ∘ α) ms_j for a generic j-cell α of W and, for the tail, (h ∘ α) inv for a generic level-(n+1) cell of 𝒦(X, W), each bare or by evidence; (SUB-lift) for parallel cells u, u′ into Sub and β : ι·u ⇒ ι·u′ meeting SUB-uni's premises at W ⊗ D^{k+1}, a lift with `inv` comparison; (SUB-cons) its invertible case. η_f is derived as the (SUB-cons) lift of ε_{ι∘f}, and inverses are (DES)'s. The groupoid core is L^≃ := Sub(L; ; inv). Sound (`notes/groupoid-core.md` Proposition W, strict models; in the reference (∞,ω) model `notes/marks-soundness.md` §10.3).

## 7. DESC (ch. 9 §9.2)

A cocartesian fibration (CF-L, Gepner–Heine's notion) is a map whose restriction to the marked cotensor and comma, `[⟦D¹⟧, E]^♮ → (p ↓ X)^♮` (maps W → [⟦D¹⟧, E]^♮ are maps W × ⟦D¹⟧ → E; (p ↓ X)^♮ := E ×_X [⟦D¹⟧, X]^♮), has a left adjoint ℓ^♮ with invertible unit and a counit whose naturality cells are `inv` (CF-1; the counit itself is not), whose hom maps are cartesian fibrations recursively (CF-hom, a tower), and whose whiskerings preserve distinguished cells (CF-wh). For a finite Γ with marking μ, diagram γ and S = colim^μ_Γ[γ], the context Desc^μ(Γ; γ) is defined by construction, as the restriction of a fibration over S to the cocone pieces: over a variable v of dimension d ≥ 1 its datum is a map (γ(x) ⊗ Dᵈ⁻¹) ×_{γ(x)} E_x → E_y over γ(v), with κ_v inv at marked v (spec §9.2). Rules: (DESC₀) gluing, glue and gp with R_μ(glue, gp) ≅ e; (DESC_{k+1}) maps over S glued from compatible maps, at every level; (DESC-univ) at μ = all, base change preserves the colimit; (DESC-tr) base change along Y → ‖Y‖_{n+1} is an equivalence between n-truncated families over a groupoid and over its truncation, with all maps between them.

## 8. Closed structure (ch. 8)

- The multimap judgment (X₁, …, Xₙ ▸ Z), with planar substitution as a term former whose laws are cells (spec §8.1); a time slot is an input ⟦Dᵏ⟧; one sort of objects, unit ⊤.
- ⊗, I, \, /, \ᵐ, the corollas m, tt, e^ℓ, e^r, e^m, and every row except the probe pair (derived from (a′), below), with its (GB-cut) and (GB-dcut) goals, are BREP read in the multimap judgment (§8.0).
- What chapter 8 adds beyond BREP: the multimap judgment itself; the `inv` clauses **A1** (I → ⊤) and **C1′** (the gap-marked tensor → A × W); a third `inv` clause **(a′)**, κ_n : C/⟦Dⁿ⟧ → lim_{(Dⁿ)°}(const C) (the right residual by a disk is chapter 6's lax cotensor), from which the probe corolla p_{Δ,Θ} : (⟦Δ⟧, ⟦Θ⟧ ▸ ⟦Δ ⊗ Θ⟧) and the probe-pair row (the mixed cells, where two time slots meet) are derived at every pair of shapes (`notes/chapter8-brep.md` §7.9, argument level, independently checked). Chapter 8 adds no heads; and the gap marks `t mix(P|Q)`, with clauses *declared*, *target (graded)*, *source*, *closure*, *cells* and (MIX-intro).
- (GB-cut_{ρ,n}) and (GB-dcut_{ρ,k}): the goals are admissible iff a template up to renaming (Lemma GB-dec); the only directed goal is oriented as its hypothesis.

## 9. h-levels (ch. 9 §9.1)

`trunc n` is **defined** (S74): `C : ⋆^{≤n}` is the telescope `(C : ⋆)^{grpd_{max(n+1,1)}}, fill_C : u₀ → v₀` (the grpd part itself a datum since S78), a filler of the universal parallel pair of level n + 1 over the finite limit P_{n+2}(C) (plus `ctr_C : ⊤ → C` at n = −2). (T-fill) at every level, (T-ctr), (T-inv) and (TRUNC-intro) are derived from it; ‖A‖_n is the INIT instance with `sq : u₀ → v₀` as a recursive constructor. Below, a clause concluding `trunc n` concludes a witness; only (T-init) and (O-pd) are not derived (since S78 they give the grpd part as a cell clause, cells of level ≥ max(n+1,1) into the object are `inv`). Closure: one principle (T-var, entailments, (T-lim), (O-init)) and per-scheme certificates (T-unit), (T-hom), (T-hom⁻), (T-init), (O-colim), (O-pd), (O-init-g).

## 10. Not in the kernel

Derived: limits, colimits, free objects, INIT, ⊗ and the closures as BREP terms; weighted limits, elements, homs, commas, cotensors (ch. 6); cylinders, cones, transfor shapes and the Gray tensor of contexts, as algorithms (ch. 5); function sets A\ᵐB (§9.6); lax functors as substitutions into A^lax with dcoh_S (§9.8); DJ_L, coproduct universality and disjointness from DESC; the filler tactics (§9.9). Outside the trusted base: `⊢hpol`, coherence insertion and every producer of kernel terms, whose output the kernel checker checks.

## 11. Where the kernel does not fit cleanly

These are the parts that resist a one-line statement on this page. Each is an open ledger item, not a settled design.

1. **Chapter 8 is still a second system.** Even with everything else read as BREP, it adds a judgment form beyond §1.2's (multimaps with planar substitution and time slots), three `inv` clauses on canonical comparisons (A1, C1′ and (a′), which replaced the probe corolla and its row), and a mark judgment on multimaps with six clauses. These are outside the published rule classes of ch. 0 §0.3 (S40), and the translation of the other corollas and cut goals into `Binder/Brep` is open (S40(e)).
2. **Three binding formers.** FULL sits beside BREP because no limit is a full sub-object on a property of points. SUB sits beside them. Every inv profile is definable without it (2026-12-22, `notes/groupoid-core.md` §1.4, §1.7: the core as a pullback of the marked cotensor of the Gray cylinder, the other profiles as images of globes), though not from the lax-functorial formers (N1). SUB stays for its rules, which the definitions do not derive without a density rule and new mark clauses (§1.8). Whether any term has a provable lifting rule for the k-cores or p-low cores is open: terms (Q_S, T_p, B_k) have their lifting rules in every decorated model studied, but no proof in every interpretation is known; a detection rule would suffice but is not a better primitive than SUB (§1.12–1.13, S64(c⁗)(ix)). Its binder syntax is encoded (`Binder/Sub`, `Binder/SubOnly`); its BinderLaws and TermStable are open (S64(c⁗)(ii″)). In Agda its premise is checked by the mark judgment the kernel instance is given, in Γ extended by the generic point, so marked variables of Γ are seen; the instance used (`fullMark`) has no coherence clauses, and the kernel's mark judgment on binder syntax (`Gray/MarksBG`) cannot yet carry FULL-mark (S64(c⁗)).
3. **`inv` is not saturated.** The clause list is exact for L, but the judgment is not closed under inv-intro, so a second, evidence-carrying form of the judgment exists beside it (§3.7).
4. **The colimit heads stay in the head table** until the review of the route deriving couni's coTr_n premise under L passes (S37(e′)).
5. **h-level closure is a list.** Seven per-scheme closure certificates sit beside the one principle, and `linv_p` is a coreflective exception to it (S49(h)).
6. **DESC carries two special clauses**: DESC-tr, not known to follow from finite descent, and the marked clause of CF-L, needed because over L a left adjoint does not determine ℓ (ch. 9 §9.2).
7. **BREP's higher clauses are stated by reference** ((C1)–(C4)), and BREP's binder laws are not yet proved in Agda (S52(b)).
