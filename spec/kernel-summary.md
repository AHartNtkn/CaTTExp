# Kernel summary

The whole kernel on one page. Each section names the chapter that states it with examples, semantics and status; that chapter is authoritative, and a disagreement between it and this page is a bug, recorded in `notes/open-issues.md` section S. The last section lists where the kernel does not fit cleanly into this page.

## 1. Syntax and judgments (ch. 1)

```
Γ, Δ ::= ε | Γ, x : A^m                      (m: finitely many marks, §4 below)
A, B ::= ⋆ | t →_A u
t, u ::= x | coh_{Δ,A}[σ] | h[σ]             (h a head of the signature, §5; a constant is h with empty arity)
       | ∀(β; Φ) | π_g(β; Φ; A, σ) | Λ(β; Φ; W, c) | β_σ, η_f, cone_h and inverses     (BREP, §6)
σ    ::= ⟨⟩ | ⟨σ, x ↦ t⟩          β ::= X₁ … X_m. Δ          Φ ::= (Θ, θ)
```
Judgments: `Γ ⊢`, `Γ ⊢ A`, `Γ ⊢ t : A`, `Δ ⊢ σ : Γ`, `Γ ⊢ps`; the mark judgments `Γ ⊢ t m` (cells) and `Γ ⊢ D m` (object terms); the multimap judgment `Γ ⊢ t : (X₁, …, Xₙ ▸ Z)` (§8). Equality of terms is syntactic identity after substitution. There is no β, η or other definitional equality; every universal property is a cell (ch. 0, §0.3). Bound variables are locally nameless, free ones de Bruijn levels.

**Structural rules (§1.2, §1.3).** (ε), (ext), (⋆), (→), (var), (op) with decidable `Valid(h)`, (⟨⟩), (ext-sub); a substitution must preserve marks. Pasting contexts: (pss), (pse), (psd), (ps), decided by a deterministic parser. Admissible, Agda-checked: substitution, weakening, decidability by a certified complete checker, suspension (constant-free), conservativity of binders.

## 2. The coherence rule (ch. 1 §1.4, ch. 2 §2.3)

```
Δ ⊢ps     Δ ⊢ t →_A u     SC_{F(Δ, μ_Δ^eq)}(Δ, t →_A u)     Γ ⊢ σ : Δ
──────────────────────────────────────────────────────────────────────── (coh)
              Γ ⊢ coh_{Δ, t →_A u}[σ] : (t →_A u)[σ]
```
- **Device.** F(Δ, μ_Δ^eq) is the free object of V + Split(Δ) on Δ, with the inner letters whose hom lands in an `ord` object set to identities. V is the least admissible strict theory on the T₁₂ signature (every interchanger directed); Split(Δ) adds the selected split schemas at objects marked `split_F`. μ_Δ^eq reads only the equational marks `split_F` and `ord` of Δ's own objects; no other mark, and nothing in Γ or σ, enters.
- **SC.** *Coherence:* ⟦t⟧ = ⟦u⟧ and Var(t : A) = Var(u : A) = Var(Δ). *Operation:* a cell c : ⟦t⟧ → ⟦u⟧ whose Gray projection π(c) has generator support, with the forced-lift condition (all simple witnesses have the same value).
- **Decision.** Normal forms in F; breadth-first search over (vertex, accumulated support), which is finite with no length bound; forced lift by enumerating simple paths. Agda-checked relative to the free-object layers (`Uniform/Kernel`, `RuleFin`, `ForcedLift`).
- **Rows.** No marks: F_V. All objects `ord` (or joined to one by `inv` 1-generators): 𝔉(Δ), the two-tier row (COH-ord⁺). Mixed: a sound sub-procedure (`ord` read as `split`).

## 3. Contexts as bases (ch. 4)

Only `coh` requires `⊢ps`. Every other diagram is a substitution out of an arbitrary well-formed Γ, read as a functor out of the free weak ω-category on Γ; no homotopicality check. `⊢hpol` is a fast path above the kernel, not a rule.

## 4. Marks (ch. 3)

- **Cell marks** `inv`, `ps`, declared on variables, read by (mark). `ps*` is a definition over `ps`.
- **Object atoms** `trunc n`, `grpd_k`, `linv_p`, `iord`, `ord`, `split_F`: one syntax-directed judgment on object terms, one clause per object former, closed under
  `trunc n ⇒ trunc n′ (n ≤ n′), grpd_{n+1}, ord (n ≤ 1)`; `grpd_k ⇒ grpd_{k′} (k ≤ k′), iord (k ≤ 2), linv_p`; `ord ⇒ iord, split_F`; `split_F ⇒ split_G (G ⊆ F)`; `linv_p ⇒ linv_{p′} (p′ ≤ p)`.
  Only `split_F` and `ord` enter SC. `inv`, `iord`, `grpd_k` act only on the mark judgment.
- **(DES)** for `t inv`: t⁻ˡ, t⁻ʳ, λ_t, ρ_t with λ_t, ρ_t `inv`; **(DES-inv)**: t⁻ˡ, t⁻ʳ `inv`.
- **`inv` at a coherence head.** Kernel rule (COH-cert): a certificate (inverse path and two finite derivations in the presentation of F(Δ, μ_γ)) as premise. Kept as kernel clauses because no certificate derives them: those that read `ps` ((PS-fac), (PS-fac_V), the `ps` branch of (OP-inv_S′)), (PART-ord) and the two-tier rules under (COH-ord), and (OP-ps_S′). (COH-inv), (OP-inv_S′) without its `ps` branch, (INV-fac_V), (INV-obj), (ORD), (INN-fac_S), (INN-fac_χ) are derived from (COH-cert). (OBJ-k) and (OBJ-seg) read `grpd_k` on any cell.
- **Schemes (§3.9).** Inv, Ps, Grpd_k, Trunc_n are built-in schemes (finite marked extensions over a generic cell, read coinductively), with generic rules (S-mark), (S-proj), (S-intro), (S-∀), (S-sub), (S-coh′) and the witnessed intro (GRPD-intro) for Grpd_k and Trunc_n. A user scheme gets closure or entailment only from a checked certificate.

## 5. Heads (ch. 1 §1.6)

| From | Heads |
|---|---|
| ch. 3, 9 | the projections of Inv (DES) and of Trunc_n (`fill`, `ctr`) |
| ch. 6 | `colim_Γ`, cocone components, `couni` (pending S37(e′); then BREP terms) |
| ch. 8 | `⊗`, `\`, `/`, `\ᵐ`; the corollas; the goals of (GB-cut), (GB-dcut) |
| ch. 9 | `glue^μ_Γ`, `gp^μ_Γ` with cocartesian structure, the DESC_k fillers |

The signature is closed: users assume things only as context variables.

## 6. BREP: the one binding former (ch. 9 §9.3)

Δ is **positive** in its sorts X_i (optionally over bases B_i): in targets, X_i only under X_i, ⊤, Hom_{X_i}(x, y), (lax) cotensors by X-free objects and finite limits of these; in sources, any accessible covariant operation; never contravariant; marks `⋆^{≤n}`, `inv`. A **cone target** Φ = (Θ, θ) obeys the target condition. Positivity and the target condition are syntax-directed.
```
(BREP-form)  ∀Δ.Φ : ⋆         (BREP-leg)  σ : Δ[A/X] ⟹ π_σ : Φ(∀Δ.Φ)[A/X, σ]
(BREP-cone)  h : σ → τ strong ⟹ Φ(h)·π_σ ≅ π_τ        (BREP-intro)  Γ, Δ ⊢ c : Φ(W), W over Γ ⟹ Λ_Δ c : W → ∀Δ.Φ
(BREP-β)     π_σ ∘ Λ_Δ c ≅ c[A/X, σ]                   (BREP-η)      Λ_Δ(π_{X,Δ} ∘ f) ≅ f
(higher)     Λ on cells via W ⊗ Dᵏ; clauses (C1)–(C4)   (BREP-mark)   at Φ = X_i, the generic model carries Δ's marks
```
Instances: Δ empty gives the limit rules of ch. 6 (`lim`, universal cone, `uni` in horn form); Φ = X gives μΔ, from which INIT is derived (Prop. B.1); colim_Γ[γ] := μ(Cocone(Γ; X)[γ]) and ⟦Γ⟧ := μ(Δ_Γ) (ch. 6 §6.3, ch. 7).

## 7. DESC (ch. 9 §9.2)

For a finite Γ with marking μ, diagram γ and S = colim^μ_Γ[γ], the context Desc^μ(Γ; γ) is computed from the Gray cylinder Γ ⊗ D¹. Rules: (DESC₀) gluing, glue and gp with R_μ(glue, gp) ≅ e; (DESC_{k+1}) maps over S glued from compatible maps, at every level; (DESC-univ) at μ = all, base change preserves the colimit; (DESC-tr) n-truncated families over a groupoid descend along Y → ‖Y‖_{n+1}.

## 8. Closed structure (ch. 8)

- (GB-form): A ⊗ B, A\B, B/A, A\ᵐB. Multimaps (X₁, …, Xₙ ▸ Z) with planar substitution; a time slot is an input ⟦Dᵏ⟧; one sort of objects, unit ⊤.
- Corollas: m_{U,V}, e^ℓ, e^r, e^m (with `mix`), p_{Δ,Θ}, pt.
- Rows (restrictions H → B): pair, probe pair, unit, left evaluation, right evaluation, (×-out), marked evaluation.
- (GB-cut_{ρ,n}): from an invertible n-ball b of type B with collar, goals c_{ρ,n} : H and invertible ε_{ρ,n} : r(c) ⇛ b. (GB-dcut_{ρ,k}): the directed goal d at a time slot, oriented as b. Admissible iff a template up to renaming (Lemma GB-dec).
- Gap marks `t mix(P|Q)`: clauses *declared*, *target (graded)*, *source*, *closure*, *cells*, and the witnessed (MIX-intro).

## 9. h-levels (ch. 9 §9.1)

`trunc n` is the scheme Trunc_n: (T-fill), (T-ctr) are its projections and (T-inv) is (OBJ-k) via `trunc n ⇒ grpd_{n+1}`. Closure: one principle (T-var, entailments, (T-lim), (O-init)) and per-scheme certificates (T-unit), (T-hom), (T-hom⁻), (T-init), (O-colim), (O-pd), (O-init-g).

## 10. Not in the kernel

Derived: limits, colimits, free objects and INIT as BREP terms; weighted limits, elements, homs, commas, cotensors (ch. 6); cylinders, cones, transfor shapes and the Gray tensor of contexts, as algorithms (ch. 5); function sets A\ᵐB (§9.6); lax functors as substitutions into A^lax with dcoh_S (§9.8); coproduct universality and disjointness from DESC; the filler tactics (§9.9). Above the kernel, each with a conservativity or correctness obligation: `⊢hpol`, coherence insertion, all surface notation.

## 11. Where the kernel does not fit cleanly

These are the parts that resist a one-line statement on this page. Each is an open ledger item, not a settled design.

1. **Chapter 8 is a second system.** It adds a judgment form beyond §1.2's (multimaps with planar substitution), six corollas, seven rows, two cut families indexed by (row, slot, gap, n or k), and a mark judgment on multimaps with six clauses. It takes as much space here as §1–2 together. One-sort leftovers remain: `pt`, the unit row at ⟦D⁰⟧ beside (unit) at ⊤, and `p_{Δ,Θ}` (S40, S49(f)).
2. **`inv` at coherence heads is not one rule.** (COH-cert) carries a certificate as a premise because the saturated mark judgment is not known to be decidable (E15, S37(a)), and a residue of clauses that no certificate derives stays beside it (§4).
3. **The mixed `ord` row of (coh) is a sound sub-procedure, not an exact test** (E15(a)).
4. **The device V is stated by reference.** V is "the forced base plus the guarded round-5 equations", least among admissible theories on the T₁₂ signature; whether it is canonical for a weak model class is open (S49(g)). The side condition of the central rule cannot be written out on this page.
5. **The colimit heads stay in the head table** until couni's coTr_n premise is derived over uniform L (Conjecture U4.6-L, S37(e′)).
6. **h-level closure is a list.** Seven per-scheme closure certificates sit beside the one principle, and `linv_p` is a coreflective exception to it (S49(h)).
7. **DESC-tr is a separate clause**, not known to follow from finite descent (ch. 9 §9.2).
8. **BREP's higher clauses are stated by reference** ((C1)–(C4)), and BREP's binder laws are not yet proved in Agda (S52(b)).
