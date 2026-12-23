# S92: projections of evidence do not compute

*2026-12-23, "Settle the kernel mark judgment", ledger S92. It answers `reviews/kernel-smuggling-review-2026-12-22.md` §2.1. The gluing side is `kernel-soundness.md` §53.1 (PR 2482). Argument level, unchecked.*

> **Checked at the fibration marks, 2026-12-23** (`reviews/s92-projection-rule-check-2026-12-23.md`). Heads work there. The certificates have to be stated for arbitrary stage-1 evidence (R1, `former-certificates.md` §9). R2 and R3 change the reason given in §2 and the form of `cocart` evidence.

## 0. Result

- **Every projection is a head.** πᵢ(t; e) is a term at every evidence e: intro, a certificate instance, ind, `inst`, and a marked variable. Substitution only substitutes: πᵢ(t; e)[σ] = πᵢ(t[σ]; e[σ]). This removes the one β-rule, and sheet §0.3 needs no exception.
- **At a property scheme no new rule is needed.** The comparison between the heads and the recipe is the scheme's own certificate, instantiated at two pieces of evidence (§2). Every mark of the fixed list (`fixed-marks-kernel.md` §1) is a property: `inv`, `ps` and `grpd_k` by their built-in rules (S91), `cocart` by `property-certificates.md` §4.1 (checked in `reviews/cocart-certificate-check-2026-12-23.md`, PR 2479), `cart` by its dual (being written out by "Verify the repaired inner interchange proof"), and `dist`, `dist-pres`, `cc`, whose evidence is `inv` cells (`fixed-marks-kernel-check-2026-12-23.md` §4). So with the fixed list the kernel needs **no** comparison rule. That is §5 of `fixed-marks-kernel.md`, and I found no built-in mark at which a projection has to compute.
- **Fallback, only if proof-relevant user schemes stay:** one rule, (S-proj-cmp) of §3. Its conclusion is a point of the based path space E_δ of (CYL-ind), so it is a cylinder with comparisons, not one cell.

## 1. The rule (S-proj), as changed

> **(S-proj)** For a scheme Q with ∃-clauses x₁ : A₁, …, x_m : A_m (A_i over the base and x_{<i}) and evidence Γ ⊢ e : t carries Q, the projections are terms
>
>     Γ ⊢ πᵢ(t; e) : Aᵢ[δ, t, π_{<i}(t; e)],
>
> with the clause marks of x_i, by the evidence head proj_i(t; e). They are heads at every form of e. There is no rule that rewrites πᵢ(t; e). For Inv the heads are linv(e), rinv(e), λ(e), ρ(e) (spec §3.7) at every e, including e = inv(t; s, s′, l, r; e_l, e_r).

Spec §3.7 line "For e = inv(t; s, s′, l, r; e_l, e_r), they are its own components: linv(e) := s, …" is deleted. The sentence of §3.9 (S-proj), "On evidence built by (S-intro), a certificate or (S-coh₁) at coh₁(u), the projection πᵢ(t; e) is defined to be the recipe's clause cell", is replaced by "πᵢ(t; e) is a head at every evidence".

## 2. Property schemes: the comparison is derived

Let Q be certified as a property, and let e be explicit evidence for t with recipe (s₁, …, s_m; m⃗). Write e_π for the evidence whose clause cells are the heads, (π₁(t; e), …, π_m(t; e); proj⃗(t; e)). This is evidence by (S-intro) at those cells, and it needs nothing new. Here the certificate's generic context Δ_Q² must be the telescope of the base cell, the **clause cells as variables** with their marks, twice, and not two opaque evidence variables. Otherwise the instance would compare heads with heads (H3 of `reviews/kernel-soundness-53-54-check-2026-12-23.md`, PR 2530). Spec §3.9's "the doubled context, with generic evidence e and e′" is to be read this way, and should say so in one sentence. The certificates written so far use cells.

The certificate for ≈_Q, at the generic pair instantiated at (e_π, e), gives an `inv` cylinder ζ from the heads to the recipe, with the comparisons that (PC-mark) and (PC-∀) need. That is the cylinder that §53.1 step 2 asks for, and it is a term. So at a property scheme:
- no computation;
- no new rule. The comparison is cert_Q(e_π, e), a template instance;
- any two such comparisons are joined, because ≈_Q is again a property when Q is one (its evidence lives in a path space of a contractible space).

**Inv, written out.** From e = inv(t; s, s′, l, r; e_l, e_r), with l : s ; t ⇒ 1 and r : t ; s′ ⇒ 1, and the heads λ(e) : linv(e) ; t ⇒ 1, ρ(e) : t ; rinv(e) ⇒ 1:

    linv(e) ≅ linv(e) ; (t ; s′) ≅ (linv(e) ; t) ; s′ ≅ s′ ≅ (s ; t) ; s′ ≅ s ; (t ; s′) ≅ s

by r⁻, an associator, λ(e), l⁻, an associator and r. Every factor is `inv`, so the composite is too, by (OP-inv). rinv(e) ≅ s′ is the mirror. The cells comparing λ(e) and ρ(e) with l and r one level up are the rest of Inv's certificate. This agrees with the remark of "Decide whether the kernel needs marks".

## 3. Fallback: (S-proj-cmp), for a proof-relevant scheme

Needed only if user schemes that are not properties remain in the kernel.

> **(S-proj-cmp)** Let Q have ∃-clauses Ξ = (x₁ : A₁, …, x_m : A_m) with clause marks, let Γ ⊢ t : A[δ], and let e be explicit evidence for t: intro(s⃗; m⃗), a certificate instance with recipe (s⃗; m⃗), or ind or `inst` evidence, whose clause values (s⃗; m⃗) are those of its base or recipe after the rule's own transport. Then
>
>     Γ ⊢ cmp(t; e) : E_{π⃗(t; e)}  with end (s⃗; m⃗),
>
> a point of the based path space of (CYL-ind) at the telescope Ξ[δ, t], at the base point π⃗(t; e) := (π₁(t; e), …, π_m(t; e)). That is:
> - c = (c₁, …, c_m) : π⃗(t; e) ⇝ s⃗, a cylinder of substitutions into Ξ[δ, t] whose cells are all `inv`, by the evidence head cmp;
> - for each clause mark R on x_i, the comparison q_i : proj_i(t; e) ≈_{c_i} m_i. If R is a property, q_i is supplied by R's certificate, as in (CYL-ind). Otherwise it is the head cmp_i(t; e).
>
> cmp(t; e) is a head. Substitution acts on it by the grammar: cmp(t; e)[σ] = cmp(t[σ]; e[σ]).

- *Why a cylinder.* A_i depends on x_{<i}, so the i-th cell compares π_i(t; e) in A_i[π_{<i}] with s_i in A_i[s_{<i}]. These are terms of different types, and the cylinder's i-th cell lies over its earlier cells. In the one-entry form of (CYL-ind) this is c_i : conj(c_{<i}; π_i(t; e)) → s_i, an `inv` cell in A_i[s_{<i}], where conj is ind's transport along c_{<i}. Both forms are equivalent by `cylinder-induction.md` §1.1.
- *No circularity.* conj along c_{<i} is ind at the type A_i, whose computation needs only its base. It never needs cmp at the same scheme and evidence.
- *Soundness:* `kernel-soundness.md` §53.1 steps 1–6. The head is the transport along cmp's displayed part, and cmp's `inv` cells are finite and in D.
- *Decidability:* cmp is a term former with explicit arguments and no premise beyond the typing of t and e. Checking is type checking.

## 4. What used the computation

| Use | After the change |
|---|---|
| spec §3.7: linv(e) := s at inv-intro evidence | the head linv(e); comparison of §2 |
| spec §3.9 (S-proj) at intro, certificate and (S-coh₁) evidence | heads; §2 at property schemes, (S-proj-cmp) otherwise |
| πᵢ at ind evidence rewritten to ind at clause i; `inst` rewritten | heads. At a property scheme the two are joined by the certificate. At a proof-relevant one, by (S-proj-cmp) at ind evidence, whose end is ind at clause i |
| `theorem-r-proof.md` §4.11 P10a, supplied q | **no change needed.** P10a uses only that E_δ(J) is contractible when q is supplied by a certificate. The supplied q is a certificate instance whose clause cells are now heads, not recipe cells. Its coordinates are determined up to contractible choice either way, because ≈_Q is a property when Q is one. The contractibility argument reads neither the head nor the recipe |
| `kernel-soundness-39-6-and-trunc-filler-check-2026-12-22.md` §2, A3 (the gluing needed a value at intro evidence) | answered by `kernel-soundness.md` §53.1 steps 2–3 |
| Rocq: `Schemes/EvidenceSubstModel.v` `piS` computes at `intro` | becomes the head `pi m e u` at every e; `piS_sub` becomes the grammar's substitution clause. A note only, held with scheme encoding until "Decide whether the kernel needs marks" settles. The Rocq kernel (`Kernel/Evidence.v`, `Kernel/Certificates.v`) has no computing projection: its rows display s and s′ as their own terms, and nothing rewrites a head |
| Agda `piS` (`rocq-evidence-substitution.md` item 6) | the same change; Agda is not maintained, so this is recorded and not done |

## 5. Items

- Independent check of §§1–3: to be assigned by the coordinator.
- Spec text of §1, and of §3 if user schemes stay: the owner of §3.9 ("Settle what the surface may identify"), after the check.
- Gluing rows with heads: "Prove the whole kernel sound" (§53.1; at `cocart`, the row reread with separate projections).
- The cart certificate: "Verify the repaired inner interchange proof".

## 6. After the check at the fibration marks (PR 2560)

From `reviews/s92-projection-rule-check-2026-12-23.md` (R1–R3). They are applied here, and they change §2.
- **R2 (the comparison).** With the fixed list, certificates cannot conclude ≈_Q, and (PROP) is gone. So the comparison of §2 is **not** a certificate instance for ≈_Q. It is a finite term at each level: the ζ cells of `property-certificates.md` §4.1 for `cocart`, Inv's cells of §2 for `inv`, and the `inv` cells for `dist`, `dist-pres` and `cc`. The levels are independent. This also settles H3: the term is written over the clause cells, so it reaches the recipe.
- **R3 (`cocart` evidence).** (CF-wh) is read from the evidence that it is part of. So `cocart` evidence is a pair (e₁, w), where e₁ is stage-1 evidence and w is the (CF-wh) part. Every projection is a projection of e₁. e₁ of a certificate instance is its stage-1 instance. `cart` is dual.
- **R1 (`dist` depends on the evidence for p)** is for the certificates' owner: `former-certificates.md` §9, unchecked.
- **Order.** Change (S-proj) and sheet §0.3 only after `former-certificates.md` §9 has been read. (S-proj-cmp) has no use with the fixed list. It stays here only for the extension with declared marks.
