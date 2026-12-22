# Evidence under substitution in the Rocq kernel

Owner: "Settle the kernel mark judgment" (T1M). Steps 1–5 agreed with "Move the formalization to Rocq"; the comparison section below is a revision sent to it for agreement. Checked on a model syntax in `rocq/Schemes/EvidenceSubstModel.v`.

## The question

A head application stores no evidence slot of its own. When a substitution entry meets a mark only by evidence, two things go wrong:

- **DES heads.** In λ_t's result type, the inverse head t⁻ˡ is applied to the marked variable t. After t ↦ u, where u is `inv` only by evidence, plain substitution gives the head applied at u with no evidence.
- **The `!` judgment.** A composite that is `!` because x is marked is no longer `!` once x ↦ u.

Whatever substitution does to evidence has to meet two conditions:

- it commutes with composition of substitutions;
- it needs no typing information.

## The design

1. **One new term node, `ev u m e`.** It means "u, with evidence e that u carries mark m". A list of marks is written as nested nodes.
   - A substitution entry is just a term, and `Sub` is unchanged. An argument that meets a mark only by evidence is written as `ev u m e`.
   - On terms, substitution is plain: `x[σ] = σ_x` and `(ev u m e)[σ] = ev u[σ] m e[σ]`.
   - When every mark is met by the judgment, no evidence appears anywhere.
2. **Evidence leaves.** The only leaf is `!` (the judgment). There is no leaf that names a variable's mark, because `!` reads it at the occurrence. So substitution on evidence is purely structural (`![σ] = !`).
3. **The mark judgment reads `ev` nodes.** marks(ev u m e) = marks(u) ∪ {m}, when e checks for m at u.
   - A composite that was `!` because x is marked stays `!` after x ↦ ev u m e, because the judgment reads e at that occurrence.
   - Nothing turns into `can`. The lemma this needs is monotonicity of the judgment in the marks at occurrences.
4. **DES at evidence is the ordinary DES head.** Substituting t ↦ ev u m e into λ_t's type gives t⁻ˡ applied to ev u m e.
5. **Projections of a proof-relevant scheme are the one computing step.** `πₘ(u)` is formed by `piS`:
   - if u's evidence for m, read through its ev nodes, is `intro s _`, then `piS` returns the recipe's cell s;
   - otherwise it returns the head.

   Substitution calls `piS`, so a π head at intro evidence is never formed. This is spec §3.9's definition of πᵢ on evidence forms. No definitional equality between two well-formed terms is added. For property schemes (Inv), nothing computes. Certificates (named closed data, with membership by syntactic equality after substitution) behave in the same way.

## Machine-checked (model syntax)

`rocq/Schemes/EvidenceSubstModel.v` checks the model with no axioms:

- `sub_comp`: t[σ][ρ] = t[σ;ρ] and e[σ][ρ] = e[σ;ρ];
- `sub_id`: t[id] = t on normal terms;
- `no_redex`: substitution preserves the invariant that no π head stands at intro evidence.

The model is untyped and leaves out the mark judgment and `check_ev`.

## Terms with evidence and bare terms: no new cell (supersedes the (EV-cmp) proposal)

`ev u m e` and u are different syntax. So, for example, λ at evidence has type (ev u m e)⁻ˡ ; (ev u m e) → 1. A first version of this note proposed an inv comparison cell evc : ev u m e → u. The review question was whether the difference can be avoided, or the comparison derived. It can be avoided, and so no cell is added.

**1. Evidence matters to a term's meaning only at *consuming* positions.** A consuming position is an argument whose head reads the evidence:

- the cell argument of a (DES) head (t⁻ˡ, t⁻ʳ, λ_t, ρ_t), because at intro evidence linv is the given s;
- the argument of a projection πᵢ of a proof-relevant scheme;
- an argument slot that a head declares as consuming a proof-relevant mark.

Everywhere else the evidence is only a certificate for a mark premise. Marks are proof-irrelevant judgments (spec §3.7, "What is a choice"), and ⟦ev u m e⟧ = ⟦u⟧. This covers:

- the arguments of composites;
- the premises of (head);
- FULL, SUB and BREP lifts, whose mark premises are all properties: inv, ps, grpd_k, mix.

**The rule.** Term comparison (the syntactic equality the checker uses on types and boundaries) ignores ev nodes at non-consuming positions. At consuming positions it compares them, and inside them it again ignores the nodes that are not consuming.

- **The term still stores the nodes.** The mark judgment reads them, so `!` still survives substitution (step 3 of the design above).
- **No typing information is needed.** Positions are fixed by head tags and argument index.
- **Substitution stability.** The comparison is a congruence, stable under substitution when substitution entries are compared in the consuming mode. This is the stronger mode, because a variable may sit in a consuming position.
- **λ at evidence.** Its type now compares as linv(u; e) ; u → 1, which is ICaTT's λ(e) : t⁻ˡ(e) ; t → 1 (spec §3.7).
- **The lift question.** A FULL, SUB or BREP lift whose argument meets its premise by evidence is the same term as the lift by judgment. So no comparison between the two lifts is needed, and no triangle law.

**Is this a definitional equality?** No cell is identified with another cell. The ev annotation is not a cell former. It records the derivation of a proof-irrelevant judgment, and it is stored only so that checking needs no search. Ignoring it in comparison is the same as not storing derivations in terms. The terms that stay distinct are exactly those whose value depends on the evidence.

**2. The terms that remain different already have their comparison.** These are DES heads at different evidence: linv(u; e) and linv(u; e′), or linv(u; e) against the judgment's u⁻ˡ. Spec §3.7 already joins them by an inv cell, s ⇒ s ; t ; s′ ⇒ s′, built from the unit cells, which are inv by (DES-inv) at evidence (Destructors at evidence). This is derived, not chosen.

The same holds for proof-relevant πᵢ. Different evidence gives different clause cells, and that is intended: for a proof-relevant scheme there is in general no comparison.

**So:** no (EV-cmp) rule, and no row in `notes/chosen-cells.md`.

**Machine check.** `rocq/Schemes/EvidenceSubstModel.v` still contains the `evc` node from the first proposal. Removing it and adding the erasing comparison, together with its substitution-congruence lemma, is the next model step (owner T1M).
