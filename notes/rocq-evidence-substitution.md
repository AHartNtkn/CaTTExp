# Evidence under substitution in the Rocq kernel

**Owner:** "Settle the kernel mark judgment" (T1M). Being agreed with "Move the formalization to Rocq".

**Machine check:** the design is checked on a model syntax in `rocq/Schemes/EvidenceSubstModel.v`.

**History:**
1. The first version put an `ev u m e` node at any position. It then needed either a comparison cell ev u m e ≅ u, or a term comparison that ignores ev nodes.
2. The comparison cell turned out to be avoidable.
3. A comparison that ignores nodes is a definitional equality beyond syntactic identity, which standard 5 rules out.
4. The design below replaces both.

## The question

When a substitution entry meets a mark only by evidence, two things can go wrong:

- a (DES) head in a result type, such as t⁻ˡ in λ_t's type, loses the evidence it reads;
- a composite that was `!` because a variable is marked is no longer `!` by the judgment.

Whatever substitution does has to commute with composition of substitutions, and has to need no typing information.

## Design: evidence in the term only where it is consumed

1. **Consuming positions.** A consuming position is an argument whose head's value reads the evidence:
   - the cell argument of a (DES) head (t⁻ˡ, t⁻ʳ, λ_t, ρ_t), because at intro evidence linv is the given s;
   - the argument of a projection πᵢ of a proof-relevant scheme;
   - an argument slot that a head declares as consuming a proof-relevant mark.

   At these positions, and only at them, the head carries its evidence as an argument: `des{e}(t)` and `πᵢ{e}(t)`. Terms are compared by plain syntactic equality, and no erase or normal form is needed.
2. **Everywhere else, evidence belongs to the derivation.** The mark premise of a composite argument, of a (head) premise, or of a FULL, SUB or BREP lift is justified in the derivation, as `t m by e` (spec §3.7), and not in the term. Marks are proof-irrelevant judgments (§3.7, "What is a choice"). So a lift whose premise is met by evidence and the lift met by the judgment are literally the same term. No comparison and no chosen cell are needed.
3. **Certified substitutions.** A substitution is a pair (σ, κ):
   - σ gives a term for each variable, as now;
   - κ gives, for each variable x and each mark m, evidence that σ_x meets m. When the judgment gives the mark, κ holds `!`.

   κ is derivation data. It changes a term only at consuming positions.
4. **Evidence syntax.** Evidence is open. It has two kinds of leaf:
   - `vmark x m`, which is (S-mark): the mark of a variable;
   - closed facts that are stable under substitution, such as (COH-inv).

   The other forms (dinv, dλ, dρ, conj, `can`, intro, cert, …) are structural. At a consuming position, evidence for a composite is written with `vmark` leaves, for example `can(coh; {i ↦ vmark xᵢ inv})`, and not with a bare `!` that depends on variable marks.
5. **Substitution.** On terms, `x[σ,κ] = σ_x`, and every other clause is structural. On evidence, `(vmark x m)[σ,κ] = κ x m`, and every other clause is structural.
6. **The one computing step is a proof-relevant πᵢ.** `πᵢ{e}(u)` is formed by `piS`: it gives the recipe's cell s when e is `intro s _` (and likewise at certificate evidence), and keeps the head otherwise. So a π head at intro evidence is never formed. This is spec §3.9's definition of πᵢ on evidence forms, and no equation between two well-formed terms is added. For property schemes (Inv), nothing computes.
7. **Derivations after substitution.** A derivation of `t m by e` over Δ, together with (σ, κ), gives a derivation of `t[σ] m by e[σ,κ]`. A `!` that depended on Δ's variable marks becomes (S-sub) evidence at derivation level, read from κ. Derivations are not compared for equality, so nothing here needs a composition law beyond the terms'.

## The two test cases raised by the kernel thread

- **A variable that is both a consuming and an ordinary argument.** λ_t's type is des{vmark t inv}(t) ; t → 1. Under t ↦ u, with κ t inv = e, it becomes des{e}(u) ; u → 1. Only the (DES) argument carries evidence. The second occurrence is the bare u, which is ICaTT's λ(e) : t⁻ˡ(e) ; t → 1. In the model this is `lambda_type`, which holds by reflexivity.
- **A former whose index holds a term.** Index terms carry evidence only at consuming positions.
  - Two indexes that differ only in derivation evidence are the same index, so the head is the same.
  - Two indexes that differ in consuming evidence are different heads, which is intended: their values differ. DES at different evidence is then joined by the inv cell that §3.7 already derives (s ⇒ s ; t ; s′ ⇒ s′).

## Machine-checked (model syntax, no axioms)

These are in `rocq/Schemes/EvidenceSubstModel.v`:

- `sub_comp`: t[σ,κ][ρ,λ] = t[(σ,κ);(ρ,λ)], and the same for evidence;
- `sub_id`: the identity (var, vmark) acts trivially on normal terms;
- `no_redex`: substitution preserves the invariant that no π head stands at intro evidence;
- `kappa_irrelevant`: on terms without consuming positions, the result does not depend on κ;
- `lambda_type`, `lambda_type_var`: the first test case above.

The model's `piS` computes at intro evidence only; certificate evidence is folded into the generic structural form. κ-irrelevance holds by construction in the model, which has no lift construct.

The model is untyped and leaves out the mark judgment, derivation-level evidence and `check_ev`.

## What changes in the kernel syntax (agreed with "Move the formalization to Rocq")

R1 lands first, with no evidence in it. This design is added afterwards.

- **κ sits beside the substitution, not inside its entries.** Substitution takes (σ, κ). The arguments stored in coh and in a former stay plain terms.
- **Only consuming parameters get an evidence argument.** A former gets one only when its head declares a consuming parameter: (DES), πᵢ, or a proof-relevant slot.
- **No new nodes.** There is no `ev` node and no `evc` node.

## Rocq status

`rocq/Kernel/Evidence.v` defines the derivation-level evidence syntax `Ev`:

- the leaves `e_vmark` and `e_bang`;
- the forms intro, can, rel, the four (DES) at evidence, conj and cert;
- substitution by a pair (σ, κ), with the only non-structural clause `e_vmark i m ↦ κ i m`;
- certificates `Cert`, aligned with a term's tree, where `c_none` means "everything by the judgment".

Inv-intro keeps both inverses s and s′. The spec's dinv(e) is split into its linv and rinv parts. (A constructor for `clock` was removed on 2026-12-23, S95.) The tree-shaped `Cert` there is superseded by the row certificates below.

It proves `ev_sub_assoc` (composition) and `ev_sub_scoped`. Everything else waits for R1b, which turns the judgment's mark list into a world. The statements below are written against R1's names and will be restated on the world.

## Certificates in the kernel (R6, 2026-12-22)

The kernel (PR 1965) takes evidence as a parameter: a function from a world, a context and a term to inv and ps marks, consulted at every node of the mark judgment. `rocq/Kernel/Certificates.v` builds that function from a certificate. Examples are in `rocq/Kernel/CertificateExamples.v`. Everything there is axiom-free.

**Form.** A certificate is an ordered list of rows. A row says that its subject has a mark by one step of §3.7, and the step's premises are judged by the kernel with the rows after it. So the list grows at its head, and the definition is a structural recursion. The forms that only feed evidence into the kernel's own rules need no row, because the kernel reads the evidence at every node:
- `can(coh[γ]; {i ↦ e_i})`: rows for the arguments;
- dinv(e), dλ(e), dρ(e): the (DES) heads t⁻ˡ, t⁻ʳ, λ_t, ρ_t, whose inv premise is judged with the evidence. At inv-intro evidence the spec also takes linv(e) := s, inv by dinv(e); that is not covered: s gets no mark without a row of its own;
- `!` and the leaf `e_vmark`.

The rows are the forms that conclude a mark from new data:
- **inv-intro**, `g_intro A s s′ l r`, with A the displayed type of the subject (spec §1.1, displayed boundaries; it fixes the types of s, s′, l and r, and the subject is checked against it). The cells l : s ; t ⇒ 1 and r : t ; s′ ⇒ 1 are type-checked with the composite and identity of the (DES) heads, and must be inv in the earlier kernel.
- **ps by conjugation**, `g_conj X d θ t′`, with X the displayed type of t and t′ and d the direction. θ is checked against t ⇛ t′ (d = true) or t′ ⇛ t, and is inv; t and t′ are typed, and t′ is ps.

A row carries the fuel with which its new terms are type-checked.

**Proved.**
- Soundness of the row check and of the evidence (`check_row_sound`, `cert_evidence_sound`). This is the step of the §3.7 judgment, as a Type.
- Monotonicity of the checker in the world at a fixed fuel (`infer_mono`).
- Growth: `certificate_le` gives the kernel's `evidence_grows` between a certificate and any extension of it at the head.
- Weakening: `cert_weakens` gives the kernel's `evidence_weakens`.
- Substitution: `cert_evidence_moves` gives the kernel's `evidence_moves`, with a certificate c′ = new ++ c0, where new is c's rows that are accepted in the source, substituted (the statement shows only the shape). Here c0 ends with c, so the original rows are kept for closed premises, and s is a substitution in c0's kernel. The fuel of the substituted rows is the depth of the substituted derivations. `cert_ok_tm_subst` is the resulting typing substitution theorem.

**Examples.** In (a b : ⋆)(x : a → b)(y : b → a)(l : y ; x ⇒ 1)^inv(r : x ; y ⇒ 1)^inv, x is inv with the row and not without it, which is spec §3.7's saturation example. x⁻ˡ is typed with the certificate and refused without it. f is ps by conjugation along an inv θ : f ⇒ g with g ps. ps by inv(e) (spec §3.7, the evidence form of (INV⇒PS)) needs no row: in (a b : ⋆)(f g : a → b)(x : f ⇒ g)(y : g ⇒ f)(l)^inv(r)^inv, the 2-cell x is ps with its inv-intro row and not without it, while the 1-cell x of the first example is inv by its row and not ps (hd = 0). The negative controls are swapped cancellation cells, a wrong displayed type of x, a wrong mark, θ without its mark, θ displayed in the wrong direction, and a wrong displayed type of f and g.

**Limits (owner T1M).**
- *Contexts that need evidence.* A row is checked in the ambient context, so its soundness needs that context to be well-formed in the kernel of the earlier rows. The substitution theorem assumes that the source context is well-formed without evidence.
- *Unfolding.* The kernel's `evidence_unfolds` quantifies over every context, so it cannot be met this way.
- *The repair.* Make a row a closed judgment in its own world, the way the kernel treats premises, and fire it where its world is below the ambient one. Its soundness then needs nothing from the ambient context.
- *Not yet rows.* rel, closed templates, and object marks from a datum (asked for by "Derive groupoid marks from the core"; the kernel field comes with the first datum term).
- *Types.* The well-formed type of a certified term is not stated yet.
- *Bodies.* Bodies of opaque definitions are still checked without evidence.

## Encoding obligations (owner T1M)

In Rocq form, the targets are:
- `ok_tm_c w G t A c`: R1's `ok_tm`, where every `satisfies` premise is met at entry i and mark m either by the judgment or by `check_ev w G (σ_i) m (κ i m)`, with κ read from the certificate node;
- `infer_c fuel w G t c` with
  - `infer_c_sound : infer_c fuel w G t c = Some A -> ok_tm_c w G t A c`,
  - `infer_c_complete : ok_tm_c w G t A c -> exists fuel, infer_c fuel w G t c = Some A`,
  - `infer_c_none : infer_c fuel w G t c_none = infer_kernel fuel w G t`;
- `ok_tm_c_subst : ok_tm_c w D t A c -> ok_sub_c w′ G (σ, κ) D w -> ok_tm_c w′ G t[σ] A[σ] (c[σ,κ])`;
- `unfold_c`: for a term over opaque definitions, a certificate for the term gives one for its unfolding, by the same induction as `Definitions.v`.

1. **A checker with certificates.** R1's `infer_kernel` decides typing from the term alone. A term that is well typed only because of an evidence step (a former whose inv premise is met by evidence, or a composite whose inv lift uses it) no longer contains the reason. So the checker takes a separate certificate: the derivation-level evidence for the mark premises.
   - Soundness: whatever it accepts is derivable.
   - Completeness: every derivation has a certificate that the checker accepts.
   - The term-only checker is the special case with the empty certificate.
2. **The substitution theorem for derivations with certificates.** From Δ ⊢ t : A with certificate c, and (σ, κ) : Γ → Δ with its certificates, conclude Γ ⊢ t[σ,κ] : A[σ,κ] with certificate c[σ,κ]. The mark premises that held by `!` over Δ become (S-sub) evidence read from κ.
3. **Opaque definitions.** `Kernel/Definitions.v` proves that unfolding keeps types and marks. It must also keep certificates usable: a certificate for a term that mentions a definition gives a certificate for its unfolding.

**Ledger:** S35. The Rocq encoding is owned by T1M, after R1.
