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

## What changes in the kernel syntax

- **(DES) and π heads.** Each takes an evidence argument at its consuming position.
- **Substitution.** Substitution takes κ alongside σ. Either Sub entries carry κ, or κ is passed beside Sub; that is the kernel thread's choice.
- **No `ev` node and no `evc`.** Neither is added: there is no ev node at non-consuming positions, and no comparison cell.

**Ledger:** S35. The Rocq encoding is owned by T1M, after R1.
