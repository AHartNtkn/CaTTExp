# Suggestions for the universe rule: mere closure as two open rules

*2026-12-27, ledger S139. Thread "Check kernel derivations and decidability", for "Design a universe of ω-categories", at the coordinator's request. Anthony (2026-12-27): the researchers' proposals hold technically, and what is wanted is an acceptable design to which their proofs can be adapted. This note attacks the baseline, mere closure (`directed-universe-answers-reading-2026-12-27.md` §4.1, rule in `conjectures/outbox/directed-universe-mere-closure.md` and `-closure.md` "The proposed sheet"), under standard 14. It proposes a shorter form. Argument level, unread. **Withdrawn the same day** in favour of (small) of `universe-by-small-places.md`, because the parameter P cannot be dropped (see "Uniform codes" below).*

> **Correction (2026-12-27, "Check canonicity of the closure rule").** The two rules of §2 give codes at a generic point only, and no map m : C² → C. A third rule repairs this, and with it canonicity holds: [`universe-open-rules-canonicity-2026-12-27.md`](universe-open-rules-canonicity-2026-12-27.md).

## 1. What the baseline has that rule 14 asks about

The mere-closure scheme has these parts:
- a closed block K, F, π;
- the abbreviation Rep_P;
- Present(X), which walks the external object inputs of a formation, descending into nested signatures;
- a parameter groupoid P with b : B → P;
- the restriction that P, B, A, b and q are *closed*;
- a numerical level with an exception for the earlier K_h and F_h.

Each part has a reason in the notes. But three of them exist only because an earlier choice needed them, which is the last bullet of rule 14:
- **P and b** exist because the rule is closed. Uniform codes such as m : C² → C need a parameter, so the parameter is put into the data.
- **Closedness** exists so that every new head is a closed constant. That was the route to soundness in the reference model (C-4) and to compatibility with (nat).
- **The descent of Present into nested signatures** exists because the slot test is written on the outer expression.

If the rule could be stated in open contexts, the first two would go. The third becomes the sheet's own notion of the fixed places of a signature.

## 2. The proposal

Keep the closed constants K : ⋆ with `grpd_1`, F : ⋆ and π : F → K. Write, with Im of sheet §8,
```
Small(X)     :=  Inv( Im R_F(X → ⊤) → ⊤ )                    X merely occurs in F
Small_B(q)   :=  Inv( Im R_F(q|Core B) → Core B )            every fibre of q merely occurs, for q : A → B
```
Both are propositions. Then two rules, **in any context**:
```
(small-form)   Δ first or last,   Small(K) for each fixed object K of Δ       ⟹   Small(U_X) for each carrier X of Δ
(small-total)  Fib(q : A → B),   Small(B),   Small_B(q)                       ⟹   Small(A)
```
"The fixed objects of Δ" is the list that the sheet already defines (§6, "a place marked K is fixed"), nested signatures included. There is nothing to walk beyond what (form) reads.

*What follows, all from results already read.*
- **Codes are unique, and univalence is a theorem.** Im R_F(t) ≃ R_D(t), from the mere-closure note §1, read. So Small(X) is equivalent to a code in the completion C := Core(U) with an identification. No separation entry is needed.
- **Uniform codes.** *Corrected the same day: this bullet was wrong.* A term over a, b : ⊤ → C is not a map C² → C, because the kernel has no rule that abstracts a point. So a parameter groupoid P is needed in the statement, as in `universe-by-small-places.md`. The rules here are therefore withdrawn in favour of its rule (small) (`universe-by-small-places-check-2026-12-27.md`).
- **The directed universe** is the classifier of F (Theorem C of `directed-classifier.md`). T1 in full follows from (dua) and descent (U-6 of `directed-universe-maths-check-2026-12-27.md`).
- **Levels.** A next universe is a second block K′, F′ π′, with Small′(K) and Small′(F) as two premises of its declaration. That is the seed, and nothing numerical is involved.

Totals over a directed base need (small-total) as stated. Point fibres alone are not enough: take many parallel arrows over the walking arrow, which is why Fib(q) is a premise. By the exactness of `-contexts.md` §2, the comma form is equivalent.

## 3. Checks

- **O1.** Nothing gives a code to an object without Small as a premise. Small(X) is not covariant in X: it contains maps out of X. So no signature can carry it, and (nat) cannot move it along a directed map. This is the U-1 case.
- **Soundness in the full model.** Read Small(X) in context Γ as "every value of X is κ-small", for an inaccessible κ above the values of K and F. Formation and totals of κ-small objects are κ-small. *Proved in the notes.*
- **Soundness in the reference model, with Theorem R.** The rules are open, so the closed-constant Lemma (C-4) does not apply. The argument I-2 of `universe-inputs-section4-check-2026-12-27.md` does. In a diagram model of shape J, Small forces its object to vary only by equivalences, since names lie in a groupoid. Each conclusion's object is determined by the premises' objects up to equivalence:
  - (small-form) by functoriality of formation on equivalences;
  - (small-total) because Fib(q) and the fibres determine A, by exactness.

  So no conclusion is asserted along a directed cell. This has to be written out as the soundness row for both rules. It is the main obligation.
- **Decidability.** An instance records Δ (or q) and the premises. The premises are ordinary terms, so checking is old checking (S110). Types stay unique if the term carries Δ, as (form) does.
- **Rule 14, "should it exist".** Yes. T8 at ℕ is not derivable without it (the ℶ_ω model of §4.1(6) of the prompt), and neither is 0 ≠ 1 in the Cauchy reals (T9).
- **Rule 14, "is it a special case of a better rule".** The general rule of §4.2 explains a universe, but costs a binder as an *entry* and gives only a comparison against declared competitors. Here the binder is a *rule premise*, indexed by signatures like (form) itself. That is the aesthetic the sheet already has.

## 4. What this costs, and what is open

1. **Canonicity has to be redone for open rules.** The argument of `directed-universe-raw.md` is for closed instances. I expect the same argument to work, because every new term has a propositional type and a closed term of ℕ uses the rules only under binders whose premises are propositions. This is not checked, and it is the deciding question.
2. **Truth values alone need much less.** T9 needs only the small propositions, closed under finite meets and joins and ∃ along small sets. If the only wanted result needing a universe were T9, a rule for the universe of propositions would be the smaller addition. T4, T7 and T8 need the full one, so this is a remark on economy, not an objection.
3. **(small-form) and (small-total) are two rules for one reason:** "small objects are closed under everything the kernel builds from them". Could totals be a case of formation? Not as the signatures stand: the total of a family is a colimit indexed by its base whose fixed place is the large El. A signature form that takes a family over a small base as a fixed place would merge them. That form is not available now.

## Open items

- The soundness row for the two open rules in the reference model (§3): for "Design a universe of ω-categories" if it adopts this form, with this thread as reader.
- Canonicity for open rules (§4, item 1): the same thread decides, then a reader. "Check canonicity of the closure rule" holds the closed version.
