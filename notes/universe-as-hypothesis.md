# A universe as a hypothesis: closure of a family can be stated without circularity

*2026-12-23, ledger S139. Thread "Design a universe of ω-categories". Argument level, **unread**. It rests on `directed-classifier.md` (checked). No kernel rule is proposed.*

**Corrected 2026-12-27.** The total objects of §1 ask for too much. With a code for the point, s gives a section of K → Core(B). For the finite sets, coded by ℕ, there is none. The right hypothesis is that the total objects *merely* occur in the family, which gives unique codes in the completed family over Core(B) (`reviews/directed-universe-answers-reading-2026-12-27.md` §1). Outcomes 1 and 2 hold with this change, and §3 (1) to (3) are answered there on paper.

## 0. Outcome

1. A closed family over a groupoid can be described by finitely many variables for each closure condition, with no circularity. The classifier B is a term in the variables K and F, so a later variable may mention it.
2. So everything a universe gives by its closure can be proved in the present kernel, in a context Γ_U. (nat), decidability and soundness need no new argument for this, since no rule changes.
3. A rule is needed only to drop the hypothesis, that is, to have a closed instance of Γ_U. By `full-subobjects.md` §6 there is none for the closure conditions of §1 with ℕ. What such a rule does to canonicity is the open question.

## 1. The context Γ_U

```
K : ⋆, a groupoid        F → K, a family
```
Let B, j : K → B and El → B be the classifier of F (`directed-classifier.md`). They are terms over these variables. The next variables are:

- **Functions.** m : K × K → K, with an equivalence F_{m(k, l)} ≃ Fun(F_k, F_l) over K × K.
- **Total objects.** Let P → K be the family with fibres Fun(F_k, B), and P° := Core(P). A point of P° is a k with a family over F_k that has fibres in F, by the classification theorem. The variables are s : P° → K and an equivalence F_{s(k, c)} ≃ ∫ c\*El over P°.
- **Constants.** A point n of K with F_n ≃ ℕ, and the same for ⊤, ∅ and any other closed object.
- **Other operations.** For a signature whose parameters are members of the family, let P be the object of these parameters, a limit over K. Its closure is a map Core(P) → K and an equivalence over Core(P).

*No circularity.* K and F are declared first, and B is formed from them alone. Then s is declared, with a type that mentions B. A circle would arise only if K were to be *generated* by its closure operations, as in an inductive-recursive definition.

*The model.* Take K := Core(U) and F := El, for U the ω-category of small ω-categories. Then B ≃ U, by Theorem 1 and the classification theorem. The closure maps exist because the objects in question are small, and they are determined up to ≡ because K → B is the core of B.

*In general K need not be the core of B.* Two points k, l with F_k ≃ F_l need not be joined in K. The closure maps are then choices.

## 2. What follows in Γ_U

- **Recursion into types.** For a : ⊤ → K, the first structure ℕ gives t : ℕ → K with t(0) ≡ a and t(n+1) ≡ m(t n, t n). The family t\*F has fibres T₀ ≃ F_a and T_{n+1} ≃ Fun(T_n, T_n).
- **Homs, univalence, classification.** These are the theorems of `directed-classifier.md`, for every base.
- **No clash with (nat).** The contradiction with codes for arbitrary object variables does not arise. A code is a point of K, which is a variable of the context, and nothing gives a code for an object that has none.

## 3. What is open

1. **Discharging Γ_U.** A constant for an instance of Γ_U is sound if there is an inaccessible cardinal. Is the kernel with it still canonical? Its terms m(k, l), s(k, c) have no rule that computes them, only the equivalences that describe their fibres. Closed points of ℕ built through F have to be shown to reduce along these.
2. **One principle.** The closure conditions above are a list with one item for each kind of signature. Is there one condition that gives them all, such as closure under total objects together with a few closed ones?
3. **Uniqueness.** Many families satisfy Γ_U. Which universal property singles one out?
4. **Families over a base that is not small, and the lax forms,** have to be checked one by one against the classification theorem.
