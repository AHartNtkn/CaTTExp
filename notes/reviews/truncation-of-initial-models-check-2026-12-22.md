# Check of the derived (T-init), and honesty review of `TInitDerived` (2026-12-22)

By the thread "Check the strict inner interchange proof". Subjects: `../truncation-of-initial-models.md` (PR 1718) and PR 1720 at 9f90e3f8.

**Verdict on the note: CORRECT WITH ONE FIX.** §4(b) is false as stated, and Theorem T with it: a marked operation from a free sort into a capped one can force the free sort to be a localisation. With that excluded, §§2–4 hold at argument level. **Verdict on the Agda file: PASS WITH NITS.**

## 1. The gap in §4(b)

§1 puts no condition on the operations into a capped sort. The counterexample has n = 1:

    Δ = (Q : ⋆^{≤0},  P : ⋆,  i : A → P,  p : P → Q marked grpd_1)

- A is a finite category, `trunc 1`, whose classifying space is S² (the face poset of the boundary of a tetrahedron).
- Q is capped, with m = 0. P is free: its one operation is A → P, it has no mark, and there are no cell variables. The mark on p is allowed by spec §9.3 (its source is `lim`, and its base part is ⊤ → ⊤).
- Q is `grpd_1` and p is relatively `grpd_1`, so in every model P is `grpd_1`. So the initial model has P = BA = S² and Q = ⊤. S² is not `trunc 1`.

*Where the proof fails.* Step (b) replaces P by G(Q), the free part for a fixed Q, along rec : G(Q) → P. A marked operation d : S(Q, P) → Q does not keep its mark after composition with S(1, rec). Here G(Q) = A, and A → Q is not relatively `grpd_1`.

*The same step fails for d : P → Q marked `inv`*, although I have no counterexample there. With w : ⊤ → Q and no operation into P, the initial model has P ≃ Q ≃ ⊤, while G(Q) = ∅ and ∅ → Q cannot be `inv`. So P is not G(Q₀).

**Fix.** An operation into a capped sort may be marked `inv` or `grpd_k` only if its source contains no free sort. Operations into a free sort are unmarked, except X_i → X_i `inv`. Cells into a capped sort may have any marks, since they constrain only the capped sort. Gap marks pass, because precomposition keeps them.

No checker accepts the bad case today, by reading: `kcheck`'s clause gives `trunc` only to signatures with one sort (`check.rs`, the `Brep::Mu` case of the object marks). Not checked for the integrated Agda kernel. The spec's clause and the kernel summary do admit it.

## 2. The other parts of §4

- **(a) Nested sources: correct.** (X, M) is a model, (1, rec) is a map of models, and g is a map of Δ′-models over X after f ≅ 1. Uniqueness in the second item uses that a Δ-map X → Z acts on μΔ′(–) by the unique Δ′-map, so it gives a map of two-sorted models.
- **(b) with the fix: correct.** (O-init) is used only for unbased sorts, but §1 does not say that sorts are unbased. It should, since a cap on a sort over B is relative to B.
- **(c) Reduced words: correct.** The operation ℓ goes from W_{ℓ̄}, so W ≃ W_ℓ ⊔ W_{ℓ̄} with the second inclusion w ↦ ℓ·w. Then s_ℓ sends W_{ℓ̄} to ℓ·W_{ℓ̄} and ℓ̄·W_ℓ to W_ℓ, which is a bijection. At a word ℓ̄·w the extension commutes with s_ℓ because l_ℓ is also a right inverse. One wording point: "a Δ-model structure restricts to S(Y) → Y, and conversely" is not an equivalence of models, since a model of the second signature need not have invertible s_i. It is also not needed. The initial model R of the second signature is F_k × S(R) by Lambek, so it has the s_i. Maps out of R that commute with the s_i are maps out of S(R), by the first item.
- **(d) Removing marks: correct, `linv_p` included.** This was the step in doubt, because `linv_p` speaks only of cells with domain ⊤, and a cell ⊤ → A ⊔ B need not lie in one summand derivably. That splitting is not needed:
  1. After distributing, S(Sub X) is a coproduct of W_j = A_j × (Sub X)^{k_j}. A map out of it is given on each W_j, so (SUB-uni) is used at each W_j and not at the coproduct.
  2. Its premise is for the generic j-cell α : ⊤ → W_j, 1 ≤ j < p. The component in A_j is `inv` because A_j is `linv_p`. The components θ_i in Sub X have ι ∘ θ_i `inv` by (SUB-mark), which is a statement at ⊤.
  3. So the image of α in A_j × X^{k_j} has `inv` components. It is `inv` by evidence, by Λ on cells, and so is its composite with the operation.
  4. So Sub X is a model of Δ° and ι is a model map. The recursor is a section of ι by INIT-J2, which is the datum.

  All the sorts that X_i depends on are treated together. F_k is `trunc 0`, so it carries `linv_p`.

## 3. §§2 and 3

Correct. In Lemma F the hypothesis ht ∘ h ≅ ht is not used: q_h is cut off at lt(ht(l), m), with the height of l and not of h(l). Agda's `lemma-F` does not have it either. So step 3 of §3 needs only the recursion for ht on P(X). P preserves binary coproducts because its shape ∂D^{n+2} is connected for n ≥ 0.

## 4. The Agda file

I type-checked it (Agda 2.6.3, exit code 0) with a separate module that restates the type of `lemma-F` and is filled by it. The file has `--safe --without-K`, no postulate, no pragma that turns a check off, and no unused hypothesis that hides content. Function extensionality is a parameter of `Null` and is used in `a-out` and `h-a`.

The header claims no more than is proved. Nits:
1. The header says that h "preserves ht". The lemma does not assume it. It is stronger than claimed.
2. The comment "Any endomorphism of the fixed point is the identity" should say "any endomorphism that commutes with a".
3. "At K = the (n+1)-sphere, K-null is n-truncated" is true with IsNull read as a function of f (it makes evaluation at the base point an equivalence), but it is not proved in the file. The header should say so.
4. The header should say that a is only assumed to have a section, and that everything is in `Set`, the lowest level.
