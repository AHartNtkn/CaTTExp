# Check: Kan extensions and the adjoint functor theorem from a universe

*2026-12-27, S139, item P-5. Thread "Check Kan extensions from the universe". Read: `conjectures/outbox/directed-universe-extensions.md`, "An internal route to T5", and T5 and T6 of `directed-universe-tests.md`, with T4 and the notes they cite. By hand, argument level. The repairs are in [`kan-extensions-with-a-universe.md`](../kan-extensions-with-a-universe.md), called **K** here.*

## 0. Verdict

**T5 and T6 hold, for pseudo cells.** I found no false statement in either. The text is not yet a proof at five places. Four are steps that are only asserted, and one is a definition that is too weak to be the one we want. All five are repaired in K, with no new rule. K is unread.

| | Place | What is missing | Repair |
|---|---|---|---|
| E-1 | right adjoint of evaluation; right Kan extension; weighted sums | "Coherent families" K(d) × D(d, f c) → H(c), natural on both sides, are used without a definition. "Cartesian currying interchanges these conditions with their joint coherences" is the statement to prove | K Theorem 1 gives right Kan extension without them. K Proposition 3 proves the exchange once, for all other uses |
| E-2 | the same places | They use fᵒᵖ for functors f, (A × B)ᵒᵖ, and the opposite of a diagram. The text treats only (Bᵒᵖ)ᵒᵖ | K Lemma 2 |
| E-3 | weighted sums, the auxiliary B₀ | B₀ depends on the diagram H. "The construction works over the core of H" needs the classifier relative to a groupoid of parameters, and the cited theorem is absolute | B₀ is the full image of the given labels in P × U, for P the groupoid of parameters (K Theorem 4) |
| E-4 | T5, free cocompletion | "Restriction is inverse by Yoneda and density, also on transformations" is one sentence for the main claim | K Theorem 6. Density is Yoneda and y_! ⊣ y* |
| E-5 | T6, "presentable" | A reflective subobject of P(C) with no bound on the reflection. The theorem is true for it, but nothing says that such an L comes from small data | K §5: local objects for a small family of maps. The reflection is a first structure |

**None of this depends on the researchers' rules.** The proofs use two closure properties of the classifier of any given family: homs of diagrams, and weighted colimits (K §7). The adjoint functor theorem uses only the first.

## 1. What I checked and found right

- **The universal arrow argument.** With pseudo squares, the arrows over h : x → x′ are the fibre of the comparison at h followed by u′, so there is exactly one. This is the read theorem of `wanted-rows-derivations.md` §3.
- **The left adjoint f_!.** It is the pushout of `yoneda-kan-and-quotients.md` §3. The new part is the parameter W. The cylinder is W × (Q ⊗ I), and the comparison of W × E → F is a map out of (W × Q) ⊗ I. The second maps onto the first by inverting mixed cells, so a map factors through W × Q on one iff it does on the other. T_B(W × Z) = W × T_B(Z) holds. So this is an equivalence of homs, with pseudo cells.
- **Sizes for small J and B.** Right. For the right adjoint it is enough that J is small and B has small homs.
- **The trick for weights.** Replacing the large Fun(A, U) by Fun(A, B₀) before extending is right. B₀ → U is fully faithful, so Fun(A, B₀) → Fun(A, U) is, and the pieces of the pushout see only arrows between points of Fun(A, B₀).
- **The formulas.** (Lan_f W)(b) for J = Aᵒᵖ and b = H is the weighted sum W ★ H. Lan_f H(d) = D(f–, d) ★ H and Ran_f H(d) = N(D(d, f–), H) have the right variance, also for 2-cells: r(a) = Hom(a, –) is covariant in them, and so is f_*E.
- **T6.** The retraction argument is right: s η ≡ 1 because R_b sees only q W, and η s ≡ 1 because maps into a reflected object are determined after η. That M needs small homs is right. M need not be cocomplete.
- **The bar construction in `directed-universe-tests.md`** is marked as a model argument, and nothing internal rests on it.

## 2. The attack on E-1

This was the likeliest place for an error, since in dimension 2 a formula can have the right variance on arrows and the wrong one on 2-cells.

*Test.* Let v ⇒ v′ : b → b′ be a 2-cell of B. It gives an arrow (j, v ; u) → (j, v′ ; u) in the fibre of b ↓ f over j. So for e : b ↓ f → E it gives an arrow v_! e → v′_! e. That is the direction of a cocartesian family at our side of ⊗. So f_*E is a family of the right kind, and U classifies it.

*Lax cells.* The exchange is false for lax transformations: it contains Yoneda, which fails for them (T4, the example over I). The text says pseudo throughout, so this is no error.

*A shorter proof.* A map h : F → f_*E is a map F ↓ f → E. It preserves transport over B iff it factors through (x, j, u) ↦ (u_! x, j). That is Lemma 1 of `lost-results-still-wanted.md` §2.1, so maps F → f_*E are maps f*F → E. No ends, opposites or universe occur. This also gives a result that the notes did not have: **right Kan extension of families in the present kernel.**

## 3. Items

| Item | Owner |
|---|---|
| An independent reading of K, first Theorem 1, Lemma 2 and Proposition 3 | reader to be named by the coordinator |
| The sizes in K Theorems 1 and 4 and Proposition 8 use closure under first and last structures, so they rest on P-1 | "Check canonicity of the closure rule" for the rule itself |
| Presentable: agreement with accessibility, closure under limits. Not used by T6 | this thread, if a result asks for it |
