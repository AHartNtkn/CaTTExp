# Coherences over Δ and A only: the contraction is a judgment, found without search

*Status, 2026-12-23. By "Move the formalization to Rocq". §2 and §3 are proved in Rocq (`contraction_unique` in `rocq/Core/ContractOrder.v`, `never_stuck` in `Eliminate.v`, `accepts_iff` in `ContractComplete.v`), and the kernel's rule is the one of §1, with the difference that §5 states. §4 and §5 are proofs on paper, read independently ([check](reviews/contraction-without-display-check-2026-12-23.md)).*

## 1. The rule

The coherence rule over contexts with cells t ≡ u ([invertible-cells-by-coherence.md](invertible-cells-by-coherence.md)) has terms that display the cells to contract, the result Γ₀, A[κ], and the order in which Γ₀ is listed. The display is determined by Δ and A. So it goes. The text for the spec, with the judgment Δ ⊢ct Γ₀ ("Δ contracts to the pasting context Γ₀"), is in [coherence-without-display.md](coherence-without-display.md). This note has the proofs it asks for.

    Δ ⊢ A      Δ ⊢ct Γ₀, by κ      CaTT's condition on (Γ₀, A[κ])      Θ ⊢ σ : Δ
    ──────────────────────────────────────────────────────────────────────────────
                                Θ ⊢ coh_{Δ,A}[σ] : A[σ]

As with ⊢ps, Δ ⊢ct Γ₀ is a decidable judgment on the context. It has at most one derivable result (§2), and a fixed order finds it (§3). There is no premise that κ is a substitution (§5). Two terms that differed only in the display are now the same term. If Δ has no cell of type ≡, then κ is the identity and this is CaTT's rule.

*This is the first form, where all cells of type ≡ are contracted and Γ₀ is a pasting context.* In the general form (coh′), Δ is contracted along some of its cells to any context. Which cells is a real choice there, and Δ keeps its list. Nothing below covers that case.

**Elimination.** A state is a substitution s from the variables of Δ to terms over them. At the start it is the identity. A step takes a cell c : a ≡_B b of Δ with s(c) = c, such that one of a[s], b[s] is a variable y and the other is a term u that does not contain y. It replaces s by s followed by y := u, c := refl_u. A step is written y ← c. The context is contracted when no variable x with s(x) = x has a type t ≡ u. Then Γ₀ has the variables x with s(x) = x, and κ is s.

"c is *solved* by τ" means a[τ] = b[τ] and τ(c) = refl_{B[τ]}(a[τ]). Every step solves its cell, and later steps keep it solved. If τ solves the cells of all steps of s, then τ = τ after s (**factoring**).

## 2. The result is unique

`contraction_unique` for two indexes of the rule, and `accepts_when_possible` for the result of any elimination: if it is a pasting context in some order, it is the Γ₀ and κ that the rule computes. The one point that needs care is that two eliminations can contract different cells, because a cell can also be removed as the end y of a cell one dimension higher.

**Joining.** Write x ~ e if x and e are linked by the cells a ≡ b that s contracts, one dimension above x. For each variable x, one of these holds: x ~ e with e a contracted cell; x ~ e with e not a variable; or x ~ e with s(x) = s(e) = e a variable that is left (`run_joined`). All terms of one such class have literally the same type over Δ, since a and b do.

## 3. From the highest dimension down, no step is ever wrong

*A guess that is wrong:* contract any cell that can be contracted, until none is left. That can get stuck where another order succeeds (the example below the theorem).

> **Theorem.** Let some elimination κ contract Δ. Then an elimination that always takes a cell of the highest dimension among the cells of type ≡ that are left, with any choice of the end y where both ends allow it, never gets stuck, and contracts Δ.

Without "the highest dimension" this is false. In x, y, p : x ≡ y, q : x ≡ y, d : (p⁻¹)⁻¹ ≡ q, f : p ≡ q, e : W(f) ≡ d one can contract p first, then d, and f : refl ≡ (refl⁻¹)⁻¹ is stuck. From the top, e removes d, then f removes p or q, and then the last one of p, q removes x or y. (Run with the kernel's checker, see [the decidability review](reviews/decidability-new-kernel-check-2026-12-23.md) after C1.)

**Lemma 1 (independence).** Let κ be an elimination and m : a ≡ b one of the cells it contracts. There is a substitution τ that solves every other cell that κ contracts, and for which one of a[τ], b[τ] is a variable z that does not occur in the other one, w.

*Proof.* By induction on the steps, with the invariant that the state is τ followed by z := w, m := refl. At the step y ← m, let τ be the state before it, z = y, w = u. Now let a later step y₂ ← m₂ have the ends y₂ and u₂ in the state, and the ends P and Q in τ. So P[z := w] = y₂ and Q[z := w] = u₂, and y₂ does not occur in u₂.

- If P = y₂, then y₂ does not occur in Q, since y₂ ≠ z would survive in u₂. Take τ' = τ followed by y₂ := Q, m₂ := refl. The new w is w[y₂ := Q]. If it contained z, then y₂ would be in w and z in Q, so y₂ would be in Q[z := w] = u₂. The two orders of replacing give the same state.
- Otherwise P = z and w = y₂. Then neither z nor y₂ occurs in Q, since either would put y₂ in u₂. So Q = u₂. Take τ' = τ followed by z := Q, m₂ := refl. The ends of m are now y₂ and Q, so the new z is y₂ and the new w is Q. ∎

**Lemma 2 (twins).** Let s be an elimination from the highest dimension down, and c a cell of dimension n with s(c) = c, where no cell of type ≡ and of dimension above n is left in s. Suppose that κ solves the cells contracted by s, and s solves the cells of dimension above n contracted by κ. Then c ~ m in κ for a cell m that κ contracts. So m has the same type a ≡ b as c, and κ solves c.

*Proof.* By joining in κ, c ~ e. The linking cells have dimension n + 1, so s solves them, and s(e) = s(c) = c. So e is a variable. It is not one that is left in κ, since its type is a ≡ b and κ contracts Δ. So e is a contracted cell. ∎

*Proof of the theorem.* The invariant is that κ solves all cells that s has contracted, and that s solves all cells contracted by κ of dimension above n, the dimension at which s works.

*A step exists.* Let c : a ≡ b be the cell that s takes, m its twin, and τ from Lemma 1 for κ and m. First, τ solves every cell c′ that s has contracted. Let m′ be the twin of c′ from the time when s took it. If m′ = m, then c ~ c′ in κ, through cells that s solves. So s(c′) = s(c) = c, but s(c′) is a refl. So m′ ≠ m, τ solves m′ and the links, and with them c′, which has the same type as m′. Now factoring gives a[s][τ] = a[τ] and b[s][τ] = b[τ]. One of these is a variable and they are different. A term that is not a variable stays one that is not a variable, so one of a[s], b[s] is a variable y, and the other, u, is not y. Since κ solves c, factoring gives κ(y) = κ(u). If y occurred in u ≠ y, then κ(y) would be a proper part of itself. For the same reason c does not occur in u or B[s], because κ(c) = refl(κ(u)). So the step can be made, and κ solves c.

*Going down.* When no cell of dimension n is left in s, let m be a cell of dimension n that κ contracts. By joining in s, m ~ e through cells that s contracted, which κ solves. A variable that is left is excluded, since it would be a cell of dimension n. If e is a cell that s contracted, it has the type of m, so s solves m too. If e is not a variable, then κ(e) = κ(m) is a refl, so e itself has the head refl. A typed term of type a ≡ b with this head is refl_a, with a and b literally equal. So s(m) = s(e) = refl, and s solves m. ∎

In Rocq the invariant needs less than "the highest dimension": at each step, no cell between cells of the type of c is left (`ready`). So a checker needs no search and no labels. The number of steps is at most the number of cells of type ≡ in Δ.

## 4. The order of Γ₀

The variables that are left have at most one listing that is a pasting context (`pasting_rigid`, `rocq/PasteRigid.v`). The proof of `pasting_rigid` gives the algorithm. Call an arrow f of the second kind if no arrow has f as its target. The parser of pasting contexts keeps a list of possible sources, one in each dimension. The next pair to list is the pair (y, f : x → y) with f of the second kind and x the highest source in the list that has such an f. In a pasting context there is at most one such f for each x, and once a pair is attached at x no higher source is used again.

## 5. κ is typed

> **Proposition.** Let Δ be a context, κ an elimination that contracts it, and let the entries x : D(x)[κ], for the variables x that are left, form a pasting context Γ₀. Then κ is a substitution from Γ₀ to Δ.

*Proof.* See [the check](reviews/contraction-without-display-check-2026-12-23.md) §1: by induction on the steps, every state s is a substitution Γ_s ⊢ s : Δ for some listing Γ_s of the variables that are left. A step y ← c with other end u first moves the variables of u, with those of their types, in front of y. ∎

**In Rocq** this is `kappa_typed` (`Core/ContractTyped.v`), with no condition on Γ₀. The row still has the premise that κ is a substitution. For an index that the row accepts, the premise holds exactly when Γ₀ is a context (`premise_iff`, `Core/ContractPremise.v`), which a pasting context always is, so the text of the rule does not need it. It stays in the table because the proof that the rule does not see definitions uses the derivation of κ. Its index also stores Γ₀, A[κ] and the order of Γ₀, because a term is read by recursion on its index. The row computes all three from Δ and A and compares, so an accepted index is determined by Δ and A (`contraction_unique`), with any condition on Γ₀. The order is the one of §4 if there is one (`arranged_found`, `Core/ContractArrange.v`), and that of Δ otherwise. What an order of steps leaves is a set of variables that depends on the order, but only by the names of the variables in Δ: Γ₀ and κ are the same (`same_left`).

## 6. What follows

- The rule has no part that CaTT's rule does not have, apart from the judgment ⊢ct in place of ⊢ps.
- The duality D sends coh_{Δ,A} to coh over the dual Δ and A, with nothing else to turn.
- The planar rule for multimaps ([chapter 8](../spec/)) can use the same judgment. Lemma 2 and the theorem of §3 are about Δ only, so they hold with any condition on Γ₀. Whether Γ₀ can be listed in one order only, for trees with several inputs, is for "Settle chapter 8's multimap judgment".

| Open | Owner |
|---|---|
| ~~For a displayed set C of cells, as in (coh′): does the fixed order contract C whenever some order does, and with the same result?~~ Yes, in Rocq (`Core/ContractChosen.v`): `chosen_contracts_iff` and `runs_agree`. If one run takes every cell of C itself, no run is ever stuck (`never_blocked`, `every_order`). Without that condition an order can be stuck where another succeeds, as for C = all cells (`order_matters`) | closed 2026-12-23 |
| ~~§5 in Rocq~~ (`Core/ContractTyped.v`: `kappa_typed`, `elim_typed`); ~~the rule read without its premise on κ~~ (`Core/ContractPremise.v`: `premise_iff`) | "Move the formalization to Rocq" |
| An independent reading of §3 and §5 | **done**: §3 correct, §5 true with a shorter proof by induction on the steps, also for planar contexts ([check](reviews/contraction-without-display-check-2026-12-23.md)) |
| The planar version. **Done**: the rule of the kernel's table, planar patterns included, accepts only what some order of steps contracts, all orders of steps agree, κ is typed, and Δ and A determine the index (`Core/KernelContraction.v`). What an order of steps leaves is accepted when listed in one order; that every order is as good needs the planar condition not to read the order of Γ₀ (`Core/PlanarOrderFree.v` has most cases). Open: the remaining cases, and duality | "Settle chapter 8's multimap judgment" for the order, "Move the formalization to Rocq" for duality |
