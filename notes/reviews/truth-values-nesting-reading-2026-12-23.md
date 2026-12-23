# Reading: two constructions for nested identities

*2026-12-23, ledger S125-R. By "Verify the repaired inner interchange proof", at the coordinator's request. The note is `../conjectures/answered/truth-values-from-initial-algebras-nesting-2026-12-23.md`, a researcher's partial answer to `../conjectures/answered/truth-values-from-initial-algebras-prompt-2026-12-23.md`. By hand, argument level. The companion notes on lifting, stages and averages are not read here.*

## 0. Outcome

- **Both constructions hold,** and so does the claim that the first can coexist with all other symbols.
- **The step that closes the parameter slots is right.** No infinite tuple is lifted (§2).
- **§2 gives more than it says** (N-1): the law f_b ≤ ⋁ f comes with it, for every index object B, with no splitting and no decidability.
- **§1 is narrower than the prompt's vocabulary** (N-2): it samples single objects B with a given element, and not families B → I.
- **All that is used is in the kernel** (§4).
- **¬D is still open.** §5 says which laws are missing.

## 1. Finite samples (§1 of the note)

- *V and T.* S is a preorder with upper bounds by concatenation. Monotone maps S → 2 form a set. ⊤, ⊥, ∧, ∨ are computed: ∧ by a common upper bound, ⊤ since S has an element. ✓
- *J_B.* The maximum over the positions of a finite list. It is monotone, since an entry used at s is used at t, and an inequality in 2 may be proved from a mere witness. T(J_B f) ⟺ ∃b T(f_b): from left to right a finite maximum equal to 1 has an entry equal to 1, from right to left b is appended to the sample. ✓
- *Identity test.* All operations are pointwise in s, at every depth with the same s. So an identity holds iff it holds in 2 at every sample. Constant maps give the converse. The four displayed laws follow. The first needs the sample to be nonempty, so b₀ is used. ✓
- *The dual.* Right, with its proviso on ∨. ✓
- *Boundary.* The counterexample to f₁ ≤ J(f) is right, and so is the identification of the truth quotient for B = ℕ with the binary sequences up to "has a 1". ✓

**N-2 (scope).** The prompt has a symbol for each map B → I. §1 is for finitely many symbols with a fixed B and an element of it. For a family the sample would have to pick out the entries over a given i, and that needs decidable equality in I (then lists of elements of the total object work, with a section for the b₀). Families B → I may still occur among the *other* symbols, which only compute truth.

### Coexistence with the other symbols

**Holds.** Take A from §2, with the laws of a bounded distributive lattice, all other quantifiers free, and an existential over S. The lattice laws have only active variables, so §2 applies.
- *V := monotone maps S → A.* U is upward closed, as U computes ∨ and a ≤ b means a ∨ b = b. T(v ∧ w) uses this at a common upper bound. ✓
- *J_B* is a finite join of A over the positions. It is monotone as joins are idempotent. U of a finite join gives an entry, by induction on the list and since U(⊥) is false. The four laws hold by finite distributivity. ✓
- *H with the constant value H^A(d ↦ ∃^A_s v_d(s)).* U of it is H of the predicates ∃s U(v_d(s)) = T(v_d). It is constant in s and S has an element, so T of it is the same. The ∃ is inside the ∀, so nothing is exchanged. This works for families D → I too. ✓
- What this class does *not* give is any law for the other symbols beyond their truth. The note says so.

## 2. Finitary contexts around infinitary operations (§2 of the note)

**The theorem holds.** I went through each step.
1. *P* is the least forward closed predicate. *W* is a W-type: a node has a tuple of elements of A in its parameter slots, and finitely many subtrees. T on W satisfies its clauses exactly, by inversion. T(w) ⇒ P(p(w)), since w ↦ P(p(w)) is forward closed on W. ✓
2. *R* is the least congruence for the active operations that contains the instances of the equations. It lies in equality after p, by the equations of A. It lies in equivalence of T: the exact clauses on W compute T(t′) as the formula of t at the predicates T(w) and P(a), and compatibility is assumed for all predicates. **This is where "no composite term in a parameter slot" is used:** for a composite term there one would need the exact clauses for P on A, which is the statement to be proved. ✓
3. *D := W/R.* The active operations descend, since D^n is covered by W^n for a finite n. T descends, with its exact clauses, since the quotient is effective. ✓
4. **Closing the parameter slots. This is the step to press, and it holds.** On D put σ^D(x, y) := σ(d ∘ x, y), for x a tuple in D of any size in the parameter slots and y in the active ones. The tuple x is composed with d : D → A, and never lifted to W.
   - *d is a homomorphism,* as d σ(d x, y) = σ^A(d x, d y). ✓
   - *D satisfies the equations.* Let y be the finitely many active variables and z the others, both with values in D. The parameter slots contain only variables, so t^D(y, z) depends on z only through d ∘ z. Lift y to w in W, which merely exists. Then t^D(y, z) = q(t′(w, d z)) by induction on t. The two sides of an equation are a generating pair of R at (w, d z). The conclusion is an equality in a set, so it does not depend on the lift. ✓
5. *The end.* i : A → D with d i = 1. S := T′ ∘ i is contained in P. The clause at i(σ^A(a, b)) = σ(d i a, i b) = σ(a, i b) has P on the parameter slots and S on the active ones. By positivity S is forward closed, so P ⊆ S. Then P satisfies the exact clauses. ✓ *Each of the two inclusions is used once, and there is no circle.*

*The test for overlapping variables* is right. The generating pairs use w and p(w), and T(w) ⇒ P(p(w)) is all that relates the two.

**N-1 (more than it says).** For a tuple f with a coordinate f_b that is also active, the note asks for a splitting of the positions, or a check that assignments lift. The check always succeeds. Let the generating pairs be indexed by (a, b, w) with a a tuple in A, b an index, and w a tree with p(w) = a_b. In D, given f and b, lift only f_b, to w. The parameter tuple is d ∘ f, and (d ∘ f)_b = p(w). So **no splitting is needed, for any B.** The test for

    f_b ∨ ⋁ f = ⋁ f

is: u ∨ ∃v = ∃v whenever u ⇒ v_b. This holds. So the theorem covers the bounded distributive lattice laws together with the upper bound law for every ∃, and also ⋁ (f ∘ g) = ⋁ f for a surjection g, which has parameters only. This is the law that §1 cannot have. For ∀ the corresponding law fails the test: it needs v ⇒ u.

## 3. The two together

The note does not claim one algebra with the laws of both sections, and there is none here. §1 has ⋁(x, x, …) = x without the upper bound law, and §2 has the upper bound law without ⋁(x, x, …) = x.

## 4. In the kernel

| Used | In the kernel |
|---|---|
| A, W, D as sets; P, R and their auxiliary sorts | first structures. Tuples of any size are sources [K, X], and finite tuples are products, both covariant. A ∀ in a clause is such a source |
| Effective quotient, descent of T | (effective) at ≡ |
| "Lift locally", image, ∃ | (−1)-truncation, eliminated into propositions only |
| Monotone maps S → A | last structures |
| Lists, finite maxima | first structures, recursion |

Neither (img) nor assumption 10 is used, and no classifier.

## 5. What is missing for ¬D

For the poset with countable joins there remain laws with a composite term, or a repeated variable, under ⋁:

    ⋁(x, x, x, …) = x        z ∨ ⋁ x = ⋁(n ↦ z ∨ x_n)

The first fails the overlap test (it needs v ⇒ u). The second has a composite term in a parameter slot. With the lattice laws and the upper bound law, these two say that ⋁ x is the *least* upper bound: if x_n ≤ z for all n, then z ∨ ⋁ x = ⋁(z, z, …) = z. So §2 gives upper bounds that compute truth, and what is open is that they are least.

## 6. Items

| Item | Owner |
|---|---|
| N-1 and N-2, for the use of the note, and its companions on lifting, stages and averages | "List wanted results from the literature" (S125-R) |
