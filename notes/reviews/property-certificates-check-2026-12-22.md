# Check of `property-certificates.md` (ledger S91)

*Thread "Build comparison cells for closed binders", 2026-12-22. Checked against spec §3.9 as it stands on main. Argument level, like the note.*

**Verdict: the idea is sound, but the format does not fit spec §3.9 as stated. Three blocking fixes.**
- **What holds.** The semantic argument of §3 is right for the certificate's cells: a uniform invertible ζ gives a (−1)-truncated evidence object.
- **F1, blocking.** In §3.9 the only introduction for ≈ is refl, and certified properties are not exempt from comparison. So (PC-mark) and (PC-∀) ask for comparisons that the kernel cannot express.
- **F2, blocking.** "Least fixed point" certifies nothing on a cycle, so the cocart/cart example fails as written. A greatest fixed point would certify it, but it needs its own soundness argument and has a narrower model scope.
- **F3, blocking.** §3 skips the evidence of the clause marks, and the soundness scope is not "every model".
- **The built-in properties** pass the format once F1 is fixed. On the format as written, Trunc_n fails (§4).

## 1. §2's conjugation against the cylinder typing of §3.9

**What matches.**
- A property certificate is a cylinder of substitutions of the telescope Δ_P(e), from (Π, t, c⃗) to (Π, t, c⃗′), with identity components on Π and t. Each component ζ_i at c_i : C_i is a cell between c_i and c′_i, whiskered by the actions of C_i's boundary terms along ζ_{<i}. That is the spec's cylinder of substitutions, a cell of the lax cotensor.
- Where C_i mentions earlier clause cells through formers, those actions are ind at ζ_{<i}, by (E-act) derived from (CYL-ind). So their soundness is (Core) for those formers, as §5 of the note says.
- The identity components on Π and t carry refl at Π's user-marked entries.

**F1 (blocking). The comparisons asked for cannot be stated.** A cylinder that (CYL-ind) or (S-conj) accepts is a point (δ′, c, q⃗) of E_δ. Spec §3.9 sets two rules for it:
- *Which entries need a comparison.* Every entry marked by a **user-defined** scheme Q must carry q : e ≈_c e′, *certified properties included*. Only Inv, Ps, Grpd_k, Trunc_n, `linv_p` and `mix` are exempt.
- *How a comparison is introduced.* The only introduction rule for ≈ is refl, and from refl (CYL-ind) derives only comparisons of the form e ≈_c conj(c; e).

In Δ_P², the evidence at c_i and at c′_i are two independent context marks. So for a clause mark Q_i that is not exempt, no derivable q_i : ev(c_i) ≈_{ζ_i} ev(c′_i) exists. That has three consequences.
- **(PC-mark)'s first alternative does not type the cylinder.** A property certificate for Q_i is not a rule that yields ≈, and §3.9 does not exempt certified properties.
- **(PC-mark)'s second alternative cannot be met.** The comparison needed is between two independent generic pieces of evidence, which refl and ind never give.
- **(PC-∀) has the same problem.** It needs inst(e, δ) and inst(e′, δ) compared at the instances, which are again independent.

So, as written, only schemes whose clause marks and ∀-clause marks are all exempt can be certified. cocart and cart, which are compared, cannot.

*Fix, two parts.*
1. **Exempt certified properties in §3.9.** An entry marked by a scheme with a checked property certificate needs no q. This is sound exactly when the certificate is: if Q's evidence object is (−1)-truncated, the comparison is unique and need not be data, and E_δ without q is still a based path space. It is also what the note means by "base cases".
2. **Define the comparison clause by clause.** For a mark that is neither exempt nor certified, (PC-mark) and (PC-∀) need a cell-level notion of comparison: cells between the clause cells of the two pieces of evidence, recursively. That is the clause-by-clause comparison of `cylinder-induction.md` §5.3, which the project has not adopted. Either adopt it for certificates only, as a local notion inside the certificate rather than a kernel judgment, or drop these alternatives and require every clause mark to be exempt or certified.

## 2. Soundness

**What holds.**
- *The core step.* Take ζ over the generic pair, invertible with all components `inv`, and fix e₀. Then ζ(e₀, −) : const_{e₀} ⇒ id_ℰ is an invertible (pseudo-natural) transformation, so ℰ ≃ ∗. Uniformity is essential, and the note says why.
- *No self-coherence needed.* The certificate does not need ζ(e, e) ≅ 1.

**F3a (blocking for the sketch). The clause evidence is skipped.**
- *Where the argument goes wrong.* ζ is a cell of ℰ only if its components include a comparison of the clause marks' evidence, and of the ∀-instances. §3 treats ζ as a cell of ℰ directly.
- *Non-cyclic declarations.* The argument closes by induction on the declaration order. If each Q_i and each ∀-clause target R is exempt or certified earlier, its evidence object is (−1)-truncated by induction. The transported evidence and the given one are then joined by a unique path, so ζ lifts to ℰ.
- *Cycles.* Here the induction is not well founded (§3 below).

**F3b. Scope: not every model.** ζ's cells are `inv` by "(PC-inv) evidence, as certificate rows, or `!`".
- *In C taken absolutely.* An `inv` cell whose evidence comes from a tower is not an equivalence (`kernel-soundness.md` §46.1, the walking coinductive isomorphism). So there ζ need not be invertible, and the conclusion fails.
- *Inv itself.* Inv is called a property "in the intended semantics" (§3.9, Proof-irrelevance), not in C.
- *Where it holds.* The certificate's soundness has the scope of (CYL-ind) and (S-conj): the coinductively complete model D and the marked gluing over C, and C itself only for tower-free certificates.
- *Fix.* Say so in §3, and stop calling it "every model".

**Coinductive clauses.** For a scheme whose clauses are marked by itself, such as Inv's l and r, or a user tower, there are two cases.
- *The clause mark is an exempt built-in.* The argument uses the built-in's (−1)-truncation as an input. For Inv this is true in D and the gluing.
- *The clause mark is the user scheme itself.* See §3 below.

## 3. Mutually declared schemes: least or greatest fixed point

**F2 (blocking). Least fixed point is the wrong closure.** The obvious reading of a least fixed point is that a scheme is certified once every certificate it cites is certified. On a cycle such as cocart ↔ cart, or on a self-citing scheme, neither member is ever certified. So the note's own example is not certified as written.

**A greatest fixed point certifies the cycle. It is sound at argument level, in D and in the gluing.**
- *The tower.* Suppose every scheme in a strongly connected group has a uniform invertible ζ at its ∃-clauses, and its clause marks lie in the group or are exempt. The evidence object of a scheme P in the group is the final coalgebra ℰ = lim ℰ_n of its finite stages.
- *Each stage.* Applying the group's certificates level by level, by substitution at each depth, gives at stage n a homotopy between pr₀ and pr₁ : ℰ ×_t ℰ → ℰ_n. These are compatible with the projections ℰ_{n+1} → ℰ_n, because they are built uniformly.
- *The limit.* The limit gives pr₀ ≃ pr₁ : ℰ ×_t ℰ → ℰ, so ℰ is (−1)-truncated.

This argument needs every coinductively built cell to be invertible, which holds in D and in the gluing but not in C absolutely (F3b).

**Can two schemes certify each other circularly when neither is a property?** I found no counterexample, and the reason is structural. A certificate must give *uniform cells* ζ at every ∃-clause, and the cycle never supplies cells, only the evidence of the marks.
- *Example.* LInv(t) := ∃ s, ∃ l : s ; t ⇒ 1 [LInv] is not a property: the two retractions of {0} → {0, 1} in Set differ. It has no certificate, because no uniform s ⇒ s̃ exists. The cycle doesn't help.
- *Example.* LAdj, with two triangle cells, fails at the triangle clauses, which need a swallowtail. That agrees with spec §3.9's statement that LAdj is not a property.

*Fix.* Replace "least fixed point" with a greatest fixed point over the finite graph of declarations. It is still decidable, since it is a finite graph with local checks. Add the stagewise argument above to §3, with its scope. A simpler alternative is to forbid cycles and certify along a well-founded order, which loses cocart/cart.

## 4. The built-in properties as a test of the format

| Scheme | Certificate | Result |
|---|---|---|
| Ps(t) | no ∃-clauses. One ∀-clause into Inv, which is exempt | trivial: passes |
| Grpd_k, ∀-form | the same, into Inv | trivial: passes |
| Grpd_k as defined, the datum (s_C, ε_C) | ζ_s is the SUB lift of ε̃⁻¹ ∘ ε : ι s_C ⇒ ι s̃_C (invertible cells lift, SUB-cons). ζ_ε is the lift's computation cell | passes. Its soundness is (Core) for SUB's ι |
| Inv(t), with clauses s, s′, l, r | ζ_s : s ⇒ s̃, ζ_{s′} : s′ ⇒ s̃′ from l, r̃ (and l̃, r) with their inverses. ζ_l, ζ_r are 3-cells from the standard argument that bi-inverse data form a property: first improve to half-adjoint data, uniformly. Clause marks Inv are exempt | passes. *Wording:* the note's "s ⇒ s′ by l and r" compares the two inverses inside one piece of evidence. What the certificate needs is s ⇒ s̃ across two pieces. "The (DES) uniqueness cells" understates ζ_l and ζ_r |
| Trunc_n(C), ∀-form: ∀ u, v of level ≥ n + 1, ∃ f : u → v [Inv] | (PC-∀): R = ∃ f [Inv] is **not** a property, so inst(e, (u, v)) and inst(e′, (u, v)) must be compared. Clause by clause the comparison is one cell f ⇒ f′, which is uniform: it is inst(e, (f, f′)), the clause one level up. The mark Inv on it is exempt | passes only with a clause-by-clause comparison. As a ≈-judgment it cannot be stated (F1) |
| Trunc_n as defined, the datum fill_C | ζ_fill : fill_C ⇒ fill′_C, a filler at level n + 2, from fill's derived higher fillers. grpd_{n+1} is exempt | passes |

So the format is right in shape. Trunc_n is the case that shows F1: every ∀-clause whose target is proof-relevant needs a comparison at the level of cells.

## 5. For the ledger

S91: checked, CORRECT IN IDEA, the format needs F1–F3.
- F1: exempt certified properties in §3.9, and define (PC-mark)'s and (PC-∀)'s comparison clause by clause, or drop it.
- F2: use a greatest fixed point, with the stagewise argument, or a well-founded order.
- F3: put the clause evidence into §3's argument, and state the scope: D and the gluing, and C only for tower-free certificates.
- Wording: §4's description of Inv.

The owner is the author ("Settle the kernel mark judgment"). F1's change to the spec also touches the (CYL-ind) text, which belongs to "Find unbiased rules for the kernel".
