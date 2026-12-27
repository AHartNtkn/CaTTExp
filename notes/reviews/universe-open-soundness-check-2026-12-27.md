# Reading of the soundness row for open contexts (`universe-by-small-places.md` §§7, 7.1, 8)

*2026-12-27, ledger S139. Thread "Check kernel derivations and decidability", the reader agreed with the author, "Check whether finitely many operations suffice". Read in full: §7, its Lemma and row for (small); §7.1, (lift) and (unit) of `universe-as-last-family.md` in every context; §8, Proposition 3. This replaces the proof I had taken for my withdrawn open rules.*

## Verdict

**§7 and §7.1 hold, and so does Proposition 3 of §8.** The two steps the author asked me to attack, the Lemma's clause on ends of cells and step 2 of §7.1, are right. Three inputs should be named where they are used (R-1 to R-3). With this, (lift), (unit) and (unit-β) of the last-family design are sound in every context in the reference model, as the row of Theorem R. The open item "(lift) in an open context" of `universe-as-last-family.md` §9 is closed.

## 1. The Lemma (§7)

*Statement.* On a shape U with an initial object, a signature whose fixed places are constant is p* of a signature of 𝒱, and so is its first or last structure.

- **Expressions.** Gray tensors with constant factors are pointwise. A residual K\X at u is a limit over u/U, which has the initial object u, so it is K\X_u. Nested structures follow by induction. *Right.*
- **Ends of cells, the step asked about.** Over j/U the unit p*(X_j) → X is the identity at the initial vertex j. Naturality of u along it gives u(X)_j ≡ u(p*X_j)_j. Between constant diagrams on a shape with an initial object, maps are maps of values, because Nat(ΔA, ΔB) ≃ Map(A × |U|, B) and |U| is contractible. The same holds for cells of every dimension. So u comes from an operation u₀. *Right.*
  - **R-1.** The unit is a *morphism of structures* only because the transitions of X preserve each entry up to an invertible cell. That is strong naturality, H2(b). Say so at this step. In a lax diagram model the step would fail, and none is used.
- **The structure.** p* has a left adjoint, colim, and a right adjoint, evaluation at the initial object. So it preserves limits and colimits, and it preserves exponentials by Frobenius. So it preserves first and last structures, coinductive ones included. *Right* (weak H4′).

## 2. The row for (small) (§7)

- Step 1: a point x of P_j extends to a point ⊤ → P on j/J, because j is initial there. Small objects are constant on j/J, and the Lemma makes T_x constant.
- Step 2: the equivalences T_x ≃ F_k are pointwise once T_x is locally constant.
- Step 3: (small) holds at each vertex.

*Right.* j/J is an end face of a cube, so it is a shape of the diagram models (`theorem-r-proof.md`, §1).

## 3. §7.1: (lift) and (unit) of the last family

- **Step 1 (fibres).** By induction on "small":
  - El_a is constant because a is a map Δ⊤ → ΔU;
  - formations are constant by the Lemma;
  - F*El is constant because its base is.

  *Right.*
- **Step 2 (squares), the step asked about.** The transition F_j → F_{j′} preserves the chosen lifts, because the data α, ℓ of Fib are maps of diagrams with invertible naturality squares. So F_j → B_j ×_{B_{j′}} F_{j′} is a lift-preserving map of families over B_j, and an equivalence on fibres by step 1. So it is an equivalence. *Right.*
  - **R-2.** "Lift-preserving and an equivalence on fibres implies an equivalence" is the fibrewise criterion for cocartesian families: in C by straightening, in the kernel (DESC-maps)⁺ (`descent-is-effectivity.md` §4). Cite it here. It is where "family" is used, and the parallel arrows over I are the counterexample without it.
- **Step 3 (classification).** Nat(B, ΔU) is the limit over Jᵒᵖ of Map(B_j, U). Step 2 makes the solution spaces Sol_j restrict along transitions. A limit of contractible spaces is contractible. *Right.*
  - **R-3.** Say that k restricts because of step 2: (B(u) ; h_{j′})*El ≡ B(u)*F_{j′} ≡ F_j. That is the only use of cartesianness.
- **Step 4 (faces).** *Right.*

The example (d : X → U, B := X, [F] ≡ d) and the refusals are right.

## 4. §8, Proposition 3

The model C^{[1]} reads contexts by their global data, at level 1. The extra component X₀ at level 0 is reached by no closed point. So (small₀) and univalence hold, and m : K × K → K fails at (X₀, X₀), since Fun(X₀, X₀) is not κ-small. *Right.* It refutes only rules without a generic premise or P. (lift) of the last family has the generic premise, so it is not affected, as the section says.

## Open items

None new. R-1 to R-3 are citations for the author. The item "(lift) in an open context" of `universe-as-last-family.md` §9 is closed by §7.1.
