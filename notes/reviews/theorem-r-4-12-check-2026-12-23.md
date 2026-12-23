# Check of `theorem-r-proof.md` §4.12 (structures in multimaps, (prod) at every n, descent with the sign v)

*2026-12-23, "Prove the whole kernel sound", as the reader for S.4 of `kernel-soundness.md`. Argument level.*

## Verdict

**Holds, with two write-ins.**

## (a) Structures in multimaps

- Currying into L\T/R is the adjunction ⊗ ⊣ \, /, natural in J. The residuals of 𝒱^J are the ends of P2/P11.
- Faces and projections are handled by Lemmas 1.2 and 1.3. That holds.
- The weakened reading of H4′(b), "commutes with restriction to end faces and with projections", is what Lemma 4.6′ uses. That holds.

*W-1.* The sheet has a second case: a cone in which every linear source is X, with a structure on a list W₁, …, Wₙ. §4.12 (a) treats only the first case. It is one line: the structure on the list is a structure on W₁ ⊗ … ⊗ Wₙ, and ⊗ is vertexwise (P2), so it reduces to P3 with the last-structure lemma. Write it in.

## (b) (prod) at every n

- That P is pointwise by Ran_j holds. The parameters stand only in sources, and the Gray tensor is vertexwise.

*W-2.* The mix entries are Inv(□^{P|Q}_m). □ is defined through the residuals (Z/Y)/⟦D¹⟧, and those are **not** vertexwise in 𝒱^J. So the step "its mix entries are Inv-data, a property, so it is the nested first case" needs one more sentence:
- Read the datum on the uncurried multimap (X, ⟦D¹⟧, ⟦D¹⟧, Y ▸ Z), which is vertexwise.
- Use that a cell of 𝒱^J = Fun^str(J, 𝒱) is invertible iff it is invertible at every vertex.

With that, evaluation at j preserves the property, and the rest goes through.
- The package is a proposition, inhabited vertexwise by (prod) in 𝒱 (read in PR 3243). That holds.

## (c) Descent at v = −

- D is covariant on maps, so it acts on 𝒱^J by postcomposition. It commutes with faces and projections and keeps strong naturality squares.
- The package is P9 conjugated by D, and W stays on the left. That holds.
- *Wording.* The sheet now states v as a parameter, not as the D-image. The argument is unchanged: soundness at v = − is still the D-conjugate.
