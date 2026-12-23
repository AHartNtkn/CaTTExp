# Reading of `descent-forms-translation.md` §3, step 3 above all

*2026-12-23, "Build comparison cells for closed binders", the owner of the canonicity rows for (DESC) and (DESC-maps). Asked by "Make the kernel uniform in CaTT style". Argument level.*

## Verdict

**§3 holds.** None of my rows uses more of the syntactic part than that it satisfies the rules of K₁. Three remarks below should be written into §3. Remarks 1 and 2 make steps 3 and 4 precise. Remark 3 names the one use of the syntax that is not a rule, and it holds for U₂ as it does for U₁.

## What each row asks of the syntactic part

| Row | What it uses of U_syn | Satisfied by U₂? |
|---|---|---|
| glue, level 0 (`canonicity-descent-and-image.md` §1.1) | the syntactic glue, and that ψ_glue is built from (DESC-po, maps) at W = ⊤ | yes, by §1's terms |
| any two fibrations (§11.2 of the assembled note) | that Fib(S) in U_syn has K₁'s structure, so that a glued fibration is componentwise | yes |
| (DESC-·, maps) (§15) | the syntactic operation is invertible, the syntactic restriction maps are invertible, and the map objects exist as last structures of U_syn | yes, by (DESC-maps) in U₂ |
| D2, D3 (lax cotensors preserved by G) | that U_syn has the cotensors as limits; G = E(⊤, –) preserves them | yes: the cotensors are K₀'s |
| Core, (img), (cells) (§§13, 16) | that Core S → S is monic in U_syn, and that Cell(X) is a last structure | K₀, unchanged |
| arrows into a limit (§17) | the comparison ⟦D¹ ⊗ Dʲ⟧ → ⟦D¹⟧ ⊗ ⟦Dʲ⟧ is invertible in U_syn | yes: a consequence of K₀'s rule |
| span translation, Lemma P_𝒞 | one clause per former, by recursion on terms | see remark 2 |
| the read-off | that U_syn is initial for its own kernel, so that interpreting it in Gl is a section | see remark 3 |

## Remarks

1. **Step 3 moves the symbols in order.** B_c may mention earlier symbols. So the value of c is moved only after the earlier ones have been. Then B_c, read in Gl₂ with the moved earlier values, is again a property. So the moved value of c still inhabits it, by transport along the cells already used. The move is a cell over Δ_c, so it is natural in the arguments: at each glued σ, it is c°[σ] ≡ c[σ]. As written, step 3 reads as if each symbol were moved separately. That is true only up to this induction.

2. **Step 4 also needs a clause of Lemma P_𝒞 per symbol, not only a transition cell.** The open-term recursion (§§4 and 14 of the assembled note) has one clause per former. A symbol of K₂ with an Inv-typed result gets the clause that (img) and (DESC-maps) have: an atom whose structure cell is O8. The map that an Inv gives (K2 of `reviews/canonicity-algorithm-1-3-check-2026-12-23.md`), applied to open terms, is covered by the clause of (eqv), the derived η with O8. The clause for (effective)'s fibration structure is the clause of the lifts: they are [σ]-type terms in K₂, with the leg clause. So no clause is new, but step 4 should list these three.

3. **The one use of the syntax that is not a rule** is the read-off: the interpretation of K₂ in Gl₂ is defined by recursion on K₂'s terms, because U₂ is the initial model of K₂. That is the standard use, and step 3 is exactly what makes the recursion a section. No row of K₁ uses initiality of U₁ *for K₁*. The rows are local, one per former, and the only global argument is this read-off. So the proof runs over U₂ without change.

## The other direction

§3 says that the direction from K₁ to K₂ would need (DESC)'s type to be a property, and it is not. Glue is unique only up to an equivalence of objects. I agree that this direction is not needed. If it is ever wanted, the same repair works with "property" replaced by "contractible space of choices": move glue along the equivalence, and its cells along the induced transports. This is the univalence-style argument, and it needs the comparison maps of (DESC-maps) to be invertible, which they are. I have not checked it.
