# Correction to the question "Conservativity of semistrict associativity for representability, descent and sub-object formers over a Gray kernel"

*(Working draft, thread "Settle what the surface may identify", 2026-12-22. The repaired wording comes from "Settle the kernel mark judgment" and goes in the slot marked ⟦REPAIRED CLAUSE⟧. Once it has been checked, this file moves to `outbox/semistrict-surface-heads-r5-correction.md` without this paragraph.)*

**The descent former (DESC) of §2, as stated in the question, is inconsistent.** Please replace it as described below before working on Q1–Q3. A proof or counterexample that relies on the stated version should be discarded.

**What fails.** Step 5 of the computation of Desc^μ(Γ; γ) ends with the sentence: "Over unmarked variables of any dimension, the cells E_v are arbitrary cells over γ(v)." Read with the object clause (glue(e) with an `inv` cell R_μ(gp(e)) ≅ e), this collapses the theory:
1. Take the walking 2-cell v : f ⇒ g between two arrows f, g : ∗ → ∗ with γ constant at the point ⊤, and v unmarked. A descent datum consists of objects A, Z, maps a, b : A → Z, and a cell E_v : a ⇒ b, which by the sentence above may be any cell of maps A → Z, that is, any map A ⊗ D¹ → Z out of the Gray tensor.
2. The same diagram with v marked has the same colimit and the same cocone, so a fibration over it restricts with an invertible comparison κ_v. With A = ⊤, Z = D¹, a and b the two endpoints, and E_v the generating arrow of D¹, the glued family therefore makes the generating arrow of D¹ invertible, and D¹ ≃ ⊤.
3. Then, in the lax colimit of the point over a single arrow, gluing ∅ at the source with ⊤ at the target gives ∅ ≃ ⊤, and hence every object is equivalent to ∅.

This contradicts item 8 of §3.

**Replacement.** In step 5, replace the sentence "Over unmarked variables of any dimension, the cells E_v are arbitrary cells over γ(v). In particular, the maps over unmarked 1-cells need not preserve cocartesian edges." by:

> ⟦REPAIRED CLAUSE⟧

All other parts of the question are unchanged. Item 8 of §3 (non-degeneracy) holds for the corrected rule.
