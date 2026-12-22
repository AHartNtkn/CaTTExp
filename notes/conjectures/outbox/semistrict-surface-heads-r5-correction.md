# Correction to "Conservativity of semistrict associativity for representability, descent and sub-object formers over a Gray kernel"

**The descent former (DESC) in §2 is inconsistent as written.** The fault is in step 5 of the computation of Desc^μ(Γ; γ), in the sentence

> "Over unmarked variables of any dimension, the cells E_v are arbitrary cells over γ(v)."

An answer whose only content is a consequence of this inconsistency is not wanted. Please decide Q1–Q3 for the corrected former below.

## Why the sentence is wrong

Let Γ be the walking 2-cell, with objects ∗, arrows f, g : ∗ → ∗ and a 2-cell v : f ⇒ g, and let γ be constant at ⊤.
- A descent datum over Γ consists of two objects A, Z, two maps a, b : A → Z and a cell E_v : a ⇒ b. If v is unmarked, the sentence allows E_v to be any cell of maps A → Z, that is any map A ⊗ D¹ → Z out of the Gray tensor.
- If v is marked instead, the partially lax colimit S is the same, with the same cocone, so the comparison κ_v of any restricted fibration must be invertible. Over this constant diagram κ_v is E_v itself.
- Take A = ⊤, Z = D¹, a and b the two endpoints, and E_v the generating arrow of D¹. With v unmarked this is a valid datum. Its gluing restricts to a datum whose κ_v is invertible, so the generating arrow of D¹ becomes invertible and D¹ ≃ ⊤.
- Then, over the lax colimit of a single arrow, the gluing of ∅ → ⊤ has equivalent fibres, so ∅ ≃ ⊤ and every object is equivalent to ∅. This contradicts item 8 of §3.

The intended data are those of the classifier of cocartesian fibrations. Over the constant diagram, the maps at f and g are objects of the **cartesian** functor category Z^A. A lax index 2-cell gives an arrow of that category, which may be non-invertible but is **pseudo-natural in A**: a map A × D¹ → Z, not A ⊗ D¹ → Z.

## The corrected question

**(a) Required.** Decide Q1–Q3 with DESC restricted to **index contexts Γ of dimension at most 1**: every positive-dimensional variable of Γ is a 1-cell. Step 5 is then empty, and the faulty sentence plays no role. The rest of DESC is unchanged: the lax and pseudo arrows of γ, the transversal marks, the cocartesian structure and the comparison marks at marked arrows, the gluing and lifting rules, and the morphism conditions.

**(b) Also wanted, if the argument allows.** Decide Q1–Q3 for all finite Γ, with the sentence replaced as follows. At an unmarked variable v of dimension d ≥ 2, E_v is a cell of the functor category of fibres, pseudo-natural in the fibre and not merely lax: at d = 2 and over a point, a map A × D¹ → Z. In general its components are taken in the cartesian product with the walking cell of the appropriate dimension, rather than in the Gray tensor.

A more precise statement of (b) for every dimension may follow separately. An answer to (a) does not depend on it.

All other parts of the question are unchanged.
