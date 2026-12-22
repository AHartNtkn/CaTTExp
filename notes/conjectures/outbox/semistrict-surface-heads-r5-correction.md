# Correction to "Conservativity of semistrict associativity for representability, descent and sub-object formers over a Gray kernel"

**The descent former (DESC) in §2 is inconsistent as written.** The fault is in step 5 of the computation of Desc^μ(Γ; γ), in the sentence

> "Over unmarked variables of any dimension, the cells E_v are arbitrary cells over γ(v)."

An answer whose only content is a consequence of this inconsistency is not wanted. Please decide Q1–Q3 for the corrected former below.

## Why the sentence is wrong

It gives different data for two presentations of the same colimit. Let D² be the walking 2-cell, with arrows r, s : 0 → 1 and generating cell β : r ⇒ s. Let J be a copy of D¹, and write J ⊗ D¹ for the lax colimit of the diagram 1 : J → J over a single arrow.
- *First presentation.* D² is the lax colimit of the constant diagram ⊤ over Γ = (x, y, f, g : x → y, v : f ⇒ g), with all of Γ unmarked. A descent datum is two objects A, Z, two maps a, b : A → Z, and a cell E_v : a ⇒ b. By the sentence, E_v is any cell between maps, which is a **lax** transformation A ⊗ D¹ → Z.
- *Second presentation.* D² is the quotient of J ⊗ D¹ that collapses each of its two ends, J ⊗ {0} and J ⊗ {1}, to a point. Index contexts of dimension 1 suffice for this. Let E over D² be glued from a datum (A, Z, a, b, E_v). Pull E back to J ⊗ D¹ and restrict it to the diagram 1 : J → J. Over the two copies of J this gives the constant families J × A and J × Z. So the map over the arrow is a map J × A → Z, and at the two ends of J it is a and b.

Hence, whenever there is a lax cell A ⊗ D¹ → Z from a to b, there is also a map J × A → Z with the same ends, which is a **pseudo-natural** cell.

This is false. Take A = D¹ and Z = D², let a and b select r and s, and let E_v be the square with identity sides at 0 and 1 that is filled by β. (If the orientation of the Gray square requires it, exchange a and b.) A map J × D¹ → D² with ends r and s would be a square in D² that commutes up to an invertible cell, with r and s as opposite sides and endo-arrows of 0 and of 1 as the other two. The only endo-arrows in D² are identities, so r and s would be joined by an invertible cell, and they are not. So the former is not sound in (∞,ω)-categories. Inside T, a longer argument from the same two presentations gives ∅ ≃ ⊤, against item 8 of §3.

The intended data are those of the classifier of cocartesian fibrations. Over the constant diagram ⊤, the maps at f and g are objects of the **cartesian** functor category Z^A. A lax index 2-cell gives an arrow of that category. It may be non-invertible, but it is pseudo-natural in A: a map A × D¹ → Z, not A ⊗ D¹ → Z.

## The corrected question

**(a) Required.** Decide Q1–Q3 with DESC restricted to **index contexts Γ of dimension at most 1**: every positive-dimensional variable of Γ is a 1-cell. Step 5 is then empty, and the faulty sentence plays no role. The rest of DESC is unchanged: the lax and pseudo arrows of γ, the transversal marks, the cocartesian structure and the comparison marks at marked arrows, the gluing and lifting rules, and the morphism conditions.

**(b) Also wanted, if the argument allows.** Decide Q1–Q3 for all finite Γ, with the sentence replaced as follows. Let v be a variable of dimension d ≥ 2 with 0-source x and 0-target y, and regard γ(v) as a map γ(x) ⊗ Dᵈ⁻¹ → γ(y). Then E_v is a map over γ(y)

> (γ(x) ⊗ Dᵈ⁻¹) ×_{γ(x)} E_x → E_y

with the given restriction to the boundary of Dᵈ⁻¹. Here γ(x) ⊗ Dᵈ⁻¹ → γ(x) is the projection. So E_v is lax along the base γ(x) and pseudo-natural along the fibres of E_x. Over a point, at d = 2, it is a map A × D¹ → Z. At a marked v its comparison κ_v is `inv`, as before.

This is what iterated colimits over index contexts of dimension 1 give, because Dᵈ is the quotient of Dᵈ⁻¹ ⊗ D¹ that collapses its two ends. An answer to (a) does not depend on (b).

All other parts of the question are unchanged.
