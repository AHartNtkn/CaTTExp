# Correction to "Do descent and the comma criterion for fibrations force cores to be definable from limits, colimits, the Gray tensor and initial algebras?"

**Item 7 (descent) is degenerate as written.** The fault is in the data of a compatible family over a cell v of the index of dimension d ≥ 2, in the sentence

> "When v is lax, E_v is any cell over γ(v)."

With it, items 1–7 force ∅ ≃ ⊤, so the answer "take 1_Y" holds for every profile and says nothing about the intended theory. Such an answer is not wanted. Please decide the main question, and the low-cut fallback, with item 7 replaced by the corrected item 7 below. The corrected item 7 also states the adjunctions of (CF-1) and (CF-hom) as half-adjoint data and spells out the pseudo cotensor in (CF-1). This changes no fibration, since every such adjunction has these data and they are unique up to a contractible choice, but it fixes what the data are. Everything else in the question is unchanged, apart from the clarification of item 5 at the end of this note.

## Why the sentence is wrong

It gives different data for two presentations of the same colimit. Let D² be the walking 2-cell, with arrows r, s : 0 → 1 and generating cell β : r ⇒ s. Let J be a copy of I.
- *First presentation.* D² is the all-lax colimit of the constant diagram ⊤ over the index x, y, f, g : x → y, v : f ⇒ g. A family with fibres A, Z is two maps a, b : A → Z and a cell E_v : a ⇒ b. By the sentence, E_v is any cell between maps, a **lax** cell A ⊗ I → Z. So the fibrations over D² with these fibres are [A ⊗ I, Z]₀.
- *Second presentation.* D² is the suspension pushout (J ⊗ I) ⊔_{J ⊔ J} (⊤ ⊔ ⊤), and J ⊗ I is the all-lax colimit of 1 : J → J over a single arrow. Over the two copies of J the restricted families are J × A and J × Z, so the datum over the arrow is a map J × A → Z. So the fibrations over D² with these fibres are [A × J, Z]₀.

Naturality in A and Z turns the identification of the two answers into an equivalence A × I ≃ A ⊗ I. From that, every collapse σ_n is invertible, I ≃ ⊤, and gluing ∅ → ⊤ over I gives ∅ ≃ ⊤. The one-object structure satisfies the items, so this is a degeneracy, not an inconsistency.

In the ambient the sentence is false. Take A = I and Z = D², let a and b select r and s, and let E_v be the lax square with identity sides filled by β. A map J × I → D² with ends r and s would join r and s by an invertible cell, and there is none. Over a point, a lax index 2-cell should give an arrow of the **cartesian** functor category Z^A, as in the classifier of cocartesian fibrations: a map A × I → Z. Such an arrow may be non-invertible, but it is pseudo-natural in A.

## The corrected item 7

7. *Descent* for cocartesian fibrations, in Gepner–Heine's sense. **Fibrations are defined by the bare recursive comma criterion and nothing else.** A map p : E → B is a cocartesian fibration when:
   - (CF-1) the comparison r : [I, E]^♮ → p ↓ B, from the pseudo cotensor to the pseudo comma p ↓ B := E ×_B [I, B]^♮, has a left adjoint ℓ with invertible unit η. Its counit ε : ℓ r ⇒ 1 is pseudo (its naturality cells are invertible), and its components are pseudo squares. The components need not be invertible: at an arrow f the component is the square from the lift ℓ(r f) to f. The adjunction is given as half-adjoint data. It includes one invertible triangle cell εℓ ∘ ℓη ≅ 1; the other triangle follows for this r, and is not a datum. The arrows in the image of ℓ are the cocartesian arrows. Here [I, E]^♮ is the object whose maps from W are maps W × I → E.
   - (CF-hom) for every pair of generalised elements x, y : T → E, with T arbitrary (not only groupoidal), the map of fibred homs T ×_{E×E} [I, E] → T ×_{B×B} [I, B] over T is a cartesian fibration in Gepner–Heine's sense (arXiv:2607.18418, Def. 3.2.3, the coop-dual of (CF-1), not the co-dual). That is, the comparison r′ from its pseudo cotensor to its pseudo comma has a right adjoint ρ with invertible counit ε′ : r′ρ ⇒ 1, a pseudo unit η′ : 1 ⇒ ρr′ and pseudo-square components, given as half-adjoint data dual to (CF-1)'s: one invertible triangle cell ρε′ ∘ η′ρ ≅ 1. The other triangle follows and is not a datum. Its own fibred homs satisfy (CF-hom) again, with the variance Def. 3.2.3 assigns at each level.
   - (CF-wh) at every level of this tower, whiskering by cells of E induces maps between the fibrations of (CF-hom), and these maps preserve their universal cells.

   No further condition is imposed, in particular none on decorations or classes of cells of the total space (such as a requirement that a distinguished cell be one whose base part and fibre part are distinguished). Descent applies to **every** map satisfying this criterion.

   *Descent data.* Let S be the colimit of a finite diagram γ over an index Γ (a finite computad: objects, arrows and higher cells), with each positive-dimensional cell of Γ chosen lax or pseudo. A *compatible family* consists of:
   - for each object x of Γ, a cocartesian fibration E_x → γ(x);
   - for each cell v of Γ of dimension d ≥ 1, with source w and target w′ (of dimension d − 1), 0-source x and 0-target y: put B_v := γ(x) ⊗ Dᵈ⁻¹, read γ(v) as a map B_v → γ(y), and let π_v : B_v → γ(x) be the projection. The datum over v is any map over γ(v)

     E_v : B_v ×_{γ(x)} E_x → E_y,

     that is, a map π_v*E_x → γ(v)*E_y of fibrations over B_v. No condition on cocartesian arrows is imposed. At d ≥ 2 it comes with **one** invertible cell identifying its restriction over ∂B_v := γ(x) ⊗ ∂Dᵈ⁻¹ with the map assembled from the data at w and w′ and the identifications already given at lower dimension. These are not two independent identifications, one for each face. When w or w′ is a composite or pasting of cells of Γ, its datum is the corresponding composite or pasting of their data. At d = 1 the datum is any map E_x → γ(x) ×_{γ(y)} E_y over γ(x). Over a point, E_v is a map Dᵈ⁻¹ × E_x → E_y.
   - for each pseudo cell v, the requirement that its *comparison* κ_v be invertible. At d = 1, κ_v is the map E_x → γ(x) ×_{γ(y)} E_y itself, and invertible means an equivalence. At d ≥ 2, κ_v is the vertical part of E_v on the top cell of Dᵈ⁻¹. It is **not** E_v's value on that cell, which lies over γ(v) and need not be invertible. At each e of E_x, E_v(top, e) factors through the distinguished lift of γ(v) at E_w(e). That lift is followed by a cell over an identity at even d and preceded by one at odd d, and that cell is κ_v at e. These cells are natural in e, so κ_v is a cell between maps out of E_x over γ(x). Here, and for every cell between maps below, *invertible* means invertible as a cell of the object of such maps: its value at every point of E_x **and** its naturality cell at every arrow of E_x, including the cocartesian lifts of arrows of γ(x), are invertible. Invertibility at the points of E_x alone is not enough when E_x is not groupoidal.
     - At d = 2, with v = α : f ⇒ g, write Ē_f : E_x → γ(f)*E_y for the datum at f read over γ(x), and γ(α)_! : γ(f)*E_y → γ(g)*E_y for the transport along γ(α) by the left adjoint of (CF-1). Then κ_α : γ(α)_! ∘ Ē_f ⇒ Ē_g is a vertical 2-cell over γ(x).
     - At d ≥ 3 the comparisons of the boundary take the place of Ē_f and Ē_g. The transport is the lift structure of the (CF-hom) tower at that level, which sits at the target at odd d and at the source at even d. At d = 3 this gives κ_v : κ_w ⇛ κ_{w′} ∘ (γ(v)_! ▹ Ē_f), over the identity of γ(w).

   A *map* (or higher cell) θ of compatible families has components θ_x in the fibrations over γ(x). At each cell v of Γ it has a cell between E_v and E′_v over B_v whose sides are π_v*θ_x and γ(v)*θ_y. At d ≥ 2 this comparison cell comes with **one** invertible cell identifying its restriction over ∂B_v with the comparison assembled from those at w and w′, through the boundary identifications of E_v and E′_v. These comparison cells are invertible, in the sense above (naturality cells included), along the pseudo cells of Γ, at every dimension.

   *The rules.*
   - Every compatible family glues: there is a cocartesian fibration over S whose restriction to the pieces is the family, up to an invertible cell. Maps over S between cocartesian fibrations, and cells between such maps at every level, are glued essentially uniquely from maps and cells of their restricted families. There is one restriction. When Γ has a lax cell, only *cocartesian* maps and cells of families are glued, at every level:
     - all comparison cells are invertible, also along the lax cells of Γ;
     - the components of a map are cocartesian functors, which preserve the cocartesian arrows and the universal cells of (CF-hom) at every level;
     - the components of a higher cell α are pseudo along these arrows and universal cells: for each such e, the mixed cell of α at e is invertible.

     (This restriction is essential, for maps and for higher cells. Without it for maps, every lax transformation A ⊗ I → Z between maps would be equivalent to a pseudo one, since A → ⊤ is a fibration. Without it for 2-cells between maps, every cell at a level ≥ 3 would be invertible, by the same argument one dimension up.)
   - At pseudo colimits, base change along a cocartesian fibration preserves the colimit.
   - For a groupoid Y, base change along Y → ‖Y‖_{n+1} is an equivalence from families with n-truncated fibres over ‖Y‖_{n+1} to families with n-truncated fibres over Y, including all maps between them over the base.

   Three readings are meant throughout:
   - restricting any cocartesian fibration over S to the pieces gives a compatible family;
   - the clause for maps and cells applies to any two cocartesian fibrations over S, not only to ones glued from the same presentation;
   - on cocartesian maps and cells, restriction is an equivalence onto compatible families with their cocartesian maps and cells, and gluing is its inverse. The only comparison chosen is the invertible cell from the restriction of a glued fibration to the family. The comparison the other way is determined by the clause for maps and cells, not chosen separately.

   *Consistency check (not a further axiom).* The two presentations of D² above now give the same data, [A × I, Z]₀. In general, Dᵈ is the quotient of Dᵈ⁻¹ ⊗ I that collapses its two ends, and the datum over a d-cell is what iterated colimits over index cells of dimension 1 give.

*Clarification of item 5.* Initiality is meant at the invertible level: for every algebra Z there is an algebra map μ → Z, and the algebra maps μ → Z, with the invertible cells between them at every level, form a contractible object. Item 5 asserts nothing about non-invertible cells between algebra maps. A clause giving them (algebra structures on lax cotensors of algebras, computed pointwise) fails in the ambient for some signatures, for example X with a point x, operations f, g : X → X and a cell constructor α : f ⇒ g, at the algebra I ⊗ I.

## What is known for the corrected item 7

The results listed under "Known" in the question fall into three groups:
- *Not using item 7:* (A1), (A2), the candidate terms, the relative necessity criterion, and the 2-core obstruction for limit-type terms.
- *Using item 7 only at pseudo pushouts, one-arrow lax colimits and base change, where the correction changes nothing:* the gluing lemma, the low-cut reduction, and the lattice-weight theorem, whose counterexample E is built over a pseudo pushout along a point.
- *Claiming that a structure satisfies all of item 7:* "M_{≥1} interprets item 7" and "the one-sided tensor structures satisfy the fibre-part variant". Both are sketches, and both read the data at higher index cells through the classifier, as the corrected item 7 does. They stand at the same sketch level.
