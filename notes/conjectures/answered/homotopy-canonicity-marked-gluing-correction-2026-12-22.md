# Correction to "Homotopy canonicity with a decidable, unsaturated invertibility judgment"

Some rules in the prompt were stated too broadly, and two of them were wrong as written. Please read the prompt with the changes below. The main question is unchanged. A counterexample that uses only a rule corrected here does not answer it.

**The judgment**
- *(UP-inv)* For descent (former 5) over a partially lax colimit, the clause holds for inv families, including their comparison cells along the unmarked arrows: the glued cell is then inv. If the family is only cocartesian, the glued cell's naturality cells at the cocartesian lifts are inv.

**The formers**
- *Former 3 (tensor).* ⟦–⟧ is monoidal on shapes, coherently. The biclosed structure is coherent, and natural in every slot, only **along cells in D**. For a cell α that is invertible only by an infinite tower, and an object R, no rule of T gives a cell α ⊗ R. So it is not known that the oriented category 𝓔 presented by T is monoidal along all its equivalences.
- *Former 4 (initial algebras).*
  - The composites bounded by a cell of a signature must land in an object that has the form of a target. They may not land in a coproduct, a tensor, or a fixed object other than ⊤. Without this the rule is inconsistent: with a point p : ⊤ → X one could declare a cell between the two copies of p in X ⊔ X, and no algebra would exist.
  - "Initial at every cell level" is replaced by: the *space* of algebra maps from μΔ to any algebra is contractible. Nothing is asserted about non-invertible cells between algebra maps. One natural form of such a statement reads a cell between algebra maps as an algebra map into a lax cotensor with the pointwise structure. That form is false in ∞Cat for some signatures, because the pointwise structure does not exist given the direction of the lax interchange.
- *[Project note, 2026-12-22: the next item is still too weak. The cell over an index cell of dimension ≥ 2 must be pseudo-natural in the fibre; see (R4′) in the corrections file.]*
- *Former 5 (descent).* A *compatible family* over a diagram γ consists of a cocartesian fibration E_x → γ(x) for each object x of the index, a map E_x → E_y over γ(f) for each arrow f : x → y, and, for each index cell of dimension ≥ 2, a cell between the corresponding composites, over its image under γ. At a marked arrow, E_x → γ(x) ×_{γ(y)} E_y is an equivalence. At a marked index cell of dimension ≥ 2, the given cell is the universal lift of its image, so it is inv when its image is. Families of maps, and of cells between maps, glue only when their components are compatible with cocartesian lifts of cells of every dimension (maps preserve them, and cells have inv naturality cells at them) and all their comparison cells along the index are inv.
- *Former 6 (wide sub-object).* A map h : W → A lifts to the wide sub-object when it sends every cell of W of dimension ≥ k to an inv cell. A j-cell between maps W → A lifts when its components of dimension ≥ k are inv, including its components at the points of W when j ≥ k.
- *Former 7 (fibrewise localisation).* The family must be stable under cocartesian transport: if w is in it, lying over the identity of c, and f : c → c′, then the transport of w along f is in it, up to equivalence. Without this the result need not be a cocartesian fibration.
- *Former 8 (bound model).* In Λc : W → ∀Δ.Φ, the object W may not depend on the bound algebra.

**Known**
- The gluing argument for formers 1–5 assumes that 𝓔 is coherently biclosed monoidal along all its equivalences. By the change to former 3 this is not known. So the tensor joins the cases not yet covered, with Full on bodies containing objects that depend on the point, and arbitrary terms in a bound algebra.
- *Span translation (sketch), which may help with former 8.* Let J be a finite power of the span 0 ← r → 1. Each term t over a context Γ has a translation t^J over the context of J-shaped families of Γ-data whose transition cells are in D. At an end of J it is t. At the apex it is built by the formers of T, and its transition cells are in D. Every inv mark of t holds for t^J, possibly by evidence. Applied to the graph of an algebra map h : σ → τ, it relates t(σ) and t(τ) by a derivable cell. This uses (UP-inv) for descent only at inv families.

**Questions**
- *2(c)* includes former 3, whose naturality T supplies only along D.
- *2(d)* becomes: for former 8, β_σ needs every glued term to be natural along the recursion map μΔ → σ. This map is not invertible, so stability along D does not give naturality. Does the gluing also work over the span shapes J, with the span translation as its syntactic part? Is the naturality cell it produces equal, by cells in D, to the cell β_σ(c) that T returns? Or is there an argument for former 8 that avoids spans?
- *3 (fallback)* becomes, in stages: formers 1–5, with 3 natural only along D; then 1–6 with arbitrary bodies in 6; and separately 1–5 with 8.
