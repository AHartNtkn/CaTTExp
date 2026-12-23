(* Structures whose operations are multimaps, in the kernel's one table
   (Core/Kernel.v), which has the coherence rule over planar trees, the multimap
   list heads and the first-or-last rows. The names here are abbreviations for
   its heads.

   A multimap (S₁ … Sₙ ▸ T) is a term of type ⟪S₁ … Sₙ⟫ → T, so an operation
   d : (S₁, …, Sₙ ▸ T) of a signature (spec/kernel-summary.md §6, "Signatures")
   is an entry ⟪S₁ … Sₙ⟫ → T, and a point x : ( ▸ X) is an entry ⟪⟫ → X.
   When every Sᵢ is over Γ, the source ⟪S₁ … Sₙ⟫ is a term over Γ, which is
   what Structures.v's signature fragment allows, so the rows of Structures.v
   apply as they are. This gives, with no new row:
     - the tensor U ⊗ V := μ(X; m : (U, V ▸ X)), with η = m, rec_σ for
       σ : (U, V ▸ A), its cell m ; rec_σ ≡ σ, and (unit). (nat) is Structures.v's row
       too, but no example here checks it at a multimap signature;
     - free objects ⟦Θ⟧ := μ(Θ placed in the multimaps ( ▸ X)) for a list Θ of
       points and cells whose ends are entries. The examples check ⟦D¹⟧ and
       ⟦D²⟧ only;
     - (shape) with no inputs beside the shape: a k-cell α between nullary
       multimaps ( ▸ A) gives [α] : (⟦Dᵏ⟧ ▸ A), with the cells [α]|_{Dᵏ} ≡ α. The examples check k = 1, with
       the cell at the source point and its refusal at the other point,
       and at k = 2 only that [α] is typed.
   The composite of a multimap with a map after it is the ordinary composite
   (Brep's comp at the object ⟪S⃗⟫), which the coherence rule accepts as a chain.

   An operation with carriers among several sources, (X, X ▸ X) or (X, I ▸ X), is read
   place by place by Structures.v (`list_parts`), with S(h) ; σ by planar
   substitution into each place of a carrier, or (in a first entry) of a former applied to
   carriers, whose map is 1⟨h⟩ (`lpre`, `lmaps`): the examples check the monoid
   signature μ(X; m : (X, X ▸ X)) with rec, its cell, whose end is σ ∘ (rec, rec), and
   (unit), and the last structure of (X, I ▸ X), with refusals (two carriers in a last
   list, a list as target). Cells of type ≡ between such operations are in (`lwhisk`); levels
   of → between them are not yet (S127).

   Not here yet: the second of the sheet's two lines for inputs beside the carrier (a cone
   of operations on a list W₁, …, Wₙ), which needs a list with the carrier
   among its entries read as several inputs (a list object is one input,
   MultimapExamples.v), and no example tests that the rows refuse it; and
   (naturality under definitions for the rows of Structures.v and ShapeInputs.v
   is proved: [kernel_is_natural], Core/GrpdNatural.v).

   The first of those two lines, (shape) with inputs beside the shape,
   [α] : (X⃗, ⟦Dᵏ⟧, Y⃗ ▸ A), is a family of its own (Core/ShapeInputs.v, heads
   m_sh), at k = 0 and k = 1, with (unit) and (unit-β) by contraction. *)
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel.

Abbreviation mhead := (head Empty_set).
Abbreviation m_rule := (@rule Empty_set).
Abbreviation m_st := (@structure Empty_set).
Abbreviation m_mm := (@multimap Empty_set).
Abbreviation m_sh := (@shape Empty_set).
Abbreviation mtable := bare_kernel.
