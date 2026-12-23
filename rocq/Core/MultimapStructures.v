(* Structures whose operations are multimaps: one table with the coherence rule
   over planar trees (Core/PlanarTree.v), the multimap list heads
   (Core/Multimap.v) and the first-or-last rows (Core/Structures.v).

   A multimap (S₁ … Sₙ ▸ T) is a term of type ⟪S₁ … Sₙ⟫ → T, so an operation
   d : (S₁, …, Sₙ ▸ T) of a signature (spec/kernel-summary.md §6, "Signatures")
   is an entry ⟪S₁ … Sₙ⟫ → T, and a point x : ( ▸ X) is an entry ⟪⟫ → X.
   When every Sᵢ is over Γ, the source ⟪S₁ … Sₙ⟫ is a term over Γ, which is
   what Structures.v's signature fragment allows, so the rows of Structures.v
   apply as they are. This gives, with no new row:
     - the tensor U ⊗ V := μ(X; m : (U, V ▸ X)), with η = m, rec_σ for
       σ : (U, V ▸ A), its cell m ; rec_σ ≡ σ, (unit) and (nat);
     - free objects ⟦Θ⟧ := μ(Θ placed in the multimaps ( ▸ X)) for a list Θ of
       points and cells whose ends are entries, e.g. ⟦D¹⟧ and ⟦D²⟧;
     - (shape) with no inputs beside the shape: a k-cell α between nullary
       multimaps ( ▸ A) gives [α] : (⟦Dᵏ⟧ ▸ A), with the cells [α]|_{Dᵏ} ≡ α.
   The composite of a multimap with a map after it is the ordinary composite
   (Brep's comp at the object ⟪S⃗⟫), which the coherence rule accepts as a chain.

   Not here yet (refused, so sound): operations with a carrier among several
   sources (X, X ▸ X), which the fragment's grammar does not read inside a list;
   (lift) in the multimaps (L, –, R ▸ A) with L or R nonempty, i.e. the two
   lines of the sheet for inputs beside the carrier, which need a list with the
   carrier among its entries read as several inputs (a list object is one
   input, MultimapExamples.v); and naturality under definitions for this table. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.Multimap Core.PlanarRule Core.PlanarTree Core.StructureNames Core.Structures.
Import ListNotations.

Inductive mhead := m_rule (c : coh_name) | m_st (b : st_name) | m_mm (m : mm_name).
Definition mhead_eqb a b := match a, b with
  | m_rule c, m_rule d => coh_name_eqb c d
  | m_st c, m_st d => st_eqb c d
  | m_mm c, m_mm d => mm_eqb c d
  | _, _ => false end.
Lemma mhead_eqb_sound a b : mhead_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; f_equal; auto using coh_name_eqb_sound, st_eqb_sound, mm_eqb_sound. Qed.
Definition mview (k : mhead) : option mm_name := match k with m_mm m => Some m | _ => None end.

Definition m_accept := Generic.tree_accept m_rule mhead_eqb mview.
Definition m_extra := Generic.tree_extra mview.
Definition m_rows (k : mhead) (ix : Data mhead) : option (row mhead) := match k with
  | m_rule c => coh_rows_with m_rule mhead_eqb m_extra m_accept c ix
  | m_st b => st_rows m_st m_rule b ix
  | m_mm m => mm_rows m_mm m ix end.
Definition mtable : table mhead := {|
  term_rows := m_rows; type_rows := fun _ _ => None;
  same_name := mhead_eqb; same_name_sound := mhead_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.

(* The list rows are those of Multimap.v, so its typing lemmas hold here *)
Lemma m_has_mm m ix : term_rows mhead mtable (m_mm m) ix = mm_rows m_mm m ix.
Proof. reflexivity. Qed.
