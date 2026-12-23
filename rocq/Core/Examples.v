(* The table with only the rules for ≡, at the kernel's side conditions, and
   its checker on the examples of Equiv/Examples.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Side.
Import ListNotations.

Definition id_name (c : cell_name) := c.
Definition cells_table : table cell_name := {|
  term_rows := cell_rows id_name cell_name_eqb gray_coherence; type_rows := fun _ _ => None;
  same_name := cell_name_eqb; same_name_sound := cell_name_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.
Lemma cell_name_eqb_refl a : cell_name_eqb a a = true. Proof. now destruct a as [|[]|[]|[]]. Qed.
(* The theorems of Core/CellsTyped.v hold of it: their hypotheses on composites and units are Core/Side.v's. *)
Definition compose_cells := then_ok cells_table then_shape.
Definition coerce_cell := bar_ok id_name cells_table (fun _ _ => eq_refl) cell_name_eqb_refl unit_shape.
Definition invert_cell := path_ok id_name cells_table (fun _ _ => eq_refl) cell_name_eqb_refl unit_shape then_shape.

Definition accepts := checks cell_name cells_table 9.
Definition x : Tm cell_name := var 0. Definition y : Tm cell_name := var 1. Definition f : Tm cell_name := var 2.
Definition g : Tm cell_name := var 3. Definition g' : Tm cell_name := var 4.
Definition Gam : Ctx cell_name :=
  extend (extend (extend (extend (extend (extend (extend (extend (extend empty
    star) star) (arr star x y)) (arr star y x)) (arr star y x))
    (eqv (arr star y y) (then_ star y x y g f) (unit_ star y)))
    (eqv (arr star x x) (then_ star x y x f g') (unit_ star x)))
    (arr (arr star y y) (then_ star y x y g f) (unit_ star y)))
    (eqv star x y).

Example path_accepted : accepts Gam (path id_name star x y f g g' (var 5) (var 6)) (eqv star x y) = true.
Proof. vm_compute. reflexivity. Qed.
Example path_co_accepted : accepts Gam (path_co id_name star x y f g g' (var 5) (var 6))
  (eqv (arr star x y) (bar id_name star x y (path id_name star x y f g g' (var 5) (var 6))) f) = true.
Proof. vm_compute. reflexivity. Qed.
(* Refused: an arrow g ; f → 1 in place of an ≡-cell *)
Example arrow_datum_refused : accepts Gam (path id_name star x y f g g' (var 7) (var 6)) (eqv star x y) = false.
Proof. vm_compute. reflexivity. Qed.

(* (path) at a coherence. The unit of a 1-cell is in the coherence case, a
   composite is not. The Gray condition of GraySupport.v has no coherence case
   at objects, so the unit 1_x is refused too; the kernel sheet accepts it. Nothing is lost: refl_x is that cell, and
   |refl_x| ≡ 1_x is the computation cell of (ind). *)
Definition arrow_ctx : Ctx cell_name := extend (extend (extend empty star) star) (arr star x y).
Definition unit_f := coh_path id_name arrow_ctx (arr (arr star x y) f f) (sub_extend (sub_extend (sub_extend sub_empty x) y) f).
Example unit_path_accepted : accepts Gam unit_f (eqv (arr star x y) f f) = true.
Proof. vm_compute. reflexivity. Qed.
Example unit_path_co_accepted :
  accepts Gam (coh_path_co id_name arrow_ctx (arr (arr star x y) f f) (sub_extend (sub_extend (sub_extend sub_empty x) y) f))
    (eqv (arr (arr star x y) f f) (bar id_name (arr star x y) f f unit_f) (unit_ (arr star x y) f)) = true.
Proof. vm_compute. reflexivity. Qed.
Definition unit_x := unit_ star x.
Example object_unit_path_refused :
  accepts Gam (coh_path id_name (extend empty star) (arr star x x) (sub_extend sub_empty x)) (eqv star x x) = false.
Proof. vm_compute. reflexivity. Qed.
Example object_unit_from_refl :
  accepts Gam (ind_comp id_name (extend empty star) star x (arr star x y) (sub_extend sub_empty x) unit_x)
    (eqv (arr star x x) (bar id_name star x x (refl id_name star x)) unit_x) = true.
Proof. vm_compute. reflexivity. Qed.
Example composite_path_refused : accepts Gam (coh_path id_name (then_ctx star) (arr star (var 0) (var 3))
  (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend sub_empty x) y) f) x) g')) (eqv star x x) = false.
Proof. vm_compute. reflexivity. Qed.
(* The same composite as a coherence is accepted. *)
Example composite_accepted : accepts Gam (then_ star x y x f g') (arr star x x) = true.
Proof. vm_compute. reflexivity. Qed.

(* Symmetry by induction, with motive b ≡ a over the context a : ⋆ *)
Definition point : Ctx cell_name := extend empty star.
Definition sym (d b c : Tm cell_name) := ind id_name point star x (eqv star y x) (sub_extend sub_empty x) d b c.
Example sym_accepted : accepts Gam (sym (refl id_name star x) y (var 8)) (eqv star y x) = true.
Proof. vm_compute. reflexivity. Qed.
Example sym_comp_accepted : accepts Gam (ind_comp id_name point star x (eqv star y x) (sub_extend sub_empty x) (refl id_name star x))
  (eqv (eqv star x x) (sym (refl id_name star x) x (refl id_name star x)) (refl id_name star x)) = true.
Proof. vm_compute. reflexivity. Qed.
(* Refused: the wrong base, a motive of type ⋆, and refl at a type that is not its own generic type *)
Example base_refused : accepts Gam (sym (refl id_name star y) y (var 8)) (eqv star y x) = false.
Proof. vm_compute. reflexivity. Qed.
Example star_motive_refused : accepts Gam (ind id_name point star x star (sub_extend sub_empty x) x y (var 8)) star = false.
Proof. vm_compute. reflexivity. Qed.
Example refl_index_refused : term_rows cell_name cells_table refl_name (d_ty (arr star y x) d_nil) = None.
Proof. vm_compute. reflexivity. Qed.

(* Certificates for (coh) (Core/Dag.v): an accepted certificate of the
   pure-CaTT checker, which reads no marks, is a derivation in this table. *)
From Stdlib Require Import PArith.BinPos.
From CaTTExp Require DagTable DagSchedule DagGray Core.Dag.
Local Open Scope positive_scope.
Definition cells_certificates := Core.Dag.check_scheduled_gray_core cells_table
  (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl).
(* 1_f : f → f over x, y : ⋆ and f : x → y. Ids count from 1. *)
Definition unit_items : list DagTable.item :=
  [DagTable.item_var 0%nat; DagTable.item_var 1%nat; DagTable.item_var 2%nat; DagTable.item_empty;
   DagTable.item_extend 4 DagTable.rstar; DagTable.item_extend 5 DagTable.rstar;
   DagTable.item_extend 6 (DagTable.rarr DagTable.rstar 1 2);
   DagTable.item_head 7 (DagTable.rarr (DagTable.rarr DagTable.rstar 1 2) 3 3);
   DagTable.item_coh 8 [3; 2; 1]].
(* Contexts are checked in order, and the ends of an arrow type are claims first. *)
Definition unit_claim A := [DagSchedule.check_context 4; DagSchedule.check_context 5; DagSchedule.check_context 6;
  DagSchedule.check_term_claim 6 1 DagTable.rstar; DagSchedule.check_term_claim 6 2 DagTable.rstar;
  DagSchedule.check_context 7; DagSchedule.check_term_claim 7 1 DagTable.rstar;
  DagSchedule.check_term_claim 7 2 DagTable.rstar; DagSchedule.check_term_claim 7 3 (DagTable.rarr DagTable.rstar 1 2);
  DagSchedule.check_coherence_head 8; DagSchedule.check_term_claim 7 9 A].
Definition unit_ty := DagTable.rarr (DagTable.rarr DagTable.rstar 1 2) 3 3.
Definition unit_query := {| DagTable.query_ctx := 7; DagTable.query_term := 9; DagTable.query_ty := unit_ty |}.
Example unit_certificate : DagGray.check_scheduled_gray unit_items (unit_claim unit_ty) unit_query = true.
Proof. vm_compute. reflexivity. Qed.
Definition unit_derivation := cells_certificates _ _ _ unit_certificate.
(* Refused: the same coherence claimed at x → y *)
Example unit_wrong_type :
  DagGray.check_scheduled_gray unit_items (unit_claim (DagTable.rarr DagTable.rstar 1 2))
    {| DagTable.query_ctx := 7; DagTable.query_term := 9; DagTable.query_ty := DagTable.rarr DagTable.rstar 1 2 |} = false.
Proof. vm_compute. reflexivity. Qed.
