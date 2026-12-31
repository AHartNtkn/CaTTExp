(* The directed evaluation component of the canonical interval cylinder. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowMapCylinder ArrowMapShape Presupposition ResultTypeFormation.
Import ListNotations.

Theorem canonical_cylinder_evaluation_typed Σ Γ left right X a b z :
  definitions_ok Σ ->
  Forall (fun Y => derivable Σ (j_tm Γ Y star)) (left ++ right) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (maps (left ++ right) X)) ->
  derivable Σ (j_tm Γ b (maps (left ++ right) X)) ->
  derivable Σ (j_tm Γ z (cell To (length left) (maps (left ++ right) X) a b)) ->
  let cyl := arr left right X [] a b z 0 in
  let l := arr left right X [] a b z 1 in
  let r := arr left right X [] a b z 2 in
  derivable Σ (j_tm Γ (arr left right X [] a b z 3)
    (eqT (cell To (length left) (maps (left ++ right) X) a b)
      (arrow_move (the_I (length left)) (Cel (arr_hom left right X []) cyl) a l b r) z)).
Proof.
  intros checked sources X_type a_type b_type z_type cyl l r.
  destruct (directed_map_cylinder_typed Σ Γ left right X a b z checked sources X_type a_type b_type z_type)
    as [typed _].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked typed)) as formed.
  assert (row : derivable Σ (j_tm Γ (arr left right X [] a b z 3) (arr_part left right X [] a b z 3 cyl l r))).
  { eapply derive with (ps :=
      [j_ty Γ (ty_of (arr_hom left right X []));
       j_tm Γ a (ty_of (arr_end (length left) (arr_hom left right X []) false));
       j_tm Γ b (ty_of (arr_end (length left) (arr_hom left right X []) true));
       j_tm Γ z (ty_of (tens (the_I (length left)) (arr_hom left right X []) a b))]).
    - apply r_term. cbn [term_row_holds]. unfold cyl, l, r. split; [lia|reflexivity].
    - rewrite !directed_endpoint_type, arrow_tensor_map_shape.
      repeat constructor; assumption. }
  assert (shape : tens (the_I (length left)) (arr_hom left right X []) a b =
    view (cell To (length left) (maps (left ++ right) X) a b)).
  { change (with_face (set_gap (length left) (end_hom (the_I (length left)) false
      (arr_hom left right X []))) To a b = view (cell To (length left) (maps (left ++ right) X) a b)).
    now rewrite arrow_endpoint_map_shape. }
  cbn [arr_part] in row. now rewrite shape in row.
Qed.
