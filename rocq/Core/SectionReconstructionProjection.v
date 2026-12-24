(* The section reconstruction path projects to the path prescribed by
   the two lift triangles. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Structures
  Core.StructureNames Core.PointMorphisms Core.LastLifts Core.ExtensionSections
  Core.ExtensionSectionMaps.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation E := extension_sections_signature.
Local Abbreviation W := (v 5).
Local Abbreviation B := (v 0).
Local Abbreviation J := extension_sections_object.
Local Definition p := mp J B extension_sections_projection.
Local Definition lift := extension_sections_lift.
Local Definition canonical := lk 5 E (Row 0 5) (Row 5 4) 6 B.
Local Definition usual := usual_op 5 E 6 (Row 0 5) (Row 5 4)
  (last_all st 5 E (Row 0 5)) (Row 9 4) B.
Local Definition rec_path := eqn W J (v 9) lift section_reconstruction.
Section Direction.
Variable reverse : bool.
Local Definition oriented x := if reverse then turn cell x else x.
Local Definition projected := post_ cell (oriented rec_path) p.
Definition section_reconstruction_projection_type :=
  eqv (eq_ty projected) (pf projected) (pf (if reverse then thn cell (turn cell canonical) usual
    else thn cell (turn cell usual) canonical)).
Local Definition centre_projection :=
  let s := mp (v 0) (v 1) (v 3) in let k := mp (v 1) (v 2) (v 4) in
  let a := eqn (v 0) (v 1) (tm s) (tm s) (v 5) in
  let b := eqn (v 0) (v 2) (v 7) (tm (cmp s k)) (v 8) in
  let q := post_ cell (oriented a) k in
  FibData.under cell
    [star; star; star; ob 0 1; ob 1 2; eq_ty a;
     eqv (eq_ty a) (v 5) (pf (same cell s)); ob 0 2; eq_ty b]
    (eq_ty q) (pf q) (pf (thn cell (turn cell b) b)).
Local Definition centre := refl_ cell (hom W J) lift.
Local Definition beta := former (st (mk_st s_unit_beta false 5 0))
  ExtensionSectionMaps.section_unit_index (sub_extend (ids 9) centre).
Local Definition at_lift := lift_sub st false 5 (sig_ix E) E.
Local Definition at_centre :=
  centre_projection
    [W; J; B; lift; tm p; subst_tm section_reconstruction at_lift; beta;
      lhs canonical; pf canonical].
Definition section_reconstruction_projection :=
  former (st (mk_st s_unit false 5 0))
    (d_ctx E [] (d_ty section_reconstruction_projection_type d_nil))
    (sub_extend (ids 13) at_centre).
End Direction.

Theorem section_reconstruction_projection_ok reverse :
  ok_tm K bare_kernel section_cone_context (section_reconstruction_projection reverse)
    (section_reconstruction_projection_type reverse).
Proof. destruct reverse; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions section_reconstruction_projection_ok.
