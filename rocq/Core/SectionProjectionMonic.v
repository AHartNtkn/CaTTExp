(* Section projections of monic legs are monic in the ordinary kernel. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Desc
  Core.ExtensionSections Core.ExtensionSectionMaps Core.PointMorphisms.
From CaTTExp Require Import Core.SectionProjectionPaths.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation R := (v 1).
Local Abbreviation M := (v 3).
Local Abbreviation m := (v 4).
Local Abbreviation B := (v 0).
Local Abbreviation J := extension_sections_object.
Local Abbreviation j := extension_sections_projection.
Local Definition p := mp J B j.
Local Definition old_diag := pull st M R m M m.
Local Definition old_path := eqn old_diag M (p_up st M R m M m) (p_down st M R m M m) (v 5).
Local Definition old_projection := post_ cell old_path (mp M R m).
Definition section_projection_monic_context :=
  extend (extend extension_sections_parameters (eq_ty old_path))
    (eqv (eq_ty old_projection) (pf old_projection) (p_cell st M R m M m)).
Local Abbreviation G := section_projection_monic_context.
Local Definition diagonal := pull st J B j J j.
Local Definition left := p_up st J B j J j.
Local Definition right := p_down st J B j J j.
Local Definition over_base := eqn diagonal B (comp diagonal J left B j) (comp diagonal J right B j)
  (p_cell st J B j J j).
Local Definition args :=
  subs (map v (seq 0 5) ++ [diagonal; lhs over_base; left;
    refl_ cell (hom diagonal B) (lhs over_base); right; pf over_base; v 5; v 6]).
Local Lemma args_ok : ok_sub K bare_kernel G args section_evaluation_pair_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.

Definition section_projection_diagonal := subst_tm section_maps_path args.
Local Definition path := eqn diagonal J left right section_projection_diagonal.
Local Definition projected := post_ cell path p.
Local Definition via_refl := thn cell (turn cell (same cell (lhs_m over_base))) over_base.
Local Definition via_refl_law :=
  let q := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in
  let e := thn cell (turn cell (same cell (lhs_m q))) q in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty q]
    (eq_ty q) (pf e) (pf q) [diagonal; B; lhs over_base; rhs over_base; pf over_base].
Local Definition compare := subst_tm section_maps_projection args.
Local Definition join_type : Ty K := eqv (ob 0 1) (v 2) (v 3).
Local Definition join_rule := ctx_of [star; star; ob 0 1; ob 0 1; join_type; join_type;
  eqv join_type (v 4) (v 5); join_type; eqv join_type (v 5) (v 7)].
Local Definition join_proof := tr2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 6) (v 8).
Local Lemma join_proof_ok : ok_tm K bare_kernel join_rule join_proof (eqv join_type (v 4) (v 7)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition join_args := subs [diagonal; B; lhs over_base; rhs over_base; pf projected;
  pf via_refl; compare; pf over_base; via_refl_law].
Local Lemma join_args_ok : ok_sub K bare_kernel G join_args join_rule.
Proof.
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G via_refl_law (eqv (eq_ty over_base) (pf via_refl) (pf over_base))).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (pf over_base) (eq_ty over_base)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ (snd section_maps_path_ok))].
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (pf via_refl) (eq_ty over_base)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  assert (sub : ok_sub K bare_kernel G (subs [diagonal; J; B; left; right; j; section_projection_diagonal])
      (ctx_of [star; star; star; ob 0 1; ob 0 1; ob 1 2; eqv (ob 0 1) (v 3) (v 4)])).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ (fst section_maps_path_ok))].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  apply ok_snoc.
  - change (ok_sub K bare_kernel G (subs [diagonal; B; lhs over_base; rhs over_base]) (Brep.take 4 join_rule)).
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - let q := constr:(post_ cell (eqn (v 0) (v 1) (v 3) (v 4) (v 6)) (mp (v 1) (v 2) (v 5))) in
    assert (post_ok : ok_tm K bare_kernel
      (ctx_of [star; star; star; ob 0 1; ob 0 1; ob 1 2; eqv (ob 0 1) (v 3) (v 4)])
      (pf q) (eq_ty q))
      by (refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity);
    exact (tm_subst K bare_kernel _ _ _ sub eq_refl _ _ post_ok).
Qed.
Definition section_projection_diagonal_law := subst_tm join_proof join_args.
Theorem section_projection_monic :
  (ok_tm K bare_kernel G section_projection_diagonal (eq_ty path) *
   ok_tm K bare_kernel G section_projection_diagonal_law
    (eqv (eq_ty over_base) (pf projected) (pf over_base)))%type.
Proof.
  split.
  - exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ (fst section_maps_path_ok)).
  - exact (tm_subst K bare_kernel _ _ _ join_args_ok eq_refl _ _ join_proof_ok).
Qed.
Print Assumptions section_projection_monic.
