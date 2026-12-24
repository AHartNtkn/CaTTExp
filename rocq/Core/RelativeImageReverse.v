(* Reverse the forward comparison of relative images when the original
   image has groupoid data. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Desc
  Core.CarrierData Core.RelativeImage Core.RelativeImageCover Core.UniverseCoverFactor
  Core.PullbackMonicMaps.
From CaTTExp Require Import Core.CoverRestrictionData Core.CoverBaseChange Core.RelativeImageReverseCone.
Import ListNotations.
Module Cone := RelativeImageReverseCone.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation X := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation R := (v 3).
Local Abbreviation I := original_image.
Local Abbreviation W := restricted_original_image.
Local Abbreviation Q := restricted_unit_domain.
Local Abbreviation J := image_after_restriction.
Local Abbreviation q := restricted_unit.
Local Abbreviation j := projection_after_restriction.
Local Abbreviation w := restricted_original_projection.
Definition relative_image_reverse_context :=
  extend (extend image_restriction_context (datum_c st I)) (datum_r st cell I 5).
Local Abbreviation G := relative_image_reverse_context.
Local Definition orig : Sub K := ids 3.
Local Lemma orig_ok : ok_sub K bare_kernel G orig image_unit_cover_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition restrict_args :=
  subs [X; I; Cone.e; W; Cone.w_1; v 5; v 6;
    subst_tm image_unit_cover orig; subst_tm image_unit_cover_arrow orig].
Local Lemma restriction_args_ok : ok_sub K bare_kernel G restrict_args covering_restriction_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ orig_ok eq_refl _ _ (snd image_unit_cover_ok))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ orig_ok eq_refl _ _ (fst image_unit_cover_ok))].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition unit_image_inverse := subst_tm covering_restriction restrict_args.
Local Definition unit_image_inverse_arrow := subst_tm covering_restriction_arrow restrict_args.

Local Definition T := pull st J R j W w.
Local Definition left := mp T J (p_up st J R j W w).
Local Definition right := mp T W (p_down st J R j W w).
Local Definition monic_args := subs [J; R; j; W; w;
  relative_image_diagonal st cell restriction R Cone.r;
  relative_image_diagonal_comparison st cell restriction R Cone.r].
Local Lemma monic_args_ok : ok_sub K bare_kernel G monic_args monic_base_change_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition d := subst_tm monic_base_change_diagonal monic_args.
Local Definition d_law := subst_tm monic_base_change_comparison monic_args.
Local Definition into_T := pair_ st J R j W w Q restricted_unit_to_new_image q restricted_unit_to_new_image_triangle.
Local Definition test_law := eqn Q W q (comp Q T into_T W (tm right))
  (pair_down st cell J R j W w Q restricted_unit_to_new_image q restricted_unit_to_new_image_triangle).
Local Definition test_args :=
  subs [Q; W; q; T; tm right; into_T; pf (turn cell test_law); d; d_law; unit_image_inverse; unit_image_inverse_arrow].
Local Definition cone_args := subs [J; R; j; W; w; Q; restricted_unit_to_new_image; q;
  restricted_unit_to_new_image_triangle].
Local Lemma cone_args_ok : ok_sub K bare_kernel G cone_args pull_sig.
Proof.
  assert (prefix : ok_sub K bare_kernel G (ids 5) image_restriction_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ prefix eq_refl _ _ (snd restricted_unit_to_new_image_ok))].
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G q (hom Q W)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ prefix eq_refl _ _ (fst restricted_unit_to_new_image_ok))].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition x := eqn (v 0) (v 1) (v 2) (v 3) (v 4).
Local Definition turn_context := ctx_of (cells (K := K)).
Local Lemma turn_ok : ok_tm K bare_kernel turn_context (pf (turn cell x)) (eq_ty (turn cell x)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition comp_rule : Ctx K := ctx_of [star; star; star; ob 0 1; ob 1 2].
Local Lemma comp_rule_ok : ok_tm K bare_kernel comp_rule
  (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (ob 0 2).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma tested_composite_ok : ok_tm K bare_kernel G (rhs test_law) (hom Q W).
Proof.
  assert (args : ok_sub K bare_kernel G (subs [Q; T; W; into_T; tm right]) comp_rule).
  { apply ok_snoc.
    2: { change (ok_tm K bare_kernel G (tm right) (hom T W)).
         refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
    apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ cone_args_ok eq_refl _ _ Cone.pair_ok)].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ comp_rule_ok).
Qed.
Local Lemma test_triangle_ok : ok_tm K bare_kernel G (pf (turn cell test_law)) (eq_ty (turn cell test_law)).
Proof.
  assert (args : ok_sub K bare_kernel G
    (subs [Q; W; lhs test_law; rhs test_law; pf test_law]) turn_context).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ cone_args_ok eq_refl _ _ Cone.pair_leg_ok)].
    apply ok_snoc; [|exact tested_composite_ok].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ turn_ok).
Qed.
Local Lemma test_args_ok : ok_sub K bare_kernel G test_args cover_test_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ restriction_args_ok eq_refl _ _ (snd covering_restriction_ok))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ restriction_args_ok eq_refl _ _ (fst covering_restriction_ok))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ monic_args_ok eq_refl _ _ (snd monic_base_change_ok))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ monic_args_ok eq_refl _ _ (fst monic_base_change_ok))].
  apply ok_snoc; [|exact test_triangle_ok].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ cone_args_ok eq_refl _ _ Cone.pair_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition choose := mp W T (subst_tm cover_factor_section test_args).
Local Definition choose_law := eqn W W (tm (cmp choose right)) (tm (id_ W))
  (subst_tm cover_factor_section_law test_args).
Definition relative_image_reverse := tm (cmp choose left).
Local Definition projected := mp J R j.
Local Definition output := mp W R w.
Local Definition test_cell := eqn T R (tm (cmp left projected)) (tm (cmp right output))
  (p_cell st J R j W w).
Definition relative_image_reverse_triangle :=
  pf (path cell (assoc cell choose left projected)
    [pre_ cell choose test_cell; turn cell (assoc cell choose right output);
     post_ cell choose_law output; one_l cell output]).

Module Evaluate.
Local Definition s := mp (v 0) (v 1) (v 4).
Local Definition a := mp (v 1) (v 2) (v 5).
Local Definition b := mp (v 1) (v 0) (v 6).
Local Definition f := mp (v 2) (v 3) (v 7).
Local Definition g := mp (v 0) (v 3) (v 8).
Local Definition h0 := eqn (v 0) (v 0) (tm (cmp s b)) (tm (id_ (v 0))) (v 9).
Local Definition h1 := eqn (v 1) (v 3) (tm (cmp a f)) (tm (cmp b g)) (v 10).
Local Definition out := cmp s a.
Local Definition triangle := path cell (assoc cell s a f)
  [pre_ cell s h1; turn cell (assoc cell s b g); post_ cell h0 g; one_l cell g].
Definition context := ctx_of [star; star; star; star; ob 0 1; ob 1 2; ob 1 0; ob 2 3; ob 0 3;
  eq_ty h0; eq_ty h1].
Lemma out_ok : ok_tm K bare_kernel context (tm out) (ob 0 2).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Lemma triangle_ok : ok_tm K bare_kernel context (pf triangle) (eq_ty triangle).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End Evaluate.
Local Definition evaluation_args :=
  subs [W; T; J; R; tm choose; tm left; tm right; j; w; pf choose_law; pf test_cell].
Local Lemma evaluation_args_ok : ok_sub K bare_kernel G evaluation_args Evaluate.context.
Proof.
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (pf test_cell) (eq_ty test_cell)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact (cover_factor_section_law_at _ _ test_args_ok)].
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G w (hom W R)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G j (hom J R)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (tm right) (hom T W)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (tm left) (hom T J)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ test_args_ok eq_refl _ _ CoverBaseChange.factor_section_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Theorem relative_image_reverse_ok :
  (ok_tm K bare_kernel G relative_image_reverse (hom W J) *
   ok_tm K bare_kernel G relative_image_reverse_triangle
    (eqv (hom W R) (comp W J relative_image_reverse R j) w))%type.
Proof.
  split.
  - exact (tm_subst K bare_kernel _ _ _ evaluation_args_ok eq_refl _ _ Evaluate.out_ok).
  - exact (tm_subst K bare_kernel _ _ _ evaluation_args_ok eq_refl _ _ Evaluate.triangle_ok).
Qed.
Print Assumptions relative_image_reverse_ok.
