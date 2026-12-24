(* Coverhood descends along a cover using the forward image comparison. *)
(* Coverhood descends along a cover, using the map from the image after
   restriction into the restriction of the original image. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.Subst Core.Cells
  Core.RelativeImage Core.UniverseImageSignature Core.UniverseImageBaseChange
  Core.UniverseImageRestriction Core.UniverseCoverFactor Core.PullbackComposition
  Core.CoverComposition Core.Structures.
From CaTTExp Require Core.FillGap.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation I := (relative_image st cell A B f).
Local Abbreviation i := (relative_image_projection st cell A B f).
Local Definition base_map := mp R B u.
Local Definition F := pull st A B f R u.
Local Definition F_R := p_down st A B f R u.
Local Definition P := pull st I B i R u.
Local Definition P_I := p_up st I B i R u.
Local Definition P_R := p_down st I B i R u.
Local Definition J := relative_image st cell F R F_R.
Local Definition j := relative_image_projection st cell F R F_R.
Local Definition U := relative_image st cell R B u.
Local Definition U_p := relative_image_projection st cell R B u.
Local Definition cover_law X Y p c := eqv (hom X Y) (arrow_of cell star X Y c) p.

Definition image_cover_descent_context : Ctx K :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; eqv star U B; cover_law U B U_p (v 5);
    eqv star J R; cover_law J R j (v 7)].

Local Definition reverse_cover := mp R J (FillGap.inv_ J R (v 7)).
Local Definition comparison := mp J P image_restriction_comparison.
Local Definition section := cmp reverse_cover comparison.
Local Definition project_R := mp P R P_R.
Local Definition project_I := mp P I P_I.
Local Definition include_I := mp I B i.

Local Definition to_base_comparison :=
  eqn J R j (tm (cmp comparison project_R)) image_restriction_comparison_over_base.
Local Definition square_P :=
  eqn P B (tm (cmp project_I include_I)) (tm (cmp project_R base_map)) (p_cell st I B i R u).

Local Definition generic_inverse_context : Ctx K :=
  ctx_of [star; star; ob 0 1; eqv star (v 0) (v 1); cover_law (v 0) (v 1) (v 2) (v 3)].
Local Definition generic_back := mp (v 1) (v 0) (FillGap.inv_ (v 0) (v 1) (v 3)).
Local Definition generic_back_law := FillGap.muc (v 0) (v 1) (v 3) (v 2) (v 4).
Local Lemma generic_inverse_data :
  (ok_tm K bare_kernel generic_inverse_context (tm generic_back) (ob 1 0) *
   ok_tm K bare_kernel generic_inverse_context (pf generic_back_law)
     (eq_ty generic_back_law))%type.
Proof.
  split; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity.
Qed.

Local Definition comparison_context : Ctx K :=
  ctx_of [star; star; star; ob 0 1; ob 1 2; ob 2 0; ob 1 0;
    eqv (ob 1 0) (v 6) (comp (v 1) (v 2) (v 4) (v 0) (v 5));
    eqv (ob 0 0) (comp (v 0) (v 1) (v 3) (v 0) (v 6)) (unit_ star (v 0))].
Local Definition b0 := mp (v 0) (v 1) (v 3).
Local Definition k0 := mp (v 1) (v 2) (v 4).
Local Definition p0 := mp (v 2) (v 0) (v 5).
Local Definition k_law := eqn (v 1) (v 0) (v 6) (tm (cmp k0 p0)) (v 7).
Local Definition b_law := eqn (v 0) (v 0) (tm (cmp b0 (mp (v 1) (v 0) (v 6))))
  (tm (id_ (v 0))) (v 8).
Local Definition comparison_path :=
  path cell (assoc cell b0 k0 p0) [pre_ cell b0 (turn cell k_law); b_law].
Local Lemma comparison_path_ok :
  ok_tm K bare_kernel comparison_context (pf comparison_path) (eq_ty comparison_path).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition comparison_args :=
  subs [R; J; P; tm reverse_cover; tm comparison; P_R; j; pf to_base_comparison;
    pf (FillGap.muc J R (v 7) j (v 8))].
Local Definition section_triangle := subst_tm (pf comparison_path) comparison_args.
Local Definition factorization_args :=
  subs [R; P; I; B; tm section; P_I; P_R; i; u; pf square_P; section_triangle].
Local Definition factorization_triangle :=
  subst_tm (pf CoverComposition.factor_triangle) factorization_args.
Definition image_cover_descent_test : Sub K :=
  subs [R; B; u; I; i; tm (cmp section project_I); factorization_triangle;
    relative_image_diagonal st cell A B f; relative_image_diagonal_comparison st cell A B f;
    v 5; v 6].

Local Notation G := image_cover_descent_context.
Local Notation gen := (gen_sub st true 3 (relative_image_index st cell) image_signature).

Local Lemma descent_context_ok : ok_ctx K bare_kernel G.
Proof.
  apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute; reflexivity.
Qed.

Lemma image_cover_descent_test_ok :
  ok_sub K bare_kernel G image_cover_descent_test cover_test_context.
Proof.
  assert (restrict_args : ok_sub K bare_kernel G (ids 5) image_restriction_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute; reflexivity. }
  assert (restrict_scope : ctx_in image_restriction_context = true) by (vm_compute; reflexivity).
  pose proof (tm_subst K bare_kernel _ _ _ restrict_args restrict_scope
    _ _ image_restriction_comparison_ok) as comparison_typed.
  pose proof (tm_subst K bare_kernel _ _ _ restrict_args restrict_scope
    _ _ image_restriction_comparison_over_base_ok) as comparison_over_typed.
  rewrite (proj1 (subst_ids (K := K) 5)), (proj1 (proj2 (subst_ids (K := K) 5)))
    in comparison_typed, comparison_over_typed.
  assert (d_F : ok_sub K bare_kernel G (subs [F; R; F_R]) image_parameters).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute; reflexivity. }
  assert (d_A : ok_sub K bare_kernel G (subs [A; B; f]) image_parameters).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute; reflexivity. }
  pose proof (ctx_scope K bare_kernel _ image_signature_ok) as image_scope.
  pose proof (image_generators_at _ _ d_F) as gen_F.
  pose proof (image_generators_at _ _ d_A) as gen_A.
  pose proof (var_subst K bare_kernel _ _ _ gen_F image_scope 3 _ eq_refl) as dJ.
  pose proof (var_subst K bare_kernel _ _ _ gen_F image_scope 4 _ eq_refl) as dj.
  pose proof (var_subst K bare_kernel _ _ _ gen_A image_scope 3 _ eq_refl) as dI.
  pose proof (var_subst K bare_kernel _ _ _ gen_A image_scope 4 _ eq_refl) as di.
  assert (span_args : ok_sub K bare_kernel G (subs [I; B; i; R; u]) generic_pullback_context).
  { repeat (apply ok_snoc; [|first [now apply ok_var | exact di | exact dI]]).
    constructor. }
  destruct (pullback_generators_at _ _ span_args) as [[[dP dP_I] dP_R] d_square].
  assert (inverse_args_ok :
    ok_sub K bare_kernel G (subs [J; R; j; v 7; v 8]) generic_inverse_context).
  { apply ok_snoc; [|now apply ok_var].
    apply ok_snoc; [|now apply ok_var].
    apply ok_snoc; [|exact dj].
    apply ok_snoc; [|now apply ok_var].
    apply ok_snoc; [constructor|exact dJ]. }
  assert (scope_inverse : ctx_in generic_inverse_context = true) by (vm_compute; reflexivity).
  destruct generic_inverse_data as [dback dback_law].
  pose proof (tm_subst K bare_kernel _ _ _ inverse_args_ok scope_inverse _ _ dback) as back_typed.
  pose proof (tm_subst K bare_kernel _ _ _ inverse_args_ok scope_inverse _ _ dback_law) as back_law_typed.
  assert (cmp_args : ok_sub K bare_kernel G
    comparison_args comparison_context).
  { apply ok_snoc; [|exact back_law_typed].
    apply ok_snoc; [|exact comparison_over_typed].
    apply ok_snoc; [|exact dj].
    apply ok_snoc; [|exact dP_R].
    apply ok_snoc; [|exact comparison_typed].
    apply ok_snoc; [|exact back_typed].
    apply ok_snoc; [|exact dP].
    apply ok_snoc; [|exact dJ].
    apply ok_snoc; [constructor|now apply ok_var]. }
  assert (cmp_scope : ctx_in comparison_context = true) by (vm_compute; reflexivity).
  pose proof (tm_subst K bare_kernel _ _ _ cmp_args cmp_scope _ _ comparison_path_ok)
    as triangle_typed.
  assert (dback_m : goodm G reverse_cover) by (repeat split; auto; now apply ok_var).
  assert (dk_m : goodm G comparison) by (repeat split; assumption).
  pose proof (good_cmp G _ _ dback_m dk_m eq_refl) as [[_ _] section_typed].
  assert (factor_args : ok_sub K bare_kernel G
    factorization_args CoverComposition.factor_triangle_context).
  { apply ok_snoc; [|exact triangle_typed].
    apply ok_snoc; [|exact d_square].
    apply ok_snoc; [|now apply ok_var].
    apply ok_snoc; [|exact di].
    apply ok_snoc; [|exact dP_R].
    apply ok_snoc; [|exact dP_I].
    apply ok_snoc; [|exact section_typed].
    apply ok_snoc; [|now apply ok_var].
    apply ok_snoc; [|exact dI].
    apply ok_snoc; [|exact dP].
    apply ok_snoc; [constructor|now apply ok_var]. }
  assert (factor_scope : ctx_in CoverComposition.factor_triangle_context = true) by (vm_compute; reflexivity).
  pose proof (tm_subst K bare_kernel _ _ _ factor_args factor_scope
    _ _ CoverComposition.factor_triangle_ok) as factor_typed.
  assert (ds_m : goodm G section) by (repeat split; auto; now apply ok_var).
  assert (dP_I_m : goodm G project_I) by (repeat split; assumption).
  pose proof (good_cmp G _ _ ds_m dP_I_m eq_refl) as [[_ _] lift_typed].
  apply ok_snoc; [|now apply ok_var].
  apply ok_snoc; [|now apply ok_var].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ gen_A image_scope 8 _ eq_refl)].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ gen_A image_scope 7 _ eq_refl)].
  apply ok_snoc; [|exact factor_typed].
  apply ok_snoc; [|exact lift_typed].
  apply ok_snoc; [|exact di].
  apply ok_snoc; [|exact dI].
  apply ok_snoc; [|now apply ok_var].
  apply ok_snoc; [|now apply ok_var].
  apply ok_snoc; [constructor|now apply ok_var].
Qed.

Definition image_cover_descent := subst_tm cover_factor_inverse image_cover_descent_test.
Definition image_cover_descent_arrow := subst_tm cover_factor_inverse_arrow image_cover_descent_test.

Theorem image_cover_descent_ok :
  (ok_tm K bare_kernel image_cover_descent_context image_cover_descent (eqv star I B) *
   ok_tm K bare_kernel image_cover_descent_context image_cover_descent_arrow
    (cover_law I B i image_cover_descent))%type.
Proof. exact (cover_factor_inverse_at _ _ image_cover_descent_test_ok). Qed.

Print Assumptions image_cover_descent_ok.
