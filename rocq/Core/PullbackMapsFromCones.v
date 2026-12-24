(* Compatible displayed cones determine a path of maps into the same
   pullback with a prescribed projection to the base. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.Subst Core.Cells
  Core.PullbackCones Core.PullbackReconstruction Core.PointMorphisms.
From CaTTExp Require Core.PullbackMonicMaps Core.PullLifts.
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
Local Abbreviation W := (v 5).
Local Definition P := pull st A B f R u.
Local Definition legA := p_up st A B f R u.
Local Definition legR := p_down st A B f R u.
Local Definition m := mp A B f.
Local Definition n := mp R B u.
Local Definition on_left h := comp W P h A legA.
Local Definition on_right h := comp W P h R legR.
Local Definition map_type := hom W P.
Local Definition args h := subs [A; B; f; R; u; W; h].
Local Definition cone h := subst_tm reconstructed_cell (args h).
Local Definition end_left h := comp W A (on_left h) B f.
Local Definition end_right h := comp W R (on_right h) B u.
Local Definition left := eqn W A (on_left (v 6)) (on_left (v 7)) (v 8).
Local Definition right := eqn W R (on_right (v 6)) (on_right (v 7)) (v 9).
Local Definition out := mp P R legR.
Local Definition bridge h := eqn W P h (subst_tm reconstructed_map (args h))
  (subst_tm pullback_reconstruction (args h)).
Local Definition right_beta h :=
  lk 5 PullLifts.PS [A; B; f; R; u]
    [W; on_left h; on_right h; cone h] 7 R.
Local Definition first_bridge := bridge (v 6).
Local Definition second_bridge := bridge (v 7).
Local Definition beta1 := right_beta (v 6).
Local Definition beta2 := right_beta (v 7).
Local Definition compared_right :=
  path cell beta1 [turn cell (post_ cell first_bridge out); right;
    post_ cell second_bridge out; turn cell beta2].
Local Definition exact_transport :=
  path cell (post_ cell left m)
    [eqn W B (end_left (v 7)) (end_right (v 7)) (cone (v 7)); turn cell (post_ cell compared_right n)].

Definition pullback_maps_from_cones_context :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; star; map_type; map_type; eq_ty left; eq_ty right;
    eqv (eqv (hom W B) (end_left (v 6)) (end_right (v 6))) (cone (v 6)) (pf exact_transport)].
Local Abbreviation G := pullback_maps_from_cones_context.

Local Definition lift_arguments :=
  subs [A; B; f; R; u; W; on_left (v 6); on_right (v 6); on_left (v 7); on_right (v 7);
    cone (v 7); pf left; pf compared_right; cone (v 6); v 10].
Local Lemma lift_arguments_ok : ok_sub K bare_kernel G lift_arguments compatible_pullback_cones_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Local Lemma first_args_ok : ok_sub K bare_kernel G (args (v 6)) pullback_reconstruction_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Local Lemma second_args_ok : ok_sub K bare_kernel G (args (v 7)) pullback_reconstruction_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Definition lift_comparison := subst_tm compatible_pullback_cones_comparison lift_arguments.
Local Definition first := subst_tm pullback_reconstruction (args (v 6)).
Local Definition second := subst_tm pullback_reconstruction (args (v 7)).
Local Definition join_context :=
  let H := ob 0 1 in ctx_of [star; star; H; H; H; H;
    eqv H (v 2) (v 3); eqv H (v 3) (v 4); eqv H (v 5) (v 4)].
Local Definition join_type := eqv (ob 0 1) (v 2) (v 5).
Local Definition join :=
  let e i j k := eqn (v 0) (v 1) (v i) (v j) (v k) in
  pf (path cell (e 2 3 6) [e 3 4 7; turn cell (e 5 4 8)]).
Local Lemma join_ok : ok_tm K bare_kernel join_context join join_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition join_prefix :=
  subs [W; P; v 6; subst_tm reconstructed_map (args (v 6)); subst_tm reconstructed_map (args (v 7)); v 7].
Local Lemma join_prefix_ok : ok_sub K bare_kernel G join_prefix (Brep.take 6 join_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Local Definition join_args := sub_extend (sub_extend (sub_extend join_prefix first) lift_comparison) second.

Definition pullback_maps_from_cones := subst_tm join join_args.
Theorem pullback_maps_from_cones_ok :
  ok_tm K bare_kernel G pullback_maps_from_cones (eqv map_type (v 6) (v 7)).
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ first_args_ok eq_refl _ _ pullback_reconstruction_ok) as first_ok.
  pose proof (tm_subst K bare_kernel _ _ _ second_args_ok eq_refl _ _ pullback_reconstruction_ok) as second_ok.
  pose proof (fst (compatible_pullback_cones_at _ _ lift_arguments_ok)) as middle_ok.
  assert (typed_args : ok_sub K bare_kernel G join_args join_context).
  { apply ok_snoc; [apply ok_snoc; [apply ok_snoc; [exact join_prefix_ok|exact first_ok]
      |exact middle_ok]|exact second_ok]. }
  exact (tm_subst K bare_kernel _ _ _ typed_args eq_refl _ _ join_ok).
Qed.

Print Assumptions pullback_maps_from_cones_ok.

Local Definition projected := post_ cell (eqn W P (v 6) (v 7) pullback_maps_from_cones) out.
Local Definition projection_prefix :=
  subs [W; P; R; tm out; v 6; v 7; rhs first_bridge; rhs second_bridge;
    pf first_bridge; pf second_bridge; lift_comparison; pf right; pf beta1; pf beta2].
Local Definition projection_law :=
  subst_tm compatible_pullback_cones_at_base lift_arguments.
Local Definition projection_args := sub_extend projection_prefix projection_law.
Local Lemma projection_prefix_ok :
  ok_sub K bare_kernel G projection_prefix (Brep.take 14 PullbackMonicMaps.projected_join_context).
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ first_args_ok eq_refl _ _ pullback_reconstruction_ok) as first_ok.
  pose proof (tm_subst K bare_kernel _ _ _ second_args_ok eq_refl _ _ pullback_reconstruction_ok) as second_ok.
  pose proof (fst (compatible_pullback_cones_at _ _ lift_arguments_ok)) as middle_ok.
  apply ok_snoc.
  2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  apply ok_snoc; [|now apply ok_var].
  apply ok_snoc; [|exact middle_ok].
  apply ok_snoc; [|exact second_ok].
  apply ok_snoc; [|exact first_ok].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition pullback_maps_from_cones_at_base := subst_tm PullbackMonicMaps.projected_join projection_args.
Theorem pullback_maps_from_cones_at_base_ok :
  ok_tm K bare_kernel G pullback_maps_from_cones_at_base (eqv (eq_ty right) (pf projected) (pf right)).
Proof.
  pose proof (snd (compatible_pullback_cones_at _ _ lift_arguments_ok)) as compared.
  assert (typed_args : ok_sub K bare_kernel G projection_args PullbackMonicMaps.projected_join_context).
  { apply ok_snoc; [exact projection_prefix_ok|exact compared]. }
  exact (tm_subst K bare_kernel _ _ _ typed_args eq_refl _ _ PullbackMonicMaps.projected_join_ok).
Qed.

Print Assumptions pullback_maps_from_cones_at_base_ok.
