(* Paths of the input maps induce paths of tensor maps. In particular
   tensor maps preserve the two inverse laws. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Import Core.TensorLabelProjection Core.TensorMaps Core.TensorFunctoriality.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation C := (v 2).
Local Abbreviation D := (v 3).
Local Definition T := binary_tensor A B.
Local Definition Q := binary_tensor C D.
Local Definition L := ConeLists.lst (@multimap Empty_set) [A; B].
Local Definition args f g := subs [A; B; C; D; f; g].
Local Definition tensor f g := subst_tm tensor_map (args f g).

Definition tensor_map_path_context : Ctx K :=
  ctx_of [star; star; star; star; ob 0 2; ob 1 3; ob 0 2; ob 1 3;
    eqv (ob 0 2) (v 4) (v 6); eqv (ob 1 3) (v 5) (v 7)].
Local Definition first_generator := subst_tm tensor_map_generator (args (v 4) (v 5)).
Local Definition second_generator := subst_tm tensor_map_generator (args (v 6) (v 7)).
Local Definition beta := eqn L Q
  (comp L T (tensor_generator A B) Q (tensor (v 4) (v 5))) first_generator
  (subst_tm tensor_map_triangle (args (v 4) (v 5))).
Local Definition comparison := eqn L Q first_generator second_generator
  (subst_tm TensorFunctoriality.pair_comparison
    (subs [A; B; C; D; Q; v 4; v 6; v 5; v 7; tensor_generator C D; v 8; v 9])).
Local Definition path_args := subs [A; B; Q; second_generator; tensor (v 4) (v 5); pf (thn cell beta comparison)].
Definition tensor_map_path := subst_tm tensor_recognition path_args.
Theorem tensor_map_path_ok :
  ok_tm K bare_kernel tensor_map_path_context tensor_map_path
    (eqv (hom T Q) (tensor (v 4) (v 5)) (tensor (v 6) (v 7))).
Proof.
  assert (typed : ok_sub K bare_kernel tensor_map_path_context path_args tensor_recognition_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ tensor_recognition_ok).
Qed.

Definition tensor_map_inverse_context : Ctx K :=
  ctx_of [star; star; star; star; ob 0 2; ob 1 3; ob 2 0; ob 3 1;
    eqv (ob 0 0) (comp A C (v 4) A (v 6)) (unit_ star A);
    eqv (ob 1 1) (comp B D (v 5) B (v 7)) (unit_ star B)].
Local Definition forward := mp T Q (tensor (v 4) (v 5)).
Local Definition reverse := mp Q T (subst_tm tensor_map (subs [C; D; A; B; v 6; v 7])).
Local Definition factor_comp_left := comp A C (v 4) A (v 6).
Local Definition factor_comp_right := comp B D (v 5) B (v 7).
Local Definition composite_map := subst_tm tensor_map (subs [A; B; A; B; factor_comp_left; factor_comp_right]).
Local Definition identity_map := subst_tm tensor_map (subs [A; B; A; B; unit_ star A; unit_ star B]).
Local Definition comp_args := subs [A; B; C; D; A; B; v 4; v 5; v 6; v 7].
Local Definition composed := eqn T T (tm (cmp forward reverse)) composite_map
  (subst_tm tensor_map_composition comp_args).
Local Definition cmp_args := subs [A; B; A; B; factor_comp_left; factor_comp_right; unit_ star A; unit_ star B; v 8; v 9].
Local Definition compared := eqn T T composite_map identity_map
  (subst_tm tensor_map_path cmp_args).
Local Definition identity := eqn T T (unit_ star T) identity_map
  (subst_tm tensor_map_identity (subs [A; B])).

Definition tensor_map_inverse := pf (path cell composed [compared; turn cell identity]).
Theorem tensor_map_inverse_ok :
  ok_tm K bare_kernel tensor_map_inverse_context tensor_map_inverse
    (eqv (hom T T) (tm (cmp forward reverse)) (unit_ star T)).
Proof.
  assert (wf : ok_ctx K bare_kernel tensor_map_inverse_context).
  { apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (compose_args : ok_sub K bare_kernel tensor_map_inverse_context comp_args tensor_composition_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (compare_args : ok_sub K bare_kernel tensor_map_inverse_context cmp_args tensor_map_path_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (id_args : ok_sub K bare_kernel tensor_map_inverse_context (subs [A; B]) tensor_identity_context).
  { repeat constructor. }
  assert (compared_ok : good tensor_map_inverse_context compared).
  { exact (tm_subst K bare_kernel _ _ _ compare_args eq_refl _ _ tensor_map_path_ok). }
  assert (composed_ok : good tensor_map_inverse_context composed).
  { exact (tm_subst K bare_kernel _ _ _ compose_args eq_refl _ _ tensor_map_composition_ok). }
  assert (identity_ok : good tensor_map_inverse_context identity).
  { exact (tm_subst K bare_kernel _ _ _ id_args eq_refl _ _ tensor_map_identity_ok). }
  exact (good_thn _ wf _ _
    (good_thn _ wf _ _ composed_ok compared_ok eq_refl eq_refl eq_refl)
    (good_turn _ wf _ identity_ok) eq_refl eq_refl eq_refl).
Qed.
Print Assumptions tensor_map_path_ok.
Print Assumptions tensor_map_inverse_ok.

Definition tensor_equivalence_context :=
  extend (extend tensor_map_inverse_context
    (eqv (ob 2 2) (comp C A (v 6) C (v 4)) (unit_ star C)))
    (eqv (ob 3 3) (comp D B (v 7) D (v 5)) (unit_ star D)).
Local Abbreviation G := tensor_equivalence_context.
Local Definition reverse_args := subs [C; D; A; B; v 6; v 7; v 4; v 5; v 10; v 11].
Definition tensor_map_reverse_inverse := subst_tm tensor_map_inverse reverse_args.
Theorem tensor_map_reverse_inverse_ok :
  ok_tm K bare_kernel G tensor_map_reverse_inverse
    (eqv (hom Q Q) (tm (cmp reverse forward)) (unit_ star Q)).
Proof.
  assert (args : ok_sub K bare_kernel G reverse_args tensor_map_inverse_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ tensor_map_inverse_ok).
Qed.

Definition tensor_equivalence :=
  LastLifts.inverse_of cell T Q (tm forward) (tm reverse) tensor_map_reverse_inverse tensor_map_inverse.
Definition tensor_equivalence_arrow :=
  LastLifts.inverse_arrow cell T Q (tm forward) (tm reverse) tensor_map_reverse_inverse tensor_map_inverse.
Local Definition inverse_parameters : Ctx K :=
  ctx_of [star; star; ob 0 1; ob 1 0;
    eqv (ob 1 1) (comp (v 1) (v 0) (v 3) (v 1) (v 2)) (unit_ star (v 1));
    eqv (ob 0 0) (comp (v 0) (v 1) (v 2) (v 0) (v 3)) (unit_ star (v 0))].
Local Definition inverse := LastLifts.inverse_of cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5).
Local Definition arrow := LastLifts.inverse_arrow cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5).
Local Lemma inverse_parameters_ok :
  (ok_tm K bare_kernel inverse_parameters inverse (eqv star (v 0) (v 1)) *
   ok_tm K bare_kernel inverse_parameters arrow
     (eqv (ob 0 1) (arrow_of cell star (v 0) (v 1) inverse) (v 2)))%type.
Proof. split; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.
Theorem tensor_equivalence_ok :
  (ok_tm K bare_kernel G tensor_equivalence (eqv star T Q) *
   ok_tm K bare_kernel G tensor_equivalence_arrow
     (eqv (hom T Q) (arrow_of cell star T Q tensor_equivalence) (tm forward)))%type.
Proof.
  assert (args : ok_sub K bare_kernel G
    (subs [T; Q; tm forward; tm reverse; tensor_map_reverse_inverse; tensor_map_inverse])
    inverse_parameters).
  { apply ok_snoc.
    2: { assert (prefix : ok_sub K bare_kernel G (ids 10) tensor_map_inverse_context).
         { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
             (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
         pose proof (tm_subst K bare_kernel _ _ _ prefix eq_refl _ _ tensor_map_inverse_ok) as law.
         rewrite (proj1 (subst_ids 10)), (proj1 (proj2 (subst_ids 10))) in law.
         exact law. }
    apply ok_snoc; [|exact tensor_map_reverse_inverse_ok].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  destruct inverse_parameters_ok as [path law]. split.
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ path).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ law).
Qed.
Print Assumptions tensor_equivalence_ok.
