(* Compare the two relative images by displayed inverse maps over the
   new base, under groupoid data for the original image. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.LastLifts Core.Subst Core.Equations
  Core.Desc Core.RelativeImage Core.UniverseImageBaseChange Core.UniverseImageRestriction
  Core.PullbackMonicMaps.
From CaTTExp Require Import Core.RelativeImageReverseCone Core.RelativeImageReverse Core.MonicComparisonEquivalence.
Import ListNotations.
Module Cone := RelativeImageReverseCone.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation G := relative_image_reverse_context.
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation W := restricted_original_image.
Local Abbreviation J := image_after_restriction.
Local Abbreviation p := projection_after_restriction.
Local Abbreviation q := restricted_original_projection.
Local Abbreviation I := original_image.
Local Abbreviation j := original_projection.
Local Definition restriction_args : Sub K := ids 5.
Local Lemma restriction_args_ok : ok_sub K bare_kernel G restriction_args image_restriction_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Definition relative_image_change_forward := subst_tm image_restriction_comparison restriction_args.
Definition relative_image_change_forward_triangle :=
  subst_tm image_restriction_comparison_over_base restriction_args.
Local Definition diagonal_args :=
  subs [I; v 1; j; R; u; relative_image_diagonal st cell (v 0) (v 1) (v 2);
    relative_image_diagonal_comparison st cell (v 0) (v 1) (v 2)].
Local Lemma diagonal_args_ok : ok_sub K bare_kernel G diagonal_args monic_base_change_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition inverse_triangle := eqn W R (comp W J relative_image_reverse R p) q relative_image_reverse_triangle.
Local Definition args_prefix :=
  subs [J; W; R; p; q; relative_image_change_forward; relative_image_reverse;
    relative_image_change_forward_triangle; pf (turn cell inverse_triangle)].
Local Definition compare_args :=
  sub_extend (sub_extend
    (sub_extend (sub_extend args_prefix (relative_image_diagonal st cell restriction R Cone.r))
      (relative_image_diagonal_comparison st cell restriction R Cone.r))
    (subst_tm monic_base_change_diagonal diagonal_args))
    (subst_tm monic_base_change_comparison diagonal_args).
Local Definition composition_context : Ctx K := ctx_of [star; star; star; ob 0 1; ob 1 2].
Local Lemma composition_ok : ok_tm K bare_kernel composition_context
  (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (ob 0 2).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma comparison_lhs_ok : ok_tm K bare_kernel G (lhs inverse_triangle) (hom W R).
Proof.
  assert (args : ok_sub K bare_kernel G (subs [W; J; R; relative_image_reverse; p]) composition_context).
  { apply ok_snoc.
    2: { change (ok_tm K bare_kernel G p (hom J R)).
         refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
    apply ok_snoc; [|exact (fst relative_image_reverse_ok)].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ composition_ok).
Qed.
Local Lemma prefix_ok : ok_sub K bare_kernel G args_prefix (Brep.take 9 monic_comparison_context).
Proof.
  apply ok_snoc.
  2: { let z := constr:(eqn (v 0) (v 1) (v 2) (v 3) (v 4)) in
       let D := constr:(ctx_of (Equations.cells (K := K))) in
       assert (typed : ok_tm K bare_kernel D (pf (turn cell z)) (eq_ty (turn cell z)))
         by (refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity);
       assert (args : ok_sub K bare_kernel G (subs [W; R; lhs inverse_triangle; rhs inverse_triangle; pf inverse_triangle]) D).
       - apply ok_snoc; [|exact (snd relative_image_reverse_ok)].
         apply ok_snoc.
         + apply ok_snoc; [|exact comparison_lhs_ok].
           change (ok_sub K bare_kernel G (subs [W; R]) (Brep.take 2 (ctx_of (Equations.cells (K := K))))).
           apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
             (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
         + change (ok_tm K bare_kernel G q (hom W R)).
           refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
       - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ typed). }
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ restriction_args_ok eq_refl _ _ image_restriction_comparison_over_base_ok)].
  apply ok_snoc; [|exact (fst relative_image_reverse_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ restriction_args_ok eq_refl _ _ image_restriction_comparison_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Module ImageMonicity.
Local Definition I := relative_image st cell (v 0) (v 1) (v 2).
Local Definition q := relative_image_projection st cell (v 0) (v 1) (v 2).
Local Definition D := pull st I (v 1) q I q.
Local Definition d := eqn D I (p_up st I (v 1) q I q) (p_down st I (v 1) q I q)
  (relative_image_diagonal st cell (v 0) (v 1) (v 2)).
Local Definition after := post_ cell d (mp I (v 1) q).
Definition context : Ctx K := ctx_of [star; star; ob 0 1].
Lemma diagonal_ok : ok_tm K bare_kernel context (pf d) (eq_ty d).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Lemma diagonal_law_ok : ok_tm K bare_kernel context
  (relative_image_diagonal_comparison st cell (v 0) (v 1) (v 2))
  (eqv (eq_ty after) (pf after) (p_cell st I (v 1) q I q)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End ImageMonicity.
Local Lemma new_image_args_ok :
  ok_sub K bare_kernel G (subs [restriction; R; Cone.r]) ImageMonicity.context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma compare_args_ok : ok_sub K bare_kernel G compare_args monic_comparison_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ diagonal_args_ok eq_refl _ _ (snd monic_base_change_ok))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ diagonal_args_ok eq_refl _ _ (fst monic_base_change_ok))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ new_image_args_ok eq_refl _ _
    ImageMonicity.diagonal_law_ok)].
  apply ok_snoc; [exact prefix_ok|].
  exact (tm_subst K bare_kernel _ _ _ new_image_args_ok eq_refl _ _ ImageMonicity.diagonal_ok).
Qed.
Definition relative_image_change_left := subst_tm monic_comparison_left compare_args.
Definition relative_image_change_right := subst_tm monic_comparison_right compare_args.
Theorem relative_image_change_of_base_ok :
  (ok_tm K bare_kernel G relative_image_change_forward (hom J W) *
   ok_tm K bare_kernel G relative_image_reverse (hom W J) *
   ok_tm K bare_kernel G relative_image_change_left
     (eqv (hom J J) (comp J W relative_image_change_forward J relative_image_reverse) (unit_ star J)) *
   ok_tm K bare_kernel G relative_image_change_right
     (eqv (hom W W) (comp W J relative_image_reverse W relative_image_change_forward) (unit_ star W)))%type.
Proof.
  destruct monic_comparison_equivalence_ok as [[[left right] _] _].
  repeat split.
  - exact (tm_subst K bare_kernel _ _ _ restriction_args_ok eq_refl _ _ image_restriction_comparison_ok).
  - exact (fst relative_image_reverse_ok).
  - exact (tm_subst K bare_kernel _ _ _ compare_args_ok eq_refl _ _ left).
  - exact (tm_subst K bare_kernel _ _ _ compare_args_ok eq_refl _ _ right).
Qed.
Print Assumptions relative_image_change_of_base_ok.

Definition relative_image_change_left_over_base :=
  subst_tm monic_comparison_left_over_base compare_args.
Definition relative_image_change_right_over_base :=
  subst_tm monic_comparison_right_over_base compare_args.
Definition relative_image_change_left_over_base_type :=
  subst_ty (eqv (eq_ty MonicComparisonEquivalence.pl) (pf MonicComparisonEquivalence.pl)
    (pf (MonicComparisonEquivalence.triangle MonicComparisonEquivalence.p MonicComparisonEquivalence.f
      MonicComparisonEquivalence.g MonicComparisonEquivalence.x MonicComparisonEquivalence.y))) compare_args.
Definition relative_image_change_right_over_base_type :=
  subst_ty (eqv (eq_ty MonicComparisonEquivalence.pr) (pf MonicComparisonEquivalence.pr)
    (pf (MonicComparisonEquivalence.triangle MonicComparisonEquivalence.q MonicComparisonEquivalence.g
      MonicComparisonEquivalence.f MonicComparisonEquivalence.y MonicComparisonEquivalence.x))) compare_args.
Theorem relative_image_change_projected_ok :
  (ok_tm K bare_kernel G relative_image_change_left_over_base relative_image_change_left_over_base_type *
   ok_tm K bare_kernel G relative_image_change_right_over_base relative_image_change_right_over_base_type)%type.
Proof.
  destruct monic_comparison_equivalence_ok as [[[_ _] left] right].
  split.
  - exact (tm_subst K bare_kernel _ _ _ compare_args_ok eq_refl _ _ left).
  - exact (tm_subst K bare_kernel _ _ _ compare_args_ok eq_refl _ _ right).
Qed.

Local Definition inverse_context :=
  ctx_of [star; star; ob 0 1; ob 1 0;
    eqv (ob 1 1) (comp (v 1) (v 0) (v 3) (v 1) (v 2)) (unit_ star (v 1));
    eqv (ob 0 0) (comp (v 0) (v 1) (v 2) (v 0) (v 3)) (unit_ star (v 0))].
Local Definition inverse := inverse_of cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5).
Local Definition inverse_arrow := LastLifts.inverse_arrow cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5).
Local Definition inverse_arrow_type := eqv (ob 0 1)
  (arrow_of cell star (v 0) (v 1) inverse) (v 2).
Local Lemma inverse_ok : ok_tm K bare_kernel inverse_context inverse (eqv star (v 0) (v 1)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma inverse_arrow_ok : ok_tm K bare_kernel inverse_context inverse_arrow inverse_arrow_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition inverse_args :=
  subs [J; W; relative_image_change_forward; relative_image_reverse;
    relative_image_change_right; relative_image_change_left].
Local Lemma inverse_args_ok : ok_sub K bare_kernel G inverse_args inverse_context.
Proof.
  destruct relative_image_change_of_base_ok as [[[f b] ll] rr].
  apply ok_snoc; [|exact ll].
  apply ok_snoc; [|exact rr].
  apply ok_snoc; [|exact b].
  apply ok_snoc; [|exact f].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Definition relative_image_change_path := subst_tm inverse inverse_args.
Definition relative_image_change_arrow := subst_tm inverse_arrow inverse_args.
Theorem relative_image_change_path_ok :
  (ok_tm K bare_kernel G relative_image_change_path (eqv star J W) *
   ok_tm K bare_kernel G relative_image_change_arrow
    (eqv (hom J W) (arrow_of cell star J W relative_image_change_path) relative_image_change_forward))%type.
Proof.
  split.
  - exact (tm_subst K bare_kernel _ _ _ inverse_args_ok eq_refl _ _ inverse_ok).
  - exact (tm_subst K bare_kernel _ _ _ inverse_args_ok eq_refl _ _ inverse_arrow_ok).
Qed.
Print Assumptions relative_image_change_projected_ok.
Print Assumptions relative_image_change_path_ok.
