(* Relative images inherit groupoid data from the base. Their base-change
   comparison therefore needs groupoid data only on the original base. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.LastLifts Core.CarrierData Core.RelativeImage
  Core.RelativeImageReverseCone Core.RelativeImageReverse Core.RelativeImageChangeOfBase.
From CaTTExp Require Import Core.MonicGroupoid.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Definition X := v 0.
Local Definition B := v 1.
Local Definition f := v 2.
Local Definition I := original_image.
Local Definition J := image_after_restriction.
Local Definition W := restricted_original_image.
Definition relative_image_over_groupoid_context :=
  extend (extend image_restriction_context (datum_c st B)) (datum_r st cell B 5).
Local Abbreviation G := relative_image_over_groupoid_context.
Local Definition monic_args :=
  subs [I; B; original_projection; relative_image_diagonal st cell X B f;
    relative_image_diagonal_comparison st cell X B f; v 5; v 6].
Local Lemma monic_args_ok : ok_sub K bare_kernel G monic_args monic_groupoid_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Definition relative_image_groupoid_path := subst_tm monic_groupoid_datum monic_args.
Definition relative_image_groupoid_law := subst_tm monic_groupoid_datum_law monic_args.
Theorem relative_image_groupoid_ok :
  (ok_tm K bare_kernel G relative_image_groupoid_path (datum_c st I) *
   ok_tm K bare_kernel G relative_image_groupoid_law
     (eqv (arr (hom (cot st I) I) (end_a st I) (end_b st I))
       (arrow_of cell (hom (cot st I) I) (end_a st I) (end_b st I) relative_image_groupoid_path)
       (ucell st I)))%type.
Proof.
  destruct monic_groupoid_datum_ok as [d e]. split.
  - exact (tm_subst K bare_kernel _ _ _ monic_args_ok eq_refl _ _ d).
  - exact (tm_subst K bare_kernel _ _ _ monic_args_ok eq_refl _ _ e).
Qed.
Definition relative_image_over_groupoid_args :=
  sub_extend (sub_extend (ids 5) relative_image_groupoid_path) relative_image_groupoid_law.
Theorem relative_image_over_groupoid_args_ok :
  ok_sub K bare_kernel G relative_image_over_groupoid_args relative_image_reverse_context.
Proof.
  apply ok_snoc; [|exact (snd relative_image_groupoid_ok)].
  apply ok_snoc; [|exact (fst relative_image_groupoid_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Notation in_base t := (subst_tm t relative_image_over_groupoid_args).
Local Notation check t ty := (ok_tm K bare_kernel G t ty).
Definition relative_image_over_groupoid_forward := in_base relative_image_change_forward.
Definition relative_image_over_groupoid_reverse := in_base relative_image_reverse.
Definition relative_image_over_groupoid_left := in_base relative_image_change_left.
Definition relative_image_over_groupoid_right := in_base relative_image_change_right.
Definition relative_image_over_groupoid_path := in_base relative_image_change_path.
Definition relative_image_over_groupoid_arrow := in_base relative_image_change_arrow.
Local Abbreviation l := relative_image_over_groupoid_forward.
Local Abbreviation r := relative_image_over_groupoid_reverse.
Local Abbreviation e := relative_image_over_groupoid_path.
Theorem relative_image_over_groupoid_ok :
  (check l (hom J W) * check r (hom W J) *
   check relative_image_over_groupoid_left (eqv (hom J J) (comp J W l J r) (unit_ star J)) *
   check relative_image_over_groupoid_right (eqv (hom W W) (comp W J r W l) (unit_ star W)) *
   check e (eqv star J W) *
   check relative_image_over_groupoid_arrow (eqv (hom J W) (arrow_of cell star J W e) l))%type.
Proof.
  destruct relative_image_change_of_base_ok as [[[fwd rev] ll] rr].
  destruct relative_image_change_path_ok as [p a].
  repeat split.
  - exact (tm_subst K bare_kernel _ _ _ relative_image_over_groupoid_args_ok eq_refl _ _ fwd).
  - exact (tm_subst K bare_kernel _ _ _ relative_image_over_groupoid_args_ok eq_refl _ _ rev).
  - exact (tm_subst K bare_kernel _ _ _ relative_image_over_groupoid_args_ok eq_refl _ _ ll).
  - exact (tm_subst K bare_kernel _ _ _ relative_image_over_groupoid_args_ok eq_refl _ _ rr).
  - exact (tm_subst K bare_kernel _ _ _ relative_image_over_groupoid_args_ok eq_refl _ _ p).
  - exact (tm_subst K bare_kernel _ _ _ relative_image_over_groupoid_args_ok eq_refl _ _ a).
Qed.
Print Assumptions relative_image_groupoid_ok.
Print Assumptions relative_image_over_groupoid_ok.

Definition relative_image_over_groupoid_left_over_base := in_base relative_image_change_left_over_base.
Definition relative_image_over_groupoid_right_over_base := in_base relative_image_change_right_over_base.
Theorem relative_image_over_groupoid_projected_ok :
  (check relative_image_over_groupoid_left_over_base
     (subst_ty relative_image_change_left_over_base_type relative_image_over_groupoid_args) *
   check relative_image_over_groupoid_right_over_base
     (subst_ty relative_image_change_right_over_base_type relative_image_over_groupoid_args))%type.
Proof.
  destruct relative_image_change_projected_ok as [ll rr].
  split.
  - exact (tm_subst K bare_kernel _ _ _ relative_image_over_groupoid_args_ok eq_refl _ _ ll).
  - exact (tm_subst K bare_kernel _ _ _ relative_image_over_groupoid_args_ok eq_refl _ _ rr).
Qed.
Print Assumptions relative_image_over_groupoid_projected_ok.
