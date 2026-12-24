(* Descent along a covering base change, given a covering comparison source
   over the new base. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Subst Core.RelativeImage
  Core.CoverTriangles Core.ImageCoverDescent.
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
Local Abbreviation D := (v 5).
Local Abbreviation d := (v 6).
Local Abbreviation comparison := (v 7).
Local Definition P := pull st A B f R u.
Local Definition projection := p_down st A B f R u.
Local Definition image X Y p := relative_image st cell X Y p.
Local Definition image_projection X Y p := relative_image_projection st cell X Y p.
Local Definition law X Y p c :=
  eqv (hom (image X Y p) Y) (arrow_of cell star (image X Y p) Y c) (image_projection X Y p).
Local Definition triangle := eqv (hom D R) (comp D P comparison R projection) d.

Definition image_cover_descent_triangle_context : Ctx K :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; star; ob 5 3; hom D P; triangle;
    eqv star (image R B u) B; law R B u (v 9);
    eqv star (image D R d) R; law D R d (v 11)].
Local Abbreviation G := image_cover_descent_triangle_context.

Local Definition comparison_arguments :=
  subs [D; P; R; comparison; projection; d; v 8; v 11; v 12].
Local Lemma comparison_arguments_ok :
  ok_sub K bare_kernel G comparison_arguments covering_triangle_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Definition restricted_cover := subst_tm covering_triangle comparison_arguments.
Local Definition restricted_cover_arrow := subst_tm covering_triangle_arrow comparison_arguments.
Local Definition descent_prefix := subs [A; B; f; R; u; v 9; v 10].
Local Definition descent_arguments :=
  sub_extend (sub_extend descent_prefix restricted_cover) restricted_cover_arrow.

Local Lemma descent_arguments_ok :
  ok_sub K bare_kernel G descent_arguments image_cover_descent_context.
Proof.
  assert (scope : ctx_in covering_triangle_context = true) by (vm_compute; reflexivity).
  destruct covering_triangle_ok as [cover law].
  pose proof (tm_subst K bare_kernel _ _ _ comparison_arguments_ok scope _ _ cover) as restricted.
  pose proof (tm_subst K bare_kernel _ _ _ comparison_arguments_ok scope _ _ law) as arrow.
  apply ok_snoc; [|exact arrow].
  apply ok_snoc; [|exact restricted].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition image_cover_descent_triangle := subst_tm image_cover_descent descent_arguments.
Definition image_cover_descent_triangle_arrow := subst_tm image_cover_descent_arrow descent_arguments.

Theorem image_cover_descent_triangle_ok :
  (ok_tm K bare_kernel G image_cover_descent_triangle (eqv star (image A B f) B) *
   ok_tm K bare_kernel G image_cover_descent_triangle_arrow
     (law A B f image_cover_descent_triangle))%type.
Proof.
  assert (scope : ctx_in image_cover_descent_context = true) by (vm_compute; reflexivity).
  destruct image_cover_descent_ok as [cover arrow].
  split.
  - exact (tm_subst K bare_kernel _ _ _ descent_arguments_ok scope _ _ cover).
  - exact (tm_subst K bare_kernel _ _ _ descent_arguments_ok scope _ _ arrow).
Qed.

Print Assumptions image_cover_descent_triangle_ok.
