(* Coverhood passes through a factorization up to a displayed triangle. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.RelativeImage Core.UniverseCoverFactor
  Core.Equations.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation M := (v 1).
Local Abbreviation C := (v 2).
Local Abbreviation g := (mp A M (v 3)).
Local Abbreviation f := (mp M C (v 4)).
Local Abbreviation h := (v 5).
Local Definition triangle := eqn A C (tm (cmp g f)) h (v 6).
Local Definition I := relative_image st cell M C (tm f).
Local Definition projection := relative_image_projection st cell M C (tm f).
Local Definition intro := mp M I (relative_image_factor st cell M C (tm f)).
Local Definition incl := mp I C projection.
Local Definition J := relative_image st cell A C h.
Local Definition source_projection := relative_image_projection st cell A C h.

Definition covering_triangle_context : Ctx K :=
  ctx_of [star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty triangle; eqv star J C;
    eqv (hom J C) (arrow_of cell star J C (v 7)) source_projection].

Local Definition image_law :=
  eqn M C (tm (cmp intro incl)) (tm f)
    (relative_image_factor_comparison st cell M C (tm f)).
Local Definition image_triangle :=
  path cell (assoc cell g intro incl) [pre_ cell g image_law; triangle].
Local Definition covering_triangle_arguments :=
  subs [A; C; h; I; projection; tm (cmp g intro); pf image_triangle;
    relative_image_diagonal st cell M C (tm f);
    relative_image_diagonal_comparison st cell M C (tm f); v 7; v 8].

Local Lemma covering_triangle_arguments_ok :
  ok_sub K bare_kernel covering_triangle_context covering_triangle_arguments cover_test_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition covering_triangle := subst_tm cover_factor_inverse covering_triangle_arguments.
Definition covering_triangle_arrow := subst_tm cover_factor_inverse_arrow covering_triangle_arguments.

Theorem covering_triangle_ok :
  (ok_tm K bare_kernel covering_triangle_context covering_triangle (eqv star I C) *
   ok_tm K bare_kernel covering_triangle_context covering_triangle_arrow
     (eqv (hom I C) (arrow_of cell star I C covering_triangle) projection))%type.
Proof. exact (cover_factor_inverse_at _ _ covering_triangle_arguments_ok). Qed.

Print Assumptions covering_triangle_ok.
