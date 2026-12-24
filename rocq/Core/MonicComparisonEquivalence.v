(* Two monic maps which factor through each other over their base
   give an ordinary inverse pair. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Desc Core.MonicCancellation.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Definition L := v 0.
Local Definition R := v 1.
Local Definition B := v 2.
Local Definition p := mp L B (v 3).
Local Definition q := mp R B (v 4).
Local Definition f := mp L R (v 5).
Local Definition g := mp R L (v 6).
Local Definition x := eqn L B (tm p) (tm (cmp f q)) (v 7).
Local Definition y := eqn R B (tm q) (tm (cmp g p)) (v 8).
Local Definition diag h t :=
  let D := pull st (dom h) B (tm h) (dom h) (tm h) in
  eqn D (dom h) (p_up st (dom h) B (tm h) (dom h) (tm h))
    (p_down st (dom h) B (tm h) (dom h) (tm h)) t.
Local Definition diag_over h t :=
  let d := diag h t in
  let a := post_ cell d h in
  eqv (eq_ty a) (pf a) (p_cell st (dom h) B (tm h) (dom h) (tm h)).
Definition monic_comparison_context :=
  ctx_of [star; star; star; ob 0 2; ob 1 2; ob 0 1; ob 1 0; eq_ty x; eq_ty y;
    eq_ty (diag p (v 9)); diag_over p (v 9); eq_ty (diag q (v 11)); diag_over q (v 11)].
Local Abbreviation G := monic_comparison_context.
Local Definition triangle p f g x y :=
  path cell (assoc cell f g p) [pre_ cell f (turn cell y); turn cell x; turn cell (one_l cell p)].
Local Definition args p f g x y d c :=
  subs [dom p; B; tm p; dom p; tm (cmp f g); tm (id_ (dom p));
    pf (triangle p f g x y); d; c].
Local Definition left_args := args p f g x y (v 9) (v 10).
Local Definition right_args := args q g f y x (v 11) (v 12).
Local Lemma left_args_ok : ok_sub K bare_kernel G left_args monic_cancellation_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma right_args_ok : ok_sub K bare_kernel G right_args monic_cancellation_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Definition monic_comparison_left := subst_tm monic_cancellation_path left_args.
Definition monic_comparison_right := subst_tm monic_cancellation_path right_args.
Local Definition l := eqn L L (tm (cmp f g)) (tm (id_ L)) monic_comparison_left.
Local Definition r := eqn R R (tm (cmp g f)) (tm (id_ R)) monic_comparison_right.
Definition monic_comparison_left_over_base := subst_tm monic_cancellation_over_base left_args.
Definition monic_comparison_right_over_base := subst_tm monic_cancellation_over_base right_args.
Local Definition pl := post_ cell l p.
Local Definition pr := post_ cell r q.
Theorem monic_comparison_equivalence_ok :
  (ok_tm K bare_kernel G monic_comparison_left (eq_ty l) *
   ok_tm K bare_kernel G monic_comparison_right (eq_ty r) *
   ok_tm K bare_kernel G monic_comparison_left_over_base
    (eqv (eq_ty pl) (pf pl) (pf (triangle p f g x y))) *
   ok_tm K bare_kernel G monic_comparison_right_over_base
    (eqv (eq_ty pr) (pf pr) (pf (triangle q g f y x))))%type.
Proof.
  destruct (monic_cancellation_at _ _ left_args_ok) as [ll lp].
  destruct (monic_cancellation_at _ _ right_args_ok) as [rl rp].
  repeat split; assumption.
Qed.
Print Assumptions monic_comparison_equivalence_ok.
