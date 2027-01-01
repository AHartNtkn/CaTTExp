(* Normalize a readback of reversed paths by its value at reflexivity. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EqualityPathTransport EqualityPointElimination
  EqualityTelescopeFormation Presupposition RenamingInduction RenamingSound RenamingSyntax
  ResultTypeFormation SourceSubstitution TypedRenaming.
Import ListNotations.

Section Adjust.
Context (g : nat) (A : ty) (x R : tm).
Local Definition point_frame := [eq_point_type true g A x;A].
Local Definition readback y h := R[! [h;y]].
Local Definition base := R[! eq_point_data g A x].
Definition adjusted_readback y h := equality_path_rebase false g A x x y base (readback y h).
Local Definition motive :=
  eqT (cell Eq g (wk_ty 2 A) (wk 2 x) (var 1))
    (equality_path_rebase false g (wk_ty 2 A) (wk 2 x) (wk 2 x) (var 1) (wk 2 base) R)
    (var 0).
Local Definition center := equality_path_rebase_same g A x x base.
Definition adjusted_readback_agreement y h :=
  con (ordinary_motive (ePt true g A x)) motive center [h;y].

Local Lemma motive_at y h :
  motive[^ [h;y]] = eqT (cell Eq g A x y) (adjusted_readback y h) h.
Proof.
  unfold motive, adjusted_readback, readback.
  assert (drop : (wk_ty 2 A)[^ [h;y]] = A).
  { unfold wk_ty. rewrite ren_ty_as_sub. transitivity (sub_ty var A).
    - apply sub_ty_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [h;y] (var i)).
    - apply sub_ty_identity. intros i; reflexivity. }
  assert (cell_action : forall u v,
    (cell Eq g (wk_ty 2 A) u v)[^ [h;y]] =
    cell Eq g ((wk_ty 2 A)[^ [h;y]]) (u[! [h;y]]) (v[! [h;y]])) by reflexivity.
  rewrite subst_eqT, equality_path_rebase_substitution, cell_action, !drop.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [h;y]).
Qed.

Theorem adjusted_readback_agreement_typed Sigma Gamma y h :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma h (cell Eq g A x y)) ->
  derivable Sigma (j_tm Gamma base (cell Eq g A x x)) ->
  derivable Sigma (j_tm (point_frame ++ Gamma) R (cell Eq g (wk_ty 2 A) (var 1) (wk 2 x))) ->
  derivable Sigma (j_tm Gamma (adjusted_readback_agreement y h)
    (eqT (cell Eq g A x y) (adjusted_readback y h) h)).
Proof.
  intros checked At xt gap yt ht bt Rt.
  pose proof (equality_point_argument_action Sigma Gamma true g A x y h
    checked At xt gap yt ht) as [frame _].
  change (derivable Sigma (j_ctx (point_frame ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ point_frame _ _ checked frame xt) as xt'.
  pose proof (weaken_typed_term_aligned _ _ point_frame _ _ checked frame bt) as bt'.
  pose proof (variable_derivable Sigma (point_frame ++ Gamma) 1 A frame eq_refl) as yt'.
  pose proof (variable_derivable Sigma (point_frame ++ Gamma) 0 (eq_point_type true g A x) frame eq_refl) as ht'.
  cbn [point_frame length] in xt',bt'.
  change (derivable Sigma (j_tm (point_frame ++ Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 x)) (var 1)))) in ht'.
  rewrite wk_ty_plus,wk_add in ht'.
  assert (shift : wk_ty 2 (cell Eq g A x x) = cell Eq g (wk_ty 2 A) (wk 2 x) (wk 2 x)).
  { unfold wk_ty. rewrite !ren_ty_as_sub.
    change (cell Eq g (sub_ty (fun i => var (2+i)) A) (sub (fun i => var (2+i)) x) (sub (fun i => var (2+i)) x) =
      cell Eq g (sub_ty (fun i => var (2+i)) A) (wk 2 x) (wk 2 x)).
    now rewrite <- !wk_as_sub. }
  rewrite shift in bt'.
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 2 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty.
    apply rename_gap. now apply derivable_side_holds in gap. }
  assert (At' : derivable Sigma (j_ty (point_frame ++ Gamma) (wk_ty 2 A))).
  { exact (Logic.proj2 (term_presupposition _ _ _ _ checked yt')). }
  pose proof (equality_path_rebase_typed Sigma (point_frame ++ Gamma) false g (wk_ty 2 A)
    (wk 2 x) (wk 2 x) (var 1) (wk 2 base) R checked At' gap' xt' xt' yt' bt' Rt) as adjusted.
  assert (motive_type : derivable Sigma (j_ty (point_frame ++ Gamma) motive)).
  { unfold motive. apply equality_type_formation_at_last_gap.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked adjusted)).
    - exact adjusted.
    - exact ht'. }
  assert (guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (center_type : derivable Sigma (j_tm Gamma center (motive[^ eq_point_data g A x]))).
  { unfold eq_point_data. rewrite motive_at. unfold center,adjusted_readback,readback.
    exact (equality_path_rebase_same_typed g A x Sigma Gamma x base checked At gap xt xt bt). }
  unfold adjusted_readback_agreement. rewrite <- motive_at.
  exact (equality_point_elimination_typed Sigma Gamma true g A x y h motive center
    At xt gap motive_type guard center_type yt ht).
Qed.
End Adjust.
