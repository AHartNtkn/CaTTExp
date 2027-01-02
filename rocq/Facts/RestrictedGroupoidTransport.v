(* Change the restricting map in the first field of the groupoid datum. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsolutePositiveDelta ContractionReflexivity ContractionReflexivityTyping
  EqualityPointElimination PlanarPostcompositionTyping PullbackFormation RenamingSound
  RenamingSyntax ResultTypeFormation SourceSubstitution TypedRenaming VerticalGroupoidDatum
  VerticalCellPullback DirectedCellModel.
Import ListNotations.

Definition restricted_groupoid_inverse_motive g k X W :=
  fst (restricted_groupoid_datum g k (wk 1 X) (wk 1 W) (var 0)).

Local Lemma restricted_groupoid_inverse_instance g k X W q :
  g <= 1 ->
  (restricted_groupoid_inverse_motive g k X W)[^ [q]] =
  fst (restricted_groupoid_datum g k X W q).
Proof.
  intro gap. unfold restricted_groupoid_inverse_motive.
  rewrite (Logic.proj1 (restricted_groupoid_datum_substitution
    (at_ [q]) g k (wk 1 X) (wk 1 W) (var 0) (var 0) gap)).
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Definition vertical_target_projection g k X B p :=
  gen (pull_sg (cell_object g (S k) X) (cell_object g k B) (cell_object g (S k) B)
    (cell_post_map g k X B p) (cell_degeneracy_map g k B)) 2.

Definition vertical_target_degeneracy g k X B p :=
  thenm (vertical_cell_pullback g k X B p) (cell_object g k B) (cell_object g (S k) B)
    (vertical_target_projection g k X B p) (cell_degeneracy_map g k B).

Definition vertical_target_post g k X B p :=
  thenm (vertical_cell_pullback g k X B p) (cell_object g (S k) X) (cell_object g (S k) B)
    (vertical_cell_projection g k X B p) (cell_post_map g k X B p).

Definition vertical_target_comparison g k X B p :=
  gen (pull_sg (cell_object g (S k) X) (cell_object g k B) (cell_object g (S k) B)
    (cell_post_map g k X B p) (cell_degeneracy_map g k B)) 3.

Theorem vertical_target_projection_and_comparison_typed Sigma Gamma g k X B p :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  let W := vertical_cell_pullback g k X B p in
  derivable Sigma (j_tm Gamma (vertical_target_projection g k X B p) (maps [W] (cell_object g k B))) /\
  derivable Sigma (j_tm Gamma (vertical_target_comparison g k X B p)
    (eqm W (cell_object g (S k) B) (vertical_target_post g k X B p)
      (vertical_target_degeneracy g k X B p))).
Proof.
  intros checked gap Xt Bt pt W.
  pose proof (cell_post_map_typed Sigma Gamma g k X B p checked gap Xt Bt pt) as P_type.
  pose proof (cell_degeneracy_map_typed Sigma Gamma g k B checked gap Bt) as D_type.
  pose proof (Logic.proj1 (universal_directed_face_types Sigma Gamma g k X checked gap Xt)) as U_type.
  pose proof (Logic.proj1 (universal_directed_face_types Sigma Gamma g k B checked gap Bt)) as Z_type.
  assert (V_type : derivable Sigma (j_tm Gamma (cell_object g k B) star)).
  { destruct k as [|k]; [exact Bt|].
    exact (Logic.proj1 (universal_directed_face_types Sigma Gamma g k B checked gap Bt)). }
  exact (pull_second_projection_and_cell_typed Sigma Gamma _ _ _ _ _
    checked U_type V_type Z_type P_type D_type).
Qed.
