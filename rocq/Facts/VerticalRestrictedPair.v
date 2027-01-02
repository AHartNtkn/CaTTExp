(* Transport the degeneracy pair to the target route of the vertical pullback. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import DirectedCellModel PlanarPostcompositionTyping
  RestrictedGroupoidPairTransport RestrictedGroupoidTransport VerticalCellPullback VerticalDegeneracyPair
  VerticalGroupoidDatum.
Import ListNotations.

Definition vertical_restricted_pair g k X B p :=
  let W := vertical_cell_pullback g k X B p in
  let q := vertical_target_projection g k X B p in
  let '(e,r) := vertical_degeneracy_inverse_pair g k B W q in
  restricted_groupoid_transport_pair false g k B W
    (vertical_target_degeneracy g k X B p) (vertical_target_post g k X B p)
    (vertical_target_comparison g k X B p) e r.

Theorem vertical_restricted_pair_typed Sigma Gamma g k X B p :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  let W := vertical_cell_pullback g k X B p in
  let '(f,s) := vertical_restricted_pair g k X B p in
  let datum := restricted_groupoid_datum g k B W (vertical_target_post g k X B p) in
  derivable Sigma (j_tm Gamma f (fst datum)) /\
  derivable Sigma (j_tm Gamma s (snd datum f)).
Proof.
  intros checked gap Xt Bt pt W.
  pose proof (vertical_cell_pullback_typed Sigma Gamma g k X B p checked gap Xt Bt pt) as Wt.
  pose proof (vertical_cell_projection_typed Sigma Gamma g k X B p checked gap Xt Bt pt) as pi1.
  pose proof (Logic.proj1 (universal_directed_face_types Sigma Gamma g k X checked gap Xt)) as Ut.
  pose proof (Logic.proj1 (universal_directed_face_types Sigma Gamma g k B checked gap Bt)) as Vt.
  destruct (vertical_target_projection_and_comparison_typed Sigma Gamma g k X B p checked gap Xt Bt pt)
    as [pi2 comparison].
  assert (source_base : derivable Sigma (j_tm Gamma (cell_object g k B) star)).
  { destruct k as [|k]; [exact Bt|].
    exact (Logic.proj1 (universal_directed_face_types Sigma Gamma g k B checked gap Bt)). }
  assert (degenerate_t : derivable Sigma (j_tm Gamma (vertical_target_degeneracy g k X B p)
    (maps [W] (cell_object g (S k) B)))).
  { unfold vertical_target_degeneracy. apply planar_postcomposition_typed; try assumption.
    - now constructor.
    - now apply cell_degeneracy_map_typed. }
  assert (post_t : derivable Sigma (j_tm Gamma (vertical_target_post g k X B p)
    (maps [W] (cell_object g (S k) B)))).
  { unfold vertical_target_post. apply planar_postcomposition_typed; try assumption.
    - now constructor.
    - now apply cell_post_map_typed. }
  unfold vertical_restricted_pair. cbv zeta. fold W.
  pose proof (vertical_degeneracy_inverse_pair_typed Sigma Gamma g k B W (vertical_target_projection g k X B p)
    checked gap Bt Wt pi2) as seed.
  destruct (vertical_degeneracy_inverse_pair g k B W (vertical_target_projection g k X B p)) as [e r].
  destruct seed as [et rt].
  exact (restricted_groupoid_transport_pair_typed Sigma Gamma false g k B W _ _ _ e r
    checked gap Bt Wt degenerate_t post_t comparison et rt).
Qed.
