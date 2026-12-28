From Stdlib Require Import Lists.List.
From CaTTExp.FreeStructure Require Import Syntax Weakening GraySupport StrictCell StrictComplex StrictTensor
  StrictSigned StrictTensorMap StrictTensorRows.
Import ListNotations.

Section RowWeaken.
Context {K : Type} (D G : Ctx K).
Hypothesis extension : forall i A, lookup D i = Some A -> lookup G i = Some A.

Lemma interval_weakening x y w :
  composable D x y w ->
  composable G x y w /\ degree G w = degree D w /\
  (forall sign, tensor_boundary G sign w = tensor_boundary D sign w).
Proof.
  revert x y. induction w as [|v w IH]; intros x y comp; [now repeat split|].
  destruct comp as (mid & endpoints_v & comp).
  destruct (IH mid y comp) as (composes & graded & boundary).
  unfold variable_endpoints in endpoints_v.
  destruct (lookup D v) as [A|] eqn:type_v; [|discriminate].
  pose proof (extension v A type_v) as type_v'.
  cbn [composable degree tensor_boundary]. unfold variable_endpoints, hom_degree.
  rewrite type_v', type_v, graded.
  split; [now exists mid|]. split; [reflexivity|].
  intros sign. rewrite boundary. unfold coordinate_face. now rewrite type_v', type_v.
Qed.

Lemma tensor_basis_weakening x y n w :
  tensor_basis D x y n w -> tensor_basis G x y n w.
Proof.
  intros [comp grade]. destruct (interval_weakening x y w comp) as [comp' [grade' _]].
  now split; [exact comp'|rewrite grade'].
Qed.

Lemma linear_boundary_weakening x y X sign :
  Forall (composable D x y) X ->
  linear_boundary G sign X = linear_boundary D sign X.
Proof.
  intros comps. induction comps as [|w X comp comps IH]; [reflexivity|].
  unfold linear_boundary in *. cbn [flat_map].
  destruct (interval_weakening x y w comp) as [_ [_ boundary]].
  now rewrite boundary, IH.
Qed.

Lemma rows_weakening x y W :
  (forall sign n, Forall (tensor_basis D x y n) (W sign n)) ->
  cellular_rows D W ->
  (forall sign n, Forall (tensor_basis G x y n) (W sign n)) /\ cellular_rows G W.
Proof.
  intros basis_D [_ [zero next]].
  assert (basis_G : forall sign n, Forall (tensor_basis G x y n) (W sign n)).
  { intros sign n. eapply Forall_impl; [apply tensor_basis_weakening|apply basis_D]. }
  assert (boundary : forall sign n, signed_boundary G (W sign n) = signed_boundary D (W sign n)).
  { intros sign n. unfold signed_boundary.
    assert (all : Forall (composable D x y) (W sign n)).
    { eapply Forall_impl with (P := tensor_basis D x y n); [intros w data; exact (proj1 data)|apply basis_D]. }
    now rewrite !(linear_boundary_weakening x y (W sign n) _ all). }
  split; [exact basis_G|]. split.
  - intros sign n. eapply Forall_impl with (P := tensor_basis G x y n); [intros w data; exact (proj2 data)|apply basis_G].
  - split.
    + intros sign. now rewrite boundary.
    + intros sign n. now rewrite boundary.
Qed.

Theorem hom_path_weakening x y hs : hom_path D x y hs -> hom_path G x y hs.
Proof.
  induction 1 as [x|x mid y h hs basis units valid path IH]; [constructor|].
  destruct (rows_weakening x mid (hom_rows h) basis valid) as [basis_G valid_G].
  econstructor; eassumption.
Qed.

End RowWeaken.

Lemma valid_hom_weakening {K} (D G : Ctx K) :
  (forall i A, lookup D i = Some A -> lookup G i = Some A) ->
  forall x y h, valid_hom D x y h -> valid_hom G x y h.
Proof.
  intros prefix x y h [typed [units valid]].
  destruct (rows_weakening D G prefix x y _ typed valid) as [typed' valid'].
  now split; [exact typed'|].
Qed.
