(* The lower vertices of an input whisk contribute no boundary or degree. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CoherenceDomain NullaryWhiskCoherence ReflexivityDeclarations
  SimultaneousWhiskDisk.
Import ListNotations.

Local Lemma sum_degree_zero_children D Gs :
  sum (degree D) Gs = 0 -> Forall (fun G => degree D G = 0) Gs.
Proof.
  induction Gs as [|G Gs IH]; intro zero; [constructor|].
  change (degree D G + sum (degree D) Gs = 0) in zero.
  constructor; [lia|apply IH; lia].
Qed.

Lemma zero_degree_piece_boundary_and_gap D G :
  degree D G = 0 -> boundary D G = [] /\ forall g o, stands D g o G.
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested.
  - intros _. split; [reflexivity|exact (fun _ _ => I)].
  - change (levels (D c) + sum (degree D) Gs = 0 ->
      boundary D (GN c Gs) = [] /\ forall g o, stands D g o (GN c Gs)).
    intro zero.
    assert (head : levels (D c) = 0) by lia.
    assert (children : Forall (fun G => boundary D G = [] /\ forall g o, stands D g o G) Gs).
    { apply Forall_forall. intros G inside. apply (Logic.proj1 (Forall_forall _ _) IH G inside).
      pose proof (sum_degree_zero_children D Gs ltac:(lia)) as zeroes.
      exact (Logic.proj1 (Forall_forall _ _) zeroes G inside). }
    split.
    + rewrite boundary_with_empty_children.
      * destruct (D c) as [|Xs Z|k h A a b]; [reflexivity|reflexivity|discriminate].
      * eapply Forall_impl; [|exact children]. exact (fun _ facts => Logic.proj1 facts).
    + intros g o. cbn [stands]. split; [now left|].
      revert o. clear IH head zero.
      induction children as [|G Gs [_ formed] _ rest]; intro o; [exact I|].
      cbn beta iota zeta. split; [apply formed|apply rest].
Qed.

Lemma whisk_disk_top_boundary Xs Z g fs ps t u Gs :
  Forall (fun G => degree
    (tyat (whisk_disk_context ps (with_face (Hom (Some (Xs,Z)) g fs) To t u))) G = 0) Gs ->
  boundary (tyat (whisk_disk_context ps (with_face (Hom (Some (Xs,Z)) g fs) To t u))) (GN 0 Gs) =
  [(false, GN 1 Gs); (true, GN 2 Gs)].
Proof.
  intros zero. set (H := Hom (Some (Xs,Z)) g fs).
  fold H in zero |- *.
  set (K := with_face H To t u).
  fold K in zero |- *.
  set (D := tyat (whisk_disk_context ps K)) in *.
  assert (lookup : D 0 = cell To g (D 2) (var 2) (var 1)).
  { unfold D, K, H. rewrite whisk_disk_context_snoc.
    exact (Logic.proj2 (Logic.proj2 (reflexivity_ladder_lookup_snoc To g
      (whisk_disk_type ps H) (whisk_disk_argument_context ps H)))). }
  rewrite boundary_with_empty_children.
  2: { eapply Forall_impl; [|exact zero]. intros G deg.
       exact (Logic.proj1 (zero_degree_piece_boundary_and_gap D G deg)). }
  rewrite lookup. cbn [view faces gap_of]. rewrite rev_app_distr. cbn [rev app].
  assert (prefix : forall i, sum (degree D) (firstn i Gs) = 0).
  { induction zero as [|G Gs deg _ IH]; intros [|i]; try reflexivity.
    cbn [firstn sum fold_right]. change (degree D G + sum (degree D) (firstn i Gs) = 0).
    now rewrite deg, IH. }
  now rewrite prefix.
Qed.
