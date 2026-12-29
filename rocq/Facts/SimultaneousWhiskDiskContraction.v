(* The contraction is the identity on the directed disk. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionIdentity ContractionReflexivityTyping SimultaneousWhiskCoherence SimultaneousWhiskDisk.
Import ListNotations.

Local Lemma directed_whisk_disk_types Xs Z g fs ps :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  Forall directed (whisk_disk_context ps (Hom (Some (Xs,Z)) g fs)).
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - intros _. rewrite whisk_disk_context_base.
    pose proof (SimultaneousWhiskCoherence.whisk_map_context_shapes (length Xs) ps) as shapes.
    eapply Forall_impl; [|exact shapes]. intros A [->|(Ns & W & ->)]; exact I.
  - intro directed. apply Forall_app in directed as [tail top].
    pose proof (Forall_inv top) as kind. cbn in kind. subst k.
    change (Hom (Some (Xs,Z)) g (fs ++ [(To,t,u)])) with
      (with_face (Hom (Some (Xs,Z)) g fs) To t u).
    rewrite whisk_disk_context_snoc. specialize (IH tail).
    pose proof (Forall_inv IH) as directed_A.
    unfold whisk_disk_context in directed_A.
    constructor; [|constructor; [|exact IH]].
    + cbn [directed]. split; [reflexivity|]. apply ContractionReflexivityTyping.reflexivity_directed_weaken. exact directed_A.
    + apply ContractionReflexivityTyping.reflexivity_directed_weaken. exact directed_A.
Qed.

Lemma directed_whisk_disk_contraction Xs Z g fs ps :
  length ps <= length Xs -> g <= length Xs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (Xs,Z)) g fs in
  let C := whisk_disk_context ps H in
  ct C (State var (seq 0 (length C))).
Proof.
  intros width gap kinds H C.
  assert (no_eq : Forall (fun A => ~ is_eq A) C).
  { eapply Forall_impl; [|exact (directed_whisk_disk_types Xs Z g fs ps kinds)].
    intros [|Xs' Q|[|] h A t u]; cbn [is_eq directed]; intuition discriminate. }
  apply (Logic.proj2 (equality_free_contraction _ _ no_eq)).
  split; [reflexivity|].
  destruct (simultaneous_whisk_directed_pasting Xs Z g fs ps width gap kinds)
    as (P & globe & formed & names).
  lazymatch type of formed with planar _ ?T => exists T end.
  exact (conj formed names).
Qed.
