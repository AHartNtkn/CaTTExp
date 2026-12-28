From Stdlib Require Import Lists.List Lia.
From CaTTExp.FreeStructure Require Import Syntax GraySupport GraySupportFacts StrictCell StrictComplex StrictInterpret StrictFaces.
Import ListNotations.

Section Reach.
Context {K : Type} (G : Ctx K).
Definition face_step x y := In y (tuple_faces (cells G) x).

Inductive face_path : nat -> tuple -> tuple -> Prop :=
| empty_face_path : forall w, face_path 0 w w
| extend_face_path : forall n w v a, face_step w v -> face_path n v a -> face_path (S n) w a.

Lemma face_path_last n w a : face_path (S n) w a ->
  exists b, face_path n w b /\ face_step b a.
Proof.
  revert w a. induction n as [|n IH]; intros w a path.
  - inversion path as [|k w' v a' first rest]; subst.
    inversion rest; subst. exists w. split; [constructor|exact first].
  - inversion path as [|k w' v a' first rest]; subst.
    destruct (IH v a rest) as (b & prefix & final).
    exists b. split; [econstructor; eassumption|exact final].
Qed.

Lemma close_faces_paths fuel X a :
  In a (close_faces fuel (cells G) X) <->
  exists w steps, In w X /\ steps <= fuel /\ face_path steps w a.
Proof.
  revert X a. induction fuel as [|fuel IH]; intros X a.
  - simpl. split.
    + intros found. exists a, 0. split; [exact found|]. split; [lia|constructor].
    + intros (w & n & found & bound & path).
      assert (n = 0) by lia. subst n. inversion path. now subst.
  - cbn [close_faces]. rewrite IH. split.
    + intros (w & n & found & bound & path).
      rewrite dedup_in, in_app_iff in found.
      destruct found as [original|added].
      * exists w, n. repeat split; [exact original|lia|exact path].
      * apply in_flat_map in added as (v & original & step).
        exists v, (S n). repeat split; [exact original|lia|]. econstructor; eassumption.
    + intros (w & n & found & bound & path).
      destruct n as [|n].
      * exists w, 0. rewrite dedup_in, in_app_iff.
        repeat split; [now left|lia|exact path].
      * inversion path as [|k w' v a' first rest]; subst.
        exists v, n. rewrite dedup_in, in_app_iff.
        split; [right; apply in_flat_map; now exists w|]. split; [lia|exact rest].
Qed.

Theorem down_paths X a :
  In a (down G X) <->
  exists w steps, In w X /\ steps <= tensor_dim (homs G) /\ face_path steps w a.
Proof.
  unfold down. rewrite close_faces_paths. setoid_rewrite dedup_in. reflexivity.
Qed.

Lemma down_contains X a : In a X -> In a (down G X).
Proof. rewrite down_paths. intros found. exists a, 0. repeat split; auto using empty_face_path; lia. Qed.

End Reach.
