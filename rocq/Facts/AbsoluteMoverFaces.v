(* The explicit face list of a native directed cell. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsolutePositiveDelta AbsoluteParallelSyntax.
Import ListNotations.

Local Definition native_source_faces k s :=
  map (fun j => (To,at_ s (2*k-1-2*j),at_ s (2*k-2-2*j))) (seq 0 k).

Local Lemma native_source_face_kinds k s :
  Forall (fun f : kind*tm*tm => fst (fst f) = To) (native_source_faces k s).
Proof. unfold native_source_faces. apply Forall_map, Forall_forall. reflexivity. Qed.

Local Lemma native_source_apex k s :
  length s = 1+2*k -> at_ s (2*k) = last s (var 0).
Proof.
  intro width. unfold at_.
  transitivity (nth (2*k) s (var 0)); [now apply nth_indep; lia|].
  apply AbsolutePositiveDelta.nth_parallel_last. lia.
Qed.

Local Lemma native_source_type g k C s :
  length s = 1+2*k ->
  (absolute_parallel_first_ty g k C)[^s] =
  ty_of (Hom (Some ([last s (var 0)], C)) g (native_source_faces k s)).
Proof.
  intro width.
  rewrite AbsolutePositiveDelta.parallel_first_instance by exact width.
  rewrite native_source_apex by exact width. apply AbsolutePositiveDelta.directed_level_hom.
Qed.
