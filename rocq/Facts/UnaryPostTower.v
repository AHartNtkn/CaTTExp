(* Unary cell types have a directed prefix and an equality suffix. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
Import ListNotations.

Definition directed_faces (fs : list (kind * tm * tm)) :=
  Forall (fun f => fst (fst f) = To) fs.

Definition equality_faces (fs : list (kind * tm * tm)) :=
  Forall (fun f => fst (fst f) = Eq) fs.

Definition unary_post_tower fs :=
  exists prefix suffix, fs = prefix ++ suffix /\ directed_faces prefix /\ equality_faces suffix.

Lemma unary_post_directed_tower fs : directed_faces fs -> unary_post_tower fs.
Proof. intro all. exists fs,[]. rewrite app_nil_r. repeat split; assumption || constructor. Qed.

Lemma unary_post_equality_tower fs : equality_faces fs -> unary_post_tower fs.
Proof. intro all. exists [],fs. repeat split; assumption || constructor. Qed.

Lemma unary_post_tower_snoc fs k x y :
  unary_post_tower (fs ++ [(k,x,y)]) ->
  unary_post_tower fs /\ (k = To -> directed_faces fs).
Proof.
  intros (prefix & suffix & layout & directed & equalities).
  destruct suffix as [|[[last l] r] suffix] using rev_ind.
  - rewrite app_nil_r in layout. rewrite <- layout in directed.
    unfold directed_faces in directed. apply Forall_app in directed as [lower _].
    split; [now apply unary_post_directed_tower|intros; exact lower].
  - rewrite app_assoc in layout.
    apply app_inj_tail in layout as [lower same]. injection same as <- _ _.
    unfold equality_faces in equalities. apply Forall_app in equalities as [earlier top].
    pose proof (Forall_inv top) as last_kind. cbn in last_kind. subst k.
    split.
    + exists prefix,suffix. now repeat split.
    + discriminate.
Qed.
