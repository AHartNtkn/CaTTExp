(* Ambient substitution past the protected entries of (mor). *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import RenamingSyntax SourceMap SourceSubstitution.
Import ListNotations.

Lemma over_ctx_ambient_substitution k f t :
  over_ctx k t -> over_ctx k (sub (up_sub k f) t).
Proof.
  intros [u <-]. exists (sub f u). symmetry. apply sub_wk_ambient.
Qed.

Lemma recorded_ambient_substitution f P t r :
  recorded (entries P) t r ->
  recorded (entries (sub_sg f P)) (sub (up_sub (sg_size P) f) t) r.
Proof.
  destruct P as [d es]. destruct r as [r|].
  - intros [bound [u <-]].
    cbn [recorded entries] in bound |- *.
    rewrite substituted_signature_length. split; [exact bound|].
    rewrite firstn_substituted_signature_measure by apply entry_size_tr.
    set (cutoff := length es - r).
    exists (sub (up_sub (total entry_size (skipn cutoff es)) f) u).
    unfold sg_size. cbn [entries].
    rewrite <- (total_split entry_size cutoff es).
    symmetry. apply sub_wk_across.
  - change (over_ctx (sg_size (Sg d es)) t ->
      over_ctx (sg_size (sub_sg f (Sg d es))) (sub (up_sub (sg_size (Sg d es)) f) t)).
    rewrite substituted_signature_entry_size. apply over_ctx_ambient_substitution.
Qed.

Local Lemma dummies_substitution n f d es :
  entries (sub_sg f (Sg d (dummies n ++ es))) =
  dummies n ++ entries (sub_sg f (Sg d es)).
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (field star [] :: entries (sub_sg f (Sg d (dummies n ++ es))) =
    field star [] :: (dummies n ++ entries (sub_sg f (Sg d es)))).
  now rewrite IH.
Qed.

Local Lemma dummies_entry_size n es :
  total entry_size (dummies n ++ es) = n + total entry_size es.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (S (total entry_size (dummies n ++ es)) = S (n + total entry_size es)).
  now rewrite IH.
Qed.

Local Lemma naturality_entries_width P :
  total entry_size (dummies (sg_mor P) ++ entries P) = sg_mor P + sg_size P.
Proof. apply dummies_entry_size. Qed.

Local Lemma substituted_naturality_entries f P :
  dummies (sg_mor (sub_sg f P)) ++ entries (sub_sg f P) =
    entries (sub_sg f (Sg (dir_of P) (dummies (sg_mor P) ++ entries P))).
Proof.
  rewrite substituted_signature_mor_size, dummies_substitution.
  now destruct P.
Qed.

Local Lemma substituted_map_base f C :
  of_maps C ->
  of_maps (sub_ty f C) /\
  base_type (sub_ty f C) = (sub_args f (fst (base_type C)), sub f (snd (base_type C))).
Proof.
  induction C as [|Xs Z|k g C IH t u].
  - contradiction.
  - intros _. now split.
  - exact IH.
Qed.

Local Lemma equality_cells_substitution f C :
  only_eq C -> of_maps C /\ only_eq (sub_ty f C).
Proof.
  induction C as [|Xs Z|[|] g C IH t u]; try contradiction.
  - now split.
  - exact IH.
Qed.
