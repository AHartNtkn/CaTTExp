(* Relative truncation of a specified map, viewed as the merely-image
   signature of its penultimate diagonal. The resulting signature is over
   that diagonal's codomain. *)
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import MerelyImageFormation RelativeTruncation
  RelativeTruncationNegativeOne.
Import ListNotations.

Definition iterated_relative_image k X B p :=
  let '(Z, d) := diagonals k X B p in Im_sg X Z d.

Lemma diagonals_successor k X B p :
  diagonals (S k) X B p =
    let '(Z, d) := diagonals k X B p in
    (pull X X Z d d, diagonal X Z d).
Proof.
  revert B p. induction k as [|k IH]; intros B p.
  - reflexivity.
  - cbn [diagonals]. apply IH.
Qed.

Lemma positive_relative_truncation_rebase k X B p :
  trunc_over (S k) X B p =
    let '(Z, d) := diagonals k X B p in trunc_over 1 X Z d.
Proof.
  unfold trunc_over. rewrite diagonals_successor.
  destruct (diagonals k X B p). reflexivity.
Qed.

Theorem iterated_relative_image_substitution rho k X B p :
  sub_sg rho (iterated_relative_image k X B p) =
    iterated_relative_image k (sub rho X) (sub rho B) (sub rho p).
Proof.
  unfold iterated_relative_image.
  pose proof (iterated_diagonal_substitution rho k X B p) as action.
  destruct (diagonals k X B p) as [Z d]. rewrite action.
  apply im_signature_substitution.
Qed.

Theorem iterated_relative_image_formed Sigma Gamma k X B p :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  first_signature_over Sigma Gamma (entries (iterated_relative_image k X B p)).
Proof.
  intros checked X_type B_type p_type.
  pose proof (iterated_diagonal_typed Sigma Gamma k X B p checked X_type B_type p_type)
    as diagonal_type.
  unfold iterated_relative_image.
  destruct (diagonals k X B p) as [Z d]. destruct diagonal_type as [Z_type d_type].
  now apply im_signature_formed.
Qed.

Theorem positive_relative_truncation_iff_iterated_image Sigma Gamma k X B p :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  (exists s equations,
    derivable Sigma (j_tm Gamma s (fst (trunc_over (S k) X B p))) /\
    Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations
      (snd (trunc_over (S k) X B p) s)) <->
  (let '(_, d) := diagonals k X B p in
   exists i u h v, derivable Sigma (j_args Gamma [v;h;u;i;d;X]
       (sg_ctx (entries (iterated_relative_image k X B p))))).
Proof.
  intros checked X_type B_type p_type.
  pose proof (iterated_diagonal_typed Sigma Gamma k X B p checked X_type B_type p_type)
    as diagonal_type.
  rewrite positive_relative_truncation_rebase.
  unfold iterated_relative_image.
  destruct (diagonals k X B p) as [Z d]. destruct diagonal_type as [Z_type d_type].
  split.
  - intros (s & equations & s_type & equations_typed).
    destruct (negative_one_relative_raw_to_signature Sigma Gamma X Z d s equations
      checked X_type Z_type d_type s_type equations_typed) as (h & v & model).
    do 4 eexists. exact model.
  - intros (i & u & h & v & model).
    destruct (negative_one_signature_to_relative_raw Sigma Gamma X Z d i u h v
      checked model) as [s_type equations_typed].
    do 2 eexists. exact (conj s_type equations_typed).
Qed.
