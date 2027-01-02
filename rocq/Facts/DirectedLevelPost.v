(* Record the posted boundaries of a directed unary ladder. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsolutePositiveDelta ConeSubstitution DirectedUnaryPostTyping PostcompositionSubstitution
  PlanarPostcompositionTyping UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.

Definition directed_level_hom g k W X ends :=
  Hom (Some ([W],X)) g (map (fun j => (To,fst (ends j),snd (ends j))) (seq 0 k)).

Definition directed_level_post g k W X B (ends : nat -> tm * tm) p t :=
  postc (Cel (directed_level_hom g k W X ends) t) B p.

Definition directed_level_post_ends g W X B ends p i :=
  (term (directed_level_post g i W X B ends p (fst (ends i))),
   term (directed_level_post g i W X B ends p (snd (ends i)))).

Local Lemma directed_level_hom_snoc g k W X ends :
  directed_level_hom g (S k) W X ends =
  with_face (directed_level_hom g k W X ends) To (fst (ends k)) (snd (ends k)).
Proof.
  unfold directed_level_hom,with_face. cbn [base_of gap_of faces].
  rewrite seq_S,map_app. reflexivity.
Qed.

Lemma directed_level_post_shape g k W X B ends p t :
  g <= 1 ->
  ty_of (hom_of (directed_level_post g k W X B ends p t)) =
  level_ty g k W B (directed_level_post_ends g W X B ends p).
Proof.
  intros gap. revert t. induction k as [|k IH]; intro t; [reflexivity|].
  unfold directed_level_post at 1.
  rewrite directed_level_hom_snoc.
  rewrite unary_post_whisk_hom by
    (cbn [with_face faces]; intro empty; apply app_eq_nil in empty as [_ impossible]; discriminate).
  rewrite unary_post_result_type_snoc.
  assert (gap_preserved : unary_post_gap (directed_level_hom g k W X ends) = g).
  { unfold unary_post_gap,directed_level_hom. change (length (firstn g [W]) = g).
    rewrite length_firstn. now apply Nat.min_l. }
  rewrite gap_preserved. cbn [level_ty].
  assert (lower : ty_of (unary_post_result_hom B p (directed_level_hom g k W X ends)) =
    level_ty g k W B (directed_level_post_ends g W X B ends p)).
  { destruct k as [|k]; [reflexivity|].
    specialize (IH t). unfold directed_level_post in IH.
    rewrite unary_post_whisk_hom in IH by (unfold directed_level_hom; discriminate).
    exact IH. }
  now rewrite lower.
Qed.

Theorem directed_level_post_typed Sigma Gamma g k W X B ends p t :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  derivable Sigma (j_tm Gamma t (level_ty g k W X ends)) ->
  derivable Sigma (j_tm Gamma (term (directed_level_post g k W X B ends p t))
    (level_ty g k W B (directed_level_post_ends g W X B ends p))).
Proof.
  intros checked gap Wt Xt Bt pt typed.
  destruct k as [|k].
  - change (derivable Sigma (j_tm Gamma (term (postc (map_cel [W] X t) B p)) (maps [W] B))).
    apply planar_postcomposition_typed; try assumption. now constructor.
  - rewrite <- (directed_level_post_shape g (S k) W X B ends p t gap).
    unfold directed_level_post, directed_level_hom.
    apply directed_unary_postcomposition_typed; try assumption.
    + apply Forall_map, Forall_forall. intros; reflexivity.
    + discriminate.
    + rewrite <- AbsolutePositiveDelta.directed_level_hom. exact typed.
Qed.

Definition substitute_level_ends rho (ends : nat -> tm * tm) i :=
  (sub rho (fst (ends i)),sub rho (snd (ends i))).

Lemma directed_level_hom_substitution rho g k W X ends :
  sub_hom rho (directed_level_hom g k W X ends) =
  directed_level_hom g k (sub rho W) (sub rho X) (substitute_level_ends rho ends).
Proof.
  unfold directed_level_hom,sub_hom. cbn [base_of gap_of faces].
  rewrite map_map. reflexivity.
Qed.

Lemma directed_level_post_substitution rho g k W X B ends p t :
  sub_cel rho (directed_level_post g k W X B ends p t) =
  directed_level_post g k (sub rho W) (sub rho X) (sub rho B)
    (substitute_level_ends rho ends) (sub rho p) (sub rho t).
Proof.
  unfold directed_level_post.
  rewrite postc_substitution by discriminate.
  now rewrite directed_level_hom_substitution.
Qed.

Lemma directed_level_post_ends_substitution rho g W X B ends p i :
  substitute_level_ends rho (directed_level_post_ends g W X B ends p) i =
  directed_level_post_ends g (sub rho W) (sub rho X) (sub rho B)
    (substitute_level_ends rho ends) (sub rho p) i.
Proof.
  unfold substitute_level_ends,directed_level_post_ends. cbn [fst snd].
  change (sub rho (term (directed_level_post g i W X B ends p (fst (ends i))))) with
    (term (sub_cel rho (directed_level_post g i W X B ends p (fst (ends i))))).
  change (sub rho (term (directed_level_post g i W X B ends p (snd (ends i))))) with
    (term (sub_cel rho (directed_level_post g i W X B ends p (snd (ends i))))).
  now rewrite !directed_level_post_substitution.
Qed.

Lemma directed_level_post_ext g k W X B left right p t :
  (forall i, i < k -> left i = right i) ->
  directed_level_post g k W X B left p t = directed_level_post g k W X B right p t.
Proof.
  intros same. unfold directed_level_post,directed_level_hom.
  f_equal. f_equal. f_equal. apply map_ext_in.
  intros i member. apply in_seq in member. now rewrite same by lia.
Qed.
