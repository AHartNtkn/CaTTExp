(* Native unary posting applies to equality between parallel typed input cells. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution NamedTermSubstitution PostcompositionSubstitution
  UnaryPostWhiskSyntax UnaryPostWhiskTemplate UnaryPostWhiskTyping.
Import ListNotations.

Definition unary_post_equality B p H l r c :=
  term (postc (Cel (with_face H Eq l r) c) B p).

Lemma unary_post_equality_typed Sigma Gamma W X B g fs p l r c :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  let H := Hom (Some ([W],X)) g fs in
  derivable Sigma (j_tm Gamma c (ty_of (with_face H Eq l r))) ->
  derivable Sigma (j_tm Gamma (unary_post_equality B p H l r c)
    (cell Eq (unary_post_gap H) (ty_of (unary_post_result_hom B p H))
      (term (postc (Cel H l) B p)) (term (postc (Cel H r) B p)))).
Proof.
  intros checked all W_type X_type B_type p_type H c_type.
  set (F := with_face H Eq l r).
  assert (has_faces : faces F <> []).
  { unfold F,H. destruct fs; discriminate. }
  assert (all_faces : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (faces F)).
  { unfold F,H. change (Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (fs ++ [(Eq,l,r)])). apply Forall_app.
    split; [exact all|repeat constructor]. }
  pose proof (unary_equality_postcomposition_typed Sigma Gamma W X B g (faces F) p c
    checked all_faces has_faces W_type X_type B_type p_type c_type) as actual.
  change (derivable Sigma (j_tm Gamma (term (postc (Cel F c) B p)) (ty_of (hom_of (postc (Cel F c) B p))))) in actual.
  rewrite unary_post_whisk_hom in actual by exact has_faces.
  unfold F in actual. now rewrite unary_post_result_type_snoc in actual.
Qed.
