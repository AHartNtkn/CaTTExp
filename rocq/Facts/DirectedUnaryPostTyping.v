(* Type native postcomposition on a unary directed disk. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DirectedUnaryPostCoherence
  RenamingInduction RenamingSyntax SubstitutionJudgment ResultTypeFormation ReflexivityTemplate TermFormation RunSound TypedRenaming
  UnaryPostWhiskSyntax UnaryPostWhiskTyping UnaryPostTower MixedUnaryPostContext MixedUnaryPostCoherence.
Import ListNotations.

Theorem directed_unary_postcomposition_typed Sigma Gamma W X B g fs p t :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = To) fs ->
  fs <> [] ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  let H := Hom (Some ([W],X)) g fs in
  derivable Sigma (j_tm Gamma t (ty_of H)) ->
  let c := postc (Cel H t) B p in
  derivable Sigma (j_tm Gamma (term c) (ty_of (hom_of c))).
Proof.
  intros checked kinds.
  apply (unary_postcomposition_typed_with Sigma Gamma W X B g fs p t checked (unary_post_directed_tower fs kinds)).
  - intros F gap all. now apply unary_post_context_typed_with.
  - intros F gap all positive. now apply unary_post_coherent_with.
Qed.
