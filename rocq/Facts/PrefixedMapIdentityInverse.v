(* Inverse data for the precomposition of a directed identity on a unary map. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ArrowReflexivityComparison ContractionReflexivity ContractionReflexivityTyping
  PlanarPostcompositionTyping Presupposition ResultTypeFormation UnaryPreIdentity
  EqualityPathTransport UnaryArrowTransport.
Import ListNotations.

Local Definition prefixed_identity_arrow_type g W U X q f :=
  let a := thenm W U X q f in cell To g (maps [W] X) a a.

Definition prefixed_map_identity_inverse g W U X q f :=
  refl (Hom (Some ([W],X)) g []) (thenm W U X q f).

Definition prefixed_map_identity_comparison g W U X q f :=
  let a := thenm W U X q f in let H := Hom (Some ([W],X)) g [] in
  let u := idt H a in let t := unary_prefixed_identity g W U X q f in
  let e := prefixed_map_identity_inverse g W U X q f in
  equality_path_rebase false g (prefixed_identity_arrow_type g W U X q f)
    (arrow_of H a a e) u t (arrow_reflexivity_comparison H a)
    (unary_prefixed_identity_comparison g W U X q f).

Theorem prefixed_map_identity_inverse_typed Sigma Gamma g W U X q f :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma q (maps [W] U)) ->
  derivable Sigma (j_tm Gamma f (maps [U] X)) ->
  let c := pre W q (idc (Cel (Hom (Some ([U],X)) g []) f)) in
  derivable Sigma (j_tm Gamma (prefixed_map_identity_inverse g W U X q f) (inverse1 g c)) /\
  derivable Sigma (j_tm Gamma (prefixed_map_identity_comparison g W U X q f)
    (inverse2 g c (prefixed_map_identity_inverse g W U X q f))).
Proof.
  intros checked gap Wt Ut Xt qt ft c.
  set (a := thenm W U X q f).
  set (H := Hom (Some ([W],X)) g []).
  set (T := cell To g (maps [W] X) a a).
  assert (arrow_shape : c = Cel (with_face H To a a) (unary_prefixed_identity g W U X q f)).
  { unfold c,H,a. destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
  assert (at_t : derivable Sigma (j_tm Gamma a (maps [W] X))).
  { apply planar_postcomposition_typed; try assumption. now constructor. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked at_t)) as A_t.
  pose proof (arrow_reflexivity_comparison_typed Sigma Gamma W X g [] a checked I gap A_t at_t) as refl_arrow.
  fold H a T in refl_arrow.
  pose proof (unary_prefixed_identity_comparison_typed Sigma Gamma g W U X q f gap Wt Ut Xt qt ft) as id_path.
  unfold unary_prefixed_identity_type in id_path. fold H a T in id_path.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked refl_arrow)) as shape0.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked id_path)) as shape1.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ shape0) as [from_t to_t].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ shape1) as [id_img_t _].
  rewrite arrow_shape.
  unfold prefixed_map_identity_inverse,prefixed_map_identity_comparison.
  cbv zeta. fold H a T.
  change (derivable Sigma (j_tm Gamma (refl H a) (cell Eq g (maps [W] X) a a)) /\
    derivable Sigma (j_tm Gamma
      (equality_path_rebase false g T (arrow_of H a a (refl H a)) (idt H a)
        (unary_prefixed_identity g W U X q f) (arrow_reflexivity_comparison H a)
        (unary_prefixed_identity_comparison g W U X q f))
      (cell Eq g T (arrow_of H a a (refl H a)) (unary_prefixed_identity g W U X q f)))).
  split.
  - change (refl H a) with (refl_at g (maps [W] X) a).
    apply (refl_at_typed Sigma Gamma g (maps [W] X) a a).
    apply reflexivity_cell_formation; try assumption. split; [discriminate|exact gap].
  - apply equality_path_rebase_typed; try assumption.
    + exact (Logic.proj2 (term_presupposition _ _ _ _ checked to_t)).
    + eapply derive; [apply r_side|constructor]. unfold T. split; [discriminate|reflexivity].
Qed.
