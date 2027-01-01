(* Assemble the comparison over the base from the two computation cells
   of a unary projected pair. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DiagonalComparedFields EqualityDifferenceReadback
  EqualityPathTransport EqualityPointElimination EqualityTargetTransportLaws EqualityTelescopeFormation PrescribedComparisonCenter.
From CaTTExp.Facts Require Import
  PrescribedOverTransport Presupposition RelativeTruncationComparisonStep ResultTypeFormation SquareResultCongruence
  UnaryPostCongruence UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque postc.

Section Center.
Context (W X B p : tm) (fs : list (kind * tm * tm)) (l r prescribed e f re rf beta gamma : tm).
Local Definition S := Hom (Some ([W],X)) 1 fs.
Local Definition H := with_face S Eq l r.
Local Definition A0 := ty_of S.
Local Definition A := cell Eq 1 A0 l r.
Local Definition B0 := ty_of (unary_post_result_hom B p S).
Local Definition L := term (postc (Cel S l) B p).
Local Definition R := term (postc (Cel S r) B p).
Local Definition Q := cell Eq 1 B0 L R.
Local Definition F := UnaryPostCongruence.F W X B p (fs ++ [(Eq,l,r)]).
Local Definition image t := term (postc (Cel H t) B p).
Local Definition Qe := cell Eq 1 Q (image e) prescribed.
Local Definition Qf := cell Eq 1 Q (image f) prescribed.
Local Definition family :=
  cell Eq 1 (wk_ty 1 Q) F (wk 1 prescribed).
Local Definition transported :=
  equality_point_transport false 1 A f e beta family rf.
Local Definition posted := term (postc (Cel (with_face H Eq e f) beta) B p).
Local Definition ap := square_result_congruence 1 A Q F e f beta.
Local Definition ap_move := target_transport 1 Q (image e) (image f) prescribed ap rf.
Local Definition native_move := target_transport 1 Q (image e) (image f) prescribed posted rf.

Local Definition native_action :=
  unary_post_congruence W X B p (fs ++ [(Eq,l,r)]) e f beta.
Local Definition transport_agreement :=
  prescribed_over_transport_agrees false 1 A0 B0 l r L R F f prescribed rf e beta.
Local Definition move_change :=
  target_transport_path_change 1 Q (image e) (image f) prescribed rf posted ap native_action.
Definition unary_compared_over_transport :=
  equality_path_rebase false 1 Qe transported ap_move native_move transport_agreement move_change.

Theorem unary_compared_over_transport_typed Sigma Gamma :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma prescribed Q) ->
  derivable Sigma (j_tm Gamma e A) ->
  derivable Sigma (j_tm Gamma f A) ->
  derivable Sigma (j_tm Gamma re Qe) ->
  derivable Sigma (j_tm Gamma rf Qf) ->
  derivable Sigma (j_tm Gamma beta (cell Eq 1 A e f)) ->
  derivable Sigma (j_tm Gamma posted (cell Eq 1 Q (image e) (image f))) /\
  derivable Sigma (j_tm Gamma unary_compared_over_transport (eqT Qe transported native_move)).
Proof.
  intros checked equalities Wt Xt Bt pt prescribed_t et ft ret rft bt.
  assert (all : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (fs ++ [(Eq,l,r)])).
  { apply Forall_app. split; [exact equalities|repeat constructor]. }
  assert (positive : fs ++ [(Eq,l,r)] <> []) by (destruct fs; discriminate).
  assert (source_shape : ty_of H = A) by (unfold H,A,A0; apply ReflexivityTemplate.reflexivity_type_add_face).
  assert (posted_shape : ty_of (unary_post_result_hom B p H) = Q)
    by (unfold H,Q,B0,L,R; rewrite unary_post_result_type_snoc; reflexivity).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked et)) as A_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked prescribed_t)) as Q_type.
  pose proof (unary_post_body_typed W X B p (fs ++ [(Eq,l,r)]) Sigma Gamma
    checked all positive Wt Xt Bt pt) as body_type.
  change (derivable Sigma (j_ty Gamma (ty_of H)) ->
    derivable Sigma (j_tm (ty_of H :: Gamma) F (wk_ty 1 (ty_of (unary_post_result_hom B p H))))) in body_type.
  rewrite source_shape, posted_shape in body_type.
  specialize (body_type A_type).
  assert (rft' : derivable Sigma (j_tm Gamma rf (PrescribedOverTransport.fibre 1 B0 L R F prescribed f))).
  { unfold PrescribedOverTransport.fibre, PrescribedOverTransport.image, F.
    rewrite UnaryPostCongruence.body_at. exact rft. }
  pose proof (prescribed_over_transport_agrees_typed false 1 A0 B0 l r L R F f prescribed rf Sigma Gamma
    checked A_type Q_type ft prescribed_t body_type rft' e beta et bt) as agree.
  unfold prescribed_over_transport_type, PrescribedOverTransport.fibre, PrescribedOverTransport.moved,
    PrescribedOverTransport.target, PrescribedOverTransport.posted, PrescribedOverTransport.family,
    PrescribedOverTransport.image in agree.
  unfold F, PrescribedOverTransport.image in agree. rewrite (UnaryPostCongruence.body_at W X B p (fs ++ [(Eq,l,r)]) e),
    (UnaryPostCongruence.body_at W X B p (fs ++ [(Eq,l,r)]) f) in agree.
  fold A Q image transported ap in agree.
  assert (et' : derivable Sigma (j_tm Gamma e (ty_of H))) by now rewrite source_shape.
  assert (ft' : derivable Sigma (j_tm Gamma f (ty_of H))) by now rewrite source_shape.
  assert (bt' : derivable Sigma (j_tm Gamma beta (cell Eq 1 (ty_of H) e f))) by now rewrite source_shape.
  pose proof (unary_post_congruence_typed W X B p (fs ++ [(Eq,l,r)]) e Sigma Gamma
    f beta checked all positive Wt Xt Bt pt et' ft' bt') as native_action.
  change (derivable Sigma (j_tm Gamma (unary_post_congruence W X B p (fs ++ [(Eq,l,r)]) e f beta)
    (eqT (cell Eq 1 (ty_of (unary_post_result_hom B p H)) (image e) (image f)) posted
      (square_result_congruence 1 (ty_of H) (ty_of (unary_post_result_hom B p H)) F e f beta)))) in native_action.
  rewrite source_shape, posted_shape in native_action. fold ap in native_action.
  pose proof (UnaryPostCongruence.native_typed W X B p (fs ++ [(Eq,l,r)]) e
    Sigma Gamma checked all positive Wt Xt Bt pt f beta bt') as posted_t.
  change (derivable Sigma (j_tm Gamma posted
    (cell Eq 1 (ty_of (unary_post_result_hom B p H)) (image e) (image f)))) in posted_t.
  rewrite posted_shape in posted_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked posted_t)) as comparison_type.
  pose proof native_action as explicit_action.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ comparison_type) in explicit_action.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked explicit_action))) as [_ ap_t].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked ret))) as [image_et _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked rft))) as [image_ft _].
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 Q)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (target_transport_path_change_typed 1 Q (image e) (image f) prescribed rf
    Sigma Gamma posted ap _ checked Q_type gap image_et image_ft prescribed_t rft posted_t ap_t native_action) as move_change.
  pose proof (target_transport_typed Sigma Gamma 1 Q (image e) (image f) prescribed posted rf
    checked Q_type gap image_et image_ft prescribed_t posted_t rft) as native_move_t.
  pose proof (target_transport_typed Sigma Gamma 1 Q (image e) (image f) prescribed ap rf
    checked Q_type gap image_et image_ft prescribed_t ap_t rft) as ap_move_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ret)) as Qe_type.
  assert (Qe_gap : derivable Sigma (j_side (s_gap Eq 1 Qe)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall u v, eqT Qe u v = cell Eq 1 Qe u v).
  { intros u v. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Qe_type). }
  fold Qe ap_move in agree.
  fold Qe ap_move native_move in move_change, ap_move_t, native_move_t.
  rewrite shape in agree, move_change.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked agree))) as [transported_t _].
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 Qe transported ap_move native_move _ _
    checked Qe_type Qe_gap transported_t ap_move_t native_move_t agree move_change) as normalized.
  split; [exact posted_t|]. rewrite <- shape in normalized. exact normalized.
Qed.

Local Definition base_step :=
  equality_path_rebase true 1 Qe re transported native_move gamma unary_compared_over_transport.
Definition unary_compared_fields_center :=
  prescribed_comparison_center 1 B0 L R (image e) (image f) prescribed posted re rf base_step.

Theorem unary_compared_fields_center_typed Sigma Gamma :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma prescribed Q) ->
  derivable Sigma (j_tm Gamma e A) ->
  derivable Sigma (j_tm Gamma f A) ->
  derivable Sigma (j_tm Gamma re Qe) ->
  derivable Sigma (j_tm Gamma rf Qf) ->
  derivable Sigma (j_tm Gamma beta (cell Eq 1 A e f)) ->
  derivable Sigma (j_tm Gamma gamma (eqT Qe re transported)) ->
  derivable Sigma (j_tm Gamma unary_compared_fields_center
    (diagonal_compared_over B p (relative_comparison_hom H e f)
      (relative_comparison_base B p H prescribed e f re rf) beta)).
Proof.
  intros checked equalities Wt Xt Bt pt prescribed_t et ft ret rft bt gt.
  destruct (unary_compared_over_transport_typed Sigma Gamma checked equalities Wt Xt Bt pt prescribed_t
    et ft ret rft bt) as [posted_t normal_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked prescribed_t)) as Q_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked ret))) as [image_et _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked rft))) as [image_ft _].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ret)) as Qe_type.
  assert (Qe_gap : derivable Sigma (j_side (s_gap Eq 1 Qe)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall u v, eqT Qe u v = cell Eq 1 Qe u v).
  { intros u v. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Qe_type). }
  rewrite shape in gt, normal_t.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked normal_t))) as [transported_t native_move_t].
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 Qe re transported native_move gamma unary_compared_over_transport
    checked Qe_type Qe_gap ret transported_t native_move_t gt normal_t) as base_step.
  rewrite <- shape in base_step.
  pose proof (prescribed_comparison_center_typed 1 B0 L R (image e) (image f) prescribed posted re rf _
    Sigma Gamma checked Q_type image_et image_ft prescribed_t posted_t ret rft base_step) as result.
  assert (posted_shape : ty_of (unary_post_result_hom B p H) = Q)
    by (unfold H,Q,B0,L,R; rewrite unary_post_result_type_snoc; reflexivity).
  unfold diagonal_compared_over, relative_comparison_hom, relative_comparison_base.
  rewrite unary_post_result_type_snoc, posted_shape.
  exact result.
Qed.
Theorem unary_compared_over_transport_inhabited Sigma Gamma :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma prescribed Q) ->
  derivable Sigma (j_tm Gamma e A) ->
  derivable Sigma (j_tm Gamma f A) ->
  derivable Sigma (j_tm Gamma re Qe) ->
  derivable Sigma (j_tm Gamma rf Qf) ->
  derivable Sigma (j_tm Gamma beta (cell Eq 1 A e f)) ->
  derivable Sigma (j_tm Gamma posted (cell Eq 1 Q (image e) (image f))) /\
  exists path, derivable Sigma (j_tm Gamma path (eqT Qe transported native_move)).
Proof.
  intros checked all Wt Xt Bt pt prescribed_t et ft ret rft bt.
  destruct (unary_compared_over_transport_typed Sigma Gamma checked all Wt Xt Bt pt prescribed_t et ft ret rft bt) as [posted_t transport_t].
  split; [exact posted_t|]. now exists unary_compared_over_transport.
Qed.

Theorem unary_compared_fields_center_inhabited Sigma Gamma :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma prescribed Q) ->
  derivable Sigma (j_tm Gamma e A) ->
  derivable Sigma (j_tm Gamma f A) ->
  derivable Sigma (j_tm Gamma re Qe) ->
  derivable Sigma (j_tm Gamma rf Qf) ->
  derivable Sigma (j_tm Gamma beta (cell Eq 1 A e f)) ->
  derivable Sigma (j_tm Gamma gamma (eqT Qe re transported)) ->
  exists witness, derivable Sigma (j_tm Gamma witness
    (diagonal_compared_over B p (relative_comparison_hom H e f)
      (relative_comparison_base B p H prescribed e f re rf) beta)).
Proof.
  intros checked all Wt Xt Bt pt prescribed_t et ft ret rft bt gt.
  exists unary_compared_fields_center.
  exact (unary_compared_fields_center_typed Sigma Gamma checked all Wt Xt Bt pt prescribed_t et ft ret rft bt gt).
Qed.

End Center.
