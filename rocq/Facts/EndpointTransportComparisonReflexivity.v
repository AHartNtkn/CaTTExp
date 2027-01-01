(* Reflexive projected changes give a reflexive action on a transported square. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConstantResultCongruenceIdentity ContractionReflexivityTyping
  EqualityDifferenceReadback EqualityEndpointTransport EqualityPathTransport
  EqualityTargetTransportLaws EqualityTelescopeFormation Presupposition RenamingInduction RenamingSound
  RenamingSyntax ResultTypeFormation TypedRenaming.
Import ListNotations.

Section ReflexiveAction.
Context (change_left : bool) (g : nat) (A : ty) (u v x y p l r q beta : tm).
Local Definition input := if change_left then cell Eq g A x u else cell Eq g A y v.
Local Definition t := if change_left then l else r.
Local Definition fixed := if change_left then r else l.
Local Definition F :=
  equality_endpoint_transport g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 x) (wk 1 y) (wk 1 p)
    (if change_left then var 0 else wk 1 l) (if change_left then wk 1 r else var 0).
Local Definition out := cell Eq g A x y.
Local Definition moved := equality_endpoint_transport g A u v x y p l r.
Local Definition act := equality_endpoint_transport_change change_left g A u v x y p fixed t t q.

Theorem endpoint_transport_change_identity_inhabited Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma l (cell Eq g A x u)) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A y v)) ->
  derivable Sigma (j_tm Gamma q (cell Eq g input t t)) ->
  derivable Sigma (j_tm Gamma beta (eqT (cell Eq g input t t) q (refl (inverse_hom g input) t))) ->
  exists c, derivable Sigma (j_tm Gamma c (eqT (cell Eq g out moved moved) act (reflT out moved))).
Proof.
  intros checked At gap ut vt xt yt pt lt rt qt betat.
  assert (tt : derivable Sigma (j_tm Gamma t input)) by (unfold t,input; destruct change_left; assumption).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked tt)) as input_type.
  pose proof (equality_endpoint_transport_typed Sigma Gamma g A u v x y p l r
    checked At gap ut vt xt yt pt lt rt) as mt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked mt)) as out_type.
  assert (frame : derivable Sigma (j_ctx (input :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [input] _ _ checked frame ut) as u'.
  pose proof (weaken_typed_term_aligned _ _ [input] _ _ checked frame vt) as v'.
  pose proof (weaken_typed_term_aligned _ _ [input] _ _ checked frame xt) as x'.
  pose proof (weaken_typed_term_aligned _ _ [input] _ _ checked frame yt) as y'.
  pose proof (weaken_typed_term_aligned _ _ [input] _ _ checked frame pt) as p'.
  pose proof (weaken_typed_term_aligned _ _ [input] _ _ checked frame lt) as l'.
  pose proof (weaken_typed_term_aligned _ _ [input] _ _ checked frame rt) as r'.
  pose proof (variable_derivable Sigma (input :: Gamma) 0 input frame eq_refl) as variable.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked u')) as At'.
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty.
    apply rename_gap. now apply derivable_side_holds in gap. }
  assert (Ft : derivable Sigma (j_tm (input :: Gamma) F (wk_ty 1 out))).
  { unfold F. apply equality_endpoint_transport_typed; try assumption.
    - unfold input in *. destruct change_left; [exact variable|exact l'].
    - unfold input in *. destruct change_left; [exact r'|exact variable]. }
  unfold act,fixed,t,F,input in *. destruct change_left;
  let body := lazymatch type of Ft with derivable _ (j_tm _ ?body _) => body end in
  first [
    destruct (constant_result_congruence_identity_inhabited g A A x u x y body l q beta Sigma Gamma
      checked input_type out_type tt Ft qt betat) as [result result_type]
  | destruct (constant_result_congruence_identity_inhabited g A A y v x y body r q beta Sigma Gamma
      checked input_type out_type tt Ft qt betat) as [result result_type] ];
  exists result;
  unfold constant_result_congruence_identity_type in result_type;
  rewrite equality_endpoint_transport_substitution, EqualityPointElimination.substitute_at_one_weakening,
    !(SourceSubstitution.subst_args_cancel_wk [_]) in result_type;
  exact result_type.
Qed.
End ReflexiveAction.

Section Pair.
Context (g : nat) (A : ty) (u v x y p l r lc rc lb rb : tm).
Local Definition P := cell Eq g A x u.
Local Definition Q := cell Eq g A y v.
Local Definition U := cell Eq g A x y.
Local Definition value := equality_endpoint_transport g A u v x y p l r.
Local Definition left_action := equality_endpoint_transport_change true g A u v x y p r l l lc.
Local Definition right_action := equality_endpoint_transport_change false g A u v x y p l r r rc.
Local Definition id_u := refl (inverse_hom g U) value.
Local Definition action := target_transport g U value value value left_action right_action.
Local Definition target := cell Eq g U value value.

Theorem endpoint_transport_pair_identity_inhabited Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma l P) ->
  derivable Sigma (j_tm Gamma r Q) ->
  derivable Sigma (j_tm Gamma lc (cell Eq g P l l)) ->
  derivable Sigma (j_tm Gamma rc (cell Eq g Q r r)) ->
  derivable Sigma (j_tm Gamma lb (eqT (cell Eq g P l l) lc (refl (inverse_hom g P) l))) ->
  derivable Sigma (j_tm Gamma rb (eqT (cell Eq g Q r r) rc (refl (inverse_hom g Q) r))) ->
  exists result, derivable Sigma (j_tm Gamma result (eqT target action id_u)).
Proof.
  intros checked At gap ut vt xt yt pt lt rt lct rct lbt rbt.
  destruct (endpoint_transport_change_identity_inhabited true g A u v x y p l r lc lb Sigma Gamma
    checked At gap ut vt xt yt pt lt rt lct lbt) as [lf lft].
  destruct (endpoint_transport_change_identity_inhabited false g A u v x y p l r rc rb Sigma Gamma
    checked At gap ut vt xt yt pt lt rt rct rbt) as [rf rft].
  change (derivable Sigma (j_tm Gamma lf (eqT target left_action (reflT U value)))) in lft.
  change (derivable Sigma (j_tm Gamma rf (eqT target right_action (reflT U value)))) in rft.
  pose proof (equality_endpoint_transport_typed Sigma Gamma g A u v x y p l r
    checked At gap ut vt xt yt pt lt rt) as Ft.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked Ft)) as Ut.
  assert (Ag : derivable Sigma (j_side (s_gap Eq g U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (Ur : reflT U value = id_u).
  { unfold id_u,U,reflT,inverse_hom,last_gap. cbn [view with_face set_gap faces].
    now destruct (faces (view A)). }
  rewrite Ur in lft,rft.
  assert (U_shape : eqT U value value = target).
  { exact (formed_higher_equality_type Sigma Gamma g A x y value value Ut). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as P_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rt)) as Q_type.
  assert (lc' : derivable Sigma (j_tm Gamma lc (eqT P l l))).
  { unfold P. now rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ P_type). }
  assert (rc' : derivable Sigma (j_tm Gamma rc (eqT Q r r))).
  { unfold Q. now rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ Q_type). }
  pose proof (equality_endpoint_transport_change_typed true g A u v x y p r Sigma Gamma l l lc
    checked At gap ut vt xt yt pt rt lt lt lc') as la.
  pose proof (equality_endpoint_transport_change_typed false g A u v x y p l Sigma Gamma r r rc
    checked At gap ut vt xt yt pt lt rt rt rc') as ra.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ Ut Ft) as ida.
  change (derivable Sigma (j_tm Gamma left_action (eqT U value value))) in la.
  change (derivable Sigma (j_tm Gamma right_action (eqT U value value))) in ra.
  change (derivable Sigma (j_tm Gamma (reflT U value) (eqT U value value))) in ida.
  rewrite U_shape in la,ra,ida. rewrite Ur in ida.
  pose proof (target_transport_path_change_typed g U value value value right_action Sigma Gamma left_action id_u lf
    checked Ut Ag Ft Ft Ft ra la ida lft) as first.
  pose proof (target_transport_reflexivity_typed g U value value right_action Sigma Gamma checked Ut Ag Ft Ft ra) as second.
  pose proof (target_transport_typed Sigma Gamma g U value value value left_action right_action checked Ut Ag Ft Ft Ft la ra) as source.
  pose proof (target_transport_typed Sigma Gamma g U value value value id_u right_action checked Ut Ag Ft Ft Ft ida ra) as middle.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ra)) as target_type.
  assert (target_gap : derivable Sigma (j_side (s_gap Eq g target)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall q q', eqT target q q' = cell Eq g target q q').
  { intros q q'. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ target_type). }
  change (derivable Sigma (j_tm Gamma (target_transport_path_change g U value value value right_action left_action id_u lf) (eqT target action (target_transport g U value value value id_u right_action)))) in first.
  change (derivable Sigma (j_tm Gamma (target_transport_reflexivity g U value value right_action) (eqT target (target_transport g U value value value id_u right_action) right_action))) in second.
  rewrite !shape in first,second,rft |- *.
  pose proof (equality_path_rebase_typed Sigma Gamma true g target _ _ _ _ _
    checked target_type target_gap source middle ra first second) as inter.
  eexists. exact (equality_path_rebase_typed Sigma Gamma true g target _ _ _ _ _
    checked target_type target_gap source ra ida inter rft).
Qed.
End Pair.
