(* The lower four source transports factor through the left comma-coordinate return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution DirectedEndpointTransportLaws CylinderEvaluationPostcomposition PasteSubstitution
  Presupposition PullbackConeBaseNaturality PullbackEndpointProjectionPasting RunSound SelfPullDataSubstitution
  SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiForwardCoordinateReturn ChiLeftInverse.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Definition parameters :=
  [star; star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 0) (v 3);
   mapT (v 0) (v 2); mapT (v 3) (v 4); mapT (v 0) (v 4);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 6)) (v 9);
   eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (v 9) (v 7)) (v 8);
   eqm (v 0) (v 4) (thenm (v 0) (v 3) (v 4) (v 8) (v 10)) (v 11)].
Section LowerPath.
Context (W A L T E f d t q k a endp beta_f beta_k last : tm).
Local Definition raw := thenm W A L f d.
Local Definition ta := thenm L T E t a.
Local Definition gta := thenm A L E d ta.
Local Definition start := thenm W A E f gta.
Local Definition x1 := thenm W L E raw ta.
Local Definition x2 := thenm W L E k ta.
Local Definition x3 := thenm W T E q a.
Local Definition with_k := thenm W L T k t.
Local Definition y1 := thenm W T E with_k a.
Local Definition d_t := thenm A L T d t.
Local Definition flat_A := thenm A T E d_t a.
Local Definition y2 := thenm W A E f flat_A.
Local Definition f_d_t := thenm W A T f d_t.
Local Definition y3 := thenm W T E f_d_t a.
Local Definition through_k :=
  glue (mH W E) [x2; y1; x3]
    [(1, 0, assoc3 W L T E k t a); (1, 2, post W T E a with_k q beta_k)] 0 2.

Definition chi_triangle_lower_source_path :=
  four_endpoint_paths W E endp x3 x2 x1 start last through_k (post W L E ta raw k beta_f)
    (reverse_map_equality W E x1 start (assoc3 W A L E f d ta)).

Definition chi_triangle_lower_source_rebased_path :=
  glue (mH W E) [start; y2; y3; x3; endp]
    [(1, 0, wh W A E f flat_A gta (assoc3 A L T E d t a)); (2, 1, assoc3 W A T E f d_t a);
     (2, 3, post W T E a f_d_t q (chi_left_forward_coordinate_return W A L T f d t q k beta_f beta_k));
     (3, 4, last)] 0 4.

Definition chi_triangle_lower_source_type :=
  eqq W E start endp chi_triangle_lower_source_path chi_triangle_lower_source_rebased_path.
End LowerPath.

Local Definition witness :=
  gencoh parameters (chi_triangle_lower_source_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)
    (v 12) (v 13) (v 14)) [v 14;v 13;v 12;v 11;v 10;v 9;v 8;v 7;v 6;v 5;v 4;v 3;v 2;v 1;v 0].
Local Definition template_type :=
  chi_triangle_lower_source_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma template_typed : derivable [] (j_tm (tel_ctx parameters) witness template_type).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 80 [] _ empty). vm_compute. reflexivity.
Qed.

Definition chi_triangle_lower_source W A L T E f d t q k a endp beta_f beta_k last :=
  witness[! [last; beta_k; beta_f; endp; a; k; q; t; d; f; E; T; L; A; W]].

Local Lemma template_instance W A L T E f d t q k a endp beta_f beta_k last :
  template_type[^ [last; beta_k; beta_f; endp; a; k; q; t; d; f; E; T; L; A; W]] =
  chi_triangle_lower_source_type W A L T E f d t q k a endp beta_f beta_k last.
Proof.
  unfold template_type, chi_triangle_lower_source_type, chi_triangle_lower_source_path, chi_triangle_lower_source_rebased_path,
    four_endpoint_paths, through_k, chi_left_forward_coordinate_return, chain_three_maps,
    ChiForwardCoordinateReturn.prestart, ChiForwardCoordinateReturn.raw_left.
  unfold start, x1, x2, x3, y1, y2, y3, with_k, f_d_t, flat_A, gta, ta, raw, d_t, PullbackEndpointProjectionPasting.post_path.
  cbv zeta.
  rewrite subst_eqq, !subst_glue, !subst_mH.
  cbn [sub_args map].
  rewrite !subst_glue, !subst_mH.
  cbn [sub_args map].
  rewrite !reverse_map_equality_substitution, !subst_wh, !subst_assoc3,
    !PullbackConeBaseNaturality.unary_post_path_substitution.
  cbn [sub_args map].
  rewrite !subst_thenm.
  reflexivity.
Qed.

Theorem chi_triangle_lower_source_typed Sigma Gamma W A L T E f d t q k a endp beta_f beta_k last :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma L star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma f (mapT W A)) -> derivable Sigma (j_tm Gamma d (mapT A L)) ->
  derivable Sigma (j_tm Gamma t (mapT L T)) -> derivable Sigma (j_tm Gamma q (mapT W T)) ->
  derivable Sigma (j_tm Gamma k (mapT W L)) -> derivable Sigma (j_tm Gamma a (mapT T E)) ->
  derivable Sigma (j_tm Gamma endp (mapT W E)) ->
  derivable Sigma (j_tm Gamma beta_f (eqm W L (thenm W A L f d) k)) ->
  derivable Sigma (j_tm Gamma beta_k (eqm W T (thenm W L T k t) q)) ->
  derivable Sigma (j_tm Gamma last (eqm W E (thenm W T E q a) endp)) ->
  derivable Sigma (j_tm Gamma (chi_triangle_lower_source W A L T E f d t q k a endp beta_f beta_k last)
    (chi_triangle_lower_source_type W A L T E f d t q k a endp beta_f beta_k last)).
Proof.
  intros registry W_type A_type L_type T_type E_type f_type d_type t_type q_type k_type a_type end_type
    forward_path left_path last_path.
  pose proof (derivable_registry_extension [] Sigma _ template_typed) as generic.
  set (args := [last; beta_k; beta_f; endp; a; k; q; t; d; f; E; T; L; A; W]).
  assert (input : derivable Sigma (j_sub Gamma args (tel_ctx parameters))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ generic)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input generic) as checked.
  unfold args in checked. now rewrite template_instance in checked.
Qed.
