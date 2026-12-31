(* Post the canonical comma-coordinate path and expose its return through the square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution PasteSubstitution SelfPullDataSubstitution PullbackConeBaseNaturality CompleteSubstitution CylinderEvaluationPostcomposition PullbackConeComparison PullbackEndpointProjectionPasting
  Presupposition RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiLeftInverse ChiRightEndpointReturn ChiTriangleCoordinatePasting.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Local Abbreviation five_path := ChiTriangleCoordinatePasting.five_path.
Local Definition projected_five W V T h a b c d e f e0 e1 e2 e3 e4 :=
  let image m := thenm W V T m h in
  five_path W T (image a) (image b) (image c) (image d) (image e) (image f)
    (post W V T h a b e0) (post W V T h b c e1) (post W V T h d c e2) (post W V T h d e e3) (post W V T h e f e4).
Local Definition distribution_type W V T h a b c d e f e0 e1 e2 e3 e4 :=
  eqq W T (thenm W V T a h) (thenm W V T f h)
    (post W V T h a f (five_path W V a b c d e f e0 e1 e2 e3 e4))
    (projected_five W V T h a b c d e f e0 e1 e2 e3 e4).
Local Definition distribution_parameters :=
  [star; star; star; mapT (v 1) (v 2);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 7) (v 6);
   eqm (v 0) (v 1) (v 7) (v 8); eqm (v 0) (v 1) (v 8) (v 9)].
Local Definition distribute W V T h a b c d e f e0 e1 e2 e3 e4 :=
  gencoh distribution_parameters
    (distribution_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14))
    [W; V; T; h; a; b; c; d; e; f; e0; e1; e2; e3; e4].
Local Definition reprioritize_type W T a b c d e f middle e0 e1 e2 e3 e4 assoc :=
  eqq W T a f (five_path W T a b c d e f e0 e1 e2 e3 e4)
    (cylinder_endpoint_chain W T a middle f
      (chain_three_maps W T a b c middle e0 e1 assoc)
      (glue (mH W T) [middle; c; d; e; f] [(1, 0, assoc); (2, 1, e2); (2, 3, e3); (3, 4, e4)] 0 4)).
Local Definition reprioritize_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 5) (v 4); eqm (v 0) (v 1) (v 5) (v 6);
   eqm (v 0) (v 1) (v 6) (v 7); eqm (v 0) (v 1) (v 4) (v 8)].
Local Definition reprioritize W T a b c d e f middle e0 e1 e2 e3 e4 assoc :=
  gencoh reprioritize_parameters
    (reprioritize_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14))
    [W; T; a; b; c; d; e; f; middle; e0; e1; e2; e3; e4; assoc].

Section Comma.
Context (W A Q V T F B e chosen q t h beta_forward beta_reverse beta_chi : tm).
Local Definition carried := thenm W W V (thenm W A W F B) t.
Local Definition nested := thenm W A V F (thenm A W V B t).
Local Definition reduced := thenm W A V F (thenm A Q V e q).
Local Definition post_map v' := thenm W V T v' h.
Local Definition posted_return := thenm W A T F (thenm A V T (thenm A Q V e q) h).
Local Definition actual :=
  chi_triangle_coordinate_pasting W A Q V F B e chosen q t beta_forward beta_reverse beta_chi.
Local Definition first := post W V T h carried nested (assoc3 W A W V F B t).
Local Definition second := post W V T h nested reduced (wh W A V F (thenm A W V B t) (thenm A Q V e q) beta_reverse).
Local Definition last := assoc3 W A V T F (thenm A Q V e q) h.

Definition chi_triangle_comma_posted_prefix :=
  chain_three_maps W T (post_map carried) (post_map nested) (post_map reduced) posted_return first second last.
Definition chi_triangle_comma_posted_return_type :=
  eqq W T (post_map carried) (post_map t) (post W V T h carried t actual)
    (cylinder_endpoint_chain W T (post_map carried) posted_return (post_map t)
      chi_triangle_comma_posted_prefix
      (chi_right_forward_coordinate_return W A Q V T F e q h t chosen beta_forward beta_chi)).
Local Definition d := thenm W Q V (thenm W A Q F e) q.
Local Definition e_at := thenm W Q V chosen q.
Local Definition e0 := assoc3 W A W V F B t.
Local Definition e1 := wh W A V F (thenm A W V B t) (thenm A Q V e q) beta_reverse.
Local Definition e2 := assoc3 W A Q V F e q.
Local Definition e3 := post W Q V q (thenm W A Q F e) chosen beta_forward.
Local Definition distributed := projected_five W V T h carried nested reduced d e_at t e0 e1 e2 e3 beta_chi.
Local Definition comparing :=
  PullbackConeComparison.square_chain W T (post_map carried) (post_map t)
    (post W V T h carried t actual) distributed
    (cylinder_endpoint_chain W T (post_map carried) posted_return (post_map t) chi_triangle_comma_posted_prefix
      (chi_right_forward_coordinate_return W A Q V T F e q h t chosen beta_forward beta_chi))
    (distribute W V T h carried nested reduced d e_at t e0 e1 e2 e3 beta_chi)
    (reprioritize W T (post_map carried) (post_map nested) (post_map reduced) (post_map d) (post_map e_at) (post_map t)
      posted_return first second (post W V T h d reduced e2) (post W V T h d e_at e3) (post W V T h e_at t beta_chi) last).
End Comma.

Local Definition parameters :=
  [star; star; star; star; star;
   mapT (v 0) (v 1); mapT (v 1) (v 0); mapT (v 1) (v 2); mapT (v 0) (v 2);
   mapT (v 2) (v 3); mapT (v 0) (v 3); mapT (v 3) (v 4);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 7)) (v 8);
   eqm (v 1) (v 3) (thenm (v 1) (v 0) (v 3) (v 6) (v 10)) (thenm (v 1) (v 2) (v 3) (v 7) (v 9));
   eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (v 8) (v 9)) (v 10)].
Local Definition template_type :=
  chi_triangle_comma_posted_return_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
    (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition template :=
  comparing (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
    (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma context_typed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 49 [] _ empty). vm_compute. reflexivity.
Qed.
Local Lemma template_typed : derivable [] (j_tm (tel_ctx parameters) template template_type).
Proof. apply (run_at_sound [] 55 60 _ _ context_typed). vm_compute. reflexivity. Qed.

Definition chi_triangle_comma_posted_return_comparison W A Q V T F B e chosen q t h beta_forward beta_reverse beta_chi :=
  template[! [beta_chi; beta_reverse; beta_forward; h; t; q; chosen; e; B; F; T; V; Q; A; W]].

Local Lemma comma_prefix_substitution s W A Q V T F B e q t h beta_reverse :
  sub s (chi_triangle_comma_posted_prefix W A Q V T F B e q t h beta_reverse) =
  chi_triangle_comma_posted_prefix (sub s W) (sub s A) (sub s Q) (sub s V) (sub s T)
    (sub s F) (sub s B) (sub s e) (sub s q) (sub s t) (sub s h) (sub s beta_reverse).
Proof.
  unfold chi_triangle_comma_posted_prefix, post_map, carried, nested, reduced, posted_return, first, second, last,
    chain_three_maps, PullbackEndpointProjectionPasting.post_path.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  now rewrite !PullbackConeBaseNaturality.unary_post_path_substitution, !subst_wh, !subst_assoc3, !subst_thenm.
Qed.

Local Lemma template_instance W A Q V T F B e chosen q t h beta_forward beta_reverse beta_chi :
  template_type[^ [beta_chi; beta_reverse; beta_forward; h; t; q; chosen; e; B; F; T; V; Q; A; W]] =
  chi_triangle_comma_posted_return_type W A Q V T F B e chosen q t h beta_forward beta_reverse beta_chi.
Proof.
  unfold template_type, chi_triangle_comma_posted_return_type, actual, post_map, carried, posted_return,
    cylinder_endpoint_chain, PullbackEndpointProjectionPasting.post_path, chi_triangle_coordinate_pasting.
  rewrite subst_eqq, PullbackConeBaseNaturality.unary_post_path_substitution,
    ChiTriangleCoordinatePasting.coordinate_pasting_substitution, subst_glue, subst_mH.
  cbn [sub_args map].
  rewrite comma_prefix_substitution, ChiRightEndpointReturn.posted_return_substitution, !subst_thenm.
  reflexivity.
Qed.

Theorem chi_triangle_comma_posted_return_comparison_typed Sigma Gamma W A Q V T F B e chosen q t h beta_forward beta_reverse beta_chi :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma A star) ->
  derivable Sigma (j_tm Gamma Q star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma F (mapT W A)) ->
  derivable Sigma (j_tm Gamma B (mapT A W)) -> derivable Sigma (j_tm Gamma e (mapT A Q)) ->
  derivable Sigma (j_tm Gamma chosen (mapT W Q)) -> derivable Sigma (j_tm Gamma q (mapT Q V)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma beta_forward (eqm W Q (thenm W A Q F e) chosen)) ->
  derivable Sigma (j_tm Gamma beta_reverse (eqm A V (thenm A W V B t) (thenm A Q V e q))) ->
  derivable Sigma (j_tm Gamma beta_chi (eqm W V (thenm W Q V chosen q) t)) ->
  derivable Sigma (j_tm Gamma (chi_triangle_comma_posted_return_comparison W A Q V T F B e chosen q t h
    beta_forward beta_reverse beta_chi)
    (chi_triangle_comma_posted_return_type W A Q V T F B e chosen q t h beta_forward beta_reverse beta_chi)).
Proof.
  intros registry W_type A_type Q_type V_type T_type F_type B_type e_type chosen_type q_type t_type h_type
    beta_forward_type beta_reverse_type beta_chi_type.
  set (args := [beta_chi; beta_reverse; beta_forward; h; t; q; chosen; e; B; F; T; V; Q; A; W]).
  assert (input : derivable Sigma (j_sub Gamma args (tel_ctx parameters))).
  { apply substitution_iff. split; [exact (derivable_registry_extension [] Sigma _ context_typed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input
    (derivable_registry_extension [] Sigma _ template_typed)) as checked.
  unfold args in checked. now rewrite template_instance in checked.
Qed.
