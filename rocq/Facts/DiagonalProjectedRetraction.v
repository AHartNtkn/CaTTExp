(* The chosen projected comparison retracts native posting of a square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalPathSubstitution DiagonalProjectedComparison
  DiagonalRetractionPasting EqualityDifferenceReadback EqualityPathTransport EqualityTargetTransportLaws
  PasteSubstitution PostUnaryEqComparison Presupposition PullbackFormation RelativeZeroProjectionBeta
  RelativeZeroTransportNormalization ResultTypeFormation SphereBridgeTyping.
Local Opaque thenm postc glue pull_sg cone_beta.

Lemma diagonal_projected_comparison_substitution rho which W X B p a b h k lambda :
  sub rho (diagonal_projected_comparison which W X B p a b h k lambda) =
  diagonal_projected_comparison which (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho k) (sub rho lambda).
Proof.
  unfold diagonal_projected_comparison, DiagonalProjectedComparison.projected_to_source,
    DiagonalProjectedComparison.leg, DiagonalProjectedComparison.projected,
    DiagonalProjectedComparison.beta_h, DiagonalProjectedComparison.beta_k,
    DiagonalProjectedComparison.U, DiagonalProjectedComparison.on_diagonal,
    DiagonalProjectedComparison.D, DiagonalProjectedComparison.d.
  rewrite fixed_endpoint_transport_substitution, target_transport_substitution, !subst_eqm.
  rewrite normalized_leg_change_substitution, !normalized_projection_substitution,
    !normalized_projection_posted_beta_substitution.
  unfold DiagonalRetractionPasting.post.
  now rewrite !DiagonalPathSubstitution.post_equation_substitution, !pull_substitution, !diagonal_substitution.
Qed.

Section Retraction.
Context (which : bool) (W X B p a b h k m : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition U := eqm W X a b.
Local Definition native := term (post_unary_eq_comparison W X D a b h k m d).
Local Definition start := DiagonalProjectedComparison.projected which W X B p a b k.
Local Definition final := normalized_projection_posted_beta which W X B p a b k.
Local Definition route := DiagonalProjectedComparison.projected_to_source which W X B p a b h k native.
Local Definition recovered := diagonal_projected_comparison which W X B p a b h k native.
Local Definition span := cell Eq 1 U start k.
Local Definition recover_roundtrip := fixed_endpoint_transport_roundtrip false true 1 U start k final h route.
Local Definition renamed := equality_path_rebase true 1 U start h k route m.
Local Definition transported := target_transport 1 U start h k route m.
Local Definition compare_native := target_transport_agrees_rebase 1 U h k m start route.
Local Definition natural := normalized_posted_leg_naturality which W X B p a b h k m.
Local Definition raw_to_final := equality_path_rebase true 1 span transported renamed final compare_native natural.
Local Definition matches := equality_path_rebase false 1 span
  (target_transport 1 U start h k route recovered) final transported recover_roundtrip raw_to_final.
Definition diagonal_projected_comparison_retract :=
  fixed_endpoint_transport_cancel false false 1 U h start k route recovered m matches.

Theorem diagonal_projected_comparison_retract_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h U) ->
  derivable Sigma (j_tm Gamma k U) ->
  derivable Sigma (j_tm Gamma m (eqq W X a b h k)) ->
  derivable Sigma (j_tm Gamma diagonal_projected_comparison_retract (eqT (eqq W X a b h k) recovered m)).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt.
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X D a b h k m d
    checked Wt Xt Dt dt at' bt ht kt mt) as native_t.
  cbv zeta in native_t. rewrite post_unary_eq_comparison_type in native_t.
  pose proof (diagonal_projected_comparison_typed which W X B p a b h k Sigma Gamma native
    checked Wt Xt Bt pt at' bt ht kt native_t) as recovered_t.
  pose proof (normalized_posted_leg_naturality_typed which W X B p a b h Sigma Gamma k m
    checked Wt Xt Bt pt at' bt ht kt mt) as natural_t.
  fold natural in natural_t.
  change (derivable Sigma (j_tm Gamma natural (eqT span renamed final))) in natural_t.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked natural_t))) as [renamed_t final_t].
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked Wt Xt Dt at' bt ht dt) as image_h.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked Wt Xt Dt at' bt kt dt) as image_k.
  pose proof (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma which W X B p a b _
    checked Wt Xt Bt pt at' bt image_h) as proj_h.
  pose proof (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma which W X B p a b _
    checked Wt Xt Bt pt at' bt image_k) as proj_k.
  destruct (normalized_leg_change_with_beta W X B p a b _ Sigma Gamma which _ native
    checked Wt Xt Bt pt at' bt image_h image_k native_t) as [observed _].
  pose proof (normalized_projection_posted_beta_typed which W X B p a Sigma Gamma b h
    checked Wt Xt Bt pt at' bt ht) as beta_h.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ht)) as Ut.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (target_transport_typed Sigma Gamma 1 U _ _ h _ _
    checked Ut gap proj_k proj_h ht observed beta_h) as route_t.
  fold route in route_t.
  pose proof (fixed_endpoint_transport_roundtrip_typed false true 1 U start k final Sigma Gamma h route
    checked Ut gap proj_k ht kt route_t final_t) as round_t.
  pose proof (target_transport_agrees_rebase_typed 1 U h k m Sigma Gamma start route
    checked Ut gap proj_k ht kt route_t mt) as compare_t.
  pose proof (target_transport_typed Sigma Gamma 1 U start h k route m
    checked Ut gap proj_k ht kt route_t mt) as transported_t.
  pose proof (target_transport_typed Sigma Gamma 1 U start h k route recovered
    checked Ut gap proj_k ht kt route_t recovered_t) as recovered_move_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked final_t)) as span_t.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq 1 span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall x y, eqT span x y = cell Eq 1 span x y).
  { intros x y. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ span_t). }
  change (derivable Sigma (j_tm Gamma compare_native (eqT span transported renamed))) in compare_t.
  change (derivable Sigma (j_tm Gamma recover_roundtrip
    (eqT span (target_transport 1 U start h k route recovered) final))) in round_t.
  rewrite shape in natural_t, compare_t, round_t.
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 span transported renamed final
    compare_native natural checked span_t span_gap transported_t renamed_t final_t compare_t natural_t) as to_final.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 span
    (target_transport 1 U start h k route recovered) final transported recover_roundtrip raw_to_final
    checked span_t span_gap recovered_move_t final_t transported_t round_t to_final) as same.
  rewrite <- shape in same.
  exact (fixed_endpoint_transport_cancel_typed false false 1 U h start k route Sigma Gamma
    recovered m matches checked Ut gap ht proj_k kt route_t recovered_t mt same).
Qed.
End Retraction.
