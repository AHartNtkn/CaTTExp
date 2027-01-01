(* The normalized path lift is a retraction of the forward path action. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition ConstantResultCongruenceComposition
  ConstantResultPathChange ConstantResultRetractionPaths EqualityActionComputation EqualityCongruenceTyping EqualityDifferenceReadback EqualityNormalizationNaturality EqualityPathTransport
  EqualityPointElimination EqualityTargetTransportLaws Presupposition ResultTypeFormation SquareResultCongruence SourceSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.

Section Unit.
Context (g : nat) (A0 B0 : ty) (a a' b b' F G eta x y p : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition GF := compose_open_terms G F.
Local Definition image t := F[! [t]].
Local Definition returned t := G[! [image t]].
Local Definition unit t := eta[! [t]].
Local Definition q := square_result_congruence g A B F x y p.
Local Definition raw := square_result_congruence g A A GF x y p.
Local Definition observed := square_result_congruence g B A G (image x) (image y) q.
Local Definition attached t := target_transport g A (returned x) (returned y) y t (unit y).
Local Definition prefix := target_transport g A (returned x) x y (unit x) p.
Local Definition S := cell Eq g A (returned x) y.
Local Definition T := cell Eq g A x y.
Local Definition normalize t := fixed_endpoint_transport false true g A (returned x) x y (unit x) t.
Local Definition lift := retract_comparison_lift g A0 B0 a a' b b' F G eta x y q.

Local Definition attachment_comparison :=
  target_transport_path_change g A (returned x) (returned y) y (unit y) raw observed
    (constant_result_congruence_composition g A0 B0 A0 a a' b b' a a' G F x y p).
Local Definition reversed_attachment :=
  equality_path_rebase false g S (attached observed) (attached observed) (attached raw)
    (reflT S (attached observed)) attachment_comparison.
Local Definition prefix_comparison :=
  equality_path_rebase true g S (attached observed) (attached raw) prefix reversed_attachment
    (equality_normalization_naturality g A0 a a' GF eta x y p).
Definition retract_comparison_lift_unit :=
  equality_path_rebase true g T lift (normalize prefix) p
    (fixed_endpoint_transport_congruence false true g A (returned x) x y (unit x)
      (attached observed) prefix prefix_comparison)
    (fixed_endpoint_transport_roundtrip false false g A x y p (returned x) (unit x)).

Theorem retract_comparison_lift_unit_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)) ->
  derivable Sigma (j_tm (B :: Gamma) G (wk_ty 1 A)) ->
  derivable Sigma (j_tm (A :: Gamma) eta (eqT (wk_ty 1 A) GF (var 0))) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p T) ->
  derivable Sigma (j_tm Gamma retract_comparison_lift_unit (eqT T lift p)).
Proof.
  intros checked At Bt Ft Gt eta_t xt yt pt.
  assert (gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall t u, eqT A t u = cell Eq g A t u).
  { intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ At). }
  assert (image_t : forall t, derivable Sigma (j_tm Gamma t A) ->
    derivable Sigma (j_tm Gamma (image t) B)).
  { intros t tt. exact (constant_body_instance Sigma Gamma A B F t checked Ft tt). }
  assert (returned_t : forall t, derivable Sigma (j_tm Gamma t A) ->
    derivable Sigma (j_tm Gamma (returned t) A)).
  { intros t tt. exact (constant_body_instance Sigma Gamma B A G (image t) checked Gt (image_t t tt)). }
  assert (unit_t : forall t, derivable Sigma (j_tm Gamma t A) ->
    derivable Sigma (j_tm Gamma (unit t) (cell Eq g A (returned t) t))).
  { intros t tt. assert (args : derivable Sigma (j_args Gamma [t] [A])).
    { apply arguments_ext_iff. split.
      - apply arguments_empty_iff. exact (term_context _ _ _ _ tt).
      - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
    pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [A] [t] eta _
      checked args eta_t) as applied.
    unfold GF in applied.
    rewrite subst_eqT, EqualityPointElimination.substitute_at_one_weakening, compose_open_terms_instance, shape in applied.
    exact applied. }
  pose proof (compose_open_terms_typed Sigma Gamma A B A G F checked Gt Ft) as GF_t.
  pose proof (constant_result_congruence_composition_typed g A0 B0 A0 a a' b b' a a' G F x
    Sigma Gamma y p checked At Bt At xt yt pt Ft Gt) as composition.
  pose proof (equality_normalization_naturality_typed g A0 a a' GF eta x Sigma Gamma y p
    checked At xt yt pt GF_t eta_t) as natural.
  rewrite normalization_naturality_type_expansion in natural.
  unfold GF in natural. rewrite !compose_open_terms_instance in natural.
  change (derivable Sigma (j_tm Gamma (equality_normalization_naturality g A0 a a' GF eta x y p)
    (eqT S (attached raw) prefix))) in natural.
  change (derivable Sigma (j_tm Gamma (constant_result_congruence_composition g A0 B0 A0 a a' b b' a a' G F x y p) (eqT (eqT A (returned x) (returned y)) raw observed))) in composition.
  rewrite shape in composition.
  assert (raw_t : derivable Sigma (j_tm Gamma raw (cell Eq g A (returned x) (returned y)))).
  { unfold returned,image. rewrite <- !compose_open_terms_instance. fold GF.
    pose proof (constant_result_congruence_typed Sigma Gamma g A A GF x y p
      checked At At gap (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t At)
      GF_t xt yt pt) as action.
    rewrite shape in action. exact action. }
  assert (observed_t : derivable Sigma (j_tm Gamma observed (cell Eq g A (returned x) (returned y)))).
  { assert (B_gap : derivable Sigma (j_side (s_gap Eq g B)))
      by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
    pose proof (constant_result_congruence_typed Sigma Gamma g A B F x y p checked At Bt gap
      (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t Bt) Ft xt yt pt) as q_t.
    rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ Bt) in q_t.
    pose proof (constant_result_congruence_typed Sigma Gamma g B A G (image x) (image y) q
      checked Bt At B_gap (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t At)
      Gt (image_t x xt) (image_t y yt) q_t) as other.
    rewrite shape in other. exact other. }
  pose proof (target_transport_path_change_typed g A (returned x) (returned y) y (unit y) Sigma Gamma
    raw observed _ checked At gap (returned_t x xt) (returned_t y yt) yt (unit_t y yt)
    raw_t observed_t composition) as compare.
  pose proof (target_transport_typed Sigma Gamma g A (returned x) (returned y) y observed (unit y)
    checked At gap (returned_t x xt) (returned_t y yt) yt observed_t (unit_t y yt)) as attached_t.
  fold attached S in attached_t,compare.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked attached_t)) as St.
  assert (S_gap : derivable Sigma (j_side (s_gap Eq g S)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (S_shape : forall t u, eqT S t u = cell Eq g S t u).
  { intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ St). }
  rewrite S_shape in compare,natural.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked natural)))
    as [attached_raw_t prefix_t].
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ St attached_t) as attached_refl.
  change (derivable Sigma (j_tm Gamma (reflT S (attached observed))
    (eqT S (attached observed) (attached observed)))) in attached_refl.
  rewrite S_shape in attached_refl.
  pose proof (equality_path_rebase_typed Sigma Gamma false g S (attached observed) (attached observed) (attached raw)
    (reflT S (attached observed)) _ checked St S_gap attached_t attached_t attached_raw_t
    attached_refl compare) as reversed.
  pose proof (equality_path_rebase_typed Sigma Gamma true g S (attached observed) (attached raw) prefix
    _ _ checked St S_gap attached_t attached_raw_t prefix_t reversed natural) as joined.
  rewrite <- S_shape in joined.
  pose proof (fixed_endpoint_transport_congruence_typed false true g A (returned x) x y (unit x)
    Sigma Gamma (attached observed) prefix _ checked At gap (returned_t x xt) xt yt (unit_t x xt)
    attached_t prefix_t joined) as lifted.
  pose proof (fixed_endpoint_transport_roundtrip_typed false false g A x y p Sigma Gamma (returned x)
    (unit x) checked At gap xt (returned_t x xt) yt (unit_t x xt) pt) as cancelled.
  fold normalize prefix in cancelled. fold normalize in lifted.
  assert (Tt : derivable Sigma (j_ty Gamma T)).
  { exact (Logic.proj2 (term_presupposition _ _ _ _ checked pt)). }
  assert (T_gap : derivable Sigma (j_side (s_gap Eq g T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (T_shape : forall t u, eqT T t u = cell Eq g T t u)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Tt)).
  change (derivable Sigma (j_tm Gamma
    (fixed_endpoint_transport_roundtrip false false g A x y p (returned x) (unit x))
    (eqT T (normalize prefix) p))) in cancelled.
  rewrite T_shape in lifted,cancelled |- *.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked lifted)))
    as [lift_t middle_t].
  exact (equality_path_rebase_typed Sigma Gamma true g T lift (normalize prefix) p
    _ _ checked Tt T_gap lift_t middle_t pt lifted cancelled).
Qed.
End Unit.

Lemma retract_comparison_lift_substitution rho g A0 B0 a a' b b' F G eta x y q :
  sub rho (retract_comparison_lift g A0 B0 a a' b b' F G eta x y q) =
  retract_comparison_lift g (sub_ty rho A0) (sub_ty rho B0)
    (sub rho a) (sub rho a') (sub rho b) (sub rho b')
    (sub (up_sub 1 rho) F) (sub (up_sub 1 rho) G) (sub (up_sub 1 rho) eta)
    (sub rho x) (sub rho y) (sub rho q).
Proof.
  unfold retract_comparison_lift, ConstantResultRetractionPaths.attached,
    ConstantResultRetractionPaths.observed, ConstantResultRetractionPaths.source_image,
    ConstantResultRetractionPaths.returned, ConstantResultRetractionPaths.unit,
    ConstantResultRetractionPaths.A, ConstantResultRetractionPaths.B.
  rewrite fixed_endpoint_transport_substitution, target_transport_substitution,
    constant_result_congruence_substitution, !subst_instantiated_source.
  cbn [sub_args map length].
  unfold ConstantResultRetractionPaths.source_image.
  rewrite !subst_instantiated_source.
  cbn [sub_args map length].
  reflexivity.
Qed.

Section NormalizeComparison.
Context (g : nat) (A : ty) (u v x y ux vy first last cap : tm).
Local Definition before := cell Eq g A u v.
Local Definition after := cell Eq g A x y.
Local Definition attach t := target_transport g A u v y t vy.
Local Definition normalize_observation t :=
  fixed_endpoint_transport false true g A u x y ux (attach t).

Definition normalize_observation_comparison :=
  fixed_endpoint_transport_congruence false true g A u x y ux (attach first) (attach last)
    (target_transport_path_change g A u v y vy first last cap).

Theorem normalize_observation_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma ux (cell Eq g A u x)) ->
  derivable Sigma (j_tm Gamma vy (cell Eq g A v y)) ->
  derivable Sigma (j_tm Gamma first before) ->
  derivable Sigma (j_tm Gamma last before) ->
  derivable Sigma (j_tm Gamma cap (eqT before first last)) ->
  derivable Sigma (j_tm Gamma normalize_observation_comparison
    (eqT after (normalize_observation first) (normalize_observation last))).
Proof.
  intros checked At gap ut vt xt yt uxt vyt first_t last_t cap_t.
  pose proof (target_transport_path_change_typed g A u v y vy Sigma Gamma first last cap
    checked At gap ut vt yt vyt first_t last_t cap_t) as moved.
  assert (attach_t : forall t, derivable Sigma (j_tm Gamma t before) ->
    derivable Sigma (j_tm Gamma (attach t) (cell Eq g A u y))).
  { intros t tt. exact (target_transport_typed Sigma Gamma g A u v y t vy checked At gap ut vt yt tt vyt). }
  exact (fixed_endpoint_transport_congruence_typed false true g A u x y ux
    Sigma Gamma (attach first) (attach last) _ checked At gap ut xt yt uxt
    (attach_t first first_t) (attach_t last last_t) moved).
Qed.
End NormalizeComparison.
