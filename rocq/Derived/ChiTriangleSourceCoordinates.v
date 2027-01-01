From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require CompleteSubstitution.
From CaTTExp.Facts Require CoherenceSound.
From CaTTExp.Facts Require ConeSubstitution.
From CaTTExp.Facts Require CylinderEvaluationPostcomposition.
From CaTTExp.Facts Require PasteSubstitution.
From CaTTExp.Facts Require PullbackConeCenterComputation.
From CaTTExp.Facts Require PullbackConeComparison.
From CaTTExp.Facts Require PullbackEndpointProjectionPasting.
From CaTTExp.Facts Require Presupposition.
From CaTTExp.Facts Require RunSound.
From CaTTExp.Facts Require SelfPullDataSubstitution.
From CaTTExp.Facts Require SubstitutionJudgment.
From CaTTExp.Facts Require TermFormation.
From CaTTExp.Facts Require UnaryArrowTransport.
From CaTTExp.Facts Require ContractionReflexivityTyping.
From CaTTExp.Facts Require DirectedEndpointTransportLaws.
From CaTTExp.Facts Require ResultTypeFormation.
From CaTTExp.Facts Require PullbackConeBaseNaturality.
From CaTTExp.Derived Require ChiForwardCoordinateReturn.
From CaTTExp.Derived Require ChiLeftInverse.
From CaTTExp.Derived Require ChiPostMapPasting.

Module ChiTriangleSourcePosting.
(* Compare direct and iterated posting in the first triangle's source path. *)
Import Judgments.
Import CompleteSubstitution CoherenceSound ConeSubstitution CylinderEvaluationPostcomposition PasteSubstitution PullbackConeCenterComputation PullbackConeComparison PullbackEndpointProjectionPasting Presupposition RunSound SelfPullDataSubstitution SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Section Source.
Context (W V T E roundtrip t h a comma normalized : tm).
Definition restricted := thenm V T E h a.
Definition moved := thenm W W V roundtrip t.
Definition before := thenm W V E t restricted.
Definition after := thenm W W E roundtrip before.
Definition original := thenm W V E moved restricted.
Definition first := thenm W T E (thenm W V T t h) a.
Definition second := thenm W T E (thenm W V T moved h) a.
Local Definition direct := post W V E restricted moved t comma.
Definition normalize :=
  post W T E a (thenm W V T moved h) (thenm W V T t h) normalized.
Local Definition start_original :=
  cylinder_endpoint_chain W E before original after
    (reverse_map_equality W E original before direct) (assoc3 W W V E roundtrip t restricted).
Definition chi_triangle_normalized_source_path :=
  glue (mH W E) [before; first; second; original; after]
    [(1, 0, assoc3 W V T E t h a); (2, 1, normalize);
     (2, 3, assoc3 W V T E moved h a); (3, 4, assoc3 W W V E roundtrip t restricted)] 0 4.
Definition chi_triangle_source_posting_type :=
  eqq W E before after start_original chi_triangle_normalized_source_path.
End Source.

Local Definition parameters :=
  [star; star; star; star;
   mapT (v 0) (v 0); mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3);
   eqm (v 0) (v 1) (thenm (v 0) (v 0) (v 1) (v 4) (v 5)) (v 5);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (thenm (v 0) (v 0) (v 1) (v 4) (v 5)) (v 6))
     (thenm (v 0) (v 1) (v 2) (v 5) (v 6));
   eqq (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (thenm (v 0) (v 0) (v 1) (v 4) (v 5)) (v 6))
     (thenm (v 0) (v 1) (v 2) (v 5) (v 6))
     (post (v 0) (v 1) (v 2) (v 6) (thenm (v 0) (v 0) (v 1) (v 4) (v 5)) (v 5) (v 8)) (v 9)].
Local Definition template_type :=
  chi_triangle_source_posting_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1).
Local Definition direct_type W V T E f g h a edge :=
  let before := thenm W V E f (thenm V T E h a) in
  let after := thenm W V E g (thenm V T E h a) in
  let left := thenm W T E (thenm W V T f h) a in
  let right := thenm W T E (thenm W V T g h) a in
  eqq W E before after (post W V E (thenm V T E h a) f g edge)
    (glue (mH W E) [before; left; right; after]
      [(1, 0, assoc3 W V T E f h a); (1, 2, post W T E a (thenm W V T f h) (thenm W V T g h)
        (post W V T h f g edge)); (2, 3, assoc3 W V T E g h a)] 0 3).
Local Definition direct_parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3);
   eqm (v 0) (v 1) (v 4) (v 5)].
Local Definition direct_comparison W V T E f g h a edge :=
  gencoh direct_parameters (direct_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; V; T; E; f; g; h; a; edge].

Local Definition reconstruct_type W E a b c d e ba cb cd de direct :=
  eqq W E a e (cylinder_endpoint_chain W E a d e (reverse_map_equality W E d a direct) de)
    (glue (mH W E) [a; b; c; d; e] [(1, 0, ba); (2, 1, cb); (2, 3, cd); (3, 4, de)] 0 4).
Local Definition reconstruct_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 3) (v 2); eqm (v 0) (v 1) (v 4) (v 3); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 5) (v 2);
   eqq (v 0) (v 1) (v 5) (v 2) (v 11)
     (glue (mH (v 0) (v 1)) [v 5; v 4; v 3; v 2] [(1, 0, v 9); (1, 2, v 8); (2, 3, v 7)] 0 3)].
Local Definition reconstruct W E a b c d e ba cb cd de direct compared :=
  gencoh reconstruct_parameters
    (reconstruct_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
    [W; E; a; b; c; d; e; ba; cb; cd; de; direct; compared].

Local Definition middle_type W E a b c d ba cb cb' cd :=
  let path x := glue (mH W E) [d; c; b; a] [(1, 0, cd); (1, 2, x); (2, 3, ba)] 0 3 in
  eqq W E d a (path cb) (path cb').
Local Definition middle_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 3) (v 2); eqm (v 0) (v 1) (v 4) (v 3); eqm (v 0) (v 1) (v 4) (v 3);
   eqm (v 0) (v 1) (v 4) (v 5); eqq (v 0) (v 1) (v 4) (v 3) (v 7) (v 8)].
Local Definition middle W E a b c d ba cb cb' cd compared :=
  gencoh middle_parameters (middle_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
    [W; E; a; b; c; d; ba; cb; cb'; cd; compared].

Section Assembly.
Context (W V T E roundtrip t h a comma normalized normalized_comparison : tm).
Local Definition assembled_moved := thenm W W V roundtrip t.
Local Definition composite := thenm V T E h a.
Local Definition ot := thenm W V T assembled_moved h.
Local Definition nt := thenm W V T t h.
Local Definition ox := thenm W V E assembled_moved composite.
Local Definition nx := thenm W V E t composite.
Local Definition old_flat := thenm W T E ot a.
Local Definition new_flat := thenm W T E nt a.
Local Definition direct_post := post W V E composite assembled_moved t comma.
Local Definition early := post W V T h assembled_moved t comma.
Local Definition assembled_before := post W T E a ot nt early.
Local Definition assembled_after := post W T E a ot nt normalized.
Local Definition early_assoc := assoc3 W V T E assembled_moved h a.
Local Definition late_assoc := assoc3 W V T E t h a.
Local Definition later_assoc := assoc3 W W V E roundtrip t composite.
Local Definition assembled_last := thenm W W E roundtrip nx.
Local Definition route e :=
  glue (mH W E) [ox; old_flat; new_flat; nx] [(1, 0, early_assoc); (1, 2, e); (2, 3, late_assoc)] 0 3.
Local Definition compared_post :=
  PullbackConeCenterComputation.post_equation W T E a ot nt early normalized normalized_comparison.
Local Definition normalized_direct :=
  PullbackConeComparison.square_chain W E ox nx direct_post (route assembled_before) (route assembled_after)
    (direct_comparison W V T E assembled_moved t h a comma)
    (middle W E nx new_flat old_flat ox late_assoc assembled_before assembled_after early_assoc compared_post).
Local Definition template_witness :=
  reconstruct W E nx new_flat old_flat ox assembled_last late_assoc assembled_after early_assoc later_assoc direct_post normalized_direct.
End Assembly.

Local Definition template :=
  template_witness (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma context_typed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 40 [] _ empty). vm_compute. reflexivity.
Qed.
Local Lemma template_typed : derivable [] (j_tm (tel_ctx parameters) template template_type).
Proof. apply (run_at_sound [] 51 58 _ _ context_typed). vm_compute. reflexivity. Qed.

Definition chi_triangle_source_posting W V T E roundtrip t h a comma normalized normalized_comparison :=
  template[! [normalized_comparison; normalized; comma; a; h; t; roundtrip; E; T; V; W]].
Local Lemma template_instance W V T E roundtrip t h a comma normalized normalized_comparison :
  template_type[^ [normalized_comparison; normalized; comma; a; h; t; roundtrip; E; T; V; W]] =
  chi_triangle_source_posting_type W V T E roundtrip t h a comma normalized.
Proof. lazymatch goal with |- ?left = ?right => exact (eq_refl right <: left = right) end. Qed.

Theorem chi_triangle_source_posting_typed Sigma Gamma W V T E roundtrip t h a comma normalized normalized_comparison :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma roundtrip (mapT W W)) -> derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) -> derivable Sigma (j_tm Gamma a (mapT T E)) ->
  derivable Sigma (j_tm Gamma comma (eqm W V (thenm W W V roundtrip t) t)) ->
  derivable Sigma (j_tm Gamma normalized (eqm W T (thenm W V T (thenm W W V roundtrip t) h) (thenm W V T t h))) ->
  derivable Sigma (j_tm Gamma normalized_comparison (eqq W T (thenm W V T (thenm W W V roundtrip t) h)
    (thenm W V T t h) (post W V T h (thenm W W V roundtrip t) t comma) normalized)) ->
  derivable Sigma (j_tm Gamma (chi_triangle_source_posting W V T E roundtrip t h a comma normalized normalized_comparison)
    (chi_triangle_source_posting_type W V T E roundtrip t h a comma normalized)).
Proof.
  intros registry W_type V_type T_type E_type roundtrip_type t_type h_type a_type comma_type normalized_type comparison_type.
  set (args := [normalized_comparison; normalized; comma; a; h; t; roundtrip; E; T; V; W]).
  assert (input : derivable Sigma (j_sub Gamma args (tel_ctx parameters))).
  { apply substitution_iff. split; [exact (derivable_registry_extension [] Sigma _ context_typed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input
    (derivable_registry_extension [] Sigma _ template_typed)) as checked.
  unfold args in checked. now rewrite template_instance in checked.
Qed.
End ChiTriangleSourcePosting.

Module ChiTriangleSourceReturn.
(* The lower four source transports factor through the left comma-coordinate return. *)
Import Judgments.
Import CompleteSubstitution ContractionReflexivityTyping ConeSubstitution DirectedEndpointTransportLaws CylinderEvaluationPostcomposition PasteSubstitution Presupposition ResultTypeFormation PullbackConeBaseNaturality PullbackConeComparison PullbackEndpointProjectionPasting RunSound SelfPullDataSubstitution SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ChiForwardCoordinateReturn ChiLeftInverse ChiPostMapPasting.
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
Definition raw := thenm W A L f d.
Definition ta := thenm L T E t a.
Definition gta := thenm A L E d ta.
Definition start := thenm W A E f gta.
Definition x1 := thenm W L E raw ta.
Definition x2 := thenm W L E k ta.
Definition x3 := thenm W T E q a.
Definition with_k := thenm W L T k t.
Definition y1 := thenm W T E with_k a.
Local Definition d_t := thenm A L T d t.
Local Definition flat_A := thenm A T E d_t a.
Local Definition y2 := thenm W A E f flat_A.
Local Definition f_d_t := thenm W A T f d_t.
Local Definition y3 := thenm W T E f_d_t a.
Definition through_k :=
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

Local Lemma four_endpoint_paths_substitution sigma W X a b c d e l m n p :
  sub sigma (four_endpoint_paths W X a b c d e l m n p) =
  four_endpoint_paths (sub sigma W) (sub sigma X) (sub sigma a) (sub sigma b) (sub sigma c)
    (sub sigma d) (sub sigma e) (sub sigma l) (sub sigma m) (sub sigma n) (sub sigma p).
Proof. unfold four_endpoint_paths; now rewrite subst_glue, subst_mH. Qed.

Local Lemma left_forward_coordinate_return_substitution sigma W A L T f d t q k beta_f beta_k :
  sub sigma (chi_left_forward_coordinate_return W A L T f d t q k beta_f beta_k) =
  chi_left_forward_coordinate_return (sub sigma W) (sub sigma A) (sub sigma L) (sub sigma T)
    (sub sigma f) (sub sigma d) (sub sigma t) (sub sigma q) (sub sigma k) (sub sigma beta_f) (sub sigma beta_k).
Proof.
  unfold chi_left_forward_coordinate_return, chain_three_maps,
    ChiForwardCoordinateReturn.prestart, ChiForwardCoordinateReturn.raw_left, PullbackEndpointProjectionPasting.post_path.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  rewrite reverse_map_equality_substitution, subst_assoc3, PullbackConeBaseNaturality.unary_post_path_substitution.
  now rewrite !subst_thenm.
Qed.

Local Lemma through_k_substitution sigma W L T E t q k a beta_k :
  sub sigma (through_k W L T E t q k a beta_k) =
  through_k (sub sigma W) (sub sigma L) (sub sigma T) (sub sigma E) (sub sigma t)
    (sub sigma q) (sub sigma k) (sub sigma a) (sub sigma beta_k).
Proof.
  unfold through_k, x2, x3, y1, with_k, ta, PullbackEndpointProjectionPasting.post_path.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  rewrite subst_assoc3, PullbackConeBaseNaturality.unary_post_path_substitution.
  now rewrite !subst_thenm.
Qed.

Local Lemma lower_source_type_substitution sigma W A L T E f d t q k a endp beta_f beta_k last :
  sub_ty sigma (chi_triangle_lower_source_type W A L T E f d t q k a endp beta_f beta_k last) =
  chi_triangle_lower_source_type (sub sigma W) (sub sigma A) (sub sigma L) (sub sigma T) (sub sigma E)
    (sub sigma f) (sub sigma d) (sub sigma t) (sub sigma q) (sub sigma k) (sub sigma a)
    (sub sigma endp) (sub sigma beta_f) (sub sigma beta_k) (sub sigma last).
Proof.
  unfold chi_triangle_lower_source_type; rewrite subst_eqq.
  unfold chi_triangle_lower_source_path, chi_triangle_lower_source_rebased_path.
  rewrite four_endpoint_paths_substitution, through_k_substitution, subst_glue, subst_mH.
  cbn [sub_args map].
  unfold start, x1, x2, x3, y2, y3, f_d_t, flat_A, gta, ta, raw, d_t, PullbackEndpointProjectionPasting.post_path.
  rewrite reverse_map_equality_substitution, subst_wh, !subst_assoc3, !PullbackConeBaseNaturality.unary_post_path_substitution,
    left_forward_coordinate_return_substitution.
  now rewrite !subst_thenm.
Qed.

Local Lemma template_instance W A L T E f d t q k a endp beta_f beta_k last :
  template_type[^ [last; beta_k; beta_f; endp; a; k; q; t; d; f; E; T; L; A; W]] =
  chi_triangle_lower_source_type W A L T E f d t q k a endp beta_f beta_k last.
Proof. unfold template_type. rewrite lower_source_type_substitution. reflexivity. Qed.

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

Local Definition cancellation_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 3) (v 2); eqm (v 0) (v 1) (v 4) (v 3); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 5) (v 6)].
Local Definition source_inward W E c b f g d l m n p :=
  glue (mH W E) [d; g; f; b; c] [(1, 0, p); (2, 1, n); (2, 3, m); (3, 4, l)] 0 4.
Local Definition source_outward W E c b f g d l m n p :=
  glue (mH W E) [c; b; f; g; d] [(1, 0, l); (2, 1, m); (2, 3, n); (3, 4, p)] 0 4.
Local Definition cancellation_type W E c b f g d l m n p :=
  eqq W E c c (cylinder_endpoint_chain W E c d c (source_outward W E c b f g d l m n p) (source_inward W E c b f g d l m n p))
    (reflT (mapT W E) c).

Local Definition source_cancellation W E c b f g d l m n p :=
  gencoh cancellation_parameters
    (cancellation_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; E; c; b; f; g; d; l; m; n; p].
Local Lemma source_cancellation_typed Sigma Gamma W E c b f g d l m n p :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma c (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma f (mapT W E)) -> derivable Sigma (j_tm Gamma g (mapT W E)) ->
  derivable Sigma (j_tm Gamma d (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E b c)) -> derivable Sigma (j_tm Gamma m (eqm W E f b)) ->
  derivable Sigma (j_tm Gamma n (eqm W E f g)) -> derivable Sigma (j_tm Gamma p (eqm W E g d)) ->
  derivable Sigma (j_tm Gamma (source_cancellation W E c b f g d l m n p) (cancellation_type W E c b f g d l m n p)).
Proof.
  intros registry W_type E_type c_type b_type f_type g_type d_type l_type m_type n_type p_type.
  set (D := tel_ctx cancellation_parameters).
  set (A := cancellation_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [p; n; m; l; d; g; f; b; c; E; W]).
  assert (generic : derivable [] (j_tm D (source_cancellation (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4)
    (v 3) (v 2) (v 1) (v 0)) A)).
  { assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
    apply (run_sound [] 76 [] _ empty). vm_compute. reflexivity. }
  pose proof (derivable_registry_extension [] Sigma _ generic) as typed.
  assert (input : derivable Sigma (j_sub Gamma args D)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ typed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input typed) as result.
  assert (instance : cancellation_type W E c b f g d l m n p = A[^ args]) by (lazy; reflexivity).
  now rewrite <- instance in result.
Qed.

Definition chi_triangle_source_loop W E c d up down := cylinder_endpoint_chain W E c d c up down.
Definition chi_triangle_source_return W E c b f g d l m n p up down up_eq down_eq :=
  let up' := source_outward W E c b f g d l m n p in
  let down' := source_inward W E c b f g d l m n p in
  PullbackConeComparison.square_chain W E c c (chi_triangle_source_loop W E c d up down)
    (chi_triangle_source_loop W E c d up' down') (reflT (mapT W E) c)
    (chi_map_paste_congruence W E c d c up up' down down' up_eq down_eq)
    (source_cancellation W E c b f g d l m n p).

Theorem chi_triangle_source_return_typed Sigma Gamma W E c b f g d l m n p up down up_eq down_eq :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma c (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma f (mapT W E)) -> derivable Sigma (j_tm Gamma g (mapT W E)) ->
  derivable Sigma (j_tm Gamma d (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E b c)) -> derivable Sigma (j_tm Gamma m (eqm W E f b)) ->
  derivable Sigma (j_tm Gamma n (eqm W E f g)) -> derivable Sigma (j_tm Gamma p (eqm W E g d)) ->
  derivable Sigma (j_tm Gamma up_eq (eqq W E c d up (source_outward W E c b f g d l m n p))) ->
  derivable Sigma (j_tm Gamma down_eq (eqq W E d c down (source_inward W E c b f g d l m n p))) ->
  derivable Sigma (j_tm Gamma (chi_triangle_source_return W E c b f g d l m n p up down up_eq down_eq)
    (eqq W E c c (chi_triangle_source_loop W E c d up down) (reflT (mapT W E) c))).
Proof.
  intros registry W_type E_type c_type b_type f_type g_type d_type l_type m_type n_type p_type upper lower.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry upper)) as upper_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ upper_formed) as (_ & up_type & up'_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry lower)) as lower_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ lower_formed) as (_ & down_type & down'_type & _).
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W E c d c _ _ _ _ _ _
    W_type E_type c_type d_type c_type up_type up'_type down_type down'_type upper lower) as normalized.
  pose proof (source_cancellation_typed Sigma Gamma W E c b f g d l m n p registry
    W_type E_type c_type b_type f_type g_type d_type l_type m_type n_type p_type) as cancelled.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry normalized)) as normalized_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ normalized_formed) as (_ & original_type & normalized_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry cancelled)) as cancelled_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ cancelled_formed) as (_ & _ & identity_type & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W E c c _ _ _ _ _
    W_type E_type c_type c_type original_type normalized_type identity_type normalized cancelled).
Qed.
End ChiTriangleSourceReturn.
