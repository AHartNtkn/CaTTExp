(* Normalize either projection of a comparison of posted paths. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DiagonalPathComparison DiagonalRetractionPasting ProductProjectionTyping
  PullbackFormation RelativeZeroProjectionBeta RelativeZeroTransportNormalization SphereBridgeTyping
  EqualityDifferenceReadback EqualityTargetTransportLaws EqualityPathTransport EqualityPointElimination
  ContractionReflexivityTyping DiagonalPathSubstitution ConeSubstitution EqualityTelescopeFormation PasteSubstitution
  RenamingSound RenamingSyntax RenamingSubstitution SourceSubstitution TypedRenaming PostSquareReflexivity PostUnaryEqComparison Presupposition ResultTypeFormation.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Projection.
Context (first : bool) (W X B p a b h k : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition ad := thenm W X D a d.
Local Definition bd := thenm W X D b d.
Local Definition on_diagonal := fun e => DiagonalRetractionPasting.post W X D a b d e.
Local Definition projected := fun e => normalized_projection first W X B p a b (on_diagonal e).
Local Definition beta_h := normalized_projection_posted_beta first W X B p a b h.
Local Definition beta_k := normalized_projection_posted_beta first W X B p a b k.

Local Definition U := eqm W X a b.
Local Definition leg lambda := normalized_leg_change W X B p a b (on_diagonal h) first (on_diagonal k) lambda.

Local Definition projected_to_source lambda :=
  target_transport 1 U (projected k) (projected h) h (leg lambda) beta_h.

Definition diagonal_projected_comparison lambda :=
  fixed_endpoint_transport false true 1 U (projected k) h k (projected_to_source lambda) beta_k.

Theorem diagonal_projected_comparison_typed Sigma Gamma lambda :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma lambda (eqq W D ad bd (on_diagonal h) (on_diagonal k))) ->
  derivable Sigma (j_tm Gamma (diagonal_projected_comparison lambda) (eqq W X a b h k)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type.
  assert (D_type : derivable Sigma (j_tm Gamma D star)).
  { exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type). }
  assert (d_type : derivable Sigma (j_tm Gamma d (mapT X D))).
  { exact (diagonal_typed _ _ _ _ _ checked X_type B_type p_type). }
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type D_type a_type b_type h_type d_type) as hd_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type D_type a_type b_type k_type d_type) as kd_type.
  pose proof (normalized_projection_posted_beta_typed first W X B p a Sigma Gamma b h
    checked W_type X_type B_type p_type a_type b_type h_type) as left_beta.
  pose proof (normalized_projection_posted_beta_typed first W X B p a Sigma Gamma b k
    checked W_type X_type B_type p_type a_type b_type k_type) as right_beta.
  pose proof (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma first W X B p a b _
    checked W_type X_type B_type p_type a_type b_type hd_type) as projected_h.
  pose proof (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma first W X B p a b _
    checked W_type X_type B_type p_type a_type b_type kd_type) as projected_k.
  destruct (normalized_leg_change_with_beta W X B p a b (on_diagonal h) Sigma Gamma first (on_diagonal k) lambda
    checked W_type X_type B_type p_type a_type b_type hd_type kd_type lambda_type) as [leg_type _].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked h_type)) as U_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (target_transport_typed Sigma Gamma 1 U (projected k) (projected h) h (leg lambda) beta_h
    checked U_type gap projected_k projected_h h_type leg_type left_beta) as transported.
  exact (fixed_endpoint_transport_typed Sigma Gamma false true 1 U (projected k) h k _ beta_k
    checked U_type gap projected_k h_type k_type transported right_beta).
Qed.
End Projection.

Section PostedLeg.
Context (which : bool) (W X B p a b h : tm).
Local Definition U0 := eqm W X a b.
Local Definition D0 := D X B p.
Local Definition dz := d X B p.
Local Definition T0 := eqm W D0 (ad W X B p a) (bd W X B p b).
Local Definition post_path := on_diagonal W X B p a b.
Local Definition proj := projected which W X B p a b.
Local Definition beta := normalized_projection_posted_beta which W X B p a b.
Local Definition post_square k m := term (post_unary_eq_comparison W X D0 a b h k m dz).
Local Definition native_then_project k m :=
  normalized_leg_change W X B p a b (post_path h) which (post_path k) (post_square k m).
Local Definition path_to_source k m := target_transport 1 U0 (proj k) (proj h) h (native_then_project k m) (beta h).
Local Definition back_to_target k m := equality_path_rebase true 1 U0 (proj k) h k (path_to_source k m) m.
Local Definition naturality_type k m := eqT (cell Eq 1 U0 (proj k) k) (back_to_target k m) (beta k).

Local Definition rh := reflT U0 h.
Local Definition rp := reflT T0 (post_path h).
Local Definition rl := reflT U0 (proj h).
Local Definition posted_refl := post_square h rh.
Local Definition post_beta := post_square_reflexivity W X D0 dz a b h.
Local Definition norm_at_reflexivity :=
  normalized_leg_change W X B p a b (post_path h) which (post_path h) rp.
Local Definition leg_cap := normalized_leg_change_congruence W X B p a b (post_path h) (post_path h) which posted_refl rp post_beta.
Local Definition leg_is_identity := equality_path_rebase true 1 (cell Eq 1 U0 (proj h) (proj h))
  (native_then_project h rh) norm_at_reflexivity rl leg_cap
  (normalized_leg_beta W X B p a b (post_path h) which).
Local Definition before_beta := target_transport 1 U0 (proj h) (proj h) h rl (beta h).
Local Definition center_left := target_transport_path_change 1 U0 (proj h) (proj h) h (beta h)
  (native_then_project h rh) rl leg_is_identity.
Local Definition center_mid := target_transport_reflexivity 1 U0 (proj h) h (beta h).
Local Definition center_right :=
  equality_point_transport_beta true 1 U0 h (eq_point_type true 1 U0 (proj h)) (path_to_source h rh).
Local Definition center_tail := equality_path_rebase true 1 (cell Eq 1 U0 (proj h) h)
  (path_to_source h rh) before_beta (beta h) center_left center_mid.
Local Definition native_leg_center := equality_path_rebase true 1 (cell Eq 1 U0 (proj h) h)
  (back_to_target h rh) (path_to_source h rh) (beta h) center_right center_tail.

Local Lemma native_leg_center_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h U0) ->
  derivable Sigma (j_tm Gamma native_leg_center (naturality_type h rh)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked h_type)) as U_type.
  assert (U_gap : derivable Sigma (j_side (s_gap Eq 1 U0)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type D_type
    a_type b_type h_type d_type) as ph_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ph_type)) as T_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ U_type h_type) as rh_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ T_type ph_type) as rp_type.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X D0 a b h h rh dz
    checked W_type X_type D_type d_type a_type b_type h_type h_type rh_type) as posted_type.
  cbn zeta in posted_type. rewrite post_unary_eq_comparison_type in posted_type.
  pose proof (post_square_reflexivity_typed Sigma Gamma W X D0 dz a b h
    W_type X_type D_type d_type a_type b_type h_type) as post_beta_type.
  pose proof (normalized_leg_change_congruence_typed W X B p a b (post_path h) (post_path h) which
    Sigma Gamma posted_refl rp post_beta checked W_type X_type B_type p_type a_type b_type ph_type ph_type posted_type rp_type post_beta_type)
    as cap_type.
  destruct (normalized_leg_change_with_beta W X B p a b (post_path h) Sigma Gamma which (post_path h) rp
    checked W_type X_type B_type p_type a_type b_type ph_type ph_type rp_type) as [at_reflexivity beta_type].
  destruct (normalized_leg_change_with_beta W X B p a b (post_path h) Sigma Gamma which (post_path h) posted_refl
    checked W_type X_type B_type p_type a_type b_type ph_type ph_type posted_type) as [projected_refl _].
  pose proof (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma which W X B p a b (post_path h)
    checked W_type X_type B_type p_type a_type b_type ph_type) as proj_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ U_type proj_type) as rl_type.
  pose proof (normalized_projection_posted_beta_typed which W X B p a Sigma Gamma b h
    checked W_type X_type B_type p_type a_type b_type h_type) as beta_h_type.
  assert (loop_type : derivable Sigma (j_ty Gamma (cell Eq 1 U0 (proj h) (proj h))))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked rl_type)).
  assert (loop_gap : derivable Sigma (j_side (s_gap Eq 1 (cell Eq 1 U0 (proj h) (proj h)))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 (cell Eq 1 U0 (proj h) (proj h))
    (native_then_project h rh) norm_at_reflexivity rl leg_cap (normalized_leg_beta W X B p a b (post_path h) which)
    checked loop_type loop_gap projected_refl at_reflexivity rl_type cap_type beta_type) as id_type.
  pose proof (target_transport_typed Sigma Gamma 1 U0 (proj h) (proj h) h (native_then_project h rh) (beta h)
    checked U_type U_gap proj_type proj_type h_type projected_refl beta_h_type) as source_type.
  pose proof (target_transport_typed Sigma Gamma 1 U0 (proj h) (proj h) h rl (beta h)
    checked U_type U_gap proj_type proj_type h_type rl_type beta_h_type) as before_type.
  pose proof (target_transport_path_change_typed 1 U0 (proj h) (proj h) h (beta h)
    Sigma Gamma (native_then_project h rh) rl leg_is_identity
    checked U_type U_gap proj_type proj_type h_type beta_h_type projected_refl rl_type id_type) as left_type.
  pose proof (target_transport_reflexivity_typed 1 U0 (proj h) h (beta h) Sigma Gamma
    checked U_type U_gap proj_type h_type beta_h_type) as middle_type.
  pose proof (equality_point_type_formed Sigma Gamma true 1 U0 (proj h)
    checked U_type U_gap proj_type) as family_type.
  assert (guard : derivable Sigma (j_side (s_cells (wk_ty 1 (eq_point_type true 1 U0 (proj h))))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (source_at : derivable Sigma (j_tm Gamma (path_to_source h rh) ((eq_point_type true 1 U0 (proj h))[^ [h]])))
    by now rewrite EqualityPointElimination.point_argument_type.
  pose proof (equality_point_transport_beta_typed Sigma Gamma true 1 U0 h (eq_point_type true 1 U0 (proj h))
    (path_to_source h rh) checked U_type h_type U_gap family_type guard source_at) as right_type.
  rewrite EqualityPointElimination.point_argument_type in right_type.
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 U0 (proj h) h h (path_to_source h rh) rh
    checked U_type U_gap proj_type h_type h_type source_type rh_type) as returned_type.
  assert (span_type : derivable Sigma (j_ty Gamma (cell Eq 1 U0 (proj h) h)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked beta_h_type)).
  assert (span_gap : derivable Sigma (j_side (s_gap Eq 1 (cell Eq 1 U0 (proj h) h))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  unfold native_leg_center,center_tail,naturality_type.
  rewrite (formed_higher_equality_type Sigma Gamma 1 U0 (proj h) h _ _ span_type).
  eapply equality_path_rebase_typed; try eassumption.
  eapply equality_path_rebase_typed; eassumption.
Qed.
End PostedLeg.

Local Lemma naturality_type_substitution rho which W X B p a b h k m :
  sub_ty rho (naturality_type which W X B p a b h k m) =
  naturality_type which (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho h) (sub rho k) (sub rho m).
Proof.
  unfold naturality_type,back_to_target,path_to_source,native_then_project,post_square,proj,projected,beta,U0.
  assert (action : forall A u v, sub_ty rho (cell Eq 1 A u v) =
    cell Eq 1 (sub_ty rho A) (sub rho u) (sub rho v)) by reflexivity.
  rewrite subst_eqT, action, equality_path_rebase_substitution, target_transport_substitution,
    !normalized_projection_posted_beta_substitution, normalized_leg_change_substitution.
  change (sub rho (term ?c)) with (term (sub_cel rho c)).
  rewrite post_unary_eq_comparison_substitution.
  unfold post_path,on_diagonal,D0,D,dz,d,DiagonalRetractionPasting.post.
  now rewrite !normalized_projection_substitution, !DiagonalPathSubstitution.post_equation_substitution,
    subst_eqm, !diagonal_substitution, !pull_substitution.
Qed.

Section Naturality.
Context (which : bool) (W X B p a b h : tm).
Local Definition A := eqm W X a b.
Local Definition E := [eq_point_type true 1 A h;A].
Local Definition nature_motive :=
  naturality_type which (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 h) (var 1) (var 0).
Definition normalized_posted_leg_naturality k m :=
  con (ordinary_motive (ePt true 1 A h)) nature_motive (native_leg_center which W X B p a b h) [m;k].
Local Lemma nature_motive_at k m : nature_motive[^ [m;k]] = naturality_type which W X B p a b h k m.
Proof.
  unfold nature_motive. rewrite naturality_type_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [m;k]).
Qed.

Theorem normalized_posted_leg_naturality_typed Sigma Gamma k m :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h A) ->
  derivable Sigma (j_tm Gamma k A) ->
  derivable Sigma (j_tm Gamma m (eqT A h k)) ->
  derivable Sigma (j_tm Gamma (normalized_posted_leg_naturality k m) (naturality_type which W X B p a b h k m)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type k_type m_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked h_type)) as A_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_point_argument_action Sigma Gamma true 1 A h k m
    checked A_type h_type gap k_type m_type) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame b_type) as b'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame h_type) as h'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 A frame eq_refl) as k'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type true 1 A h) frame eq_refl) as m'.
  cbn [E length] in h'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 A))) in k'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 h)) (var 1)))) in m'.
  rewrite wk_ty_plus,wk_add in m'.
  unfold wk_ty,A in h',k',m'.
  rewrite ren_ty_as_sub, subst_eqm, <- !wk_as_sub in h',k'.
  assert (m'' : derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (eqq (wk 2 W) (wk 2 X) (wk 2 a) (wk 2 b) (wk 2 h) (var 1)))).
  { rewrite ren_ty_as_sub, subst_eqm, <- !wk_as_sub in m'. exact m'. }
  assert (motive_type : derivable Sigma (j_ty (E ++ Gamma) nature_motive)).
  { set (w := wk 2 W); set (x := wk 2 X); set (b0 := wk 2 B); set (p0 := wk 2 p);
    set (s := wk 2 a); set (t := wk 2 b); set (h0 := wk 2 h).
    pose proof (pull_typed _ _ _ _ _ _ _ checked X' X' B' p' p') as D_type.
    pose proof (diagonal_typed _ _ _ _ _ checked X' B' p') as d_type.
    pose proof (post_unary_eq_comparison_typed Sigma (E ++ Gamma) w x (D x b0 p0) s t h0 (var 1) (var 0) (d x b0 p0)
      checked W' X' D_type d_type a' b' h' k' m'') as posted.
    cbn zeta in posted. rewrite post_unary_eq_comparison_type in posted.
    pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W' X' D_type a' b' h' d_type) as ph.
    pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W' X' D_type a' b' k' d_type) as pk.
    destruct (normalized_leg_change_with_beta w x b0 p0 s t (on_diagonal w x b0 p0 s t h0) Sigma (E ++ Gamma)
      which (on_diagonal w x b0 p0 s t (var 1)) (post_square w x b0 p0 s t h0 (var 1) (var 0))
      checked W' X' B' p' a' b' ph pk posted) as [step _].
    pose proof (normalized_projection_posted_beta_typed which w x b0 p0 s Sigma (E ++ Gamma) t h0
      checked W' X' B' p' a' b' h') as cap_h.
    pose proof (normalized_projection_posted_beta_typed which w x b0 p0 s Sigma (E ++ Gamma) t (var 1)
      checked W' X' B' p' a' b' k') as cap_k.
    pose proof (RelativeZeroProjectionBeta.normalized_projection_typed Sigma (E ++ Gamma) which w x b0 p0 s t _
      checked W' X' B' p' a' b' ph) as proj_h.
    pose proof (RelativeZeroProjectionBeta.normalized_projection_typed Sigma (E ++ Gamma) which w x b0 p0 s t _
      checked W' X' B' p' a' b' pk) as proj_k.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked h')) as U_type.
    assert (U_gap : derivable Sigma (j_side (s_gap Eq 1 (eqm w x s t))))
      by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
    pose proof (target_transport_typed Sigma (E ++ Gamma) 1 (eqm w x s t)
      (projected which w x b0 p0 s t (var 1)) (projected which w x b0 p0 s t h0) h0
      (native_then_project which w x b0 p0 s t h0 (var 1) (var 0)) (normalized_projection_posted_beta which w x b0 p0 s t h0)
      checked U_type U_gap proj_k proj_h h' step cap_h) as initial.
    pose proof (equality_path_rebase_typed Sigma (E ++ Gamma) true 1 (eqm w x s t)
      (projected which w x b0 p0 s t (var 1)) h0 (var 1) (path_to_source which w x b0 p0 s t h0 (var 1) (var 0)) (var 0)
      checked U_type U_gap proj_k h' k' initial m'') as first_result.
    unfold nature_motive,naturality_type. apply equality_type_formation_at_last_gap; [|exact first_result|exact cap_k].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked cap_k)). }
  assert (guard : derivable Sigma (j_side (s_cells nature_motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (branch : derivable Sigma (j_tm Gamma (native_leg_center which W X B p a b h)
    (nature_motive[^ eq_point_data 1 A h]))).
  { unfold eq_point_data. rewrite nature_motive_at. now apply native_leg_center_typed. }
  unfold normalized_posted_leg_naturality. rewrite <- nature_motive_at.
  now apply equality_point_elimination_typed.
Qed.
End Naturality.

Section RecoverLeg.
Context (which : bool) (W X B p a b h k lambda : tm).
Local Definition A0 := eqm W X a b.
Local Definition left_proj := projected which W X B p a b h.
Local Definition right_proj := projected which W X B p a b k.
Local Definition left_beta := normalized_projection_posted_beta which W X B p a b h.
Local Definition right_beta := normalized_projection_posted_beta which W X B p a b k.
Local Definition chosen := diagonal_projected_comparison which W X B p a b h k lambda.
Local Definition from_lambda := leg which W X B p a b h k lambda.
Local Definition from_chosen := native_then_project which W X B p a b h k chosen.
Local Definition left_route := projected_to_source which W X B p a b h k lambda.
Local Definition right_route := path_to_source which W X B p a b h k chosen.
Local Definition final_span := cell Eq 1 A0 right_proj k.
Local Definition final_via_lambda := equality_path_rebase true 1 A0 right_proj h k left_route chosen.
Local Definition final_via_chosen := equality_path_rebase true 1 A0 right_proj h k right_route chosen.
Local Definition first_comparison := target_transport_agrees_rebase 1 A0 h k chosen right_proj left_route.
Local Definition move_back := fixed_endpoint_transport_roundtrip false true 1 A0 right_proj k right_beta h left_route.
Local Definition inverse_move := target_transport 1 A0 right_proj h k left_route chosen.
Local Definition first_comparison_reversed :=
  equality_path_rebase false 1 final_span final_via_lambda final_via_lambda inverse_move
    (reflT final_span final_via_lambda) first_comparison.
Local Definition left_natural :=
  equality_path_rebase true 1 final_span final_via_lambda inverse_move right_beta
    first_comparison_reversed move_back.
Local Definition left_matches_right :=
  equality_path_rebase false 1 final_span final_via_lambda right_beta final_via_chosen left_natural
    (normalized_posted_leg_naturality which W X B p a b h k chosen).
Local Definition routes_match :=
  fixed_endpoint_transport_cancel true true 1 A0 h k right_proj chosen left_route right_route left_matches_right.
Local Definition left_rebased := equality_path_rebase true 1 A0 right_proj left_proj h from_lambda left_beta.
Local Definition right_rebased := equality_path_rebase true 1 A0 right_proj left_proj h from_chosen left_beta.
Local Definition route_span := cell Eq 1 A0 right_proj h.
Local Definition route_then_right :=
  equality_path_rebase true 1 route_span left_route right_route right_rebased routes_match
    (target_transport_agrees_rebase 1 A0 left_proj h left_beta right_proj from_chosen).
Local Definition rebased_match :=
  equality_path_rebase true 1 route_span left_rebased left_route right_rebased
    (equality_path_rebase false 1 route_span left_rebased left_rebased left_route
      (reflT route_span left_rebased)
      (target_transport_agrees_rebase 1 A0 left_proj h left_beta right_proj from_lambda))
    route_then_right.
Definition diagonal_projected_comparison_posting :=
  fixed_endpoint_transport_cancel true true 1 A0 left_proj h right_proj left_beta
    from_lambda from_chosen rebased_match.

Theorem diagonal_projected_comparison_posting_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h A0) ->
  derivable Sigma (j_tm Gamma k A0) ->
  derivable Sigma (j_tm Gamma lambda (eqq W (D X B p) (ad W X B p a) (bd W X B p b)
    (on_diagonal W X B p a b h) (on_diagonal W X B p a b k))) ->
  derivable Sigma (j_tm Gamma diagonal_projected_comparison_posting
    (eqT (cell Eq 1 A0 right_proj left_proj) from_lambda from_chosen)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked h_type)) as A_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A0)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type D_type a_type b_type h_type d_type) as hd.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type D_type a_type b_type k_type d_type) as kd.
  pose proof (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma which W X B p a b _
    checked W_type X_type B_type p_type a_type b_type hd) as left_proj_type.
  pose proof (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma which W X B p a b _
    checked W_type X_type B_type p_type a_type b_type kd) as right_proj_type.
  pose proof (normalized_projection_posted_beta_typed which W X B p a Sigma Gamma b h
    checked W_type X_type B_type p_type a_type b_type h_type) as left_beta_type.
  pose proof (normalized_projection_posted_beta_typed which W X B p a Sigma Gamma b k
    checked W_type X_type B_type p_type a_type b_type k_type) as right_beta_type.
  pose proof (diagonal_projected_comparison_typed which W X B p a b h k Sigma Gamma lambda
    checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type) as chosen_type.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X (D X B p) a b h k chosen (d X B p)
    checked W_type X_type D_type d_type a_type b_type h_type k_type chosen_type) as posted_type.
  cbn zeta in posted_type. rewrite post_unary_eq_comparison_type in posted_type.
  destruct (normalized_leg_change_with_beta W X B p a b (on_diagonal W X B p a b h)
    Sigma Gamma which (on_diagonal W X B p a b k) lambda
    checked W_type X_type B_type p_type a_type b_type hd kd lambda_type) as [from_lambda_type _].
  destruct (normalized_leg_change_with_beta W X B p a b (on_diagonal W X B p a b h)
    Sigma Gamma which (on_diagonal W X B p a b k) (post_square W X B p a b h k chosen)
    checked W_type X_type B_type p_type a_type b_type hd kd posted_type) as [from_chosen_type _].
  assert (route_type : forall edge, derivable Sigma (j_tm Gamma edge (cell Eq 1 A0 right_proj left_proj)) ->
    derivable Sigma (j_tm Gamma (target_transport 1 A0 right_proj left_proj h edge left_beta) route_span)).
  { intros. eapply target_transport_typed; eassumption. }
  pose proof (route_type _ from_lambda_type) as left_route_type.
  pose proof (route_type _ from_chosen_type) as right_route_type.
  pose proof (target_transport_typed Sigma Gamma 1 A0 right_proj h k left_route chosen
    checked A_type gap right_proj_type h_type k_type left_route_type chosen_type) as inverse_type.
  pose proof (target_transport_agrees_rebase_typed 1 A0 h k chosen Sigma Gamma right_proj left_route
    checked A_type gap right_proj_type h_type k_type left_route_type chosen_type) as first_type.
  pose proof (fixed_endpoint_transport_roundtrip_typed false true 1 A0 right_proj k right_beta Sigma Gamma h left_route
    checked A_type gap right_proj_type h_type k_type left_route_type right_beta_type) as round_type.
  pose proof (normalized_posted_leg_naturality_typed which W X B p a b h Sigma Gamma k chosen
    checked W_type X_type B_type p_type a_type b_type h_type k_type chosen_type) as right_natural.
  assert (move_type : forall t, derivable Sigma (j_tm Gamma t route_span) ->
    derivable Sigma (j_tm Gamma (equality_path_rebase true 1 A0 right_proj h k t chosen) final_span)).
  { intros. eapply equality_path_rebase_typed; eassumption. }
  pose proof (move_type _ left_route_type) as final_left.
  pose proof (move_type _ right_route_type) as final_right.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked right_beta_type)) as final_type.
  assert (final_gap : derivable Sigma (j_side (s_gap Eq 1 final_span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ final_type final_left) as final_refl.
  assert (reversed : derivable Sigma (j_tm Gamma first_comparison_reversed
    (cell Eq 1 final_span final_via_lambda inverse_move))).
  { unfold first_comparison_reversed. eapply equality_path_rebase_typed; eassumption. }
  assert (final_eq : derivable Sigma (j_tm Gamma left_matches_right (eqT final_span final_via_lambda final_via_chosen))).
  { change (derivable Sigma (j_tm Gamma left_matches_right (cell Eq 1 final_span final_via_lambda final_via_chosen))).
    unfold left_matches_right,left_natural.
    eapply equality_path_rebase_typed; try eassumption.
    eapply equality_path_rebase_typed; eassumption. }
  pose proof (fixed_endpoint_transport_cancel_typed true true 1 A0 h k right_proj chosen Sigma Gamma
    left_route right_route left_matches_right checked A_type gap h_type k_type right_proj_type
    chosen_type left_route_type right_route_type final_eq) as route_eq.
  pose proof (target_transport_agrees_rebase_typed 1 A0 left_proj h left_beta Sigma Gamma right_proj from_lambda
    checked A_type gap right_proj_type left_proj_type h_type from_lambda_type left_beta_type) as lambda_comp.
  pose proof (target_transport_agrees_rebase_typed 1 A0 left_proj h left_beta Sigma Gamma right_proj from_chosen
    checked A_type gap right_proj_type left_proj_type h_type from_chosen_type left_beta_type) as chosen_comp.
  assert (rebased_type : forall edge, derivable Sigma (j_tm Gamma edge (cell Eq 1 A0 right_proj left_proj)) ->
    derivable Sigma (j_tm Gamma (equality_path_rebase true 1 A0 right_proj left_proj h edge left_beta) route_span)).
  { intros. eapply equality_path_rebase_typed; eassumption. }
  pose proof (rebased_type _ from_lambda_type) as rebased_left.
  pose proof (rebased_type _ from_chosen_type) as rebased_right.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked left_route_type)) as route_span_type.
  assert (route_gap : derivable Sigma (j_side (s_gap Eq 1 route_span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ route_span_type rebased_left) as id_rebased.
  assert (rebased_eq : derivable Sigma (j_tm Gamma rebased_match (eqT route_span left_rebased right_rebased))).
  { change (derivable Sigma (j_tm Gamma rebased_match (cell Eq 1 route_span left_rebased right_rebased))).
    unfold rebased_match,route_then_right. eapply equality_path_rebase_typed; try eassumption;
      eapply equality_path_rebase_typed; eassumption. }
  exact (fixed_endpoint_transport_cancel_typed true true 1 A0 left_proj h right_proj left_beta Sigma Gamma
    from_lambda from_chosen rebased_match checked A_type gap left_proj_type h_type right_proj_type
    left_beta_type from_lambda_type from_chosen_type rebased_eq).
Qed.
End RecoverLeg.
