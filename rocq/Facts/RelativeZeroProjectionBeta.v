(* The level-zero comparison field is stable under an equality of input paths. *)
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ContractionReflexivityTyping CommonStartReflexiveComparison DiagonalIdentityComparison DiagonalPathComparison ConeSubstitution CoherenceSound RunSound TermFormation DiagonalPathSubstitution
  DiagonalRestrictedLegs EqualityPointElimination EqualityTelescopeFormation PasteSubstitution
  Presupposition PostPathReflexivity ProductProjectionTyping SphereBridgeTyping PullbackFormation PullConeSubstitution RelativeZeroBaseComparison RelativeZeroFieldTransport
  RenamingSound RenamingSubstitution ResultTypeFormation SourceSubstitution SubstitutionContractions SubstitutionJudgment TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.


Local Abbreviation v := var.
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Ltac check_template Sigma Gamma D C args W_type :=
  let typed := fresh "typed" in
  assert (typed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] 35 [] _ empty_context); vm_compute; reflexivity);
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args])));
  apply reflexivity_apply_coherence; [exact typed|apply (coherent_b_sound 27); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ typed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).


Local Definition loop_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 2) (v 3)].
Local Definition loop_type W X u a l :=
  eqq W X a a (common_start W X u a a l l) (reflT (mapT W X) a).
Definition common_start_to_reflexivity W X u a l :=
  gencoh loop_context (loop_type (v 0) (v 1) (v 2) (v 3) (v 4)) [W;X;u;a;l].
Theorem common_start_to_reflexivity_typed Sigma Gamma W X u a l :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma u (mapT W X)) -> derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X u a)) ->
  derivable Sigma (j_tm Gamma (common_start_to_reflexivity W X u a l) (loop_type W X u a l)).
Proof.
  intros W_type X_type u_type a_type l_type.
  set (D := tel_ctx loop_context).
  set (C := loop_type (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [l;a;u;X;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Definition normalized_projection (first : bool) W X B p a b z :=
  if first then relative_zero_first_path W X B p a b z else relative_zero_second_path W X B p a b z.

Lemma normalized_projection_substitution rho first W X B p a b z :
  sub rho (normalized_projection first W X B p a b z) =
  normalized_projection first (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b) (sub rho z).
Proof. exact (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a b z first). Qed.
Section Transport.
Context (first : bool) (W X B p a b k : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition A := eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition Q z := eqq W X a b (normalized_projection first W X B p a b z) k.
Local Definition family :=
  eqq (wk 2 W) (wk 2 X) (wk 2 a) (wk 2 b)
    (normalized_projection first (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (var 1)) (wk 2 k).
Definition normalized_projection_transport z' z e base :=
  con (ordinary_motive (ePt true 1 A z')) family base [e;z].

Definition normalized_projection_transport_beta z' base :=
  conb (ordinary_motive (ePt true 1 A z')) family base.

Local Lemma specialize_field e z :
  family[^ [e;z]] = Q z.
Proof.
  unfold family, Q.
  rewrite subst_eqq, normalized_projection_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [e;z]).
Qed.

Theorem normalized_projection_transport_with_beta_typed Sigma Gamma z' z e base :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma z' A) -> derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma e (eqT A z' z)) ->
  derivable Sigma (j_tm Gamma base (Q z')) ->
  derivable Sigma (j_tm Gamma (normalized_projection_transport z' z e base)
    (Q z)) /\
  derivable Sigma (j_tm Gamma (normalized_projection_transport_beta z' base)
    (eqT (Q z') (normalized_projection_transport z' z' (reflT A z') base) base)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type k_type z'_type z_type e_type base_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z'_type)) as A_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A))).
  { eapply derive; [apply r_side|constructor].
    split; [discriminate|reflexivity]. }
  assert (contracted : telescope_contracts Sigma Gamma (ePt true 1 A z')
    [eq_point_type true 1 A z';A] (eq_point_data 1 A z')).
  { apply (telescope_contraction _ _ _
      (Contraction [j_ty Gamma A;j_tm Gamma z' A;j_side (s_gap Eq 1 A)]
        [eq_point_type true 1 A z';A] (eq_point_data 1 A z') (fun T => j_side (s_cells T)))).
    - reflexivity.
    - repeat constructor; assumption. }
  destruct (equality_telescope_formation _ _ _ _ _ _ _ _ checked contracted) as [frame _].
  set (Gamma' := [eq_point_type true 1 A z';A] ++ Gamma) in *.
  assert (family_type : derivable Sigma (j_ty Gamma' family)).
  { pose proof (weaken_typed_term_aligned _ _ [eq_point_type true 1 A z';A] _ _ checked frame W_type) as W'.
    pose proof (weaken_typed_term_aligned _ _ [eq_point_type true 1 A z';A] _ _ checked frame X_type) as X'.
    pose proof (weaken_typed_term_aligned _ _ [eq_point_type true 1 A z';A] _ _ checked frame B_type) as B'.
    pose proof (weaken_typed_term_aligned _ _ [eq_point_type true 1 A z';A] _ _ checked frame p_type) as p'.
    pose proof (weaken_typed_term_aligned _ _ [eq_point_type true 1 A z';A] _ _ checked frame a_type) as a'.
    pose proof (weaken_typed_term_aligned _ _ [eq_point_type true 1 A z';A] _ _ checked frame b_type) as b'.
    pose proof (variable_derivable Sigma Gamma' 1 A frame eq_refl) as internal_z.
    unfold A, D, d, wk_ty in internal_z.
    rewrite ren_ty_as_sub, subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution,
      <- !wk_as_sub in internal_z.
    destruct (relative_zero_base_comparison_typed _ _ _ _ _ _ _ _ _
      checked W' X' B' p' a' b' internal_z) as [l [r _]].
    pose proof (weaken_typed_term_aligned _ _ [eq_point_type true 1 A z';A]
      _ _ checked frame k_type) as k'.
    unfold wk_ty in k'. rewrite ren_ty_as_sub, subst_eqm, <- !wk_as_sub in k'.
    assert (path : derivable Sigma (j_tm Gamma'
      (normalized_projection first (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (var 1))
      (eqm (wk 2 W) (wk 2 X) (wk 2 a) (wk 2 b)))) by (destruct first; assumption).
    unfold family.
    eapply equality_type_formation_at_last_gap.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked path)).
    - exact path.
    - exact k'. }
  assert (guard : derivable Sigma (j_side (s_cells family)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (base_at : derivable Sigma (j_tm Gamma base (family[^ eq_point_data 1 A z']))).
  { unfold eq_point_data. rewrite specialize_field. exact base_type. }
  split.
  - rewrite <- (specialize_field e z). unfold normalized_projection_transport.
    exact (equality_point_elimination_typed Sigma Gamma true 1 A z' z e family base
      A_type z'_type gap family_type guard base_at z_type e_type).
  - pose proof (equality_point_elimination_beta_typed Sigma Gamma true 1 A z' family base
      A_type z'_type gap family_type guard base_at) as beta.
    unfold eq_point_data in beta. rewrite specialize_field in beta. exact beta.
Qed.

Theorem normalized_projection_transport_typed Sigma Gamma z' z e base :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma z' A) -> derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma e (eqT A z' z)) ->
  derivable Sigma (j_tm Gamma base (Q z')) ->
  derivable Sigma (j_tm Gamma (normalized_projection_transport z' z e base)
    (Q z)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type k_type z'_type z_type e_type base_type.
  exact (Logic.proj1 (normalized_projection_transport_with_beta_typed Sigma Gamma z' z e base
    checked W_type X_type B_type p_type a_type b_type k_type z'_type z_type e_type base_type)).
Qed.

End Transport.

Lemma normalized_projection_transport_substitution rho first W X B p a b k z' z e t :
  sub rho (normalized_projection_transport first W X B p a b k z' z e t) =
  normalized_projection_transport first (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho k) (sub rho z') (sub rho z) (sub rho e) (sub rho t).
Proof.
  unfold normalized_projection_transport.
  rewrite SubstitutionContractions.substitute_con_syntax.
  cbn [motive_tel tel_size sub_args map sub_motive sub_tel].
  unfold family,A,D,d.
  rewrite subst_eqq, normalized_projection_substitution, !sub_wk_ambient.
  cbn [up_sub].
  unfold sub_motive, sub_tel. cbn [tr_motive tr_tel].
  now rewrite subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution.
Qed.

Section Posted.
Context (first : bool) (W X B p a : tm).
Local Definition D' := pull X X B p p.
Local Definition d' := diagonal X B p.
Local Definition start := thenm W X D' a d'.
Local Definition Bpath := mapT W X.
Local Definition pm := DiagonalRetractionPasting.post.
Local Definition motive :=
  eqq (wk 2 W) (wk 2 X) (wk 2 a) (var 1)
    (normalized_projection first (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (var 1)
      (pm (wk 2 W) (wk 2 X) (pull (wk 2 X) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 p)) (wk 2 a) (var 1)
        (diagonal (wk 2 X) (wk 2 B) (wk 2 p)) (var 0))) (var 0).

Local Lemma specialize_posted h b :
  motive[^ [h;b]] = eqq W X a b (normalized_projection first W X B p a b (pm W X D' a b d' h)) h.
Proof.
  unfold motive, pm. rewrite subst_eqq, normalized_projection_substitution.
  unfold DiagonalRetractionPasting.post at 1.
  rewrite DiagonalPathSubstitution.post_equation_substitution.
  rewrite pull_substitution, diagonal_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [h;b]).
Qed.

Local Definition posted_reflexive := pm W X D' a a d' (reflT Bpath a).
Local Definition reflexive_post := reflT (mapT W D') start.
Local Definition normalized_projection_loop :=
  let P := pull_sg X X B p p in
  if first
  then common_start_to_reflexivity W X (thenm W D' X start (gen P 1)) a
    (diagonal_restricted_first X B p W a start reflexive_post)
  else common_start_to_reflexivity W X (thenm W D' X start (gen P 2)) a
    (diagonal_restricted_second X B p W a start reflexive_post).
Local Definition normalized_projection_posted_base :=
  let reflected := post_path_reflexivity W X D' a d' in
  let reversed := reverse_path_comparison W D' start start posted_reflexive reflexive_post reflected in
  normalized_projection_transport first W X B p a a (reflT Bpath a)
    reflexive_post posted_reflexive reversed normalized_projection_loop.
Definition normalized_projection_posted_beta b h :=
  con (ordinary_motive (ePt true 1 Bpath a)) motive normalized_projection_posted_base [h;b].

Theorem normalized_projection_posted_beta_typed Sigma Gamma b h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma (normalized_projection_posted_beta b h)
    (eqq W X a b (normalized_projection first W X B p a b (pm W X D' a b d' h)) h)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked a_type)) as Bpath_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  fold D' in D_type. fold D' d' in d_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type D_type a_type d_type) as start_type.
  fold start in start_type.
  pose proof (reflexive_unary_map_typed _ _ _ _ _ W_type X_type a_type) as ha_type.
  pose proof (reflexive_unary_map_typed _ _ _ _ _ W_type D_type start_type) as za_type.
  pose proof (post_path_reflexivity_typed _ _ _ _ _ _ _ W_type X_type D_type a_type d_type) as posted_refl.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked posted_refl))) as [post_reflected _].
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _
    W_type D_type start_type start_type post_reflected za_type posted_refl) as reversed.
  destruct (diagonal_restricted_legs_typed X B p W a start (reflT (mapT W D') start) Sigma Gamma
    checked X_type B_type p_type W_type a_type start_type za_type) as [l [r _]].
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as q0_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type B_type p_type p_type) as [q1_type _].
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type D_type X_type start_type q0_type) as l_source.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type D_type X_type start_type q1_type) as r_source.
  assert (loop : derivable Sigma (j_tm Gamma normalized_projection_loop
    (eqq W X a a (normalized_projection first W X B p a a reflexive_post) (reflT Bpath a)))).
  { unfold normalized_projection_loop, reflexive_post. destruct first; cbn;
      apply common_start_to_reflexivity_typed; eassumption. }
  assert (base : derivable Sigma (j_tm Gamma normalized_projection_posted_base
    (eqq W X a a (normalized_projection first W X B p a a posted_reflexive) (reflT Bpath a)))).
  { unfold normalized_projection_posted_base.
    exact (normalized_projection_transport_typed first W X B p a a (reflT Bpath a) Sigma Gamma _ _ _ _
      checked W_type X_type B_type p_type a_type a_type ha_type za_type post_reflected reversed loop). }
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 Bpath))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|apply Nat.le_refl]. }
  assert (contracted : telescope_contracts Sigma Gamma (ePt true 1 Bpath a)
    [eq_point_type true 1 Bpath a;Bpath] (eq_point_data 1 Bpath a)).
  { apply (telescope_contraction _ _ _
      (Contraction [j_ty Gamma Bpath;j_tm Gamma a Bpath;j_side (s_gap Eq 1 Bpath)]
        [eq_point_type true 1 Bpath a;Bpath] (eq_point_data 1 Bpath a) (fun T => j_side (s_cells T)))).
    - reflexivity.
    - repeat constructor; assumption. }
  destruct (equality_telescope_formation _ _ _ _ _ _ _ _ checked contracted) as [frame _].
  set (F := [eq_point_type true 1 Bpath a;Bpath]).
  set (Gamma' := F ++ Gamma).
  fold F Gamma' in frame.
  assert (motive_type : derivable Sigma (j_ty Gamma' motive)).
  { pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame W_type) as W'.
    pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame X_type) as X'.
    pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame B_type) as B'.
    pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame D_type) as D''.
    pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame p_type) as p'.
    pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame d_type) as d''.
    pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame a_type) as a'.
    pose proof (variable_derivable Sigma Gamma' 1 Bpath frame eq_refl) as b'.
    pose proof (variable_derivable Sigma Gamma' 0 (eq_point_type true 1 Bpath a) frame eq_refl) as h'.
    unfold eq_point_type at 1 in h'.
    change (derivable Sigma (j_tm Gamma' (var 0)
      (cell Eq 1 (wk_ty 1 (wk_ty 1 Bpath)) (wk 1 (wk 1 a)) (var 1)))) in h'.
    rewrite wk_ty_plus, wk_add in h'.
    pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W' X' D'' a' b' h' d'') as z'.
    cbn [F length] in z'.
    rewrite (wk_as_sub 2 D'), (wk_as_sub 2 d') in z'.
    unfold D', d' in z'.
    rewrite pull_substitution, diagonal_substitution, <- !wk_as_sub in z'.
    cbn [F length] in W', X', B', p', a', b'.
    destruct (relative_zero_base_comparison_typed _ _ _ _ _ _ _ _ _
       checked W' X' B' p' a' b' z') as [left_path [right_path _]].
    assert (path : derivable Sigma (j_tm Gamma'
      (normalized_projection first (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (var 1)
        (pm (wk 2 W) (wk 2 X) (pull (wk 2 X) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 p)) (wk 2 a) (var 1)
          (diagonal (wk 2 X) (wk 2 B) (wk 2 p)) (var 0)))
      (eqm (wk 2 W) (wk 2 X) (wk 2 a) (var 1)))) by (destruct first; assumption).
    unfold motive.
    eapply equality_type_formation_at_last_gap.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked path)).
    - exact path.
    - exact h'. }
  rewrite <- (specialize_posted h b).
  unfold normalized_projection_posted_beta.
  apply (equality_point_elimination_typed Sigma Gamma true 1 Bpath a b h motive); try assumption.
  - eapply derive; [apply r_side|constructor]. discriminate.
  - unfold eq_point_data. rewrite specialize_posted. exact base.
Qed.
Theorem normalized_projection_of_posted_path Sigma Gamma b h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  exists beta, derivable Sigma (j_tm Gamma beta
    (eqq W X a b (normalized_projection first W X B p a b (pm W X D' a b d' h)) h)).
Proof.
  intros. exists (normalized_projection_posted_beta b h).
  now apply normalized_projection_posted_beta_typed.
Qed.
End Posted.

Local Lemma normalized_projection_typed Sigma Gamma first W X B p a b z :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  let D := pull X X B p p in let d := diagonal X B p in
  derivable Sigma (j_tm Gamma z (eqm W D (thenm W X D a d) (thenm W X D b d))) ->
  derivable Sigma (j_tm Gamma (normalized_projection first W X B p a b z) (eqm W X a b)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type D d z_type.
  destruct (relative_zero_base_comparison_typed _ _ _ _ _ _ _ _ _
    checked W_type X_type B_type p_type a_type b_type z_type) as [l [r _]].
  destruct first; assumption.
Qed.

Lemma normalized_projection_transport_beta_substitution rho first W X B p a b k z' t :
  sub rho (normalized_projection_transport_beta first W X B p a b k z' t) =
  normalized_projection_transport_beta first (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho k) (sub rho z') (sub rho t).
Proof.
  unfold normalized_projection_transport_beta.
  rewrite SubstitutionContractions.substitute_conb_syntax.
  cbn [motive_tel tel_size sub_args map sub_motive sub_tel].
  unfold family,A,D,d.
  rewrite subst_eqq, normalized_projection_substitution, !sub_wk_ambient.
  cbn [up_sub].
  unfold sub_motive, sub_tel. cbn [tr_motive tr_tel].
  now rewrite subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution.
Qed.

Lemma normalized_projection_posted_beta_substitution rho first W X B p a b h :
  sub rho (normalized_projection_posted_beta first W X B p a b h) =
  normalized_projection_posted_beta first (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h).
Proof.
  unfold normalized_projection_posted_beta.
  rewrite SubstitutionContractions.substitute_con_syntax.
  change (sub_motive rho (ordinary_motive (ePt true 1 (Bpath W X) a))) with
    (ordinary_motive (ePt true 1 (sub_ty rho (Bpath W X)) (sub rho a))).
  cbn [motive_tel tel_size sub_args map sub_motive sub_tel].
  unfold motive,Bpath,pm.
  rewrite subst_eqq, normalized_projection_substitution.
  unfold DiagonalRetractionPasting.post at 1.
  rewrite DiagonalPathSubstitution.post_equation_substitution.
  rewrite pull_substitution, diagonal_substitution, !sub_wk_ambient.
  unfold normalized_projection_posted_base.
  rewrite normalized_projection_transport_substitution.
  unfold posted_reflexive,reflexive_post,start,D',d',pm,Bpath.
  change (sub rho (reverse_path_comparison ?w ?x ?a ?b ?h ?k ?e))
    with (reverse_path_comparison (sub rho w) (sub rho x) (sub rho a) (sub rho b) (sub rho h) (sub rho k) (sub rho e)).
  change (sub rho (post_path_reflexivity ?w ?x ?b ?a ?p))
    with (post_path_reflexivity (sub rho w) (sub rho x) (sub rho b) (sub rho a) (sub rho p)).
  unfold DiagonalRetractionPasting.post at 1.
  rewrite DiagonalPathSubstitution.post_equation_substitution.
  assert (map_action : forall x y, sub_ty rho (mapT x y) = mapT (sub rho x) (sub rho y)) by reflexivity.
  unfold normalized_projection_loop, DiagonalRetractionPasting.post.
  rewrite DiagonalPathSubstitution.post_equation_substitution.
  destruct first; change (sub rho (common_start_to_reflexivity ?w ?x ?u ?a ?l))
    with (common_start_to_reflexivity (sub rho w) (sub rho x) (sub rho u) (sub rho a) (sub rho l));
  unfold reflexive_post,start,D',d';
  rewrite ?diagonal_restricted_first_substitution, ?diagonal_restricted_second_substitution;
  now rewrite !subst_reflT, !map_action, !subst_thenm, !diagonal_substitution, !pull_substitution, !subst_pull_part.
Qed.
