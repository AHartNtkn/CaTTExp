(* Restricting the ordinary pullback projection square along a unary map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeProjectionFormation ContractionReflexivityTyping
  LiftArrowTransformEquations PullbackSquarePastingLaws Presupposition ProductProjectionTyping PullbackConeComparison PullbackFormation
  PullbackSquareProjectionCompatibility ResultTypeFormation RunSound SelfPullCellCoherences SelfPullPasteFormation SelfPullSupportingCoherences
  SphereBridgeTyping SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := PullbackSquarePastingLaws.chain.
Local Definition rebase W V X g a b A B u l r :=
  three (mH W X) A (thenm W V X g a) (thenm W V X g b) B l (wh W V X g a b u) r.
Local Definition post W E X a b h p := term (postc (Cel (Hm W E a b) h) X p).

Definition restricted_given_square W V E S X g e x p t z :=
  let left := thenm V E X e p in
  let right := thenm V S X x t in
  rebase W V X g left right
    (thenm W E X (thenm W V E g e) p) (thenm W S X (thenm W V S g x) t) z
    (assoc3 W V E X g e p) (assoc3 W V S X g x t).

Theorem restricted_given_square_typed Sigma Gamma W V E S X g e x p t z :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma g (mapT W V)) ->
  derivable Sigma (j_tm Gamma e (mapT V E)) -> derivable Sigma (j_tm Gamma x (mapT V S)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma z (eqm V X (thenm V E X e p) (thenm V S X x t))) ->
  derivable Sigma (j_tm Gamma (restricted_given_square W V E S X g e x p t z)
    (eqm W X (thenm W E X (thenm W V E g e) p) (thenm W S X (thenm W V S g x) t))).
Proof.
  intros registry W_type V_type E_type S_type X_type g_type e_type x_type p_type t_type z_type.
  unfold restricted_given_square, rebase. cbv zeta.
  apply three_typed; auto 4 using thenm_typed, assoc3_typed, wh_typed.
Qed.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Ltac check_restriction Sigma Gamma D C args W_type :=
  let formed := fresh "formed" in
  assert (formed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] 56 [] _ empty_context); vm_compute; reflexivity);
  let current := lazymatch goal with |- ?current => current end in
  replace current with (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) by (lazy; reflexivity);
  apply reflexivity_apply_coherence;
    [exact formed|apply (coherent_b_sound 48); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Local Definition interchange_type W V E X g p a e eta :=
  let a' := thenm W V E g a in let e' := thenm W V E g e in
  let A := thenm W E X a' p in let B := thenm W E X e' p in
  eqq W X A B (post W E X a' e' (wh W V E g a e eta) p)
    (restricted_given_square W V E E X g a e p p (post V E X a e eta p)).

Local Definition interchange_parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 2) (v 3); mapT (v 1) (v 2); mapT (v 1) (v 2);
   eqm (v 1) (v 2) (v 6) (v 7)].
Local Definition interchange W V E X g p a e eta :=
  gencoh interchange_parameters (interchange_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; V; E; X; g; p; a; e; eta].

Local Lemma interchange_typed Sigma Gamma W V E X g p a e eta :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma g (mapT W V)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma e (mapT V E)) ->
  derivable Sigma (j_tm Gamma eta (eqm V E a e)) ->
  derivable Sigma (j_tm Gamma (interchange W V E X g p a e eta) (interchange_type W V E X g p a e eta)).
Proof.
  intros W_type V_type E_type X_type g_type p_type a_type e_type eta_type.
  set (D := tel_ctx interchange_parameters).
  set (C := interchange_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [eta; e; a; p; g; X; E; V; W]).
  check_restriction Sigma Gamma D C args W_type.
Qed.

Local Definition chain_parameters :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 1) (v 2);
   mapT (v 0) (v 2); mapT (v 0) (v 2); mapT (v 0) (v 2);
   eqm (v 0) (v 2) (v 7) (thenm (v 0) (v 1) (v 2) (v 3) (v 4));
   eqm (v 0) (v 2) (v 8) (thenm (v 0) (v 1) (v 2) (v 3) (v 5));
   eqm (v 0) (v 2) (v 9) (thenm (v 0) (v 1) (v 2) (v 3) (v 6));
   eqm (v 1) (v 2) (v 4) (v 5); eqm (v 1) (v 2) (v 5) (v 6);
   eqm (v 0) (v 2) (v 7) (v 8); eqm (v 0) (v 2) (v 8) (v 9);
   eqq (v 0) (v 2) (v 7) (v 8) (v 15)
     (rebase (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 8) (v 13) (v 10) (v 11));
   eqq (v 0) (v 2) (v 8) (v 9) (v 16)
     (rebase (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 8) (v 9) (v 14) (v 11) (v 12))].

Local Definition rebracket_type (forward : bool) W V X g a b c A B C l r u z h k :=
  let given := chain W X A B C h k in
  let restricted := rebase W V X g a c A C (chain V X a b c u z) l r in
  if forward then eqq W X A C given restricted else eqq W X A C restricted given.

Local Definition rebracket forward W V X g a b c A B C l m r u z h k h_eq k_eq :=
  gencoh chain_parameters
    (rebracket_type forward (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
      (v 10) (v 12) (v 13) (v 14) (v 15) (v 16))
    [W; V; X; g; a; b; c; A; B; C; l; m; r; u; z; h; k; h_eq; k_eq].

Local Lemma rebracket_typed Sigma Gamma forward W V X g a b c A B C l m r u z h k h_eq k_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma g (mapT W V)) ->
  derivable Sigma (j_tm Gamma a (mapT V X)) -> derivable Sigma (j_tm Gamma b (mapT V X)) ->
  derivable Sigma (j_tm Gamma c (mapT V X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma C (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A (thenm W V X g a))) ->
  derivable Sigma (j_tm Gamma m (eqm W X B (thenm W V X g b))) ->
  derivable Sigma (j_tm Gamma r (eqm W X C (thenm W V X g c))) ->
  derivable Sigma (j_tm Gamma u (eqm V X a b)) -> derivable Sigma (j_tm Gamma z (eqm V X b c)) ->
  derivable Sigma (j_tm Gamma h (eqm W X A B)) -> derivable Sigma (j_tm Gamma k (eqm W X B C)) ->
  derivable Sigma (j_tm Gamma h_eq (eqq W X A B h (rebase W V X g a b A B u l m))) ->
  derivable Sigma (j_tm Gamma k_eq (eqq W X B C k (rebase W V X g b c B C z m r))) ->
  derivable Sigma (j_tm Gamma (rebracket forward W V X g a b c A B C l m r u z h k h_eq k_eq)
    (rebracket_type forward W V X g a b c A B C l r u z h k)).
Proof.
  intros W_type V_type X_type g_type a_type b_type c_type A_type B_type C_type l_type m_type r_type
    u_type z_type h_type k_type h_eq_type k_eq_type.
  set (D := tel_ctx chain_parameters).
  set (T := rebracket_type forward (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10)
    (v 9) (v 8) (v 6) (v 5) (v 4) (v 3) (v 2)).
  set (args := [k_eq; h_eq; k; h; z; u; r; m; l; C; B; A; c; b; a; g; X; V; W]).
  destruct forward.
  - check_restriction Sigma Gamma D T args W_type.
  - check_restriction Sigma Gamma D T args W_type.
Qed.

Local Definition comparison_parameters :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 0) (v 2); mapT (v 0) (v 2);
   eqm (v 0) (v 2) (v 6) (thenm (v 0) (v 1) (v 2) (v 3) (v 4));
   eqm (v 0) (v 2) (v 7) (thenm (v 0) (v 1) (v 2) (v 3) (v 5));
   eqm (v 1) (v 2) (v 4) (v 5); eqm (v 1) (v 2) (v 4) (v 5); eqq (v 1) (v 2) (v 4) (v 5) (v 10) (v 11)].

Local Definition restricted_square_comparison_type W V X g a x A B l r h h' :=
  eqq W X A B (rebase W V X g a x A B h l r) (rebase W V X g a x A B h' l r).
Local Definition restricted_square_comparison W V X g a x A B l r h h' c :=
  gencoh comparison_parameters
    (restricted_square_comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
    [W; V; X; g; a; x; A; B; l; r; h; h'; c].

Local Lemma restricted_square_comparison_typed Sigma Gamma W V X g a x A B l r h h' c :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma g (mapT W V)) ->
  derivable Sigma (j_tm Gamma a (mapT V X)) -> derivable Sigma (j_tm Gamma x (mapT V X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A (thenm W V X g a))) ->
  derivable Sigma (j_tm Gamma r (eqm W X B (thenm W V X g x))) ->
  derivable Sigma (j_tm Gamma h (eqm V X a x)) -> derivable Sigma (j_tm Gamma h' (eqm V X a x)) ->
  derivable Sigma (j_tm Gamma c (eqq V X a x h h')) ->
  derivable Sigma (j_tm Gamma (restricted_square_comparison W V X g a x A B l r h h' c)
    (restricted_square_comparison_type W V X g a x A B l r h h')).
Proof.
  intros W_type V_type X_type g_type a_type x_type A_type B_type l_type r_type h_type h'_type c_type.
  set (D := tel_ctx comparison_parameters).
  set (C := restricted_square_comparison_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
    (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [c; h'; h; r; l; B; A; x; a; g; X; V; W]).
  check_restriction Sigma Gamma D C args W_type.
Qed.

Section OrdinaryCone.
Context (E S X p t V e x z W g : tm).
Local Definition P := pull_sg E S X p t.
Local Definition args := [z; x; e; V].
Local Definition U := gen P 0.
Local Definition u := gen P 1.
Local Definition v' := gen P 2.
Local Definition k := lft P args 0.
Local Definition a := thenm V U E k u.
Local Definition b := thenm V U S k v'.
Local Definition ap := thenm V E X a p.
Local Definition ep := thenm V E X e p.
Local Definition bt := thenm V S X b t.
Local Definition xt := thenm V S X x t.
Local Definition up := thenm U E X u p.
Local Definition vt := thenm U S X v' t.
Local Definition kp := thenm V U X k up.
Local Definition kt := thenm V U X k vt.
Local Definition eta_E := cone_beta P args 1.
Local Definition eta_S := cone_beta P args 2.

Definition ordinary_cone_square :=
  three (mH V X) ap kp kt bt (assoc3 V U E X k u p) (wh V U X k up vt (gen P 3))
    (assoc3 V U S X k v' t).

Definition restricted_cone_square := restricted_given_square W V E S X g a b p t ordinary_cone_square.

Local Definition A := thenm W E X (thenm W V E g a) p.
Local Definition B := thenm W E X (thenm W V E g e) p.
Local Definition C := thenm W S X (thenm W V S g b) t.
Local Definition D := thenm W S X (thenm W V S g x) t.
Local Definition a_assoc := assoc3 W V E X g a p.
Local Definition e_assoc := assoc3 W V E X g e p.
Local Definition b_assoc := assoc3 W V S X g b t.
Local Definition x_assoc := assoc3 W V S X g x t.
Local Definition l := post V E X a e eta_E p.
Local Definition r := post V S X b x eta_S t.
Local Definition left_restricted :=
  post W E X (thenm W V E g a) (thenm W V E g e) (wh W V E g a e eta_E) p.
Local Definition right_restricted :=
  post W S X (thenm W V S g b) (thenm W V S g x) (wh W V S g b x eta_S) t.
Local Definition given_restricted := restricted_given_square W V E S X g e x p t z.
Local Definition left_orig := chain V X ap ep xt l z.
Local Definition right_orig := chain V X ap bt xt ordinary_cone_square r.
Local Definition left_norm := rebase W V X g ap xt A D left_orig a_assoc x_assoc.
Local Definition right_norm := rebase W V X g ap xt A D right_orig a_assoc x_assoc.
Local Definition left_route := chain W X A B D left_restricted given_restricted.
Local Definition right_route := chain W X A C D restricted_cone_square right_restricted.
Definition pullback_square_projection_restriction_type := eqq W X A D left_route right_route.

Local Definition left_comp :=
  rebracket true W V X g ap ep xt A B D a_assoc e_assoc x_assoc l z left_restricted given_restricted
    (interchange W V E X g p a e eta_E)
    (reflT (eqm W X B D) given_restricted).
Local Definition right_comp :=
  rebracket false W V X g ap bt xt A C D a_assoc b_assoc x_assoc ordinary_cone_square r
    restricted_cone_square right_restricted (reflT (eqm W X A C) restricted_cone_square)
    (interchange W V S X g t b x eta_S).
Local Definition middle_comp := restricted_square_comparison W V X g ap xt A D a_assoc x_assoc left_orig right_orig
  (pullback_square_projection_compatibility E S X p t V e x z).

Definition pullback_square_projection_restriction :=
  PullbackConeComparison.square_chain W X A D left_route right_norm right_route
    (PullbackConeComparison.square_chain W X A D left_route left_norm right_norm left_comp middle_comp)
    right_comp.

Local Opaque pull_sg cone_beta thenm wh assoc3 glue postc.

Theorem pullback_square_projection_restriction_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma e (mapT V E)) -> derivable Sigma (j_tm Gamma x (mapT V S)) ->
  derivable Sigma (j_tm Gamma z (eqm V X ep xt)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma g (mapT W V)) ->
  derivable Sigma (j_tm Gamma pullback_square_projection_restriction pullback_square_projection_restriction_type).
Proof.
  intros registry E_type S_type X_type p_type t_type V_type e_type x_type z_type W_type g_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  pose proof (pull_first_projection_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as u_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)
    as [v_type cell_type].
  pose proof (into_pull_typed Sigma Gamma E S X p t V e x z registry E_type S_type X_type p_type t_type
    V_type e_type x_type z_type) as k_type.
  fold U in k_type, U_type, u_type, v_type, cell_type. fold k in k_type. fold u in u_type. fold v' in v_type.
  pose proof (thenm_typed Sigma Gamma V U E k u V_type U_type E_type k_type u_type) as a_type.
  pose proof (thenm_typed Sigma Gamma V U S k v' V_type U_type S_type k_type v_type) as b_type.
  pose proof (thenm_typed Sigma Gamma U E X u p U_type E_type X_type u_type p_type) as up_type.
  pose proof (thenm_typed Sigma Gamma U S X v' t U_type S_type X_type v_type t_type) as vt_type.
  fold a in a_type. fold b in b_type. fold up in up_type. fold vt in vt_type.
  pose proof (thenm_typed Sigma Gamma V E X a p V_type E_type X_type a_type p_type) as ap_type.
  pose proof (thenm_typed Sigma Gamma V E X e p V_type E_type X_type e_type p_type) as ep_type.
  pose proof (thenm_typed Sigma Gamma V S X b t V_type S_type X_type b_type t_type) as bt_type.
  pose proof (thenm_typed Sigma Gamma V S X x t V_type S_type X_type x_type t_type) as xt_type.
  pose proof (pull_projection_beta_typed Sigma Gamma E S X p t V e x z true
    registry E_type S_type X_type p_type t_type V_type e_type x_type z_type) as eta_E_type.
  pose proof (pull_projection_beta_typed Sigma Gamma E S X p t V e x z false
    registry E_type S_type X_type p_type t_type V_type e_type x_type z_type) as eta_S_type.
  assert (square_type : derivable Sigma (j_tm Gamma ordinary_cone_square (eqm V X ap bt))).
  { unfold ordinary_cone_square, kp, kt.
    apply three_typed.
    - exact V_type.
    - exact X_type.
    - exact ap_type.
    - exact (thenm_typed Sigma Gamma V U X k up V_type U_type X_type k_type up_type).
    - exact (thenm_typed Sigma Gamma V U X k vt V_type U_type X_type k_type vt_type).
    - exact bt_type.
    - exact (assoc3_typed Sigma Gamma V U E X k u p V_type U_type E_type X_type k_type u_type p_type).
    - exact (wh_typed Sigma Gamma V U X k up vt (gen P 3) registry V_type U_type X_type
        k_type up_type vt_type cell_type).
    - exact (assoc3_typed Sigma Gamma V U S X k v' t V_type U_type S_type X_type k_type v_type t_type). }
  pose proof (restricted_given_square_typed Sigma Gamma W V E S X g e x p t z
    registry W_type V_type E_type S_type X_type g_type e_type x_type p_type t_type z_type) as given_type.
  pose proof (restricted_given_square_typed Sigma Gamma W V E S X g a b p t ordinary_cone_square
    registry W_type V_type E_type S_type X_type g_type a_type b_type p_type t_type square_type) as restricted_type.
  pose proof (interchange_typed Sigma Gamma W V E X g p a e eta_E
    W_type V_type E_type X_type g_type p_type a_type e_type eta_E_type) as left_interchange.
  pose proof (interchange_typed Sigma Gamma W V S X g t b x eta_S
    W_type V_type S_type X_type g_type t_type b_type x_type eta_S_type) as right_interchange.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry left_interchange))) as [left_restricted_type _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry right_interchange))) as [right_restricted_type _].
  pose proof (pullback_square_projection_compatibility_typed E S X p t V e x z Sigma Gamma
    registry E_type S_type X_type p_type t_type V_type e_type x_type z_type) as original_comp.
  assert (original_type : derivable Sigma (j_tm Gamma (pullback_square_projection_compatibility E S X p t V e x z)
    (eqq V X ap xt left_orig right_orig))).
  { cbv [pullback_square_projection_compatibility_type pasted_square_cancellation_type] in original_comp.
    exact original_comp. }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry original_type))) as [left_orig_type right_orig_type].
  assert (l_type : derivable Sigma (j_tm Gamma l (eqm V X ap ep))).
  { unfold l, post. now apply SphereBridgeTyping.sphere_post_equation_typed. }
  assert (r_type : derivable Sigma (j_tm Gamma r (eqm V X bt xt))).
  { unfold r, post. now apply SphereBridgeTyping.sphere_post_equation_typed. }
  assert (A_type : derivable Sigma (j_tm Gamma A (mapT W X))) by (unfold A; eauto using thenm_typed).
  assert (B_type : derivable Sigma (j_tm Gamma B (mapT W X))) by (unfold B; eauto using thenm_typed).
  assert (C_type : derivable Sigma (j_tm Gamma C (mapT W X))) by (unfold C; eauto using thenm_typed).
  assert (D_type : derivable Sigma (j_tm Gamma D (mapT W X))) by (unfold D; eauto using thenm_typed).
  assert (a_assoc_type : derivable Sigma (j_tm Gamma a_assoc (eqm W X A (thenm W V X g ap)))).
  { exact (assoc3_typed Sigma Gamma W V E X g a p W_type V_type E_type X_type g_type a_type p_type). }
  assert (e_assoc_type : derivable Sigma (j_tm Gamma e_assoc (eqm W X B (thenm W V X g ep)))).
  { exact (assoc3_typed Sigma Gamma W V E X g e p W_type V_type E_type X_type g_type e_type p_type). }
  assert (b_assoc_type : derivable Sigma (j_tm Gamma b_assoc (eqm W X C (thenm W V X g bt)))).
  { exact (assoc3_typed Sigma Gamma W V S X g b t W_type V_type S_type X_type g_type b_type t_type). }
  assert (x_assoc_type : derivable Sigma (j_tm Gamma x_assoc (eqm W X D (thenm W V X g xt)))).
  { exact (assoc3_typed Sigma Gamma W V S X g x t W_type V_type S_type X_type g_type x_type t_type). }
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W X B D given_restricted registry given_type) as given_refl.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W X A C restricted_cone_square registry restricted_type)
    as restricted_refl.
  assert (left_type : derivable Sigma (j_tm Gamma left_comp (eqq W X A D left_route left_norm))).
  { exact (rebracket_typed Sigma Gamma true W V X g ap ep xt A B D a_assoc e_assoc x_assoc l z
      left_restricted given_restricted _ _ W_type V_type X_type g_type ap_type ep_type xt_type A_type B_type D_type
      a_assoc_type e_assoc_type x_assoc_type l_type z_type left_restricted_type given_type left_interchange given_refl). }
  assert (right_type : derivable Sigma (j_tm Gamma right_comp (eqq W X A D right_norm right_route))).
  { exact (rebracket_typed Sigma Gamma false W V X g ap bt xt A C D a_assoc b_assoc x_assoc ordinary_cone_square r
      restricted_cone_square right_restricted _ _ W_type V_type X_type g_type ap_type bt_type xt_type A_type C_type D_type
      a_assoc_type b_assoc_type x_assoc_type square_type r_type restricted_type right_restricted_type
      restricted_refl right_interchange). }
  pose proof (restricted_square_comparison_typed Sigma Gamma W V X g ap xt A D a_assoc x_assoc left_orig right_orig _
    W_type V_type X_type g_type ap_type xt_type A_type D_type a_assoc_type x_assoc_type left_orig_type right_orig_type
    original_type) as middle_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry left_type))) as [left_route_type left_norm_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry right_type))) as [right_norm_type right_route_type].
  unfold pullback_square_projection_restriction, pullback_square_projection_restriction_type.
  apply PullbackConeComparison.square_chain_typed; try assumption.
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W X A D left_route left_norm right_norm left_comp
    middle_comp W_type X_type A_type D_type left_route_type left_norm_type right_norm_type left_type middle_type).
Qed.
End OrdinaryCone.
