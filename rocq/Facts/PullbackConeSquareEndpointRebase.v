(* Changing the cone map from the evaluated cylinder to the restricted ordinary cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping
  CylinderEndpointPostcompositionCoherences CylinderEvaluationPostcomposition PasteSubstitution
  PostcompositionSubstitution Presupposition ProductProjectionTyping ResultTypeFormation RunSound
  SelfPullDataSubstitution SelfPullSupportingCoherences SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post := CylinderEndpointPostcompositionCoherences.post_eq.

Definition cone_square_path W U E S X f e q p t z :=
  let e_X := thenm U E X e p in let q_X := thenm U S X q t in
  three (mH W X) (thenm W E X (thenm W U E f e) p) (thenm W U X f e_X)
    (thenm W U X f q_X) (thenm W S X (thenm W U S f q) t)
    (assoc3 W U E X f e p) (wh W U X f e_X q_X z) (assoc3 W U S X f q t).

Definition projected_cone_map_change W V U E X g k f e p delta :=
  let ev := thenm W U E f e in
  let comp := thenm W U E (thenm W V U g k) e in
  let restrict := thenm W V E g (thenm V U E k e) in
  post W E X ev restrict (chain W E ev comp restrict
    (post W U E f (thenm W V U g k) delta e) (assoc3 W V U E g k e)) p.

Definition cone_square_endpoint_rebase_type W V U E S X g k f e q p t delta z :=
  let e' := thenm V U E k e in let q' := thenm V U S k q in
  let a := thenm W E X (thenm W U E f e) p in
  let b := thenm W S X (thenm W U S f q) t in
  let A := thenm W E X (thenm W V E g e') p in
  let B := thenm W S X (thenm W V S g q') t in
  let at_f := cone_square_path W U E S X f e q p t z in
  let at_k := cone_square_path V U E S X k e q p t z in
  let restricted := cone_square_path W V E S X g e' q' p t at_k in
  let left := projected_cone_map_change W V U E X g k f e p delta in
  let right := projected_cone_map_change W V U S X g k f q t delta in
  eqq W X a B (chain W X a b B at_f right) (chain W X a A B left restricted).

Local Definition pre_path W U X f a b A B z l r :=
  three (mH W X) A (thenm W U X f a) (thenm W U X f b) B l (wh W U X f a b z) r.

Local Definition map_change W V U X g k f a delta :=
  let at_f := thenm W U X f a in
  let at_comp := thenm W U X (thenm W V U g k) a in
  let restricted := thenm W V X g (thenm V U X k a) in
  chain W X at_f at_comp restricted
    (post W U X f (thenm W V U g k) delta a) (assoc3 W V U X g k a).

Local Definition transport W V U X g k f a A C A' delta at_f at_k at_g :=
  let f_a := thenm W U X f a in
  let k_a := thenm V U X k a in
  let g_k_a := thenm W V X g k_a in
  let g_C := thenm W V X g C in
  three (mH W X) A f_a g_k_a A' at_f (map_change W V U X g k f a delta)
    (chain W X A' g_C g_k_a at_g (wh W V X g C k_a at_k)).

Local Definition leg_change_type W V U E X g k f e p delta :=
  let e' := thenm V U E k e in
  let ep := thenm U E X e p in
  let A := thenm W E X (thenm W U E f e) p in
  let C := thenm V E X e' p in
  let A' := thenm W E X (thenm W V E g e') p in
  eqq W X A A' (projected_cone_map_change W V U E X g k f e p delta)
    (transport W V U X g k f ep A C A' delta
      (assoc3 W U E X f e p) (assoc3 V U E X k e p) (assoc3 W V E X g e' p)).

Local Lemma post_substitution sigma W E X a b h p :
  sub sigma (post W E X a b h p) =
  post (sub sigma W) (sub sigma E) (sub sigma X) (sub sigma a) (sub sigma b) (sub sigma h) (sub sigma p).
Proof.
  unfold post, CylinderEndpointPostcompositionCoherences.post_eq.
  pose proof (f_equal term (postc_substitution sigma (Hm W E a b) h X p ltac:(discriminate))) as image.
  now rewrite subst_hm in image.
Qed.

Local Lemma chain_substitution sigma W X a b c h k :
  sub sigma (chain W X a b c h k) =
  chain (sub sigma W) (sub sigma X) (sub sigma a) (sub sigma b) (sub sigma c) (sub sigma h) (sub sigma k).
Proof. unfold chain, cylinder_endpoint_chain. now rewrite subst_glue, subst_mH. Qed.

Local Lemma leg_change_type_substitution sigma W V U E X g k f e p delta :
  sub_ty sigma (leg_change_type W V U E X g k f e p delta) =
  leg_change_type (sub sigma W) (sub sigma V) (sub sigma U) (sub sigma E) (sub sigma X)
    (sub sigma g) (sub sigma k) (sub sigma f) (sub sigma e) (sub sigma p) (sub sigma delta).
Proof.
  unfold leg_change_type, projected_cone_map_change, transport, map_change. cbv zeta.
  rewrite subst_eqq, !post_substitution, subst_three, subst_mH, !chain_substitution.
  now rewrite !post_substitution, !subst_wh, !subst_assoc3, !subst_thenm.
Qed.

Local Definition leg_parameters :=
  [star; star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 0) (v 2);
   mapT (v 2) (v 3); mapT (v 3) (v 4); eqm (v 0) (v 2) (v 7) (thenm (v 0) (v 1) (v 2) (v 5) (v 6))].
Local Definition leg_change W V U E X g k f e p delta :=
  gencoh leg_parameters
    (leg_change_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; V; U; E; X; g; k; f; e; p; delta].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Ltac check_rebase Sigma Gamma D C args W_type fuel :=
  let context := fresh "context" in
  assert (context : derivable [] (j_ctx D)) by
    (apply (run_sound [] fuel [] _ empty_context); vm_compute; reflexivity);
  let formed := fresh "formed" in
  assert (formed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] fuel _ _ context); vm_compute; reflexivity);
  let current := lazymatch goal with |- ?current => current end in
  replace current with (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) by exact (eq_refl current);
  apply reflexivity_apply_coherence;
    [exact formed|apply (coherent_b_sound fuel); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Local Lemma leg_change_typed Sigma Gamma W V U E X g k f e p delta :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma g (mapT W V)) ->
  derivable Sigma (j_tm Gamma k (mapT V U)) -> derivable Sigma (j_tm Gamma f (mapT W U)) ->
  derivable Sigma (j_tm Gamma e (mapT U E)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma delta (eqm W U f (thenm W V U g k))) ->
  derivable Sigma (j_tm Gamma (leg_change W V U E X g k f e p delta)
    (leg_change_type W V U E X g k f e p delta)).
Proof.
  intros W_type V_type U_type E_type X_type g_type k_type f_type e_type p_type delta_type.
  set (D := tel_ctx leg_parameters).
  set (C := leg_change_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [delta; p; e; f; k; g; X; E; U; V; W]).
  replace (leg_change_type W V U E X g k f e p delta) with (C[^ args]).
  - check_rebase Sigma Gamma D C args W_type 50.
  - unfold C. rewrite leg_change_type_substitution. reflexivity.
Qed.

Local Definition rebase_type W V U X g k f a b A B C D A' B' z f_a f_b k_a k_b g_a g_b left right :=
  let at_f := pre_path W U X f a b A B z f_a f_b in
  let at_k := pre_path V U X k a b C D z k_a k_b in
  let restricted := pre_path W V X g C D A' B' at_k g_a g_b in
  eqq W X A B' (chain W X A B B' at_f right) (chain W X A A' B' left restricted).

Local Definition rebase_parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 0) (v 2);
   mapT (v 2) (v 3); mapT (v 2) (v 3); mapT (v 0) (v 3); mapT (v 0) (v 3);
   mapT (v 1) (v 3); mapT (v 1) (v 3); mapT (v 0) (v 3); mapT (v 0) (v 3);
   eqm (v 0) (v 2) (v 6) (thenm (v 0) (v 1) (v 2) (v 4) (v 5));
   eqm (v 2) (v 3) (v 7) (v 8);
   eqm (v 0) (v 3) (v 9) (thenm (v 0) (v 2) (v 3) (v 6) (v 7));
   eqm (v 0) (v 3) (v 10) (thenm (v 0) (v 2) (v 3) (v 6) (v 8));
   eqm (v 1) (v 3) (v 11) (thenm (v 1) (v 2) (v 3) (v 5) (v 7));
   eqm (v 1) (v 3) (v 12) (thenm (v 1) (v 2) (v 3) (v 5) (v 8));
   eqm (v 0) (v 3) (v 13) (thenm (v 0) (v 1) (v 3) (v 4) (v 11));
   eqm (v 0) (v 3) (v 14) (thenm (v 0) (v 1) (v 3) (v 4) (v 12));
   eqm (v 0) (v 3) (v 9) (v 13); eqm (v 0) (v 3) (v 10) (v 14);
   eqq (v 0) (v 3) (v 9) (v 13) (v 23)
     (transport (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 9) (v 11) (v 13)
       (v 15) (v 17) (v 19) (v 21));
   eqq (v 0) (v 3) (v 10) (v 14) (v 24)
     (transport (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 8) (v 10) (v 12) (v 14)
       (v 15) (v 18) (v 20) (v 22))].

Local Definition rebase W V U X g k f a b A B C D A' B' delta z f_a f_b k_a k_b g_a g_b left right left_eq right_eq :=
  gencoh rebase_parameters
    (rebase_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)
      (v 13) (v 14) (v 16) (v 17) (v 18) (v 19) (v 20) (v 21) (v 22) (v 23) (v 24))
    [W; V; U; X; g; k; f; a; b; A; B; C; D; A'; B'; delta; z; f_a; f_b; k_a; k_b; g_a; g_b; left; right;
     left_eq; right_eq].

Local Lemma rebase_typed Sigma Gamma W V U X g k f a b A B C D A' B' delta z f_a f_b k_a k_b g_a g_b left right left_eq right_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma g (mapT W V)) -> derivable Sigma (j_tm Gamma k (mapT V U)) ->
  derivable Sigma (j_tm Gamma f (mapT W U)) ->
  derivable Sigma (j_tm Gamma a (mapT U X)) -> derivable Sigma (j_tm Gamma b (mapT U X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma C (mapT V X)) -> derivable Sigma (j_tm Gamma D (mapT V X)) ->
  derivable Sigma (j_tm Gamma A' (mapT W X)) -> derivable Sigma (j_tm Gamma B' (mapT W X)) ->
  derivable Sigma (j_tm Gamma delta (eqm W U f (thenm W V U g k))) ->
  derivable Sigma (j_tm Gamma z (eqm U X a b)) ->
  derivable Sigma (j_tm Gamma f_a (eqm W X A (thenm W U X f a))) ->
  derivable Sigma (j_tm Gamma f_b (eqm W X B (thenm W U X f b))) ->
  derivable Sigma (j_tm Gamma k_a (eqm V X C (thenm V U X k a))) ->
  derivable Sigma (j_tm Gamma k_b (eqm V X D (thenm V U X k b))) ->
  derivable Sigma (j_tm Gamma g_a (eqm W X A' (thenm W V X g C))) ->
  derivable Sigma (j_tm Gamma g_b (eqm W X B' (thenm W V X g D))) ->
  derivable Sigma (j_tm Gamma left (eqm W X A A')) ->
  derivable Sigma (j_tm Gamma right (eqm W X B B')) ->
  derivable Sigma (j_tm Gamma left_eq (eqq W X A A' left (transport W V U X g k f a A C A' delta f_a k_a g_a))) ->
  derivable Sigma (j_tm Gamma right_eq (eqq W X B B' right (transport W V U X g k f b B D B' delta f_b k_b g_b))) ->
  derivable Sigma (j_tm Gamma (rebase W V U X g k f a b A B C D A' B' delta z f_a f_b k_a k_b g_a g_b
    left right left_eq right_eq) (rebase_type W V U X g k f a b A B C D A' B' z f_a f_b k_a k_b g_a g_b left right)).
Proof.
  intros W_type V_type U_type X_type g_type k_type f_type a_type b_type A_type B_type C_type D_type A'_type B'_type
    delta_type z_type fa_type fb_type ka_type kb_type ga_type gb_type l_type r_type l_eq_type r_eq_type.
  set (T := tel_ctx rebase_parameters).
  set (R := rebase_type (v 26) (v 25) (v 24) (v 23) (v 22) (v 21) (v 20) (v 19) (v 18) (v 17) (v 16)
    (v 15) (v 14) (v 13) (v 12) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)).
  set (args := [right_eq; left_eq; right; left; g_b; g_a; k_b; k_a; f_b; f_a; z; delta;
                B'; A'; D; C; B; A; b; a; f; k; g; X; U; V; W]).
  check_rebase Sigma Gamma T R args W_type 100.
Qed.

Section Cone.
Context (W V U E S X g k f e q p t delta z : tm).

Local Definition e_k := thenm V U E k e.
Local Definition q_k := thenm V U S k q.
Local Definition ep := thenm U E X e p.
Local Definition qt := thenm U S X q t.
Local Definition left_at_f := thenm W E X (thenm W U E f e) p.
Local Definition right_at_f := thenm W S X (thenm W U S f q) t.
Local Definition left_at_k := thenm V E X e_k p.
Local Definition right_at_k := thenm V S X q_k t.
Local Definition left_restricted := thenm W E X (thenm W V E g e_k) p.
Local Definition right_restricted := thenm W S X (thenm W V S g q_k) t.
Local Definition left_change := projected_cone_map_change W V U E X g k f e p delta.
Local Definition right_change := projected_cone_map_change W V U S X g k f q t delta.
Local Definition left_change_eq := leg_change W V U E X g k f e p delta.
Local Definition right_change_eq := leg_change W V U S X g k f q t delta.

Definition cone_square_endpoint_rebase :=
  rebase W V U X g k f ep qt left_at_f right_at_f left_at_k right_at_k left_restricted right_restricted
    delta z (assoc3 W U E X f e p) (assoc3 W U S X f q t) (assoc3 V U E X k e p) (assoc3 V U S X k q t)
    (assoc3 W V E X g e_k p) (assoc3 W V S X g q_k t) left_change right_change left_change_eq right_change_eq.

Local Opaque thenm assoc3 wh postc glue.

Theorem cone_square_endpoint_rebase_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma g (mapT W V)) -> derivable Sigma (j_tm Gamma k (mapT V U)) ->
  derivable Sigma (j_tm Gamma f (mapT W U)) -> derivable Sigma (j_tm Gamma e (mapT U E)) ->
  derivable Sigma (j_tm Gamma q (mapT U S)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma delta (eqm W U f (thenm W V U g k))) ->
  derivable Sigma (j_tm Gamma z (eqm U X ep qt)) ->
  derivable Sigma (j_tm Gamma cone_square_endpoint_rebase
    (cone_square_endpoint_rebase_type W V U E S X g k f e q p t delta z)).
Proof.
  intros registry W_type V_type U_type E_type S_type X_type g_type k_type f_type e_type q_type p_type t_type delta_type z_type.
  pose proof (thenm_typed Sigma Gamma V U E k e V_type U_type E_type k_type e_type) as e_k_type.
  pose proof (thenm_typed Sigma Gamma V U S k q V_type U_type S_type k_type q_type) as q_k_type.
  pose proof (leg_change_typed Sigma Gamma W V U E X g k f e p delta
    W_type V_type U_type E_type X_type g_type k_type f_type e_type p_type delta_type) as left_eq_type.
  pose proof (leg_change_typed Sigma Gamma W V U S X g k f q t delta
    W_type V_type U_type S_type X_type g_type k_type f_type q_type t_type delta_type) as right_eq_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry left_eq_type))) as [left_change_type _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry right_eq_type))) as [right_change_type _].
  assert (ep_type : derivable Sigma (j_tm Gamma ep (mapT U X))) by (unfold ep; now apply thenm_typed).
  assert (qt_type : derivable Sigma (j_tm Gamma qt (mapT U X))) by (unfold qt; now apply thenm_typed).
  assert (left_at_f_type : derivable Sigma (j_tm Gamma left_at_f (mapT W X))).
  { unfold left_at_f. eauto using thenm_typed. }
  assert (right_at_f_type : derivable Sigma (j_tm Gamma right_at_f (mapT W X))).
  { unfold right_at_f. eauto using thenm_typed. }
  assert (left_at_k_type : derivable Sigma (j_tm Gamma left_at_k (mapT V X))).
  { unfold left_at_k. now apply thenm_typed. }
  assert (right_at_k_type : derivable Sigma (j_tm Gamma right_at_k (mapT V X))).
  { unfold right_at_k. now apply thenm_typed. }
  assert (left_restricted_type : derivable Sigma (j_tm Gamma left_restricted (mapT W X))).
  { unfold left_restricted. eauto using thenm_typed. }
  assert (right_restricted_type : derivable Sigma (j_tm Gamma right_restricted (mapT W X))).
  { unfold right_restricted. eauto using thenm_typed. }
  unfold cone_square_endpoint_rebase.
  exact (rebase_typed Sigma Gamma W V U X g k f ep qt left_at_f right_at_f left_at_k right_at_k
    left_restricted right_restricted delta z _ _ _ _ _ _ left_change right_change _ _
    W_type V_type U_type X_type g_type k_type f_type ep_type qt_type left_at_f_type right_at_f_type left_at_k_type
    right_at_k_type left_restricted_type right_restricted_type delta_type z_type
    (assoc3_typed Sigma Gamma W U E X f e p W_type U_type E_type X_type f_type e_type p_type)
    (assoc3_typed Sigma Gamma W U S X f q t W_type U_type S_type X_type f_type q_type t_type)
    (assoc3_typed Sigma Gamma V U E X k e p V_type U_type E_type X_type k_type e_type p_type)
    (assoc3_typed Sigma Gamma V U S X k q t V_type U_type S_type X_type k_type q_type t_type)
    (assoc3_typed Sigma Gamma W V E X g e_k p W_type V_type E_type X_type g_type e_k_type p_type)
    (assoc3_typed Sigma Gamma W V S X g q_k t W_type V_type S_type X_type g_type q_k_type t_type)
    left_change_type right_change_type left_eq_type right_eq_type).
Qed.
End Cone.
