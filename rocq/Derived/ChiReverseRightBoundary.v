(* Reassociate the projected right boundary at a composite map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution PasteSubstitution ProductProjectionTyping SelfPullSupportingCoherences SelfPullCellCoherences UnaryMapEquations CoherenceSound ContractionReflexivity ContractionReflexivityTyping CylinderEvaluationPostcomposition
  EqualityTelescopeFormation Presupposition PullbackConeComparison PullbackEndpointProjectionPasting
  ResultTypeFormation RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiLeftInverse ChiPostMapTriple ChiPostMapPasting ChiRightKNormalization ChiProjectedPullbackReturn ChiRightEndpointReturn.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Section First.
Context (W A H R T F e r pi u beta : tm).
Local Definition ef := thenm W A H F e.
Local Definition er := thenm A H R e r.
Local Definition rp := thenm H R T r pi.
Local Definition erp := thenm A R T er pi.
Local Definition start := thenm W R T (thenm W H R ef r) pi.
Local Definition nested := thenm W R T (thenm W A R F er) pi.
Local Definition finish := thenm W A T F (thenm A H T e u).
Local Definition middle := thenm W A T F erp.
Local Definition left :=
  chain_three_maps W T start nested middle finish
    (post W R T pi (thenm W H R ef r) (thenm W A R F er) (assoc3 W A H R F e r))
    (assoc3 W A R T F er pi)
    (wh W A T F erp (thenm A H T e u)
      (chain A T erp (thenm A H T e rp) (thenm A H T e u) (assoc3 A H R T e r pi) (wh A H T e rp u beta))).
Local Definition right :=
  chain_three_maps W T start (thenm W H T ef rp) (thenm W H T ef u) finish
    (assoc3 W H R T ef r pi) (wh W H T ef rp u beta) (assoc3 W A H T F e u).
Local Definition first_type := eqq W T start finish left right.
End First.
Local Definition first_params :=
  [star;star;star;star;star;
   mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 2) (v 3);mapT (v 3) (v 4);mapT (v 2) (v 4);
   eqm (v 2) (v 4) (thenm (v 2) (v 3) (v 4) (v 7) (v 8)) (v 9)].
Local Definition first_face_template := first_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition first_face W A H R T F e r pi u beta :=
  coh (tel_ctx first_params) first_face_template [beta;u;pi;r;e;F;T;R;H;A;W].
Local Lemma first_face_coherent : side_holds (s_coherent (tel_ctx first_params) first_face_template).
Proof. apply (coherent_b_sound 95). vm_compute. reflexivity. Qed.
Local Lemma first_face_context : derivable [] (j_ctx (tel_ctx first_params)).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma first_face_formed : derivable [] (j_ty (tel_ctx first_params) first_face_template).
Proof. apply (run_sound [] 85 _ _ first_face_context). vm_compute. reflexivity. Qed.
Local Lemma first_face_left_instance W A H R T F e r pi u beta :
  (left (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))[! [beta;u;pi;r;e;F;T;R;H;A;W]] = left W A H R T F e r pi u beta.
Proof.
  lazymatch goal with |- ?left = ?right => exact (eq_refl right <: left = right) end.
Qed.

Local Lemma first_face_right_instance W A H R T F e r pi u beta :
  (right (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))[! [beta;u;pi;r;e;F;T;R;H;A;W]] = right W A H R T F e r pi u beta.
Proof.
  lazymatch goal with |- ?left = ?right => exact (eq_refl right <: left = right) end.
Qed.

Local Lemma first_face_instance W A H R T F e r pi u beta :
  first_face_template[^ [beta;u;pi;r;e;F;T;R;H;A;W]] = first_type W A H R T F e r pi u beta.
Proof.
  unfold first_face_template, first_type. rewrite subst_eqq, first_face_left_instance, first_face_right_instance.
  reflexivity.
Qed.

Local Lemma first_face_typed Sigma Gamma W A H R T F e r pi u beta :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma A star) ->
  derivable Sigma (j_tm Gamma H star) ->
  derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma F (mapT W A)) ->
  derivable Sigma (j_tm Gamma e (mapT A H)) ->
  derivable Sigma (j_tm Gamma r (mapT H R)) ->
  derivable Sigma (j_tm Gamma pi (mapT R T)) ->
  derivable Sigma (j_tm Gamma u (mapT H T)) ->
  derivable Sigma (j_tm Gamma beta (eqm H T (thenm H R T r pi) u)) ->
  derivable Sigma (j_tm Gamma (first_face W A H R T F e r pi u beta) (first_type W A H R T F e r pi u beta)).
Proof.
  intros W_type A_type H_type R_type T_type F_type e_type r_type pi_type u_type beta_type.
  rewrite <- (first_face_instance W A H R T F e r pi u beta).
  set (args := [beta;u;pi;r;e;F;T;R;H;A;W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh (tel_ctx first_params) first_face_template args) (first_face_template[^ args]))) <: result)
  end.
  pose proof (derivable_registry_extension [] Sigma _ first_face_formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact first_face_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Section Last.
Context (W A H V T F e q h : tm).
Local Definition last_ef := thenm W A H F e.
Local Definition eq := thenm A H V e q.
Local Definition qh := thenm H V T q h.
Local Definition last_start := thenm W H T last_ef qh.
Local Definition last_finish := thenm W A T F (thenm A V T eq h).
Local Definition last_left :=
  chain W T last_start (thenm W A T F (thenm A H T e qh)) last_finish
    (assoc3 W A H T F e qh)
    (wh W A T F (thenm A H T e qh) (thenm A V T eq h)
      (reverse_map_equality A T (thenm A V T eq h) (thenm A H T e qh) (assoc3 A H V T e q h))).
Local Definition last_right :=
  chain_three_maps W T last_start (thenm W V T (thenm W H V last_ef q) h) (thenm W V T (thenm W A V F eq) h) last_finish
    (reverse_map_equality W T (thenm W V T (thenm W H V last_ef q) h) last_start (assoc3 W H V T last_ef q h))
    (post W V T h (thenm W H V last_ef q) (thenm W A V F eq) (assoc3 W A H V F e q))
    (assoc3 W A V T F eq h).
Local Definition last_type := eqq W T last_start last_finish last_left last_right.
End Last.
Local Definition last_params :=
  [star;star;star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 2) (v 3);mapT (v 3) (v 4)].
Local Definition last_face_template := last_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition last_face W A H V T F e q h :=
  coh (tel_ctx last_params) last_face_template [h;q;e;F;T;V;H;A;W].
Local Lemma last_face_coherent : side_holds (s_coherent (tel_ctx last_params) last_face_template).
Proof. apply (coherent_b_sound 95). vm_compute. reflexivity. Qed.
Local Lemma last_face_context : derivable [] (j_ctx (tel_ctx last_params)).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma last_face_formed : derivable [] (j_ty (tel_ctx last_params) last_face_template).
Proof. apply (run_sound [] 85 _ _ last_face_context). vm_compute. reflexivity. Qed.
Local Lemma last_face_left_instance W A H V T F e q h :
  (last_left (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))[! [h;q;e;F;T;V;H;A;W]] = last_left W A H V T F e q h.
Proof.
  lazymatch goal with |- ?left = ?right => exact (eq_refl right <: left = right) end.
Qed.

Local Lemma last_face_right_instance W A H V T F e q h :
  (last_right (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))[! [h;q;e;F;T;V;H;A;W]] = last_right W A H V T F e q h.
Proof.
  lazymatch goal with |- ?left = ?right => exact (eq_refl right <: left = right) end.
Qed.

Local Lemma last_face_instance W A H V T F e q h :
  last_face_template[^ [h;q;e;F;T;V;H;A;W]] = last_type W A H V T F e q h.
Proof.
  unfold last_face_template, last_type. rewrite subst_eqq, last_face_left_instance, last_face_right_instance.
  reflexivity.
Qed.

Local Lemma last_face_typed Sigma Gamma W A H V T F e q h :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma A star) ->
  derivable Sigma (j_tm Gamma H star) ->
  derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma F (mapT W A)) ->
  derivable Sigma (j_tm Gamma e (mapT A H)) ->
  derivable Sigma (j_tm Gamma q (mapT H V)) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma (last_face W A H V T F e q h) (last_type W A H V T F e q h)).
Proof.
  intros W_type A_type H_type V_type T_type F_type e_type q_type h_type.
  rewrite <- (last_face_instance W A H V T F e q h).
  set (args := [h;q;e;F;T;V;H;A;W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh (tel_ctx last_params) last_face_template args) (last_face_template[^ args]))) <: result)
  end.
  pose proof (derivable_registry_extension [] Sigma _ last_face_formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact last_face_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition peel_type W A T F outer nested a b c d e0 e1 f0 f1 f2 :=
  eqq W T outer (thenm W A T F d)
    (ChiRightEndpointReturn.current W A T F outer nested a b c d e0 e1 f0 f1 f2)
    (cylinder_endpoint_chain W T outer (thenm W A T F c) (thenm W A T F d)
      (ChiRightEndpointReturn.previous W A T F outer nested a b c e0 e1 f0 f1)
      (wh W A T F c d (reverse_map_equality A T d c f2))).
Local Definition peel_template := lower_ty 15 (peel_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14)).
Local Definition peel W A T F outer nested a b c d e0 e1 f0 f1 f2 :=
  coh (tel_ctx ChiRightEndpointReturn.association_parameters) peel_template [f2;f1;f0;e1;e0;d;c;b;a;nested;outer;F;T;A;W].
Local Lemma peel_coherent : side_holds (s_coherent (tel_ctx ChiRightEndpointReturn.association_parameters) peel_template).
Proof. apply (coherent_b_sound 95). vm_compute. reflexivity. Qed.
Local Lemma peel_context : derivable [] (j_ctx (tel_ctx ChiRightEndpointReturn.association_parameters)).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma peel_formed : derivable [] (j_ty (tel_ctx ChiRightEndpointReturn.association_parameters) peel_template).
Proof. apply (run_sound [] 85 _ _ peel_context). vm_compute. reflexivity. Qed.
Local Lemma peel_typed Sigma Gamma W A T F outer nested a b c d e0 e1 f0 f1 f2 :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma A star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma F (mapT W A)) ->
  derivable Sigma (j_tm Gamma outer (mapT W T)) ->
  derivable Sigma (j_tm Gamma nested (mapT W T)) ->
  derivable Sigma (j_tm Gamma a (mapT A T)) ->
  derivable Sigma (j_tm Gamma b (mapT A T)) ->
  derivable Sigma (j_tm Gamma c (mapT A T)) ->
  derivable Sigma (j_tm Gamma d (mapT A T)) ->
  derivable Sigma (j_tm Gamma e0 (eqm W T outer nested)) ->
  derivable Sigma (j_tm Gamma e1 (eqm W T nested (thenm W A T F a))) ->
  derivable Sigma (j_tm Gamma f0 (eqm A T a b)) ->
  derivable Sigma (j_tm Gamma f1 (eqm A T b c)) ->
  derivable Sigma (j_tm Gamma f2 (eqm A T d c)) ->
  derivable Sigma (j_tm Gamma (peel W A T F outer nested a b c d e0 e1 f0 f1 f2) (peel_type W A T F outer nested a b c d e0 e1 f0 f1 f2)).
Proof.
  intros W_type A_type T_type F_type outer_type nested_type a_type b_type c_type d_type e0_type e1_type f0_type f1_type f2_type.
  set (args := [f2;f1;f0;e1;e0;d;c;b;a;nested;outer;F;T;A;W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh (tel_ctx ChiRightEndpointReturn.association_parameters) peel_template args) (peel_template[^ args]))) <: result)
  end.
  pose proof (derivable_registry_extension [] Sigma _ peel_formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact peel_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition join_params :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 5) (v 4); eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 6) (v 7)].
Local Definition join_type W T a b c d e f p q r s t :=
  eqq W T a f
    (chain W T a c f (chain W T a b c p q) (chain_three_maps W T c d e f (reverse_map_equality W T d c r) s t))
    (chain W T a d f (three (mH W T) a b c d p q r) (chain W T d e f s t)).
Local Definition join_faces_template := lower_ty 13 (join_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)).
Local Definition join_faces W T a b c d e f p q r s t :=
  coh (tel_ctx join_params) join_faces_template [t;s;r;q;p;f;e;d;c;b;a;T;W].
Local Lemma join_faces_coherent : side_holds (s_coherent (tel_ctx join_params) join_faces_template).
Proof. apply (coherent_b_sound 95). vm_compute. reflexivity. Qed.
Local Lemma join_faces_context : derivable [] (j_ctx (tel_ctx join_params)).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma join_faces_formed : derivable [] (j_ty (tel_ctx join_params) join_faces_template).
Proof. apply (run_sound [] 85 _ _ join_faces_context). vm_compute. reflexivity. Qed.
Local Lemma join_faces_typed Sigma Gamma W T a b c d e f p q r s t :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) ->
  derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) ->
  derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma e (mapT W T)) ->
  derivable Sigma (j_tm Gamma f (mapT W T)) ->
  derivable Sigma (j_tm Gamma p (eqm W T a b)) ->
  derivable Sigma (j_tm Gamma q (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma r (eqm W T d c)) ->
  derivable Sigma (j_tm Gamma s (eqm W T d e)) ->
  derivable Sigma (j_tm Gamma t (eqm W T e f)) ->
  derivable Sigma (j_tm Gamma (join_faces W T a b c d e f p q r s t) (join_type W T a b c d e f p q r s t)).
Proof.
  intros W_type T_type a_type b_type c_type d_type e_type f_type p_type q_type r_type s_type t_type.
  set (args := [t;s;r;q;p;f;e;d;c;b;a;T;W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh (tel_ctx join_params) join_faces_template args) (join_faces_template[^ args]))) <: result)
  end.
  pose proof (derivable_registry_extension [] Sigma _ join_faces_formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact join_faces_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition regroup_params :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 5) (v 6)].
Local Definition regroup_type W T a b c d e p q r s :=
  eqq W T a e (chain W T a d e (chain_three_maps W T a b c d p q r) s)
    (chain W T a c e (chain W T a b c p q) (chain W T c d e r s)).
Local Definition regroup_faces_template := lower_ty 11 (regroup_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)).
Local Definition regroup_faces W T a b c d e p q r s :=
  coh (tel_ctx regroup_params) regroup_faces_template [s;r;q;p;e;d;c;b;a;T;W].
Local Lemma regroup_faces_coherent : side_holds (s_coherent (tel_ctx regroup_params) regroup_faces_template).
Proof. apply (coherent_b_sound 95). vm_compute. reflexivity. Qed.
Local Lemma regroup_faces_context : derivable [] (j_ctx (tel_ctx regroup_params)).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma regroup_faces_formed : derivable [] (j_ty (tel_ctx regroup_params) regroup_faces_template).
Proof. apply (run_sound [] 85 _ _ regroup_faces_context). vm_compute. reflexivity. Qed.
Local Lemma regroup_faces_typed Sigma Gamma W T a b c d e p q r s :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) ->
  derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) ->
  derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma e (mapT W T)) ->
  derivable Sigma (j_tm Gamma p (eqm W T a b)) ->
  derivable Sigma (j_tm Gamma q (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma r (eqm W T c d)) ->
  derivable Sigma (j_tm Gamma s (eqm W T d e)) ->
  derivable Sigma (j_tm Gamma (regroup_faces W T a b c d e p q r s) (regroup_type W T a b c d e p q r s)).
Proof.
  intros W_type T_type a_type b_type c_type d_type e_type p_type q_type r_type s_type.
  set (args := [s;r;q;p;e;d;c;b;a;T;W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh (tel_ctx regroup_params) regroup_faces_template args) (regroup_faces_template[^ args]))) <: result)
  end.
  pose proof (derivable_registry_extension [] Sigma _ regroup_faces_formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact regroup_faces_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Section Boundary.
Context (W A H R V T F e r q h pi beta : tm).
Local Definition boundary_ef := thenm W A H F e.
Local Definition boundary_er := thenm A H R e r.
Local Definition boundary_rp := thenm H R T r pi.
Local Definition boundary_qh := thenm H V T q h.
Local Definition boundary_eq := thenm A H V e q.
Local Definition boundary_erp := thenm A R T boundary_er pi.
Local Definition erp' := thenm A H T e boundary_rp.
Local Definition eqh := thenm A H T e boundary_qh.
Local Definition coord := thenm A V T boundary_eq h.
Local Definition projected x := thenm W V T x h.
Local Definition before := thenm W R T (thenm W H R boundary_ef r) pi.
Local Definition nested_r := thenm W R T (thenm W A R F boundary_er) pi.
Local Definition corner1 := thenm W H T boundary_ef boundary_rp.
Local Definition corner2 := thenm W H T boundary_ef boundary_qh.
Local Definition corner3 := thenm W A T F eqh.
Local Definition comma_start := projected (thenm W H V boundary_ef q).
Local Definition comma_middle := projected (thenm W A V F boundary_eq).
Local Definition after := thenm W A T F coord.
Local Definition assoc_r := post W R T pi (thenm W H R boundary_ef r) (thenm W A R F boundary_er) (assoc3 W A H R F e r).
Local Definition assoc_pi := assoc3 W A R T F boundary_er pi.
Local Definition assoc_e_pi := assoc3 A H R T e r pi.
Local Definition wh_e := wh A H T e boundary_rp boundary_qh beta.
Local Definition assoc_e_q := assoc3 A H V T e q h.
Local Definition edge1 := assoc3 W H R T boundary_ef r pi.
Local Definition edge2 := wh W H T boundary_ef boundary_rp boundary_qh beta.
Local Definition edge3 := assoc3 W A H T F e boundary_qh.
Local Definition edge4 := wh W A T F eqh coord (reverse_map_equality A T coord eqh assoc_e_q).
Local Definition edge_at_comma := assoc3 W H V T boundary_ef q h.
Local Definition post_assoc := post W V T h (thenm W H V boundary_ef q) (thenm W A V F boundary_eq) (assoc3 W A H V F e q).
Local Definition associate_h := assoc3 W A V T F boundary_eq h.
Local Definition near := ChiProjectedPullbackReturn.chi_projected_left_return W A H R T F e r boundary_qh pi beta.
Local Definition original := chi_projected_right_return W A H R V T F e r q h pi beta.
Local Definition left_half := chain_three_maps W T before corner1 corner2 corner3 edge1 edge2 edge3.
Local Definition right_half := chain_three_maps W T corner2 comma_start comma_middle after
  (reverse_map_equality W T comma_start corner2 edge_at_comma) post_assoc associate_h.
Local Definition first_two := chain W T before corner1 corner2 edge1 edge2.
Local Definition peel_result := chain W T before corner3 after near edge4.
Local Definition left_result := chain W T before corner3 after left_half edge4.
Local Definition regrouped := chain W T before corner2 after first_two (chain W T corner2 corner3 after edge3 edge4).
Local Definition with_right := chain W T before corner2 after first_two right_half.

Definition chi_reverse_right_boundary_at_composite :=
  ChiProjectedPullbackReturn.compare_left_at W H R V T boundary_ef r q h pi beta.
Definition chi_reverse_right_boundary_prefix :=
  chain W T comma_start comma_middle after post_assoc associate_h.
Definition chi_reverse_right_boundary_type :=
  eqq W T before after original
    (chain W T before comma_start after chi_reverse_right_boundary_at_composite chi_reverse_right_boundary_prefix).
Local Definition combined :=
  chain W T before comma_start after chi_reverse_right_boundary_at_composite chi_reverse_right_boundary_prefix.
Local Definition left_change :=
  chi_map_paste_congruence W T before corner3 after near left_half edge4 edge4
    (first_face W A H R T F e r pi boundary_qh beta) (reflT (eqm W T corner3 after) edge4).
Local Definition right_change :=
  chi_map_paste_congruence W T before corner2 after first_two first_two (chain W T corner2 corner3 after edge3 edge4) right_half
    (reflT (eqm W T before corner2) first_two) (last_face W A H V T F e q h).
Local Definition split_whisker :=
  peel W A T F before nested_r boundary_erp erp' eqh coord assoc_r assoc_pi assoc_e_pi wh_e assoc_e_q.
Local Definition regroup :=
  regroup_faces W T before corner1 corner2 corner3 after edge1 edge2 edge3 edge4.
Local Definition join :=
  join_faces W T before corner1 corner2 comma_start comma_middle after edge1 edge2 edge_at_comma post_assoc associate_h.

Definition chi_reverse_right_boundary :=
  PullbackConeComparison.square_chain W T before after original left_result combined
    (PullbackConeComparison.square_chain W T before after original peel_result left_result split_whisker left_change)
    (PullbackConeComparison.square_chain W T before after left_result regrouped combined regroup
      (PullbackConeComparison.square_chain W T before after regrouped with_right combined right_change join)).

Local Opaque thenm wh glue assoc3 postc.
Theorem chi_reverse_right_boundary_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma A star) ->
  derivable Sigma (j_tm Gamma H star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma F (mapT W A)) -> derivable Sigma (j_tm Gamma e (mapT A H)) ->
  derivable Sigma (j_tm Gamma r (mapT H R)) -> derivable Sigma (j_tm Gamma q (mapT H V)) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) -> derivable Sigma (j_tm Gamma pi (mapT R T)) ->
  derivable Sigma (j_tm Gamma beta (eqm H T boundary_rp boundary_qh)) ->
  derivable Sigma (j_tm Gamma original (eqm W T before after)) ->
  derivable Sigma (j_tm Gamma chi_reverse_right_boundary chi_reverse_right_boundary_type).
Proof.
  intros registry W_type A_type H_type R_type V_type T_type F_type e_type r_type q_type h_type pi_type beta_type original_type.
  pose proof (thenm_typed Sigma Gamma H V T q h H_type V_type T_type q_type h_type) as qh_type.
  pose proof (thenm_typed Sigma Gamma H R T r pi H_type R_type T_type r_type pi_type) as rp_type.
  pose proof (thenm_typed Sigma Gamma A H R e r A_type H_type R_type e_type r_type) as er_type.
  pose proof (thenm_typed Sigma Gamma A R T boundary_er pi A_type R_type T_type er_type pi_type) as erp_type.
  pose proof (thenm_typed Sigma Gamma A H T e boundary_rp A_type H_type T_type e_type rp_type) as erp'_type.
  pose proof (thenm_typed Sigma Gamma A H T e boundary_qh A_type H_type T_type e_type qh_type) as eqh_type.
  pose proof (thenm_typed Sigma Gamma A H V e q A_type H_type V_type e_type q_type) as eq_type.
  pose proof (thenm_typed Sigma Gamma A V T boundary_eq h A_type V_type T_type eq_type h_type) as coord_type.
  pose proof (assoc3_typed Sigma Gamma A H R T e r pi A_type H_type R_type T_type e_type r_type pi_type) as assoc_e_pi_type.
  pose proof (assoc3_typed Sigma Gamma A H V T e q h A_type H_type V_type T_type e_type q_type h_type) as assoc_e_q_type.
  pose proof (wh_typed Sigma Gamma A H T e boundary_rp boundary_qh beta registry A_type H_type T_type e_type rp_type qh_type beta_type) as wh_e_type.
  pose proof (first_face_typed Sigma Gamma W A H R T F e r pi boundary_qh beta W_type A_type H_type R_type T_type
    F_type e_type r_type pi_type qh_type beta_type) as first_typed.
  pose proof (last_face_typed Sigma Gamma W A H V T F e q h
    W_type A_type H_type V_type T_type F_type e_type q_type h_type) as last_typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_typed)) as first_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ first_formed) as (_ & near_type & left_half_type & _).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false W T before nested_r _ corner3 assoc_r assoc_pi _ near_type)
    as (before_type & nested_type & _ & corner3_type & assoc_r_type & assoc_pi_type & _).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false W T before corner1 corner2 corner3 edge1 edge2 edge3 left_half_type)
    as (_ & corner1_type & corner2_type & _ & edge1_type & edge2_type & edge3_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry last_typed)) as last_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ last_formed) as (_ & _ & right_half_type & _).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false W T corner2 comma_start comma_middle after _ post_assoc associate_h
    right_half_type) as (_ & comma_start_type & comma_middle_type & after_type & _ & post_assoc_type & associate_h_type).
  pose proof (thenm_typed Sigma Gamma W A H F e W_type A_type H_type F_type e_type) as ef_type.
  pose proof (assoc3_typed Sigma Gamma W H V T boundary_ef q h W_type H_type V_type T_type ef_type q_type h_type) as edge_at_comma_type.
  pose proof (reverse_map_equality_typed Sigma Gamma A T coord eqh assoc_e_q A_type T_type coord_type eqh_type assoc_e_q_type)
    as rev_assoc.
  pose proof (wh_typed Sigma Gamma W A T F eqh coord _ registry W_type A_type T_type F_type eqh_type coord_type rev_assoc) as edge4_type.
  pose proof (peel_typed Sigma Gamma W A T F before nested_r boundary_erp erp' eqh coord assoc_r assoc_pi assoc_e_pi wh_e assoc_e_q
    W_type A_type T_type F_type before_type nested_type erp_type erp'_type eqh_type coord_type assoc_r_type assoc_pi_type
    assoc_e_pi_type wh_e_type assoc_e_q_type) as peel_typed'.
  pose proof (regroup_faces_typed Sigma Gamma W T before corner1 corner2 corner3 after edge1 edge2 edge3 edge4
    W_type T_type before_type corner1_type corner2_type corner3_type after_type edge1_type edge2_type edge3_type edge4_type)
    as regroup_typed'.
  pose proof (join_faces_typed Sigma Gamma W T before corner1 corner2 comma_start comma_middle after
    edge1 edge2 edge_at_comma post_assoc associate_h W_type T_type before_type corner1_type corner2_type comma_start_type
    comma_middle_type after_type edge1_type edge2_type edge_at_comma_type post_assoc_type associate_h_type) as join_typed'.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry regroup_typed')) as regroup_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ regroup_formed) as (_ & left_result_type & regrouped_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry join_typed')) as joined_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ joined_formed) as (_ & with_right_type & combined_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry peel_typed')) as peel_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ peel_formed) as (_ & _ & peel_result_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry edge4_type)) as edge_four_formed.
  pose proof (refl_at_typed Sigma Gamma 1 (eqm W T corner3 after) edge4 edge4
    (equality_type_formation_at_last_gap Sigma Gamma _ _ _ edge_four_formed edge4_type edge4_type)) as fix_four.
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T before corner3 after near left_half edge4 edge4
    _ _ W_type T_type before_type corner3_type after_type near_type left_half_type edge4_type edge4_type first_typed fix_four)
    as left_changed.
  pose proof (ChiRightKNormalization.pair_map_comparison_typed Sigma Gamma W T before corner1 corner2 edge1 edge2
    W_type T_type before_type corner1_type corner2_type edge1_type edge2_type) as first_two_type.
  pose proof (ChiRightKNormalization.pair_map_comparison_typed Sigma Gamma W T corner2 corner3 after edge3 edge4
    W_type T_type corner2_type corner3_type after_type edge3_type edge4_type) as last_pair_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_two_type)) as first_two_formed.
  pose proof (refl_at_typed Sigma Gamma 1 (eqm W T before corner2) first_two first_two
    (equality_type_formation_at_last_gap Sigma Gamma _ _ _ first_two_formed first_two_type first_two_type)) as fix_first.
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T before corner2 after first_two first_two
    (chain W T corner2 corner3 after edge3 edge4) right_half _ _ W_type T_type before_type corner2_type after_type
    first_two_type first_two_type last_pair_type right_half_type fix_first last_typed) as right_changed.
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W T before after original left_result combined _ _
    W_type T_type before_type after_type original_type left_result_type combined_type
    (PullbackConeComparison.square_chain_typed Sigma Gamma W T before after original peel_result left_result _ _
      W_type T_type before_type after_type original_type peel_result_type left_result_type peel_typed' left_changed)
    (PullbackConeComparison.square_chain_typed Sigma Gamma W T before after left_result regrouped combined _ _
      W_type T_type before_type after_type left_result_type regrouped_type combined_type regroup_typed'
      (PullbackConeComparison.square_chain_typed Sigma Gamma W T before after regrouped with_right combined _ _
        W_type T_type before_type after_type regrouped_type with_right_type combined_type right_changed join_typed'))).
Qed.
End Boundary.
