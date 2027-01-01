(* Paste the unit comparison and two pullback square comparisons along the diagonal. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivity ContractionReflexivityTyping
  CylinderEvaluationPostcomposition Presupposition PullbackEndpointCommutationPasting RunSound
  SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition unprefix W B a b c l h := chain W B b a c (reverse_map_equality W B a b l) h.
Local Definition suffix := PullbackEndpointCommutationPasting.append.
Local Definition word W B a A C m alpha l h := unprefix W B A a m alpha (chain W B A C m l h).

Local Definition parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 2);eqm (v 0) (v 1) (v 5) (v 3);
   eqm (v 0) (v 1) (v 4) (v 6);eqm (v 0) (v 1) (v 5) (v 7);
   eqm (v 0) (v 1) (v 6) (v 8);eqm (v 0) (v 1) (v 7) (v 8);
   eqm (v 0) (v 1) (v 8) (v 8);
   eqm (v 0) (v 1) (v 6) (v 7);eqm (v 0) (v 1) (v 4) (v 5);eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 8);eqm (v 0) (v 1) (v 3) (v 8);
   eqq (v 0) (v 1) (v 8) (v 8) (v 15) (reflT (mapT (v 0) (v 1)) (v 8));
   eqq (v 0) (v 1) (v 6) (v 7)
     (suffix (v 0) (v 1) (v 6) (v 8) (v 7)
       (chain (v 0) (v 1) (v 6) (v 8) (v 8) (v 13) (v 15)) (v 14)) (v 16);
   eqq (v 0) (v 1) (v 4) (v 5)
     (suffix (v 0) (v 1) (v 4) (v 7) (v 5)
       (chain (v 0) (v 1) (v 4) (v 6) (v 7) (v 11) (v 16)) (v 12)) (v 17);
   eqq (v 0) (v 1) (v 2) (v 3)
     (unprefix (v 0) (v 1) (v 4) (v 2) (v 3) (v 9)
       (chain (v 0) (v 1) (v 4) (v 5) (v 3) (v 17) (v 10))) (v 18);
   eqq (v 0) (v 1) (v 2) (v 8) (v 19)
     (word (v 0) (v 1) (v 2) (v 4) (v 6) (v 8) (v 9) (v 11) (v 13));
   eqq (v 0) (v 1) (v 3) (v 8) (v 20)
     (word (v 0) (v 1) (v 3) (v 5) (v 7) (v 8) (v 10) (v 12) (v 14))].

Definition diagonal_square_pasting_type W B a b m z L R :=
  eqq W B a m L (chain W B a b m z R).

Definition diagonal_square_pasting W B a b A B' C D m alpha beta l r h k rho T S z L R
    rho_eq T_eq S_eq z_eq L_eq R_eq :=
  gencoh parameters
    (diagonal_square_pasting_type (v 0) (v 1) (v 2) (v 3) (v 8) (v 18) (v 19) (v 20))
    [W;B;a;b;A;B';C;D;m;alpha;beta;l;r;h;k;rho;T;S;z;L;R;rho_eq;T_eq;S_eq;z_eq;L_eq;R_eq].
Theorem diagonal_square_pasting_typed Sigma Gamma W B a b A B' C D m alpha beta l r h k rho T S z L R
    rho_eq T_eq S_eq z_eq L_eq R_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma A (mapT W B)) -> derivable Sigma (j_tm Gamma B' (mapT W B)) ->
  derivable Sigma (j_tm Gamma C (mapT W B)) -> derivable Sigma (j_tm Gamma D (mapT W B)) ->
  derivable Sigma (j_tm Gamma m (mapT W B)) ->
  derivable Sigma (j_tm Gamma alpha (eqm W B A a)) -> derivable Sigma (j_tm Gamma beta (eqm W B B' b)) ->
  derivable Sigma (j_tm Gamma l (eqm W B A C)) -> derivable Sigma (j_tm Gamma r (eqm W B B' D)) ->
  derivable Sigma (j_tm Gamma h (eqm W B C m)) -> derivable Sigma (j_tm Gamma k (eqm W B D m)) ->
  derivable Sigma (j_tm Gamma rho (eqm W B m m)) ->
  derivable Sigma (j_tm Gamma T (eqm W B C D)) -> derivable Sigma (j_tm Gamma S (eqm W B A B')) ->
  derivable Sigma (j_tm Gamma z (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma L (eqm W B a m)) -> derivable Sigma (j_tm Gamma R (eqm W B b m)) ->
  derivable Sigma (j_tm Gamma rho_eq (eqq W B m m rho (reflT (mapT W B) m))) ->
  derivable Sigma (j_tm Gamma T_eq (eqq W B C D (suffix W B C m D (chain W B C m m h rho) k) T)) ->
  derivable Sigma (j_tm Gamma S_eq (eqq W B A B' (suffix W B A D B' (chain W B A C D l T) r) S)) ->
  derivable Sigma (j_tm Gamma z_eq (eqq W B a b (unprefix W B A a b alpha (chain W B A B' b S beta)) z)) ->
  derivable Sigma (j_tm Gamma L_eq (eqq W B a m L (word W B a A C m alpha l h))) ->
  derivable Sigma (j_tm Gamma R_eq (eqq W B b m R (word W B b B' D m beta r k))) ->
  derivable Sigma (j_tm Gamma
    (diagonal_square_pasting W B a b A B' C D m alpha beta l r h k rho T S z L R rho_eq T_eq S_eq z_eq L_eq R_eq)
    (diagonal_square_pasting_type W B a b m z L R)).
Proof.
  intros W_type B_type a_type b_type A_type B'_type C_type D_type m_type alpha_type beta_type
    l_type r_type h_type k_type rho_type T_type S_type z_type L_type R_type
    rho_eq_type T_eq_type S_eq_type z_eq_type L_eq_type R_eq_type.
  set (ctx := tel_ctx parameters).
  set (typ := diagonal_square_pasting_type (v 26) (v 25) (v 24) (v 23) (v 18) (v 8) (v 7) (v 6)).
  set (args := [R_eq;L_eq;z_eq;S_eq;T_eq;rho_eq;R;L;z;S;T;rho;k;h;r;l;beta;alpha;m;D;C;B';A;b;a;B;W]).
  assert (formed : derivable Sigma (j_ty ctx typ)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 60 []).
    - eapply derive; [apply r_empty|constructor].
    - vm_compute. reflexivity. }
  let target := lazymatch goal with |- ?goal => goal end in
  replace target with (derivable Sigma (j_tm Gamma (coh ctx typ args) (typ[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 44); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.

From CaTTExp.Facts Require Import PullbackSquareProjectionRestriction.
Local Definition post W X B a b p h := term (postc (Cel (Hm W X a b) h) B p).
Local Definition posted_word_type W X B p a A C m alpha l h :=
  let a' := thenm W X B a p in let A' := thenm W X B A p in
  let C' := thenm W X B C p in let m' := thenm W X B m p in
  eqq W B a' m' (post W X B a m p (word W X a A C m alpha l h))
    (word W B a' A' C' m' (post W X B A a p alpha) (post W X B A C p l) (post W X B C m p h)).
Local Definition word_parameters :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   mapT (v 0) (v 1);eqm (v 0) (v 1) (v 5) (v 4);eqm (v 0) (v 1) (v 5) (v 6);
   eqm (v 0) (v 1) (v 6) (v 7)].
Local Definition posted_word W X B p a A C m alpha l h :=
  gencoh word_parameters (posted_word_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W;X;B;p;a;A;C;m;alpha;l;h].

Local Definition restricted_refl_type W X B g p :=
  let i := id_ob X in let j := thenm X X B i p in
  let a := thenm W X B (thenm W X X g i) p in
  eqq W B a a (restricted_given_square W X X X B g i i p p (reflT (mapT X B) j)) (reflT (mapT W B) a).
Local Definition refl_parameters := [star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2)].
Local Definition restricted_refl W X B g p :=
  gencoh refl_parameters (restricted_refl_type (v 0) (v 1) (v 2) (v 3) (v 4)) [W;X;B;g;p].

Local Ltac solve_template Sigma Gamma D C args W_type :=
  let formed := fresh in
  assert (formed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] 40 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]);
  let result := lazymatch goal with |- ?goal => goal end in
  replace result with (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) by (lazy; reflexivity);
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 36); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Local Lemma posted_word_typed Sigma Gamma W X B p a A C m alpha l h :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma A (mapT W X)) ->
  derivable Sigma (j_tm Gamma C (mapT W X)) -> derivable Sigma (j_tm Gamma m (mapT W X)) ->
  derivable Sigma (j_tm Gamma alpha (eqm W X A a)) -> derivable Sigma (j_tm Gamma l (eqm W X A C)) ->
  derivable Sigma (j_tm Gamma h (eqm W X C m)) ->
  derivable Sigma (j_tm Gamma (posted_word W X B p a A C m alpha l h) (posted_word_type W X B p a A C m alpha l h)).
Proof.
  intros W_type X_type B_type p_type a_type A_type C_type m_type alpha_type l_type h_type.
  set (ctx := tel_ctx word_parameters).
  set (typ := posted_word_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [h;l;alpha;m;C;A;a;p;B;X;W]).
  solve_template Sigma Gamma ctx typ args W_type.
Qed.

Local Lemma restricted_refl_typed Sigma Gamma W X B g p :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma g (mapT W X)) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma (restricted_refl W X B g p) (restricted_refl_type W X B g p)).
Proof.
  intros W_type X_type B_type g_type p_type.
  set (ctx := tel_ctx refl_parameters).
  set (typ := restricted_refl_type (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [p;g;B;X;W]).
  solve_template Sigma Gamma ctx typ args W_type.
Qed.
