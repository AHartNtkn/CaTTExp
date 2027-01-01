(* Projected cone comparisons for the split-diagonal retraction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivity ContractionReflexivityTyping
  CylinderEvaluationPostcomposition Presupposition PullbackEndpointCommutationPasting RunSound
  SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition suffix := PullbackEndpointCommutationPasting.append.
Local Definition loop W B a := reflT (mapT W B) a.
Local Definition route W B a b m L R S :=
  eqq W B a m (chain W B a m m L (loop W B m)) (chain W B a b m S R).
Local Definition path W B a b c d l h u :=
  chain W B a b d l (chain W B b c d h u).

Local Definition restriction_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 3) (v 5);
   eqm (v 0) (v 1) (v 4) (v 6);eqm (v 0) (v 1) (v 5) (v 6);
   eqm (v 0) (v 1) (v 6) (v 7);eqm (v 0) (v 1) (v 6) (v 6);
   eqm (v 0) (v 1) (v 4) (v 5);eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 7);eqm (v 0) (v 1) (v 3) (v 7);
   eqq (v 0) (v 1) (v 6) (v 6) (v 13) (loop (v 0) (v 1) (v 6));
   eqq (v 0) (v 1) (v 4) (v 5)
     (suffix (v 0) (v 1) (v 4) (v 6) (v 5) (chain (v 0) (v 1) (v 4) (v 6) (v 6) (v 10) (v 13)) (v 11)) (v 14);
   eqq (v 0) (v 1) (v 2) (v 3)
     (suffix (v 0) (v 1) (v 2) (v 5) (v 3) (chain (v 0) (v 1) (v 2) (v 4) (v 5) (v 8) (v 14)) (v 9)) (v 15);
   eqq (v 0) (v 1) (v 2) (v 7) (v 16)
     (path (v 0) (v 1) (v 2) (v 4) (v 6) (v 7) (v 8) (v 10) (v 12));
   eqq (v 0) (v 1) (v 3) (v 7) (v 17)
     (path (v 0) (v 1) (v 3) (v 5) (v 6) (v 7) (v 9) (v 11) (v 12))].
Definition restriction_commutes W B a b A B' m n l r h k u rho T S L R rho_eq T_eq S_eq L_eq R_eq :=
  gencoh restriction_context (route (v 0) (v 1) (v 2) (v 3) (v 7) (v 16) (v 17) (v 15))
    [W;B;a;b;A;B';m;n;l;r;h;k;u;rho;T;S;L;R;rho_eq;T_eq;S_eq;L_eq;R_eq].

Local Definition identity_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 3) (v 5);
   eqm (v 0) (v 1) (v 4) (v 5);eqm (v 0) (v 1) (v 4) (v 5);eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 3) (v 4);
   eqq (v 0) (v 1) (v 4) (v 5) (v 8) (v 9);
   eqq (v 0) (v 1) (v 2) (v 3)
     (suffix (v 0) (v 1) (v 2) (v 5) (v 3) (chain (v 0) (v 1) (v 2) (v 4) (v 5) (v 6) (v 9)) (v 7)) (v 10);
   eqq (v 0) (v 1) (v 3) (v 4) (v 11) (suffix (v 0) (v 1) (v 3) (v 5) (v 4) (v 7) (v 8))].
Definition identity_commutes W B a b A B' l r h z S R z_eq S_eq R_eq :=
  gencoh identity_context (route (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 11) (v 10))
    [W;B;a;b;A;B';l;r;h;z;S;R;z_eq;S_eq;R_eq].

Local Ltac solve_template Sigma Gamma D C args W_type :=
  let formed := fresh in
  assert (formed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] 56 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]);
  let result := lazymatch goal with |- ?goal => goal end in
  replace result with (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) by (lazy; reflexivity);
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 44); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Theorem restriction_commutes_typed Sigma Gamma W B a b A B' m n l r h k u rho T S L R rho_eq T_eq S_eq L_eq R_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma A (mapT W B)) -> derivable Sigma (j_tm Gamma B' (mapT W B)) ->
  derivable Sigma (j_tm Gamma m (mapT W B)) -> derivable Sigma (j_tm Gamma n (mapT W B)) ->
  derivable Sigma (j_tm Gamma l (eqm W B a A)) -> derivable Sigma (j_tm Gamma r (eqm W B b B')) ->
  derivable Sigma (j_tm Gamma h (eqm W B A m)) -> derivable Sigma (j_tm Gamma k (eqm W B B' m)) ->
  derivable Sigma (j_tm Gamma u (eqm W B m n)) -> derivable Sigma (j_tm Gamma rho (eqm W B m m)) ->
  derivable Sigma (j_tm Gamma T (eqm W B A B')) -> derivable Sigma (j_tm Gamma S (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma L (eqm W B a n)) -> derivable Sigma (j_tm Gamma R (eqm W B b n)) ->
  derivable Sigma (j_tm Gamma rho_eq (eqq W B m m rho (loop W B m))) ->
  derivable Sigma (j_tm Gamma T_eq (eqq W B A B' (suffix W B A m B' (chain W B A m m h rho) k) T)) ->
  derivable Sigma (j_tm Gamma S_eq (eqq W B a b (suffix W B a B' b (chain W B a A B' l T) r) S)) ->
  derivable Sigma (j_tm Gamma L_eq (eqq W B a n L (path W B a A m n l h u))) ->
  derivable Sigma (j_tm Gamma R_eq (eqq W B b n R (path W B b B' m n r k u))) ->
  derivable Sigma (j_tm Gamma (restriction_commutes W B a b A B' m n l r h k u rho T S L R rho_eq T_eq S_eq L_eq R_eq)
    (route W B a b n L R S)).
Proof.
  intros W_type B_type a_type b_type A_type B'_type m_type n_type l_type r_type h_type k_type u_type rho_type T_type S_type
    L_type R_type rho_eq_type T_eq_type S_eq_type L_eq_type R_eq_type.
  set (ctx := tel_ctx restriction_context).
  set (typ := route (v 22) (v 21) (v 20) (v 19) (v 15) (v 6) (v 5) (v 7)).
  set (args := [R_eq;L_eq;S_eq;T_eq;rho_eq;R;L;S;T;rho;u;k;h;r;l;n;m;B';A;b;a;B;W]).
  solve_template Sigma Gamma ctx typ args W_type.
Qed.

Theorem identity_commutes_typed Sigma Gamma W B a b A B' l r h z S R z_eq S_eq R_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma A (mapT W B)) -> derivable Sigma (j_tm Gamma B' (mapT W B)) ->
  derivable Sigma (j_tm Gamma l (eqm W B a A)) -> derivable Sigma (j_tm Gamma r (eqm W B b B')) ->
  derivable Sigma (j_tm Gamma h (eqm W B A B')) -> derivable Sigma (j_tm Gamma z (eqm W B A B')) ->
  derivable Sigma (j_tm Gamma S (eqm W B a b)) -> derivable Sigma (j_tm Gamma R (eqm W B b A)) ->
  derivable Sigma (j_tm Gamma z_eq (eqq W B A B' h z)) ->
  derivable Sigma (j_tm Gamma S_eq (eqq W B a b (suffix W B a B' b (chain W B a A B' l z) r) S)) ->
  derivable Sigma (j_tm Gamma R_eq (eqq W B b A R (suffix W B b B' A r h))) ->
  derivable Sigma (j_tm Gamma (identity_commutes W B a b A B' l r h z S R z_eq S_eq R_eq)
    (route W B a b A l R S)).
Proof.
  intros W_type B_type a_type b_type A_type B'_type l_type r_type h_type z_type S_type R_type z_eq_type S_eq_type R_eq_type.
  set (ctx := tel_ctx identity_context).
  set (typ := route (v 14) (v 13) (v 12) (v 11) (v 10) (v 8) (v 3) (v 4)).
  set (args := [R_eq;S_eq;z_eq;R;S;z;h;r;l;B';A;b;a;B;W]).
  solve_template Sigma Gamma ctx typ args W_type.
Qed.

Local Definition post W X B a b p h := term (postc (Cel (Hm W X a b) h) B p).
Local Definition posted_path_context :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);
   mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 5) (v 6);eqm (v 0) (v 1) (v 6) (v 7)].
Local Definition posted_path_type W X B p a b c d l h u :=
  let a' := thenm W X B a p in let b' := thenm W X B b p in
  let c' := thenm W X B c p in let d' := thenm W X B d p in
  eqq W B a' d' (post W X B a d p (path W X a b c d l h u))
    (path W B a' b' c' d' (post W X B a b p l) (post W X B b c p h) (post W X B c d p u)).
Local Definition posted_path W X B p a b c d l h u :=
  gencoh posted_path_context (posted_path_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W;X;B;p;a;b;c;d;l;h;u].
Local Lemma posted_path_typed Sigma Gamma W X B p a b c d l h u :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma d (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a b)) -> derivable Sigma (j_tm Gamma h (eqm W X b c)) ->
  derivable Sigma (j_tm Gamma u (eqm W X c d)) ->
  derivable Sigma (j_tm Gamma (posted_path W X B p a b c d l h u) (posted_path_type W X B p a b c d l h u)).
Proof.
  intros W_type X_type B_type p_type a_type b_type c_type d_type l_type h_type u_type.
  set (ctx := tel_ctx posted_path_context).
  set (typ := posted_path_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [u;h;l;d;c;b;a;p;B;X;W]).
  solve_template Sigma Gamma ctx typ args W_type.
Qed.

Local Definition posted_suffix_context :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);
   mapT (v 0) (v 1);eqm (v 0) (v 1) (v 4) (v 5);eqm (v 0) (v 1) (v 6) (v 5)].
Local Definition posted_suffix_type W X B p a b c l h :=
  let a' := thenm W X B a p in let b' := thenm W X B b p in let c' := thenm W X B c p in
  eqq W B a' c' (post W X B a c p (suffix W X a b c l h))
    (suffix W B a' b' c' (post W X B a b p l) (post W X B c b p h)).
Local Definition posted_suffix W X B p a b c l h :=
  gencoh posted_suffix_context (posted_suffix_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;X;B;p;a;b;c;l;h].
Local Lemma posted_suffix_typed Sigma Gamma W X B p a b c l h :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a b)) -> derivable Sigma (j_tm Gamma h (eqm W X c b)) ->
  derivable Sigma (j_tm Gamma (posted_suffix W X B p a b c l h) (posted_suffix_type W X B p a b c l h)).
Proof.
  intros W_type X_type B_type p_type a_type b_type c_type l_type h_type.
  set (ctx := tel_ctx posted_suffix_context).
  set (typ := posted_suffix_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [h;l;c;b;a;p;B;X;W]).
  solve_template Sigma Gamma ctx typ args W_type.
Qed.
