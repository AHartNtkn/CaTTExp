(* Combining the normalized endpoint projections with ordinary cone commutation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation CanonicalCylinderPostcomposition CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition PullbackConeComparison ResultTypeFormation RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.

Local Definition append W X a b c h r := chain W X a b c h (reverse W X c b r).
Local Definition append_parameters (which : bool) :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 4) (v 3);
   if which then eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) else eqq (v 0) (v 1) (v 2) (v 3) (v 6) (v 5)].
Local Definition append_type W X a b c p q r :=
  eqq W X a c (append W X a b c p r) (append W X a b c q r).
Local Definition append_comparison which W X a b c p q r same :=
  gencoh (append_parameters which) (append_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W; X; a; b; c; p; q; r; same].

Local Definition cancel_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4)].
Local Definition cancel_type W X a b c p r :=
  eqq W X a b (append W X a c b (chain W X a b c p r) r) p.
Local Definition cancel W X a b c p r :=
  gencoh cancel_parameters (cancel_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) [W; X; a; b; c; p; r].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Ltac check_pasting Sigma Gamma D C args W_type :=
  let formed := fresh "formed" in
  assert (formed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension; apply (run_sound [] 80 [] _ empty_context);
      vm_compute; reflexivity);
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args])));
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 75); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Local Lemma append_comparison_typed Sigma Gamma (which : bool) W X a b c p q r same :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) -> derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma p (eqm W X a b)) -> derivable Sigma (j_tm Gamma q (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X c b)) ->
  derivable Sigma (j_tm Gamma same (if which then eqq W X a b p q else eqq W X a b q p)) ->
  derivable Sigma (j_tm Gamma (append_comparison which W X a b c p q r same) (append_type W X a b c p q r)).
Proof.
  intros W_type X_type a_type b_type c_type p_type q_type r_type same_type.
  set (D := tel_ctx (append_parameters which)).
  set (C := append_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [same; r; q; p; c; b; a; X; W]).
  destruct which; check_pasting Sigma Gamma D C args W_type.
Qed.

Local Lemma cancel_typed Sigma Gamma W X a b c p r :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) -> derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma p (eqm W X a b)) -> derivable Sigma (j_tm Gamma r (eqm W X b c)) ->
  derivable Sigma (j_tm Gamma (cancel W X a b c p r) (cancel_type W X a b c p r)).
Proof.
  intros W_type X_type a_type b_type c_type p_type r_type.
  set (D := tel_ctx cancel_parameters).
  set (C := cancel_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r; p; c; b; a; X; W]).
  check_pasting Sigma Gamma D C args W_type.
Qed.

Local Definition solve_right_type W X a b c left right suffix := eqq W X a b (append W X a c b left suffix) right.
Local Definition solve_right which W X a b c left right suffix same :=
  let route := chain W X a b c right suffix in
  PullbackConeComparison.square_chain W X a b (append W X a c b left suffix) (append W X a c b route suffix) right
    (append_comparison which W X a c b left route suffix same) (cancel W X a b c right suffix).
Local Lemma solve_right_typed Sigma Gamma (which : bool) W X a b c left right suffix same :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) -> derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma left (eqm W X a c)) ->
  derivable Sigma (j_tm Gamma right (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma suffix (eqm W X b c)) ->
  derivable Sigma (j_tm Gamma same (let route := chain W X a b c right suffix in
    if which then eqq W X a c left route else eqq W X a c route left)) ->
  derivable Sigma (j_tm Gamma (solve_right which W X a b c left right suffix same) (solve_right_type W X a b c left right suffix)).
Proof.
  intros registry W_type X_type a_type b_type c_type left_type right_type suffix_type same_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W X a b c right suffix W_type X_type
    a_type b_type c_type right_type suffix_type) as route_type.
  pose proof (append_comparison_typed Sigma Gamma which W X a c b left (chain W X a b c right suffix) suffix same
    W_type X_type a_type c_type b_type left_type route_type suffix_type same_type) as append_type.
  pose proof (cancel_typed Sigma Gamma W X a b c right suffix W_type X_type a_type b_type c_type right_type suffix_type)
    as cancel_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry append_type)))
    as [left_append right_append].
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W X a b (append W X a c b left suffix)
    (append W X a c b (chain W X a b c right suffix) suffix) right _ _
    W_type X_type a_type b_type left_append right_append right_type append_type cancel_type).
Qed.

Local Definition given_word W X a e f b l z r := three (mH W X) a e f b l z r.
Local Definition leg_word W X a A B c transport ordinary supplied :=
  chain W X a A c transport (chain W X A B c ordinary supplied).
Definition pullback_endpoint_commutation_paste_type W X a b c d left right square desired :=
  eqq W X a d (chain W X a c d left desired) (chain W X a b d square right).
Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 7) (v 6); eqm (v 0) (v 1) (v 8) (v 7);
   eqm (v 0) (v 1) (v 9) (v 8); eqm (v 0) (v 1) (v 4) (v 7); eqm (v 0) (v 1) (v 3) (v 8);
   eqm (v 0) (v 1) (v 2) (v 9); eqm (v 0) (v 1) (v 2) (v 5); eqm (v 0) (v 1) (v 9) (v 6);
   eqq (v 0) (v 1) (v 4) (v 7) (v 17) (given_word (v 0) (v 1) (v 4) (v 5) (v 6) (v 7) (v 12) (v 13) (v 14));
   solve_right_type (v 0) (v 1) (v 3) (v 8) (v 7) (chain (v 0) (v 1) (v 3) (v 4) (v 7) (v 11) (v 17)) (v 18) (v 15);
   solve_right_type (v 0) (v 1) (v 2) (v 9) (v 8) (chain (v 0) (v 1) (v 2) (v 3) (v 8) (v 10) (v 18)) (v 19) (v 16);
   eqq (v 0) (v 1) (v 2) (v 5) (v 20) (leg_word (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 10) (v 11) (v 12));
   eqq (v 0) (v 1) (v 9) (v 6) (v 21) (leg_word (v 0) (v 1) (v 9) (v 8) (v 7) (v 6) (v 16) (v 15) (v 14))].
Local Definition paste W X a A A' c d B' B b ta la la' z rb' rb tb given restricted square l r given_eq restricted_eq square_eq l_eq r_eq :=
  gencoh parameters (pullback_endpoint_commutation_paste_type (v 0) (v 1) (v 2) (v 9) (v 5) (v 6) (v 20) (v 21) (v 19) (v 13))
    [W; X; a; A; A'; c; d; B'; B; b; ta; la; la'; z; rb'; rb; tb; given; restricted; square; l; r;
     given_eq; restricted_eq; square_eq; l_eq; r_eq].
Local Lemma paste_typed Sigma Gamma W X a A A' c d B' B b ta la la' z rb' rb tb given restricted square l r
    given_eq restricted_eq square_eq l_eq r_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma A (mapT W X)) ->
  derivable Sigma (j_tm Gamma A' (mapT W X)) -> derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma d (mapT W X)) -> derivable Sigma (j_tm Gamma B' (mapT W X)) ->
  derivable Sigma (j_tm Gamma B (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma ta (eqm W X a A)) -> derivable Sigma (j_tm Gamma la (eqm W X A A')) ->
  derivable Sigma (j_tm Gamma la' (eqm W X A' c)) -> derivable Sigma (j_tm Gamma z (eqm W X c d)) ->
  derivable Sigma (j_tm Gamma rb' (eqm W X B' d)) -> derivable Sigma (j_tm Gamma rb (eqm W X B B')) ->
  derivable Sigma (j_tm Gamma tb (eqm W X b B)) -> derivable Sigma (j_tm Gamma given (eqm W X A' B')) ->
  derivable Sigma (j_tm Gamma restricted (eqm W X A B)) -> derivable Sigma (j_tm Gamma square (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a c)) -> derivable Sigma (j_tm Gamma r (eqm W X b d)) ->
  derivable Sigma (j_tm Gamma given_eq (eqq W X A' B' given (given_word W X A' c d B' la' z rb'))) ->
  derivable Sigma (j_tm Gamma restricted_eq (solve_right_type W X A B B' (chain W X A A' B' la given) restricted rb)) ->
  derivable Sigma (j_tm Gamma square_eq (solve_right_type W X a b B (chain W X a A B ta restricted) square tb)) ->
  derivable Sigma (j_tm Gamma l_eq (eqq W X a c l (leg_word W X a A A' c ta la la'))) ->
  derivable Sigma (j_tm Gamma r_eq (eqq W X b d r (leg_word W X b B B' d tb rb rb'))) ->
  derivable Sigma (j_tm Gamma (paste W X a A A' c d B' B b ta la la' z rb' rb tb given restricted square l r
    given_eq restricted_eq square_eq l_eq r_eq) (pullback_endpoint_commutation_paste_type W X a b c d l r square z)).
Proof.
  intros W_type X_type a_type A_type A'_type c_type d_type B'_type B_type b_type ta_type la_type la'_type z_type rb'_type rb_type
    tb_type given_type restricted_type square_type l_type r_type given_eq_type restricted_eq_type square_eq_type l_eq_type r_eq_type.
  set (D := tel_ctx parameters).
  set (C := pullback_endpoint_commutation_paste_type (v 26) (v 25) (v 24) (v 17) (v 21) (v 20) (v 6) (v 5) (v 7) (v 13)).
  set (args := [r_eq; l_eq; square_eq; restricted_eq; given_eq; r; l; square; restricted; given; tb; rb; rb'; z; la'; la; ta;
    b; B; B'; d; c; A'; A; a; X; W]).
  check_pasting Sigma Gamma D C args W_type.
Qed.

Definition pullback_endpoint_commutation_paste W X a A A' c d B' B b ta la la' z rb' rb tb given restricted square l r
    given_eq ordinary_eq rebase_eq l_eq r_eq :=
  paste W X a A A' c d B' B b ta la la' z rb' rb tb given restricted square l r given_eq
    (solve_right true W X A B B' (chain W X A A' B' la given) restricted rb ordinary_eq)
    (solve_right false W X a b B (chain W X a A B ta restricted) square tb rebase_eq) l_eq r_eq.

Local Opaque paste solve_right cylinder_endpoint_chain.
Theorem pullback_endpoint_commutation_paste_typed Sigma Gamma W X a A A' c d B' B b ta la la' z rb' rb tb given restricted square l r
    given_eq ordinary_eq rebase_eq l_eq r_eq :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma z (eqm W X c d)) ->
  derivable Sigma (j_tm Gamma given_eq (eqq W X A' B' given (given_word W X A' c d B' la' z rb'))) ->
  derivable Sigma (j_tm Gamma ordinary_eq (eqq W X A B' (chain W X A A' B' la given) (chain W X A B B' restricted rb))) ->
  derivable Sigma (j_tm Gamma rebase_eq (eqq W X a B (chain W X a b B square tb) (chain W X a A B ta restricted))) ->
  derivable Sigma (j_tm Gamma l_eq (eqq W X a c l (leg_word W X a A A' c ta la la'))) ->
  derivable Sigma (j_tm Gamma r_eq (eqq W X b d r (leg_word W X b B B' d tb rb rb'))) ->
  derivable Sigma (j_tm Gamma (pullback_endpoint_commutation_paste W X a A A' c d B' B b ta la la' z rb' rb tb given restricted square l r
    given_eq ordinary_eq rebase_eq l_eq r_eq) (pullback_endpoint_commutation_paste_type W X a b c d l r square z)).
Proof.
  intros registry W_type X_type z_type given_eq_type ordinary_type rebase_type l_eq_type r_eq_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry l_eq_type))) as [l_type l_word_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry r_eq_type))) as [r_type r_word_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry ordinary_type)))
    as [ordinary_left_type ordinary_right_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry rebase_type)))
    as [rebase_left_type rebase_right_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X a A c ta (chain W X A A' c la la') l_word_type)
    as [ta_type l_tail_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X A A' c la la' l_tail_type) as [la_type la'_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X b B d tb (chain W X B B' d rb rb') r_word_type)
    as [tb_type r_tail_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X B B' d rb rb' r_tail_type) as [rb_type rb'_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X A A' B' la given ordinary_left_type)
    as [_ given_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X A B B' restricted rb ordinary_right_type)
    as [restricted_type _].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X a b B square tb rebase_left_type)
    as [square_type _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry ta_type))) as [a_type A_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry tb_type))) as [b_type B_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry given_type))) as [A'_type B'_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry z_type))) as [c_type d_type].
  pose proof (solve_right_typed Sigma Gamma true W X A B B' (chain W X A A' B' la given) restricted rb ordinary_eq
    registry W_type X_type A_type B_type B'_type ordinary_left_type restricted_type rb_type ordinary_type) as restricted_eq_type.
  pose proof (solve_right_typed Sigma Gamma false W X a b B (chain W X a A B ta restricted) square tb rebase_eq
    registry W_type X_type a_type b_type B_type rebase_right_type square_type tb_type rebase_type) as square_eq_type.
  exact (paste_typed Sigma Gamma W X a A A' c d B' B b ta la la' z rb' rb tb given restricted square l r given_eq
    (solve_right true W X A B B' (chain W X A A' B' la given) restricted rb ordinary_eq)
    (solve_right false W X a b B (chain W X a A B ta restricted) square tb rebase_eq) l_eq r_eq
    W_type X_type a_type A_type A'_type c_type d_type B'_type B_type b_type ta_type la_type la'_type z_type rb'_type rb_type tb_type
    given_type restricted_type square_type l_type r_type given_eq_type restricted_eq_type square_eq_type l_eq_type r_eq_type).
Qed.
