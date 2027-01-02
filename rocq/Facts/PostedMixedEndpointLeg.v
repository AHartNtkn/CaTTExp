(* Normalize the twice-posted observation of a cylinder leg. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.

Local Definition post W Y X p a b h := term (postc (Cel (Hm W Y a b) h) X p).
Local Definition image W Y X p a := thenm W Y X a p.
Local Definition to_center W Y X p center a x mid outer middle inner :=
  chain W X a (image W Y X p mid) (image W Y X p center)
    (chain W X a (image W Y X p x) (image W Y X p mid) outer (post W Y X p x mid middle))
    (post W Y X p mid center inner).
Local Definition raw_leg W Y X p a b x y from_a from_b h :=
  chain W X a (image W Y X p y) b
    (chain W X a (image W Y X p x) (image W Y X p y) from_a (post W Y X p x y h))
    (reverse W X b (image W Y X p y) from_b).
Local Definition conclusion W Y X p center a b x y mid_x mid_y from_a from_b x_beta y_beta path_x path_y posted :=
  eqq W X a b posted
    (chain W X a (image W Y X p center) b
      (to_center W Y X p center a x mid_x from_a x_beta path_x)
      (reverse W X b (image W Y X p center) (to_center W Y X p center b y mid_y from_b y_beta path_y))).

Local Definition params :=
  [star;
   star;
   star;
   mapT (v 1) (v 2);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 2);
   mapT (v 0) (v 2);
   eqm (v 0) (v 2) (v 9) (image (v 0) (v 1) (v 2) (v 3) (v 5));
   eqm (v 0) (v 2) (v 10) (image (v 0) (v 1) (v 2) (v 3) (v 6));
   eqm (v 0) (v 1) (v 5) (v 7);
   eqm (v 0) (v 1) (v 6) (v 8);
   eqm (v 0) (v 1) (v 7) (v 4);
   eqm (v 0) (v 1) (v 8) (v 4);
   eqm (v 0) (v 1) (v 5) (v 6);
   eqm (v 0) (v 2) (v 9) (v 10);
   eqq (v 0) (v 1) (v 5) (v 6) (v 17) (chain (v 0) (v 1) (v 5) (v 4) (v 6) (chain (v 0) (v 1) (v 5) (v 7) (v 4) (v 13) (v 15)) (reverse (v 0) (v 1) (v 6) (v 4) (chain (v 0) (v 1) (v 6) (v 8) (v 4) (v 14) (v 16))));
   eqq (v 0) (v 2) (v 9) (v 10) (v 18) (raw_leg (v 0) (v 1) (v 2) (v 3) (v 9) (v 10) (v 5) (v 6) (v 11) (v 12) (v 17))].
Local Definition template :=
  conclusion (v 20) (v 19) (v 18) (v 17) (v 16) (v 11) (v 10) (v 15) (v 14) (v 13) (v 12) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 2).
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma template_formed : derivable [] (j_ty (tel_ctx params) template).
Proof. apply (run_sound [] 52 [] _ empty_context). vm_compute. reflexivity. Qed.

Definition posted_mixed_endpoint_leg
  W Y X p center x y mid_x mid_y a b from_a from_b x_beta y_beta path_x path_y h posted local_norm outer_norm :=
  coh (tel_ctx params) template [outer_norm;local_norm;posted;h;path_y;path_x;y_beta;x_beta;from_b;from_a;b;a;mid_y;mid_x;y;x;center;p;X;Y;W].

Theorem posted_mixed_endpoint_leg_typed Σ Γ
  W Y X p center x y mid_x mid_y a b from_a from_b x_beta y_beta path_x path_y h posted local_norm outer_norm :
  derivable Σ (j_tm Γ W (star)) ->
  derivable Σ (j_tm Γ Y (star)) ->
  derivable Σ (j_tm Γ X (star)) ->
  derivable Σ (j_tm Γ p (mapT Y X)) ->
  derivable Σ (j_tm Γ center (mapT W Y)) ->
  derivable Σ (j_tm Γ x (mapT W Y)) ->
  derivable Σ (j_tm Γ y (mapT W Y)) ->
  derivable Σ (j_tm Γ mid_x (mapT W Y)) ->
  derivable Σ (j_tm Γ mid_y (mapT W Y)) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ from_a (eqm W X a (image W Y X p x))) ->
  derivable Σ (j_tm Γ from_b (eqm W X b (image W Y X p y))) ->
  derivable Σ (j_tm Γ x_beta (eqm W Y x mid_x)) ->
  derivable Σ (j_tm Γ y_beta (eqm W Y y mid_y)) ->
  derivable Σ (j_tm Γ path_x (eqm W Y mid_x center)) ->
  derivable Σ (j_tm Γ path_y (eqm W Y mid_y center)) ->
  derivable Σ (j_tm Γ h (eqm W Y x y)) ->
  derivable Σ (j_tm Γ posted (eqm W X a b)) ->
  derivable Σ (j_tm Γ local_norm (eqq W Y x y h (chain W Y x center y (chain W Y x mid_x center x_beta path_x) (reverse W Y y center (chain W Y y mid_y center y_beta path_y))))) ->
  derivable Σ (j_tm Γ outer_norm (eqq W X a b posted (raw_leg W Y X p a b x y from_a from_b h))) ->
  derivable Σ (j_tm Γ (posted_mixed_endpoint_leg W Y X p center x y mid_x mid_y a b from_a from_b x_beta y_beta path_x path_y h posted local_norm outer_norm)
    (conclusion W Y X p center a b x y mid_x mid_y from_a from_b x_beta y_beta path_x path_y posted)).
Proof.
  intros W_t Y_t X_t p_t center_t x_t y_t mid_x_t mid_y_t a_t b_t from_a_t from_b_t x_beta_t y_beta_t path_x_t path_y_t h_t posted_t local_norm_t outer_norm_t.
  set (args := [outer_norm;local_norm;posted;h;path_y;path_x;y_beta;x_beta;from_b;from_a;b;a;mid_y;mid_x;y;x;center;p;X;Y;W]).
  pose proof (derivable_registry_extension [] Σ _ template_formed) as formed.
  change (derivable Σ (j_tm Γ (coh (tel_ctx params) template args) (template[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 55). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_t).
Qed.
