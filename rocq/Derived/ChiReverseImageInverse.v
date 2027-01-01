(* Read the inverse image square through its two coordinate boundaries. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  PullbackEndpointProjectionPasting PullbackConeBaseNaturality ConeSubstitution PasteSubstitution RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiLeftInverse.
Import ListNotations.
Local Abbreviation v := var.

Section Inverse.
Context (W R T p a b c d alpha beta square : tm).
Local Definition image x := thenm W R T x p.
Local Definition post x y proof := PullbackEndpointProjectionPasting.post_path W R T p x y proof.
Definition chi_reverse_image_square_route :=
  chain_three_maps W T c (image a) (image b) d
    (reverse_map_equality W T (image a) c alpha) (post a b square) beta.
Definition chi_reverse_image_inverse_route :=
  chain_three_maps W T (image b) d c (image a) beta
    (reverse_map_equality W T c d chi_reverse_image_square_route)
    (reverse_map_equality W T (image a) c alpha).
Definition chi_reverse_image_inverse_type :=
  eqq W T (image b) (image a) (post b a (reverse_map_equality W R a b square)) chi_reverse_image_inverse_route.
End Inverse.

Local Definition parameters :=
  [star; star; star; mapT (v 1) (v 2);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 2); mapT (v 0) (v 2);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (v 6);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 3)) (v 7);
   eqm (v 0) (v 1) (v 4) (v 5)].
Local Definition template :=
  chi_reverse_image_inverse_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 85). vm_compute. reflexivity. Qed.
Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 65 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof. apply (run_sound [] 65 _ _ context_formed). vm_compute. reflexivity. Qed.

Definition chi_reverse_image_inverse W R T p a b c d alpha beta square :=
  coh (tel_ctx parameters) template [square;beta;alpha;d;c;b;a;p;T;R;W].

Local Lemma template_instance W R T p a b c d alpha beta square :
  template[^ [square;beta;alpha;d;c;b;a;p;T;R;W]] = chi_reverse_image_inverse_type W R T p a b c d alpha beta square.
Proof.
  unfold template, chi_reverse_image_inverse_type, chi_reverse_image_inverse_route, chi_reverse_image_square_route,
    image, post, chain_three_maps.
  rewrite subst_eqq.
  repeat first [rewrite reverse_map_equality_substitution | rewrite unary_post_path_substitution |
    rewrite subst_glue | rewrite subst_mH | rewrite subst_thenm | progress cbn [sub_args map]].
  reflexivity.
Qed.

Theorem chi_reverse_image_inverse_typed Sigma Gamma W R T p a b c d alpha beta square :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma p (mapT R T)) ->
  derivable Sigma (j_tm Gamma a (mapT W R)) -> derivable Sigma (j_tm Gamma b (mapT W R)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma alpha (eqm W T (thenm W R T a p) c)) ->
  derivable Sigma (j_tm Gamma beta (eqm W T (thenm W R T b p) d)) ->
  derivable Sigma (j_tm Gamma square (eqm W R a b)) ->
  derivable Sigma (j_tm Gamma (chi_reverse_image_inverse W R T p a b c d alpha beta square)
    (chi_reverse_image_inverse_type W R T p a b c d alpha beta square)).
Proof.
  intros W_type R_type T_type p_type a_type b_type c_type d_type alpha_type beta_type square_type.
  rewrite <- (template_instance W R T p a b c d alpha beta square).
  set (args := [square;beta;alpha;d;c;b;a;p;T;R;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
