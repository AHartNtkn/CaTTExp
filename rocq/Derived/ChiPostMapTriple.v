(* Project each edge of a three-edge map pasting. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping GenericTemplateInstantiation JudgmentPresentations
  PasteSubstitution PostcompositionSubstitution Presupposition RunSound SelfPullPasteFormation
  SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiLeftInverse ChiPostMapPasting.
Import ListNotations.
Local Abbreviation v := var.

Local Definition last_path_type (reverse_last : bool) W R c d :=
  if reverse_last then eqm W R d c else eqm W R c d.

Definition chi_map_triple (reverse_last : bool) W R a b c d e f g :=
  if reverse_last then three (mH W R) a b c d e f g else chain_three_maps W R a b c d e f g.

Definition chi_post_map_triple_path reverse_last W R T p a b c d e f g :=
  let image m := thenm W R T m p in
  let post := chi_post_map_path W R T p in
  chi_map_triple reverse_last W T (image a) (image b) (image c) (image d)
    (post a b e) (post b c f) (if reverse_last then post d c g else post c d g).

Definition chi_post_map_triple_type (forward : bool) reverse_last W R T p a b c d e f g :=
  let source := thenm W R T a p in let target := thenm W R T d p in
  let before := chi_post_map_path W R T p a d (chi_map_triple reverse_last W R a b c d e f g) in
  let after := chi_post_map_triple_path reverse_last W R T p a b c d e f g in
  if forward then eqq W T source target before after else eqq W T source target after before.

Local Definition parameters reverse_last :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 5) (v 6);
   last_path_type reverse_last (v 0) (v 1) (v 6) (v 7)].

Definition chi_post_map_triple forward reverse_last W R T p a b c d e f g :=
  gencoh (parameters reverse_last)
    (chi_post_map_triple_type forward reverse_last (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; R; T; p; a; b; c; d; e; f; g].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma triple_inputs Sigma Gamma reverse_last W R a b c d e f g :
  derivable Sigma (j_tm Gamma (chi_map_triple reverse_last W R a b c d e f g) (eqm W R a d)) ->
  derivable Sigma (j_tm Gamma a (mapT W R)) /\ derivable Sigma (j_tm Gamma b (mapT W R)) /\
  derivable Sigma (j_tm Gamma c (mapT W R)) /\ derivable Sigma (j_tm Gamma d (mapT W R)) /\
  derivable Sigma (j_tm Gamma e (eqm W R a b)) /\ derivable Sigma (j_tm Gamma f (eqm W R b c)) /\
  derivable Sigma (j_tm Gamma g (last_path_type reverse_last W R c d)).
Proof.
  intro typed.
  apply term_derivation_iff in typed as (premises & row & derived).
  destruct reverse_last.
  - change (Some ([j_ty SelfPullPasteFormation.three_domain SelfPullPasteFormation.three_codomain; j_side (s_coherent SelfPullPasteFormation.three_domain SelfPullPasteFormation.three_codomain);
        j_sub Gamma [g; f; e; d; c; b; a; R; W] SelfPullPasteFormation.three_domain], eqm W R a d) =
      Some (premises, eqm W R a d)) in row.
    inversion row; subst premises;
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail derived))) as arguments;
    apply substitution_iff in arguments as [_ arguments];
    repeat (apply arguments_ext_iff in arguments as [arguments ?]);
    repeat split; assumption.
  - change (Some ([j_ty ChiLeftInverse.chain_domain ChiLeftInverse.chain_codomain;
        j_side (s_coherent ChiLeftInverse.chain_domain ChiLeftInverse.chain_codomain);
        j_sub Gamma [g; f; e; d; c; b; a; R; W] ChiLeftInverse.chain_domain], eqm W R a d) =
      Some (premises, eqm W R a d)) in row.
    inversion row; subst premises;
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail derived))) as arguments;
    apply substitution_iff in arguments as [_ arguments];
    repeat (apply arguments_ext_iff in arguments as [arguments ?]);
    repeat split; assumption.
Qed.

Local Lemma post_path_substitution sigma W R T p a b e :
  sub sigma (chi_post_map_path W R T p a b e) =
  chi_post_map_path (sub sigma W) (sub sigma R) (sub sigma T) (sub sigma p) (sub sigma a) (sub sigma b) (sub sigma e).
Proof.
  pose proof (f_equal term (postc_substitution sigma (Hm W R a b) e T p ltac:(discriminate))) as comparison.
  now rewrite subst_hm in comparison.
Qed.

Local Lemma triple_substitution sigma reverse_last W R a b c d e f g :
  sub sigma (chi_map_triple reverse_last W R a b c d e f g) =
  chi_map_triple reverse_last (sub sigma W) (sub sigma R) (sub sigma a) (sub sigma b)
    (sub sigma c) (sub sigma d) (sub sigma e) (sub sigma f) (sub sigma g).
Proof.
  destruct reverse_last; unfold chi_map_triple, three, chain_three_maps; now rewrite subst_glue, subst_mH.
Qed.

Local Lemma post_triple_type_substitution sigma forward reverse_last W R T p a b c d e f g :
  sub_ty sigma (chi_post_map_triple_type forward reverse_last W R T p a b c d e f g) =
  chi_post_map_triple_type forward reverse_last (sub sigma W) (sub sigma R) (sub sigma T) (sub sigma p)
    (sub sigma a) (sub sigma b) (sub sigma c) (sub sigma d) (sub sigma e) (sub sigma f) (sub sigma g).
Proof.
  destruct forward, reverse_last; unfold chi_post_map_triple_type, chi_post_map_triple_path; cbv beta iota zeta;
    now rewrite subst_eqq, !triple_substitution, !post_path_substitution, !triple_substitution, !subst_thenm.
Qed.

Theorem chi_post_map_triple_typed Sigma Gamma forward reverse_last W R T p a b c d e f g :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma p (mapT R T)) ->
  derivable Sigma (j_tm Gamma (chi_map_triple reverse_last W R a b c d e f g) (eqm W R a d)) ->
  derivable Sigma (j_tm Gamma (chi_post_map_triple forward reverse_last W R T p a b c d e f g)
    (chi_post_map_triple_type forward reverse_last W R T p a b c d e f g)).
Proof.
  intros W_type R_type T_type p_type triple.
  destruct (triple_inputs Sigma Gamma reverse_last W R a b c d e f g triple)
    as (a_type & b_type & c_type & d_type & e_type & f_type & g_type).
  set (D := tel_ctx (parameters reverse_last)).
  set (args := [W; R; T; p; a; b; c; d; e; f; g]).
  set (C := lower_ty (length args) (chi_post_map_triple_type forward reverse_last (v 0) (v 1) (v 2) (v 3) (v 4)
    (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 40 [] _ empty_context). destruct forward, reverse_last; vm_compute; reflexivity. }
  assert (instance_shape : C[^ rev args] = chi_post_map_triple_type forward reverse_last W R T p a b c d e f g).
  { unfold C. rewrite template_lower_instance, post_triple_type_substitution. reflexivity. }
  rewrite <- instance_shape.
  change (derivable Sigma (j_tm Gamma (coh D C (rev args)) (C[^ rev args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 27). destruct forward, reverse_last; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct reverse_last; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
