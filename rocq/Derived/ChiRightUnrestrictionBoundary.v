(* The inverse coordinate witness for unrestricting along an arbitrary map into the restricted cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping ProductProjectionTyping Presupposition PullbackSquareProjectionRestriction RunSound SubstitutionJudgment SelfPullCellCoherences SelfPullPasteFormation SelfPullSupportingCoherences TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiProjectedPullbackReturn.
Import ListNotations.

Section Boundary.
Context (W H U V T k rho q h pi beta : tm).
Local Abbreviation from_r := (thenm H U T rho pi).
Local Abbreviation from_q := (thenm H V T q h).
Local Abbreviation t := (thenm W H V k q).
Local Abbreviation j := (thenm W H U k rho).
Local Abbreviation source := (thenm W V T t h).
Local Abbreviation target := (thenm W U T j pi).
Local Abbreviation r_mid := (thenm W H T k from_r).
Local Abbreviation q_mid := (thenm W H T k from_q).
Definition right_unrestriction_boundary :=
  reverse_map_equality W T target source (ChiProjectedPullbackReturn.compare_left_at W H U V T k rho q h pi beta).

Theorem right_unrestriction_boundary_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma H star) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma k (mapT W H)) -> derivable Sigma (j_tm Gamma rho (mapT H U)) ->
  derivable Sigma (j_tm Gamma q (mapT H V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma pi (mapT U T)) ->
  derivable Sigma (j_tm Gamma beta (eqm H T from_r from_q)) ->
  derivable Sigma (j_tm Gamma right_unrestriction_boundary (eqm W T source target)).
Proof.
  intros registry W_type H_type U_type V_type T_type k_type rho_type q_type h_type pi_type beta_type.
  pose proof (thenm_typed Sigma Gamma H U T rho pi H_type U_type T_type rho_type pi_type) as from_r_type.
  pose proof (thenm_typed Sigma Gamma H V T q h H_type V_type T_type q_type h_type) as from_q_type.
  pose proof (thenm_typed Sigma Gamma W H U k rho W_type H_type U_type k_type rho_type) as j_type.
  pose proof (thenm_typed Sigma Gamma W H V k q W_type H_type V_type k_type q_type) as t_type.
  pose proof (thenm_typed Sigma Gamma W U T j pi W_type U_type T_type j_type pi_type) as target_type.
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as source_type.
  pose proof (thenm_typed Sigma Gamma W H T k from_r W_type H_type T_type k_type from_r_type) as r_type.
  pose proof (thenm_typed Sigma Gamma W H T k from_q W_type H_type T_type k_type from_q_type) as q_mid_type.
  pose proof (assoc3_typed Sigma Gamma W H U T k rho pi W_type H_type U_type T_type k_type rho_type pi_type)
    as r_assoc.
  pose proof (assoc3_typed Sigma Gamma W H V T k q h W_type H_type V_type T_type k_type q_type h_type)
    as q_assoc.
  pose proof (wh_typed Sigma Gamma W H T k from_r from_q beta registry W_type H_type T_type k_type from_r_type from_q_type beta_type)
    as whiskered.
  unfold right_unrestriction_boundary.
  apply reverse_map_equality_typed; try assumption.
  exact (three_typed Sigma Gamma W T target r_mid q_mid source _ _ _
    W_type T_type target_type r_type q_mid_type source_type r_assoc whiskered q_assoc).
Qed.

Definition right_unrestriction_restricted_square :=
  restricted_given_square W H V U T k q rho h pi (reverse_map_equality H T from_r from_q beta).
Definition right_unrestriction_boundary_naturality_type :=
  eqq W T source target right_unrestriction_restricted_square right_unrestriction_boundary.
End Boundary.

Local Abbreviation v := var.
Local Definition swap_parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 3) (v 4);eqm (v 0) (v 1) (v 5) (v 4)].
Local Definition revwh_type W H T k a b q := eqq W T (thenm W H T k b) (thenm W H T k a)
  (wh W H T k b a (reverse_map_equality H T a b q))
  (reverse_map_equality W T (thenm W H T k a) (thenm W H T k b) (wh W H T k a b q)).
Local Definition revwh_parameters :=
  [star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 1) (v 2);eqm (v 1) (v 2) (v 4) (v 5)].
Local Definition revwh_template := lower_ty 7 (revwh_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)).
Local Definition invert_type W T a b c d l m r n := eqq W T d a
  (three (mH W T) d c b a r n l)
  (reverse_map_equality W T a d (three (mH W T) a b c d l m r)).
Local Definition invert_parameters :=
  swap_parameters ++ [eqm (v 0) (v 1) (v 4) (v 3);
    eqq (v 0) (v 1) (v 4) (v 3) (v 9) (reverse_map_equality (v 0) (v 1) (v 3) (v 4) (v 7))].
Local Definition invert_template := lower_ty 11 (invert_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)).

Local Ltac check_path_template Sigma Gamma parameters template args base :=
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^args])));
  let formed := fresh in
  assert (formed : derivable [] (j_ty (tel_ctx parameters) template)) by
    (apply (run_sound [] 65 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]);
  apply reflexivity_apply_coherence; [exact (derivable_registry_extension [] Sigma _ formed)|
    apply (coherent_b_sound 85); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (type_context _ _ _ (derivable_registry_extension [] Sigma _ formed))|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (term_context _ _ _ _ base).

Local Definition revwh W H T k a b q := coh (tel_ctx revwh_parameters) revwh_template [q;b;a;k;T;H;W].
Local Lemma revwh_typed Sigma Gamma W H T k a b q :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma H star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma k (mapT W H)) ->
  derivable Sigma (j_tm Gamma a (mapT H T)) -> derivable Sigma (j_tm Gamma b (mapT H T)) ->
  derivable Sigma (j_tm Gamma q (eqm H T a b)) ->
  derivable Sigma (j_tm Gamma (revwh W H T k a b q) (revwh_type W H T k a b q)).
Proof.
  intros W_type H_type T_type k_type a_type b_type q_type.
  check_path_template Sigma Gamma revwh_parameters revwh_template [q;b;a;k;T;H;W] W_type.
Qed.

Local Definition invert W T a b c d l m r n eq :=
  coh (tel_ctx invert_parameters) invert_template [eq;n;r;m;l;d;c;b;a;T;W].
Local Lemma invert_typed Sigma Gamma W T a b c d l m r n eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma l (eqm W T a b)) -> derivable Sigma (j_tm Gamma m (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma r (eqm W T d c)) -> derivable Sigma (j_tm Gamma n (eqm W T c b)) ->
  derivable Sigma (j_tm Gamma eq (eqq W T c b n (reverse_map_equality W T b c m))) ->
  derivable Sigma (j_tm Gamma (invert W T a b c d l m r n eq) (invert_type W T a b c d l m r n)).
Proof.
  intros W_type T_type a_type b_type c_type d_type l_type m_type r_type n_type eq_type.
  check_path_template Sigma Gamma invert_parameters invert_template [eq;n;r;m;l;d;c;b;a;T;W] W_type.
Qed.

Section Naturality.
Context (W H U V T k rho q h pi beta : tm).
Local Abbreviation from_r := (thenm H U T rho pi).
Local Abbreviation from_q := (thenm H V T q h).
Local Abbreviation source := (thenm W V T (thenm W H V k q) h).
Local Abbreviation target := (thenm W U T (thenm W H U k rho) pi).
Local Abbreviation r_mid := (thenm W H T k from_r).
Local Abbreviation q_mid := (thenm W H T k from_q).
Local Abbreviation left := (assoc3 W H U T k rho pi).
Local Abbreviation right := (assoc3 W H V T k q h).
Local Abbreviation posted := (wh W H T k from_r from_q beta).
Local Abbreviation posted_inverse := (wh W H T k from_q from_r (reverse_map_equality H T from_r from_q beta)).

Definition right_unrestriction_boundary_naturality :=
  invert W T target r_mid q_mid source left posted right posted_inverse (revwh W H T k from_r from_q beta).
Theorem right_unrestriction_boundary_naturality_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma H star) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma k (mapT W H)) -> derivable Sigma (j_tm Gamma rho (mapT H U)) ->
  derivable Sigma (j_tm Gamma q (mapT H V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma pi (mapT U T)) ->
  derivable Sigma (j_tm Gamma beta (eqm H T from_r from_q)) ->
  derivable Sigma (j_tm Gamma right_unrestriction_boundary_naturality
    (right_unrestriction_boundary_naturality_type W H U V T k rho q h pi beta)).
Proof.
  intros registry W_type H_type U_type V_type T_type k_type rho_type q_type h_type pi_type beta_type.
  pose proof (thenm_typed Sigma Gamma H U T rho pi H_type U_type T_type rho_type pi_type) as from_r_type.
  pose proof (thenm_typed Sigma Gamma H V T q h H_type V_type T_type q_type h_type) as from_q_type.
  pose proof (thenm_typed Sigma Gamma W H U k rho W_type H_type U_type k_type rho_type) as j_type.
  pose proof (thenm_typed Sigma Gamma W H V k q W_type H_type V_type k_type q_type) as t_type.
  pose proof (thenm_typed Sigma Gamma W U T _ pi W_type U_type T_type j_type pi_type) as target_type.
  pose proof (thenm_typed Sigma Gamma W V T _ h W_type V_type T_type t_type h_type) as source_type.
  pose proof (thenm_typed Sigma Gamma W H T k from_r W_type H_type T_type k_type from_r_type) as r_type.
  pose proof (thenm_typed Sigma Gamma W H T k from_q W_type H_type T_type k_type from_q_type) as q_mid_type.
  pose proof (assoc3_typed Sigma Gamma W H U T k rho pi W_type H_type U_type T_type k_type rho_type pi_type)
    as r_assoc.
  pose proof (assoc3_typed Sigma Gamma W H V T k q h W_type H_type V_type T_type k_type q_type h_type)
    as q_assoc.
  pose proof (wh_typed Sigma Gamma W H T k from_r from_q beta registry W_type H_type T_type k_type from_r_type from_q_type beta_type)
    as whiskered.
  pose proof (reverse_map_equality_typed Sigma Gamma H T from_r from_q beta H_type T_type from_r_type from_q_type beta_type)
    as rev.
  pose proof (wh_typed Sigma Gamma W H T k from_q from_r _ registry W_type H_type T_type k_type from_q_type from_r_type rev)
    as whiskered_inverse.
  unfold right_unrestriction_boundary_naturality, right_unrestriction_boundary_naturality_type.
  exact (invert_typed Sigma Gamma W T target r_mid q_mid source left posted right posted_inverse _
    W_type T_type target_type r_type q_mid_type source_type r_assoc whiskered q_assoc whiskered_inverse
    (revwh_typed Sigma Gamma W H T k from_r from_q beta W_type H_type T_type k_type from_r_type from_q_type beta_type)).
Qed.
End Naturality.
