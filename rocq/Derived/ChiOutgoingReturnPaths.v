(* The posted reverse endpoint has the canonical inverse and unit cancellations. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition Presupposition PullbackConeCenterComputation
  PullbackEndpointProjectionPasting PullbackSquarePastingLaws SubstitutionJudgment UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiRightReturnFields.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation path := PullbackEndpointProjectionPasting.post_path.

Definition inverse_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 2);
   eqq (v 0) (v 1) (v 3) (v 2) (v 5) (reverse_map_equality (v 0) (v 1) (v 2) (v 3) (v 4))].
Definition source_cancel_type W X A a l L :=
  eqq W X a a (cylinder_endpoint_chain W X a A a L l) (reflT (mapT W X) a).
Definition source_cancel W X A a l L H :=
  gencoh inverse_parameters (source_cancel_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
    [W; X; A; a; l; L; H].
Definition unit_parameters :=
  [star; star; mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 2);
   eqq (v 0) (v 1) (v 2) (v 2) (v 3) (reflT (mapT (v 0) (v 1)) (v 2))].
Definition unit_cancel_type W X c U :=
  eqq W X c c (cylinder_endpoint_chain W X c c c U U) (reflT (mapT W X) c).
Definition unit_cancel W X c U H :=
  gencoh unit_parameters (unit_cancel_type (v 0) (v 1) (v 2) (v 3)) [W; X; c; U; H].


Definition posted_reverse_type W T E s u a l X p :=
  let A := thenm W T E s u in
  let on q := thenm W E X q p in
  let forward := path W E X p A a l in
  eqq W X (on a) (on A)
    (path W E X p a A (ChiRightReturnFields.back W T E s u a l))
    (reverse_map_equality W X (on A) (on a) forward).
Definition posted_reverse W T E s u a l X p :=
  gencoh ChiRightReturnFields.posted_parameters
    (posted_reverse_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; T; E; s; u; a; l; X; p].
Definition posted_cancellation_type W T E s u a l X p :=
  let A := thenm W T E s u in
  let on q := thenm W E X q p in
  let forward := path W E X p A a l in
  let backward := path W E X p a A (ChiRightReturnFields.back W T E s u a l) in
  eqT (source_cancel_type W X (on A) (on a) forward backward)
    (ChiRightReturnFields.posted_loop W T E s u a l X p)
    (source_cancel W X (on A) (on a) forward backward (posted_reverse W T E s u a l X p)).
Definition posted_unit_comparison_type W E X p z :=
  let image := thenm W E X z p in
  let unit := path W E X p z z (reflT (mapT W E) z) in
  eqT (unit_cancel_type W X image unit) (ChiRightReturnFields.posted_unit W E X p z)
    (unit_cancel W X image unit (PullbackConeCenterComputation.post_refl W E X p z)).

Definition posted_cancellation W T E s u a l X p :=
  gencoh ChiRightReturnFields.posted_parameters
    (posted_cancellation_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; T; E; s; u; a; l; X; p].
Local Definition posted_unit_parameters := [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1)].
Definition posted_unit_comparison W E X p z :=
  gencoh posted_unit_parameters (posted_unit_comparison_type (v 0) (v 1) (v 2) (v 3) (v 4))
    [W; E; X; p; z].

Theorem posted_reverse_typed Sigma Gamma W T E s u a l X p :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma s (mapT W T)) -> derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma a (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E (thenm W T E s u) a)) ->
  derivable Sigma (j_tm Gamma (posted_reverse W T E s u a l X p) (posted_reverse_type W T E s u a l X p)).
Proof.
  intros W_type T_type E_type X_type s_type u_type p_type a_type l_type.
  set (D := tel_ctx ChiRightReturnFields.posted_parameters).
  set (C := posted_reverse_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [p; X; l; a; u; s; E; T; W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 120 120).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Theorem posted_cancellation_typed Sigma Gamma W T E s u a l X p :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma s (mapT W T)) -> derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma a (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E (thenm W T E s u) a)) ->
  derivable Sigma (j_tm Gamma (posted_cancellation W T E s u a l X p) (posted_cancellation_type W T E s u a l X p)).
Proof.
  intros W_type T_type E_type X_type s_type u_type p_type a_type l_type.
  set (D := tel_ctx ChiRightReturnFields.posted_parameters).
  set (C := posted_cancellation_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [p; X; l; a; u; s; E; T; W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 120 120).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Theorem posted_unit_comparison_typed Sigma Gamma W E X p z :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma (posted_unit_comparison W E X p z) (posted_unit_comparison_type W E X p z)).
Proof.
  intros W_type E_type X_type p_type z_type.
  set (D := tel_ctx posted_unit_parameters).
  set (C := posted_unit_comparison_type (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [z; p; X; E; W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 120 120).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
