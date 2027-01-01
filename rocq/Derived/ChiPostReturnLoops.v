(* Cancellation of a reversed path with an appended identity, before and after posting. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition Presupposition PullbackEndpointProjectionPasting
  PullbackConeCenterComputation PullbackSquarePastingLaws SubstitutionJudgment UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiRightReturnFields.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

(* The reverse path appends a posted identity. Abstracting this identity and its
   comparison with reflexivity keeps the directed generator in a pasting context. *)
Local Definition path_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 2); eqq (v 0) (v 1) (v 2) (v 2) (v 5) (reflT (mapT (v 0) (v 1)) (v 2))].
Definition back W E A a l d :=
  cylinder_endpoint_chain W E a A A (reverse_map_equality W E A a l) d.
Definition source_type W E A a l d :=
  eqq W E a a (cylinder_endpoint_chain W E a A a (back W E A a l d) l) (reflT (mapT W E) a).
Definition source_loop W E A a l d e :=
  gencoh path_parameters (source_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) [W; E; A; a; l; d; e].
Local Definition posted_parameters := path_parameters ++ [star; mapT (v 1) (v 7)].
Definition posted_type W E A a l d X p :=
  let on q := thenm W E X q p in
  eqq W X (on a) (on a) (cylinder_endpoint_chain W X (on a) (on A) (on a)
    (post W E X p a A (back W E A a l d)) (post W E X p A a l)) (reflT (mapT W X) (on a)).
Definition posted_loop W E A a l d e X p :=
  gencoh posted_parameters (posted_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 8))
    [W; E; A; a; l; d; e; X; p].
Definition source_comparison_type W T E s u a l :=
  let A := thenm W T E s u in
  let d := post W T E u s s (reflT (mapT W T) s) in
  let e := PullbackConeCenterComputation.post_refl W T E u s in
  eqT (source_type W E A a l d) (ChiRightReturnFields.source_loop W T E s u a l)
    (source_loop W E A a l d e).
Definition posted_comparison_type W T E s u a l X p :=
  let A := thenm W T E s u in
  let d := post W T E u s s (reflT (mapT W T) s) in
  let e := PullbackConeCenterComputation.post_refl W T E u s in
  eqT (posted_type W E A a l d X p) (ChiRightReturnFields.posted_loop W T E s u a l X p)
    (posted_loop W E A a l d e X p).
Definition source_comparison W T E s u a l :=
  gencoh ChiRightReturnFields.return_parameters
    (source_comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    [W; T; E; s; u; a; l].

Definition posted_comparison W T E s u a l X p :=
  gencoh ChiRightReturnFields.posted_parameters
    (posted_comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; T; E; s; u; a; l; X; p].

Theorem source_comparison_typed Sigma Gamma W T E s u a l :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma s (mapT W T)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma a (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E (thenm W T E s u) a)) ->
  derivable Sigma (j_tm Gamma (source_comparison W T E s u a l) (source_comparison_type W T E s u a l)).
Proof.
  intros W_type T_type E_type s_type u_type a_type l_type.
  set (D := tel_ctx ChiRightReturnFields.return_parameters).
  set (C := source_comparison_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [l; a; u; s; E; T; W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 118 90).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Theorem posted_comparison_typed Sigma Gamma W T E s u a l X p :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma s (mapT W T)) -> derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma a (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E (thenm W T E s u) a)) ->
  derivable Sigma (j_tm Gamma (posted_comparison W T E s u a l X p) (posted_comparison_type W T E s u a l X p)).
Proof.
  intros W_type T_type E_type X_type s_type u_type p_type a_type l_type.
  set (D := tel_ctx ChiRightReturnFields.posted_parameters).
  set (C := posted_comparison_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [p; X; l; a; u; s; E; T; W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 118 90).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
