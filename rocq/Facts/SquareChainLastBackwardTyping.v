(* Typing a composite of three squares with the last edge reversed. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import Presupposition PullbackSquarePastingLaws SubstitutionJudgment.
Import ListNotations.
Local Abbreviation v := var.

Theorem square_chain_last_backward_typed Σ Γ W X a z s t u v' p q r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ s (eqm W X a z)) -> derivable Σ (j_tm Γ t (eqm W X a z)) ->
  derivable Σ (j_tm Γ u (eqm W X a z)) -> derivable Σ (j_tm Γ v' (eqm W X a z)) ->
  derivable Σ (j_tm Γ p (eqq W X a z s t)) -> derivable Σ (j_tm Γ q (eqq W X a z t u)) ->
  derivable Σ (j_tm Γ r (eqq W X a z v' u)) ->
  derivable Σ (j_tm Γ
    (glue (view (eqm W X a z)) [s;t;u;v'] [(0,1,p);(1,2,q);(3,2,r)] 0 3) (eqq W X a z s v')).
Proof.
  intros W_type X_type a_type z_type s_type t_type u_type v_type p_type q_type r_type.
  set (D := tel_ctx [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
    eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
    eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
    eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
    eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
    eqq (v 0) (v 1) (v 2) (v 3) (v 7) (v 6)]).
  set (A := eqq (v 10) (v 9) (v 8) (v 7) (v 6) (v 3)).
  set (args := [r;q;p;v';u;t;s;z;a;X;W]).
  change (derivable Σ (j_tm Γ (coh D A args) (A[^ args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 35 25).
  1,2: vm_compute; reflexivity.
  unfold D,args. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
