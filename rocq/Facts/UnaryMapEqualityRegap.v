(* Change the chosen gap of an equality between unary maps by one coherence. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping
  Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition regap_context from :=
  [cell Eq from (maps [v 3] (v 2)) (v 1) (v 0); maps [v 2] (v 1); maps [v 1] (v 0);star;star].

Local Definition regap_type to := cell Eq to (maps [v 4] (v 3)) (v 2) (v 1).

Definition map_equality_at_gap W X a b e from to :=
  coh (regap_context from) (regap_type to) [e;b;a;X;W].

Local Lemma regap_empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma regap_type_formed from to :
  from <= 1 -> to <= 1 -> derivable [] (j_ty (regap_context from) (regap_type to)).
Proof.
  intros gap_from gap_to. apply (run_sound [] 24 [] _ regap_empty).
  destruct from as [|[|n]],to as [|[|m]]; try lia; vm_compute; reflexivity.
Qed.

Local Lemma regap_type_coherent from to :
  from <= 1 -> to <= 1 -> coherent (regap_context from) (regap_type to).
Proof.
  intros gap_from gap_to. apply (coherent_b_sound 24).
  destruct from as [|[|n]],to as [|[|m]]; try lia; vm_compute; reflexivity.
Qed.

Theorem map_equality_at_gap_typed Sigma Gamma W X a b e from to :
  from <= 1 -> to <= 1 ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (maps [W] X)) -> derivable Sigma (j_tm Gamma b (maps [W] X)) ->
  derivable Sigma (j_tm Gamma e (cell Eq from (maps [W] X) a b)) ->
  derivable Sigma (j_tm Gamma (map_equality_at_gap W X a b e from to)
    (cell Eq to (maps [W] X) a b)).
Proof.
  intros from_gap to_gap Wt Xt atype btype et.
  set (s := [e;b;a;X;W]).
  change (derivable Sigma (j_tm Gamma (coh (regap_context from) (regap_type to) s) ((regap_type to)[^s]))).
  pose proof (derivable_registry_extension [] Sigma _ (regap_type_formed from to from_gap to_gap)) as Ty.
  apply reflexivity_apply_coherence; [exact Ty|now apply regap_type_coherent|].
  apply substitution_iff. split.
  - exact (SubstitutionJudgment.type_context _ _ _ Ty).
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
