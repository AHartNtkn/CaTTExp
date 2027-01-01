(* Pass a coordinate comparison through reversal of the coordinate path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping PullbackSquarePastingLaws
  RunSound SubstitutionJudgment TermFormation Presupposition UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation inv := reverse_map_equality.
Local Definition parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)].
Local Definition template :=
  eqq (v 6) (v 5) (v 3) (v 4) (inv (v 6) (v 5) (v 4) (v 3) (v 2)) (inv (v 6) (v 5) (v 4) (v 3) (v 1)).
Definition reverse_coordinate_comparison W T a b x y q :=
  coh (tel_ctx parameters) template [q;y;x;b;a;T;W].
Theorem reverse_coordinate_comparison_typed Sigma Gamma W T a b x y q :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma x (eqm W T a b)) -> derivable Sigma (j_tm Gamma y (eqm W T a b)) ->
  derivable Sigma (j_tm Gamma q (eqq W T a b x y)) ->
  derivable Sigma (j_tm Gamma (reverse_coordinate_comparison W T a b x y q)
    (eqq W T b a (inv W T a b x) (inv W T a b y))).
Proof.
  intros W_type T_type a_type b_type x_type y_type q_type.
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template [q;y;x;b;a;T;W])
    (template[^ [q;y;x;b;a;T;W]]))).
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma (tel_ctx parameters) template [q;y;x;b;a;T;W] 33 23).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
