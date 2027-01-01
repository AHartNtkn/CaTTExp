(* Rebase the two endpoints of a directed equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound FibrationUnaryWhiskering GlueTyping Presupposition RunSound ResultTypeFormation
  SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Definition rebase_directed_equation variance side W X a b x x' y y' l e r :=
  glue (view (arrv variance side W X a b)) [x;x';y;y'] [(0,1,l);(0,2,e);(2,3,r)] 1 3.

Lemma rebase_directed_equation_typed Sigma Gamma variance side W X a b x x' y y' l e r :
  let A := arrv variance side W X a b in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma x' A) ->
  derivable Sigma (j_tm Gamma y A) -> derivable Sigma (j_tm Gamma y' A) ->
  derivable Sigma (j_tm Gamma l (eqT A x x')) -> derivable Sigma (j_tm Gamma e (eqT A x y)) ->
  derivable Sigma (j_tm Gamma r (eqT A y y')) ->
  derivable Sigma (j_tm Gamma (rebase_directed_equation variance side W X a b x x' y y' l e r)
    (eqT A x' y')).
Proof.
  intros A registry W_type X_type a_type b_type x_type x'_type y_type y'_type l_type e_type r_type.
  unfold rebase_directed_equation.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry x_type)) as formed.
  destruct variance, side;
    eapply glue_typed_from_coherent_template; try exact formed; try reflexivity.
  all: try solve [repeat constructor; assumption].
  all: try solve [repeat (apply Forall_cons; [unfold typed_glue_edge; do 2 eexists; split; [reflexivity|split; [reflexivity|assumption]]|]); constructor].
  all: try solve [change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
    apply (run_sound [] 70 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]].
  all: apply (coherent_b_sound 60); vm_compute; reflexivity.
Qed.
