(* Extensionality of the two ordinary legs of the parallel object P_1(C). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsolutePropositionDelta
  CompleteSubstitution ConeSubstitution EqualityPathTransport PasteSubstitution Presupposition RunSound
  SourceSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.

Definition absolute_prop_cone C W x y := lft (parallel_sg 1 1 C) [y;x;W] 0.

Local Definition cone_comparison C W x y h p q :=
  let P := parallel_sg 1 1 C in let W0 := gen P 0 in
  let a := absolute_prop_leg true C in let b := absolute_prop_leg false C in
  let args := [y;x;W] in let T := maps [W] C in
  let first := part_at P args 1 in let f_args := [h;W0] in
  let first_value := carried_ first f_args in
  let fst_witness := equality_path_rebase false 1 T first_value x
    (thenm W W0 C h a) (drop_ first f_args) p in
  let second := part_at P args 2 in let s_args := [fst_witness;h;a;W0] in
  let second_value := carried_ second s_args in
  let snd_witness := equality_path_rebase false 1 T second_value y
    (thenm W W0 C h b) (drop_ second s_args) q in
  let center := absolute_prop_cone C W x y in
  let A := maps [W] W0 in
  con (ordinary_motive (eLift P args))
    (eqT (wk_ty 3 A) (wk 3 center) (var 2))
    (reflT A center) [snd_witness;fst_witness;h].

Local Definition cone_context :=
  [eqT (maps [var 4] (var 5))
     (thenm (var 4) (absolute_parallel_apex 1 1 (var 5)) (var 5)
       (var 1) (absolute_prop_leg false (var 5))) (var 2);
   eqT (maps [var 3] (var 4))
     (thenm (var 3) (absolute_parallel_apex 1 1 (var 4)) (var 4)
       (var 0) (absolute_prop_leg true (var 4))) (var 2);
   maps [var 2] (absolute_parallel_apex 1 1 (var 3));
   maps [var 1] (var 2); maps [var 0] (var 1); star; star].

Local Definition cone_template :=
  cone_comparison (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0).
Local Definition cone_template_type :=
  eqT (maps [var 5] (absolute_parallel_apex 1 1 (var 6)))
    (absolute_prop_cone (var 6) (var 5) (var 4) (var 3)) (var 2).

Local Lemma cone_template_typed : derivable [] (j_tm cone_context cone_template cone_template_type).
Proof.
  assert (empty : derivable [] (j_ctx []))
    by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 50 [] _ empty). vm_compute. reflexivity.
Qed.

Definition absolute_prop_cone_comparison C W x y h p q :=
  sub (at_ [q;p;h;y;x;W;C]) cone_template.

Theorem absolute_prop_cone_comparison_typed Sigma Gamma C W x y h p q :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma C star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma x (maps [W] C)) -> derivable Sigma (j_tm Gamma y (maps [W] C)) ->
  derivable Sigma (j_tm Gamma h (maps [W] (absolute_parallel_apex 1 1 C))) ->
  derivable Sigma (j_tm Gamma p (eqT (maps [W] C)
    (thenm W (absolute_parallel_apex 1 1 C) C h (absolute_prop_leg true C)) x)) ->
  derivable Sigma (j_tm Gamma q (eqT (maps [W] C)
    (thenm W (absolute_parallel_apex 1 1 C) C h (absolute_prop_leg false C)) y)) ->
  derivable Sigma (j_tm Gamma (absolute_prop_cone_comparison C W x y h p q)
    (eqT (maps [W] (absolute_parallel_apex 1 1 C)) (absolute_prop_cone C W x y) h)).
Proof.
  intros checked Ct Wt xt yt ht pt qt.
  pose proof (derivable_registry_extension [] Sigma _ cone_template_typed) as template.
  assert (args : derivable Sigma (j_sub Gamma [q;p;h;y;x;W;C] cone_context)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold cone_context.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Ct). }
  pose proof (substitute_complete_term Sigma checked _ _ _ _ _ args template) as actual.
  unfold cone_template_type in actual. rewrite subst_eqT in actual.
  exact actual.
Qed.
