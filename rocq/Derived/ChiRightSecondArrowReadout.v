(* Read the base-directed field of a right-cone carrier lift. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CompleteSubstitution OrdinaryMorphismFormation
  RunSound Presupposition SideChecks SignatureContractionSubstitution SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Export ChiRightSecondArrowReadoutFrame.
Import ListNotations.
Local Abbreviation v := var.
Local Lemma template_cocart_before : derivable [] (second_arrow_template Cocart Before).
Proof.
  apply (run_sound [] 65 _ _ (second_arrow_frame_formed Cocart Before)).
  vm_compute. reflexivity.
Qed.

Local Lemma template_cart_before : derivable [] (second_arrow_template Cart Before).
Proof.
  apply (run_sound [] 65 _ _ (second_arrow_frame_formed Cart Before)).
  vm_compute. reflexivity.
Qed.

Local Lemma naturality_template variance side : derivable [] (second_arrow_template variance side).
Proof.
  destruct variance, side; first [apply second_arrow_template_cocart_after|apply template_cocart_before|apply second_arrow_template_cart_after|apply template_cart_before].
Qed.


Local Lemma right_second_arrow_frame_naturality_typed Sigma Gamma variance side T E X p u u' W t z m k U s y m' j i1 i2 i3 :
  let base := [k;m;z;t;W;u';u;p;X;E;T] in
  definitions_ok Sigma ->
  derivable Sigma (j_args Gamma base (right_second_arrow_parameters variance side)) ->
  derivable Sigma (j_args Gamma [i3;i2;i1;j;m';y;s;U] (sub_ctx (at_ base) (second_arrow_frame variance side))) ->
  derivable Sigma (j_tm Gamma
    (right_second_arrow_naturality variance side T E X p u u' W t z m k U s y m' j i1 i2 i3)
    (right_second_arrow_naturality_type variance side T E X p u u' W t z m k U s y m' j i1 i2 i3)).
Proof.
  intros base registry inputs morphism.
  pose proof (derivable_registry_extension [] Sigma _ (naturality_template variance side)) as checked.
  assert (data : derivable Sigma (j_sub Gamma ([i3;i2;i1;j;m';y;s;U] ++ base)
    (second_arrow_frame variance side ++ right_second_arrow_parameters variance side))).
  { apply substitution_iff. split.
    - eapply term_context. exact checked.
    - now apply append_relative_arguments. }
  unfold second_arrow_template in checked.
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ data checked) as result.
  rewrite naturality_substitution, naturality_type_substitution in result.
  exact result.
Qed.

Local Lemma frame_substitution f variance side :
  let P := right_second_arrow_prefix variance side (v 10) (v 9) (v 6) in
  sub_ctx f (second_arrow_frame variance side) =
  morphism_frame (sub_sg f P) (sub_args f [v 1;v 2;v 3;v 4]).
Proof.
  intros P.
  assert (placed : any_signature P).
  { apply (any_signature_b_sound 20). destruct variance, side; vm_compute; reflexivity. }
  destruct (any_signature_entries _ placed) as [base entries_placed].
  assert (sg_scoped : scoped_sg 11 P).
  { destruct variance, side; vm_compute; repeat split; lia. }
  assert (ctx_scoped : scoped_ctx 11 (sg_ctx (entries P))).
  { destruct variance, side; vm_compute; repeat split; lia. }
  pose proof (morphism_contraction_data_substitution 11 f AnySignature Last (entries P)
    [v 1;v 2;v 3;v 4] entries_placed sg_scoped ctx_scoped eq_refl) as moved.
  exact (Logic.proj1 moved).
Qed.

Theorem right_second_arrow_naturality_typed Sigma Gamma variance side T E X p u u' W t z m k U s y m' j i1 i2 i3 :
  definitions_ok Sigma ->
  derivable Sigma (j_args Gamma [k;m;z;t;W;u';u;p;X;E;T] (right_second_arrow_parameters variance side)) ->
  derivable Sigma (j_args Gamma [i3;i2;i1;j;m';y;s;U]
    (morphism_frame (right_second_arrow_prefix variance side T E u) [m;z;t;W])) ->
  derivable Sigma (j_tm Gamma
    (right_second_arrow_naturality variance side T E X p u u' W t z m k U s y m' j i1 i2 i3)
    (right_second_arrow_naturality_type variance side T E X p u u' W t z m k U s y m' j i1 i2 i3)).
Proof.
  intros registry args morphism.
  apply right_second_arrow_frame_naturality_typed; try assumption.
  rewrite frame_substitution, prefix_substitution.
  exact morphism.
Qed.
