(* Absolute n = -1 over the original unbased carrier, with the prefix model fixed. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelAppend AbsoluteParallelSyntax AbsolutePropositionReadback
  AbsolutePropositionReassembly AbsoluteTruncationContractibleAppend RecordedSourceActions.
Import ListNotations.

Definition append_absolute_proposition es i := append_absolute_parallel_field es i 1 1 0.

Theorem append_absolute_proposition_formed Sigma Gamma es i :
  definitions_ok Sigma ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  carrier_at es i -> proj_of es i = None -> el_of es i = None ->
  first_signature_over Sigma Gamma (append_absolute_proposition es i).
Proof.
  intros checked formed placement carrier projection family.
  exact (Logic.proj1 (append_absolute_parallel_field_formed Sigma Gamma es i 1 1 0
    checked (le_n 1) (le_n 1) formed placement carrier projection family)).
Qed.

Theorem append_absolute_proposition_iff Sigma Gamma es i args :
  definitions_ok Sigma ->
  first_signature_over Sigma Gamma es ->
  carrier_at es i ->
  derivable Sigma (j_args Gamma args (sg_ctx es)) ->
  let C := at_ args i in
  (exists s e, derivable Sigma (j_tm Gamma s (fst (trunc 1 1 C))) /\
    derivable Sigma (j_tm Gamma e (snd (trunc 1 1 C) s))) <->
  (exists comparison, derivable Sigma (j_args Gamma (comparison :: args)
    (sg_ctx (append_absolute_proposition es i)))).
Proof.
  intros checked formed carrier model C.
  pose proof (AbsoluteTruncationContractibleAppend.absolute_carrier_context Sigma Gamma es i formed carrier) as generic.
  pose proof (substitute_relative_term _ _ _ _ _ _ checked model generic) as Ct.
  change (derivable Sigma (j_tm Gamma C star)) in Ct.
  split.
  - intros (s & e & st & et).
    exists (absolute_prop_readback C s e).
    apply append_absolute_parallel_field_arguments_iff. split; [exact model|].
    now apply absolute_prop_readback_typed.
  - intros (comparison & extended).
    apply append_absolute_parallel_field_arguments_iff in extended as [_ comparison_t].
    exists (absolute_prop_section C), (absolute_prop_section_equation C comparison).
    now apply absolute_prop_section_typed.
Qed.
