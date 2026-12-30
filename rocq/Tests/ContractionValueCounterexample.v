(* An operation-free variable can acquire a generator as its image under
   contraction when an equality declaration has a non-operation-free endpoint. *)
From CaTTExp.Kernel Require Import CompactContext Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution StructuralStatementProofs TypedRenaming.
From CaTTExp.Tests Require Import StandaloneJudgments.
Import ListNotations.

Local Definition generated := gen (Sg First [carrier]) 0.
Local Definition source := [cell Eq 0 star generated (var 0); star; star].
Local Definition collapsed :=
  State (fun x => if x =? 1 then generated else
                  if x =? 0 then refl_at 0 star generated else var x) [2].

Local Lemma source_formed : derivable [] (j_ctx source).
Proof.
  pose proof (StandaloneJudgments.object_context _
    (StandaloneJudgments.object_context _ StandaloneJudgments.empty_context)) as objects.
  assert (generator : derivable [] (j_tm [star; star] generated star)).
  { eapply derive; [apply r_tm; reflexivity|].
    constructor; [eapply derive; [apply r_side, StandaloneJudgments.placed_carrier|constructor]|].
    constructor; [now apply StandaloneJudgments.object_context|constructor]. }
  eapply derive; [apply r_ext|]. constructor; [|constructor].
  eapply derive; [apply r_cell|].
  constructor; [eapply derive; [apply r_star|now constructor]|].
  constructor; [exact generator|].
  constructor; [exact (variable_derivable [] [star; star] 0 star objects eq_refl)|].
  constructor; [|constructor]. eapply derive; [apply r_side|constructor].
  split; [exact (fun _ => I)|now split].
Qed.

Local Lemma collapsed_context : ct source collapsed.
Proof.
  split.
  - split.
    + apply (steps_one source (State var [0; 1; 2]) collapsed collapsed); [|constructor].
      change (step source (State var [0; 1; 2])
        (State (fun x => sub (fun n => if n =? 1 then generated else
          if n =? 0 then refl_at 0 star generated else var n) (var x)) (without 0 1 [0; 1; 2]))).
      apply (step_at source (State var [0; 1; 2]) 0 1 generated 0 star generated (var 1)).
      * now left.
      * now right; left.
      * reflexivity.
      * now left.
      * exists generated. reflexivity.
      * intros c here equality. destruct here as [<-|[<-|[<-|[]]]].
        -- reflexivity.
        -- exact (False_rect _ equality).
        -- exact (False_rect _ equality).
      * discriminate.
    + intros x [<-|[]]. cbn [now collapsed is_eq]. tauto.
  - exists (Edge 2). split; [now constructor|reflexivity].
Qed.

Example operation_free_variable_without_contracted_value :
  definitions_ok [] /\ derivable [] (j_ctx source) /\
  ct source collapsed /\ operation_free (var 1) /\ derivable [] (j_tm source (var 1) star) /\
  derivable [] (j_sub [star] (compact_arguments source collapsed [2]) source) /\
  derivable [] (j_tm [star] (sub (kappa collapsed) (var 1)) star) /\
  ~ exists z, value_of (now source collapsed) (rest collapsed) (sub (kappa collapsed) (var 1)) z.
Proof.
  assert (variable : derivable [] (j_tm source (var 1) star)).
  { exact (variable_derivable [] source 1 star source_formed eq_refl). }
  assert (contracted_substitution : derivable [] (j_sub [star] (compact_arguments source collapsed [2]) source)).
  { exact (contraction_pasting_substitution_from_ambient_transport [] source collapsed (Edge 2)
      no_definitions source_formed (Logic.proj1 collapsed_context)
      (planar_edge (now source collapsed) 2 eq_refl) (Permutation_refl [2])). }
  split; [constructor|]. split; [exact source_formed|].
  split; [exact collapsed_context|]. split; [constructor|].
  split; [exact variable|]. split; [exact contracted_substitution|]. split.
  - exact (substitute_complete_term [] no_definitions _ _ _ _ _ contracted_substitution variable).
  - intros [z value]. inversion value.
Qed.
