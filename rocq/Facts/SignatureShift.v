From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Structures.
From CaTTExp.Checker Require Import FreeVariableTests.
From CaTTExp.Facts Require Import Equality FreeVariableTestsCorrect RenamingSyntax
  StructureSourceSubstitution.

Local Abbreviation tm_var := (fun (f : nat -> nat) i => var (f i)).
Definition ordinary_signature_shift cutoff offset :=
  tr_sg (nat -> nat) tm_var up_ren (wk_in cutoff offset).

Lemma shift_below_cutoff cutoff offset i :
  (i <? cutoff) = (wk_in cutoff (S offset) i =? i).
Proof.
  unfold wk_in, up_ren.
  destruct (i <? cutoff) eqn:below; [now rewrite Nat.eqb_refl|].
  apply Nat.ltb_ge in below. symmetry. apply Nat.eqb_neq. lia.
Qed.

Lemma signature_shift_fixed cutoff offset P :
  test_sg_variables (fun i => i <? cutoff) P = true ->
  ordinary_signature_shift cutoff (S offset) P = P.
Proof.
  intro fixed.
  destruct FreeVariableTestsCorrect.syntax_tests_renaming as (_ & _ & _ & compare & _).
  specialize (compare P (fun i => i <? cutoff) (wk_in cutoff (S offset)) (shift_below_cutoff cutoff offset)).
  unfold FreeVariableTestsCorrect.tests_sg in compare.
  rewrite fixed in compare. symmetry in compare. now apply eqsg_eq in compare.
Qed.

Lemma signature_shift_zero cutoff P : ordinary_signature_shift cutoff 0 P = P.
Proof.
  assert (agree : forall i, wk_in cutoff 0 i = Nat.add 0 i).
  { intro i. unfold wk_in, up_ren. destruct (i <? cutoff) eqn:below; [reflexivity|].
    apply Nat.ltb_ge in below. lia. }
  pose proof (ren_tm_ext _ _ agree (gen P 0)) as same.
  change (gen (ordinary_signature_shift cutoff 0 P) 0 = gen (wk_sg 0 P) 0) in same.
  rewrite StructureSourceSubstitution.wk_sg_zero in same. now injection same.
Qed.

Definition signature_shift cutoff offset P :=
  match offset with
  | 0 => P
  | S _ =>
      if test_sg_variables (fun i => i <? cutoff) P then P
      else ordinary_signature_shift cutoff offset P
  end.

Theorem signature_shift_exact cutoff offset P :
  signature_shift cutoff offset P = ordinary_signature_shift cutoff offset P.
Proof.
  destruct offset as [|offset]; [symmetry; apply signature_shift_zero|].
  cbn [signature_shift]. destruct (test_sg_variables _ P) eqn:fixed; [|reflexivity].
  symmetry. now apply signature_shift_fixed.
Qed.
