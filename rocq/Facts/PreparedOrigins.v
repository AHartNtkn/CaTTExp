From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import Equality SharedArgumentSubstitution SharedPullbackSignature.
Import ListNotations.

Local Definition select_origin cached P :=
  match cached with
  | Some origin =>
      if eqsg (signature_of_origin origin) P then origin else make_generator_origin P
  | None => make_generator_origin P
  end.

Local Lemma select_origin_exact cached P :
  signature_of_origin (select_origin cached P) = P.
Proof.
  destruct cached as [origin|]; [|reflexivity].
  cbn [select_origin]. destruct (eqsg (signature_of_origin origin) P) eqn:equal; [|reflexivity].
  now apply eqsg_eq.
Qed.

Local Fixpoint prepare_arguments_from (cached : option generator_origin) arguments :=
  match arguments with
  | [] => []
  | (gen P i) :: rest =>
      let origin := select_origin cached P in
      prepare_generator origin i :: prepare_arguments_from (Some origin) rest
  | t :: rest => prepare_argument t :: prepare_arguments_from None rest
  end.

Definition prepare_argument_origins := prepare_arguments_from None.

Local Lemma prepare_arguments_from_exact cached arguments :
  map original_argument (prepare_arguments_from cached arguments) = arguments.
Proof.
  revert cached. induction arguments as [|t rest IH]; intro cached; [reflexivity|].
  destruct t; cbn [prepare_arguments_from map original_argument prepare_argument prepare_generator];
    now rewrite IH, ?select_origin_exact.
Qed.

Lemma prepare_argument_origins_exact arguments :
  map original_argument (prepare_argument_origins arguments) = arguments.
Proof. apply prepare_arguments_from_exact. Qed.

Definition substitute_with_origins arguments A :=
  let prepared := prepare_argument_origins arguments in
  SharedArgumentSubstitution.shared_sub_ty_at arguments (length arguments) (prepared_arguments prepared) A.

Lemma substitute_with_origins_exact arguments A :
  substitute_with_origins arguments A = sub_ty (at_ arguments) A.
Proof.
  unfold substitute_with_origins. apply SharedArgumentSubstitution.shared_sub_ty_at_eq.
  rewrite <- (prepare_argument_origins_exact arguments) at 1.
  apply SharedPullbackSignature.prepared_arguments_exact.
Qed.
