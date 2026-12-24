(* Availability of declared names is stable under ordinary substitution.
   Indices and local coherence bodies are unchanged by that substitution. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Kernel Core.UniverseDeclarations.

Section AvailabilitySubstitution.
Context (es : registry).
Local Abbreviation K := (head declaration_name).

Lemma available_sub_lookup (s : Sub K) i :
  available_sub es s = true -> available_tm es (sub_lookup s i) = true.
Proof.
  induction s as [|s IH t]; cbn [available_sub sub_lookup]; [reflexivity|].
  intros [args typed]%andb_true_iff. destruct (Nat.eqb i (sub_len s)); auto.
Qed.

Theorem available_substitution :
  (forall A s, available_ty es A = true -> available_sub es s = true ->
    available_ty es (subst_ty A s) = true) /\
  (forall t s, available_tm es t = true -> available_sub es s = true ->
    available_tm es (subst_tm t s) = true) /\
  (forall r s, available_sub es r = true -> available_sub es s = true ->
    available_sub es (compose r s) = true).
Proof.
  apply syntax_ind; intros; cbn [available_ty available_tm available_sub subst_ty subst_tm compose] in *;
    repeat rewrite andb_true_iff in *; intuition eauto using available_sub_lookup.
Qed.
End AvailabilitySubstitution.

Print Assumptions available_substitution.

Lemma available_head_more older newer :
  includes_fields older newer ->
  forall k, available older k = true -> available newer k = true.
Proof.
  intros more k. destruct k; try reflexivity. destruct n; [reflexivity|].
  cbn [available]. destruct (field_type older declaration field) as [A|] eqn:found;
    [|discriminate].
  intros _. now rewrite (more _ _ _ found).
Qed.

Theorem available_more older newer :
  includes_fields older newer ->
  (forall A, available_ty older A = true -> available_ty newer A = true) /\
  (forall t, available_tm older t = true -> available_tm newer t = true) /\
  (forall G, available_ctx older G = true -> available_ctx newer G = true) /\
  (forall s, available_sub older s = true -> available_sub newer s = true) /\
  (forall D, available_data older D = true -> available_data newer D = true).
Proof.
  intros more. apply syntax_data_ind; intros;
    cbn [available_ty available_tm available_ctx available_sub available_data] in *;
    repeat rewrite andb_true_iff in *; intuition eauto using available_head_more.
Qed.

Print Assumptions available_more.
