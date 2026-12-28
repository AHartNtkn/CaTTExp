(* Reflection for the operation-free syntax check used by coherence. *)
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import Substitution.

Local Lemma forallb_reflect_list {A} (f : A -> bool) (P : A -> Prop) xs :
  list_all A (fun x => f x = true <-> P x) xs ->
  forallb f xs = true <-> Forall P xs.
Proof.
  induction 1 as [|x head xs tail IH]; cbn [forallb].
  - split; [intros _; constructor | reflexivity].
  - rewrite andb_true_iff, head, IH.
    split; [intros [ok_x ok_xs]; now constructor | inversion 1; now split].
Qed.

Local Lemma free_checks_reflect :
  (forall A, free_ty A = true <-> operation_free_ty A) /\
  (forall t, free_tm t = true <-> operation_free t) /\
  (forall E : tel, True) /\ (forall P : sg, True) /\
  (forall e : entry, True) /\ (forall w : value, True) /\ (forall F : family, True).
Proof.
  apply syntax_ind; intros; cbn [free_ty free_tm]; try exact I;
    try solve [split; [intros _; constructor | reflexivity]];
    try solve [split; [discriminate | inversion 1]].
  - rewrite andb_true_iff, (forallb_reflect_list _ _ _ H), H0.
    split; [intros [inputs output]; now constructor | inversion 1; now split].
  - rewrite !andb_true_iff, H, H0, H1.
    split; [intros [[base left] right]; now constructor | inversion 1; now repeat split].
  - rewrite !andb_true_iff, (forallb_reflect_list _ _ _ H), H0,
      (forallb_reflect_list _ _ _ H1).
    split; [intros [[context type] args]; now constructor | inversion 1; now repeat split].
Qed.

Lemma free_ty_reflect A : free_ty A = true <-> operation_free_ty A.
Proof. apply free_checks_reflect. Qed.

Lemma free_tm_reflect t : free_tm t = true <-> operation_free t.
Proof. apply free_checks_reflect. Qed.
