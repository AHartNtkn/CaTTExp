(* Reindexing an entire typed declaration domain transports context contraction. *)
From CaTTExp.Kernel Require Import Renaming.
From CaTTExp.Facts Require Import ContractionReindexNames ContractionReindexStep
  ContractionTrace PastingRenaming Substitution.

Local Lemma nodup_images_injective (φ : nat -> nat) names :
  NoDup (map φ names) ->
  forall x y, In x names -> In y names -> φ x = φ y -> x = y.
Proof.
  induction names as [|a names IH]; [intros _ x y []|].
  intros distinct x y x_here y_here equal.
  inversion distinct as [|? ? apart tail]; subst.
  destruct x_here as [<-|x_here], y_here as [<-|y_here].
  - reflexivity.
  - exfalso. apply apart. rewrite equal. now apply in_map.
  - exfalso. apply apart. rewrite <- equal. now apply in_map.
  - exact (IH tail x y x_here y_here equal).
Qed.

Lemma typed_renaming_tyat Σ D E ρ :
  typed_renaming Σ D E ρ -> forall x, x < length D ->
  tyat E (ρ x) = ren_ty ρ (tyat D x).
Proof.
  intros [_ [_ lookup]] x bound.
  destruct (nth_error D x) as [A|] eqn:found.
  - destruct (lookup x A found) as (B & read & type).
    unfold tyat. now rewrite found, read.
  - exfalso. exact (Logic.proj2 (nth_error_Some D x) bound found).
Qed.

Local Lemma reindex_initial Σ D E ρ :
  typed_renaming Σ D E ρ ->
  Permutation (map ρ (seq 0 (length D))) (seq 0 (length E)) ->
  contraction_reindex_on D E ρ (State var (seq 0 (length D))) (State var (seq 0 (length E))) ρ.
Proof.
  intros typed domains. split.
  - split; [exact domains|]. apply nodup_images_injective.
    apply (Permutation_NoDup (Permutation_sym domains)), seq_NoDup.
  - split; [|reflexivity]. intros x present.
    cbn [rest] in present. apply in_seq in present as [_ bound].
    unfold now. cbn [kappa]. rewrite !sub_ty_identity by (intros i; reflexivity).
    exact (typed_renaming_tyat Σ D E ρ typed x bound).
Qed.

Local Lemma contraction_reindex_run Σ D E ρ s out :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  steps D s out ->
  steps D (State var (seq 0 (length D))) s ->
  forall t φ, contraction_reindex_on D E ρ s t φ ->
  exists target ψ, steps E t target /\ contraction_reindex_on D E ρ out target ψ.
Proof.
  intros checked formed run.
  induction run as [s|s middle out next tail IH]; intros prefix t φ related.
  - exists t, φ. split; [constructor|exact related].
  - destruct (contraction_reindex_step Σ D E ρ s t φ middle checked formed prefix next related)
      as (next_target & φ' & next_step & after_step).
    assert (extended : steps D (State var (seq 0 (length D))) middle).
    { eapply append_steps; [exact prefix|]. exact (steps_one D s middle middle next (steps_none D middle)). }
    destruct (IH extended next_target φ' after_step) as (target & ψ & rest_steps & after_rest).
    exists target, ψ. split; [eapply steps_one; eassumption|exact after_rest].
Qed.

Theorem contraction_reindex Σ D E ρ s :
  definitions_ok Σ ->
  typed_renaming Σ D E ρ ->
  Permutation (map ρ (seq 0 (length D))) (seq 0 (length E)) ->
  ct D s ->
  exists t ψ, ct E t /\ contraction_reindex_on D E ρ s t ψ.
Proof.
  intros checked typed domain [[run finished] pasted].
  destruct (contraction_reindex_run Σ D E ρ _ s checked (Logic.proj1 typed) run
    (steps_none D _) (State var (seq 0 (length E))) ρ (reindex_initial Σ D E ρ typed domain))
    as (t & ψ & target_run & result).
  exists t, ψ. split; [|exact result].
  destruct result as [names [lookup _]].
  split.
  - split; [exact target_run|]. intros x present equality.
    destruct (reindex_name_preimage ψ _ _ x names present) as (d & d_here & <-).
    rewrite (lookup d d_here) in equality.
    exact (finished d d_here (Logic.proj1 (reindex_renamed_equality ψ _) equality)).
  - destruct (pasting_rename_on (now D s) (now E t) (rest s) ψ pasted lookup)
      as (T & planar_tree & ordered).
    exists T. split; [exact planar_tree|]. exact (Permutation_trans ordered (Logic.proj1 names)).
Qed.
