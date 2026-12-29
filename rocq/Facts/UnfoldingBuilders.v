(* Unfolding commutes with named constructors using fixed signature templates. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import OperationHeadBounds SignatureHeadBounds UnfoldingHeadBounds
  UnfoldingHom UnfoldingSubstitution.

Section Builders.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation Sg' := (unfold_sg h b).
Local Abbreviation Args := (unfold_args h b).

Lemma unfold_vs start width : Args (vs start width) = vs start width.
Proof. unfold unfold_args, vs. rewrite map_map. reflexivity. Qed.

Lemma unfold_sub_sg f P : Sg' (sub_sg f P) = sub_sg (fun i => U (f i)) (Sg' P).
Proof.
  unfold sub_sg. destruct (unfold_substitution h b) as (_ & _ & _ & translate & _).
  exact (translate P f _ (fun _ => eq_refl)).
Qed.

Lemma unfold_sig_from_template d width es args :
  let P := Sg d (fold_left (fun es e => record es (lower_entry (width + total entry_size es) e) :: es) es []) in
  Sg' P = P -> Sg' (sig d width es args) = sig d width es (Args args).
Proof.
  cbn zeta. intro fixed. unfold sig, sig_with.
  destruct (unfold_substitution h b) as (_ & _ & _ & translate & _).
  unfold sub_sg. rewrite translate with (g := at_ (rev (Args args))).
  - now rewrite fixed.
  - intro i. unfold unfold_args. rewrite <- map_rev. apply unfold_at.
Qed.

Lemma unfold_sig d width es args :
  list_head_bound entry_head_bound es <= h ->
  Sg' (sig d width es args) = sig d width es (Args args).
Proof.
  intro bounded. apply unfold_sig_from_template.
  destruct (unfold_head_bounded_syntax h b) as (_ & _ & _ & fixed & _).
  apply fixed, recorded_template_head_bound; [exact bounded|apply Nat.le_0_l].
Qed.

Lemma unfold_pull_sg E S X p f :
  Sg' (pull_sg E S X p f) = pull_sg (U E) (U S) (U X) (U p) (U f).
Proof. apply unfold_sig, Nat.le_0_l. Qed.

Lemma unfold_pull_part E S X p f i :
  U (gen (pull_sg E S X p f) i) = gen (pull_sg (U E) (U S) (U X) (U p) (U f)) i.
Proof.
  change (gen (Sg' (pull_sg E S X p f)) i = gen (pull_sg (U E) (U S) (U X) (U p) (U f)) i).
  now rewrite unfold_pull_sg.
Qed.

Lemma unfold_pull E S X p f : U (pull E S X p f) = pull (U E) (U S) (U X) (U p) (U f).
Proof. apply unfold_pull_part. Qed.

Lemma unfold_tensor A B : U (tensor A B) = tensor (U A) (U B).
Proof. unfold tensor, tensor_sg. cbn [unfold_tm]. f_equal. apply unfold_sig, Nat.le_0_l. Qed.

Lemma unfold_id_ob X : U (id_ob X) = id_ob (U X).
Proof. unfold id_ob. now rewrite unfold_gencoh. Qed.

Lemma unfold_thenm X Y Z f g : U (thenm X Y Z f g) = thenm (U X) (U Y) (U Z) (U f) (U g).
Proof.
  change (U (gencoh [star; star; star; maps [var 2] (var 0); maps [var 0] (var 1)]
    (maps [var 2] (var 1)) [Y; Z; X; f; g]) =
    gencoh [star; star; star; maps [var 2] (var 0); maps [var 0] (var 1)]
    (maps [var 2] (var 1)) [U Y; U Z; U X; U f; U g]).
  now rewrite unfold_gencoh.
Qed.
End Builders.
