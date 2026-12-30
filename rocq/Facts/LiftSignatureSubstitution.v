(* The recursive identity list and indexed morphism types. *)
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import LiftComponentSubstitution PlacesAmbientSyntax
  RuleWidths ScopeTraversal SourceSubstitution Substitution.
From Stdlib Require Import Lia.

Definition signature_cut_atoms_substitution f es : Prop :=
  forall before e tail j, es = before ++ e :: tail ->
    e <> carrier -> mor_size e <= 2 -> j < mor_size e ->
    cut_atom_substitution f tail e j.

Local Lemma tail_cut_atoms_substitution f e es :
  signature_cut_atoms_substitution f (e :: es) -> signature_cut_atoms_substitution f es.
Proof.
  intros checked before a tail j shape. apply (checked (e :: before) a tail j).
  cbn [app]. now f_equal.
Qed.

Local Lemma placed_tail m e es {bz} :
  all_entries m [] [] bz (e :: es) -> all_entries m [] [] bz es.
Proof. intros checked. now inversion checked. Qed.

Local Lemma substitute_entries_mor_size f es :
  total mor_size (substitute_entries f es) = total mor_size es.
Proof. exact (substituted_signature_mor_size f (Sg First es)). Qed.

Local Lemma one_fold_substitution f d e es σ :
  let es' := substitute_entries f es in
  let e' := sub_entry (up_sub (total entry_size es) f) e in
  (forall j ones, j < mor_size e -> length ones = total mor_size es + j ->
    sub f (one_comp d es e j σ ones) =
    one_comp d es' e' j (sub_args f σ) (sub_args f ones)) ->
  forall count start ones, start + count <= mor_size e -> length ones = total mor_size es + start ->
  sub_args f (fold_left (fun xs j => one_comp d es e j σ xs :: xs) (seq start count) ones) =
  fold_left (fun xs j => one_comp d es' e' j (sub_args f σ) xs :: xs) (seq start count) (sub_args f ones).
Proof.
  intros es' e' component count. induction count as [|count IH].
  - reflexivity.
  - intros start ones within width. cbn [seq fold_left].
    rewrite <- (component start ones) by lia.
    change (sub f (one_comp d es e start σ ones) :: sub_args f ones) with
      (sub_args f (one_comp d es e start σ ones :: ones)).
    apply IH; [lia|]. cbn [length]. lia.
Qed.

Theorem one_mor_placed_substitution f m d es σ {bz} :
  all_entries m [] [] bz es ->
  signature_cut_atoms_substitution f es -> length σ = total entry_size es ->
  sub_args f (one_mor d es σ) =
  one_mor d (substitute_entries f es) (sub_args f σ).
Proof.
  revert σ. induction es as [|e es IH]; intros σ checked atoms σ_width.
  - reflexivity.
  - pose proof (placed_tail m e es checked) as tail.
    pose proof (tail_cut_atoms_substitution f e es atoms) as tail_atoms.
    assert (tail_width : length (skipn (entry_size e) σ) = total entry_size es).
    { rewrite length_skipn, σ_width. cbn [total]. lia. }
    pose proof (IH _ tail tail_atoms tail_width) as renamed_tail.
    rewrite substitute_entries_cons. cbn [one_mor].
    rewrite sub_entry_size, sub_entry_mor_size, skipn_sub_args, <- renamed_tail.
    apply one_fold_substitution.
    + intros j ones index width. apply (placed_one_component_substitution f m d es e j σ ones (bz := bz));
        try assumption.
      intros noncarrier ordinary. exact (atoms [] e es j eq_refl noncarrier ordinary index).
    + lia.
    + rewrite one_mor_length. lia.
Qed.

Theorem mor_ty_placed_substitution f m d es i σ τ h ones {bz} :
  all_entries m [] [] bz es ->
  signature_cut_atoms_substitution f es -> i < total mor_size es ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length h = i -> length ones = total mor_size es ->
  sub_ty f (mor_ty d es i σ τ h ones) =
  mor_ty d (substitute_entries f es) i (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones).
Proof.
  revert i σ τ h ones.
  induction es as [|e es IH]; intros i σ τ h ones checked atoms
    index σ_width τ_width h_width ones_width.
  - reflexivity.
  - rewrite substitute_entries_cons. cbn [mor_ty].
    rewrite substitute_entries_mor_size. destruct (total mor_size es <=? i) eqn:position.
    + apply Nat.leb_le in position. rewrite sub_entry_mor_size, skipn_sub_args.
      apply (placed_component_substitution f m d es e _ σ τ h _ (bz := bz)); try assumption.
      * cbn [total] in index. lia.
      * intros noncarrier ordinary. apply (atoms [] e es _ eq_refl noncarrier ordinary). cbn [total] in index. lia.
      * lia.
      * rewrite length_skipn, ones_width. cbn [total] in index |- *. lia.
    + apply Nat.leb_gt in position. rewrite sub_entry_size, sub_entry_mor_size, !skipn_sub_args.
      apply IH.
      * exact (placed_tail m e es checked).
      * exact (tail_cut_atoms_substitution f e es atoms).
      * exact position.
      * rewrite length_skipn, σ_width. cbn [total]. lia.
      * rewrite length_skipn, τ_width. cbn [total]. lia.
      * exact h_width.
      * rewrite length_skipn, ones_width. cbn [total]. lia.
Qed.

Theorem one_mor_checked_substitution n f m d es σ {bz} :
  all_entries m [] [] bz es -> scoped_sg n (Sg d es) -> scoped_ctx n (sg_ctx es) ->
  signature_cut_atoms_substitution f es -> length σ = total entry_size es ->
  sub_args f (one_mor d es σ) =
  one_mor d (substitute_entries f es) (sub_args f σ).
Proof.
  intros. eapply one_mor_placed_substitution; eassumption.
Qed.

Theorem mor_ty_checked_substitution n f m d es i σ τ h ones {bz} :
  all_entries m [] [] bz es -> scoped_sg n (Sg d es) -> scoped_ctx n (sg_ctx es) ->
  signature_cut_atoms_substitution f es -> i < total mor_size es ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length h = i -> length ones = total mor_size es ->
  sub_ty f (mor_ty d es i σ τ h ones) =
  mor_ty d (substitute_entries f es) i (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones).
Proof.
  intros. eapply mor_ty_placed_substitution; eassumption.
Qed.
