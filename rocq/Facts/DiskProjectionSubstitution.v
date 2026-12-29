(* The disk constructors and their displayed projections under ambient substitution. *)
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import SourceSubstitution ConeSubstitution PasteSubstitution
  InverseResidualSubstitution PostcompositionSubstitution.
From Stdlib Require Import Lia.

Local Fixpoint disk_level_type j : ty :=
  match j with
  | 0 => maps [] (var 0)
  | S j => cell To 0 (disk_level_type j) (var (2 * j + 1)) (var (2 * j + 2))
  end.

Local Lemma renamed_disk_level_scope j n ρ :
  (forall i, ρ i < n) -> scoped_ty n (ren_ty ρ (disk_level_type j)).
Proof.
  intros local. induction j; cbn [disk_level_type ren_ty tr_ty tr_tm scoped_ty scoped_tm scoped_all];
    repeat split; auto.
Qed.

Local Definition disk_record_step es e :=
  record es (lower_entry (total entry_size es) e) :: es.

Local Lemma disk_recorded_fields_scope fields acc :
  Forall (fun e => exists j, e = op_ (disk_level_type j)) fields ->
  0 < total entry_size acc -> scoped_sg 0 (Sg First acc) ->
  scoped_sg 0 (Sg First (fold_left disk_record_step fields acc)).
Proof.
  intros fields_ok. revert acc.
  induction fields_ok as [|e fields [j ->] fields_ok IH]; intros acc width scope; [exact scope|].
  cbn [fold_left]. apply IH.
  - change (0 < 1 + total entry_size acc). lia.
  - change (scoped_ty (total entry_size acc + 0)
      (lower_ty (total entry_size acc) (disk_level_type j)) /\ scoped_sg 0 (Sg First acc)).
    rewrite Nat.add_0_r. split; [|exact scope].
    unfold lower_ty. apply renamed_disk_level_scope. intro i. lia.
Qed.

Local Lemma disk_template_scope k :
  scoped_sg 0 (Sg First (fold_left disk_record_step
    (carrier :: flat_map (fun j => [op_ (disk_level_type j); op_ (disk_level_type j)]) (seq 0 k)
      ++ [op_ (disk_level_type k)]) [])).
Proof.
  change (scoped_sg 0 (Sg First (fold_left disk_record_step
    (flat_map (fun j => [op_ (disk_level_type j); op_ (disk_level_type j)]) (seq 0 k)
      ++ [op_ (disk_level_type k)]) [carrier]))).
  apply disk_recorded_fields_scope; [|exact (Nat.lt_0_succ _) | exact (conj I I)].
  apply Forall_app. split.
  - apply Forall_forall. intros e present. apply in_flat_map in present as [j [_ member]].
    exists j. cbn [In] in member. intuition congruence.
  - constructor; [now exists k|constructor].
Qed.

Theorem disk_substitution f k : sub f (disk k) = disk k.
Proof.
  set (P := Sg First (fold_left disk_record_step
    (carrier :: flat_map (fun j => [op_ (disk_level_type j); op_ (disk_level_type j)]) (seq 0 k)
      ++ [op_ (disk_level_type k)]) [])).
  change (sub f ((gen P 0)[! []]) = (gen P 0)[! sub_args f []]).
  apply subst_scoped_macro. exact (disk_template_scope k).
Qed.

Local Lemma tensor_signature_shape A B :
  tensor_sg A B = Sg First [field (maps [wk 1 A; wk 1 B] (var 0)) [None; None]; carrier].
Proof. reflexivity. Qed.

Lemma tensor_signature_substitution f A B :
  sub_sg f (tensor_sg A B) = tensor_sg (sub f A) (sub f B).
Proof.
  rewrite !tensor_signature_shape. cbn [sub_sg tr_sg tr_entry tr_ty total entry_size map]. fold sub.
  now rewrite !sub_wk_ambient.
Qed.

Lemma tensor_object_substitution f A B :
  sub f (tensor A B) = tensor (sub f A) (sub f B).
Proof. unfold tensor. cbn [sub tr_tm]. fold sub_sg. now rewrite tensor_signature_substitution. Qed.

Local Lemma discard_lift_substitution f left A :
  sub f (lft point_sg [res left A A [] (id_ob A) 0; resid left A A] 0) =
    lft point_sg [res left (sub f A) (sub f A) [] (id_ob (sub f A)) 0;
      resid left (sub f A) (sub f A)] 0.
Proof.
  change (lft point_sg [res left (sub f A) (sub f A) [] (sub f (id_ob A)) 0; sub f (resid left A A)] 0 =
    lft point_sg [res left (sub f A) (sub f A) [] (id_ob (sub f A)) 0;
      resid left (sub f A) (sub f A)] 0).
  now rewrite subst_identity, residual_object_substitution.
Qed.

Local Lemma discard_substitution f left A B :
  sub f (discard left A B) = discard left (sub f A) (sub f B).
Proof.
  unfold discard.
  rewrite residual_evaluation_substitution, !subst_thenm, discard_lift_substitution,
    residual_object_substitution.
  reflexivity.
Qed.

Lemma with_disk_substitution f flip S_ k :
  sub f (with_disk flip S_ k) = with_disk flip (sub f S_) k.
Proof. destruct flip; cbn [with_disk]; now rewrite tensor_object_substitution, disk_substitution. Qed.

Lemma on_disk_substitution f flip S_ k :
  sub_args f (on_disk flip S_ k) = on_disk flip (sub f S_) k.
Proof. destruct flip; cbn [on_disk sub_args map]; now rewrite disk_substitution. Qed.

Lemma list_proj_substitution f flip S_ k C q :
  sub f (list_proj flip S_ k C q) = list_proj flip (sub f S_) k (sub f C) (sub f q).
Proof.
  unfold list_proj.
  set (H := Hom (Some (on_disk flip S_ k, S_)) 0 []).
  set (t := if flip then proj2 (disk k) S_ else proj1 S_ (disk k)).
  change (sub f (term (postc (Cel H t) C q)) =
    term (postc (map_cel (on_disk flip (sub f S_) k) (sub f S_)
      (if flip then proj2 (disk k) (sub f S_) else proj1 (sub f S_) (disk k))) (sub f C) (sub f q))).
  assert (based : base_of H <> None) by (unfold H; discriminate).
  pose proof (f_equal term (postc_substitution f H t C q based)) as same.
  cbn [sub_cel term] in same. rewrite same.
  assert (shape : sub_hom f H = Hom (Some (on_disk flip (sub f S_) k, sub f S_)) 0 []).
  { change (Hom (Some (sub_args f (on_disk flip S_ k), sub f S_)) 0 [] =
      Hom (Some (on_disk flip (sub f S_) k, sub f S_)) 0 []).
    now rewrite on_disk_substitution. }
  rewrite shape. unfold t. destruct flip.
  all: unfold proj1 || unfold proj2.
  all: now rewrite discard_substitution, disk_substitution.
Qed.

Lemma disk_proj_substitution f flip S_ k C q :
  sub f (disk_proj flip S_ k C q) = disk_proj flip (sub f S_) k (sub f C) (sub f q).
Proof.
  unfold disk_proj. cbn [sub tr_tm map]. fold sub sub_sg.
  rewrite list_proj_substitution. destruct flip;
    now rewrite tensor_signature_substitution, disk_substitution.
Qed.
