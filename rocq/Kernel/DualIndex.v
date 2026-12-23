From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Duality GrayMarks Kernel.Rules Kernel.Brep Kernel.Full Kernel.Sub Kernel.Dual.
Import ListNotations.

(* The index condition [index_args] of Kernel/Dual.v for FULL's heads. *)
Section Common.
Context (sig : Signature).
Local Notation K := (constants sig).

Lemma result_judged p A ms R ps dc lift ix :
  Forall (premise_args sig ix) (premises (plain_rule p A ms R ps dc lift)) -> coh_args_ty R.
Proof.
  cbn [premises plain_rule]. rewrite Forall_app. intros [_ last]. inversion last as [|h l here]. exact here.
Qed.

Lemma cell_judged ix P ns W U (bnds : Sub K) m :
  Forall (premise_args sig ix) (cell_premises P ns W U bnds m) ->
  forall i, i < m + m -> coh_args_tm (sub_lookup K bnds i).
Proof.
  induction m as [|m IH]; intros all i bound; [lia|].
  cbn [cell_premises] in all. rewrite Forall_app, !Forall_cons_iff in all.
  destruct all as (prefix & [here _] & [there _] & _). cbn [premise_args] in here, there.
  destruct (Nat.lt_ge_cases i (m + m)) as [low|high]; [exact (IH prefix i low)|].
  assert (i = m + m \/ i = S (m + m)) as [->| ->] by lia; assumption.
Qed.

Lemma lookups_args (s : Sub K) : (forall i, i < sub_len K s -> coh_args_tm (sub_lookup K s i)) -> coh_args_sub s.
Proof.
  induction s as [|s IH t]; intros each; [exact I|]. cbn [coh_args_sub]. split.
  - apply IH. intros i bound. specialize (each i). cbn [sub_len sub_lookup] in each.
    rewrite (proj2 (Nat.eqb_neq i (sub_len K s)) ltac:(lia)) in each. apply each. lia.
  - specialize (each (sub_len K s)). cbn [sub_len sub_lookup] in each. rewrite Nat.eqb_refl in each. apply each. lia.
Qed.

End Common.

Ltac index_case all found :=
  repeat match type of found with
  | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate
  end;
  injection found as <-; split; try (eapply result_judged; exact all);
  cbn [premises plain_rule app] in all; repeat rewrite ?Forall_app, ?Forall_cons_iff in all;
  cbn [premise_args item] in all;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat match goal with H : forall t, Some ?a = Some t -> _ |- _ => specialize (H a eq_refl) end;
  cbn [coh_args_data coh_args_tm coh_args_ctx coh_args_ty coh_args_sub full_at iota_at at_head full_ix over_ix
       sub_head sub_ix sub_over forall_at leg_at] in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat split; try assumption;
  repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?] end;
  try match goal with
  | E : Nat.eqb (sub_len _ ?b) _ = true, C : Forall _ (cell_premises _ _ _ _ ?b _) |- coh_args_sub ?b =>
      apply Nat.eqb_eq in E;
      apply lookups_args; intros i bound; rewrite E in bound; eapply cell_judged; [exact C|exact bound]
  end.

Section FullIndex.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (full : full_name -> K) (is_top : Tm K -> bool).

Lemma full_index n ix r : full_rule full is_top n ix = Some r ->
  Forall (premise_args sig ix) (premises r) -> coh_args_data ix /\ coh_args_ty (result r).
Proof. intros found all. unfold full_rule in found. index_case all found. Qed.

End FullIndex.

Section SubIndex.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (sub : sub_name -> K) (is_top : Tm K -> bool).

Lemma sub_index n ix r : sub_rule sub is_top n ix = Some r ->
  Forall (premise_args sig ix) (premises r) -> coh_args_data ix /\ coh_args_ty (result r).
Proof. intros found all. unfold sub_rule in found. index_case all found. Qed.
End SubIndex.

Section BrepIndex.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (brep : brep_name -> K) (eqk : K -> K -> bool).

(* The index of a generic model's operation occurs in the operation's source. *)
Lemma fix_judged P q v E ms d W c T : fix_parts brep P q v E ms d = Some (W, c, T) ->
  coh_args_tm W -> coh_args_ctx E /\ coh_args_sub v.
Proof.
  unfold fix_parts. destruct (negb _); [discriminate|].
  destruct (lookup E d) as [[|[] [| | |] [| | |]]|]; try discriminate. destruct (_ && _); [|discriminate].
  intros [= <- _ _]. cbn [forall_at coh_args_tm coh_args_data]. tauto.
Qed.

Lemma brep_index n ix r : brep_rule brep eqk n ix = Some r ->
  Forall (premise_args sig ix) (premises r) -> coh_args_data ix /\ coh_args_ty (result r).
Proof. intros found all. unfold brep_rule in found. index_case all found; eapply fix_judged; eassumption. Qed.
End BrepIndex.

(* For a table, the condition at its heads follows from the condition at its
   rules, so the three lemmas above give it for any table whose rules are
   FULL's, SUB's or BREP's. *)
Lemma index_args_of (sig : Signature) (kit : Worlds.formers (constants sig)) :
  (forall k ix r, Worlds.rule_of kit k ix = Some r ->
     Forall (premise_args sig ix) (premises r) -> coh_args_data ix /\ coh_args_ty (result r)) ->
  forall k ix r, head (Worlds.rule_of kit) k ix = Some r ->
     Forall (premise_args sig ix) (premises r) -> coh_args_data ix /\ coh_args_ty (result r).
Proof. intros at_rules k ix r found. exact (at_rules k ix r (head_rule _ k ix r found)). Qed.
