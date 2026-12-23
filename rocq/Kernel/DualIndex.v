From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Subst DerivedWithBase Pasting Duality PasteDual GrayMarks DesArity DesHeads DesInterfaces
  Kernel.Rules Kernel.Brep Kernel.Cones Kernel.BrepPhi Kernel.Full Kernel.Sub Kernel.Ind Kernel.SlotCoh Kernel.Dual.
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

Section IndIndex.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (ind : ind_name -> K).

Lemma disk_args n : coh_args_ty (disk_ty (K:=K) n).
Proof. induction n; cbn [disk_ty coh_args_ty coh_args_tm]; tauto. Qed.
Lemma boundary_args (B : Ty K) : coh_args_ty B -> coh_args_sub (boundary B).
Proof. induction B as [|B IH t u]; cbn [boundary coh_args_ty coh_args_sub]; tauto. Qed.
Lemma boundary_size (B : Ty K) : sub_len K (boundary B) = dim K B + dim K B.
Proof. induction B as [|B IH t u]; cbn [boundary sub_len dim]; lia. Qed.

Lemma ind_index n ix r : ind_rule ind n ix = Some r ->
  Forall (premise_args sig ix) (premises r) -> coh_args_data ix /\ coh_args_ty (result r).
Proof.
  intros found all. unfold ind_rule in found. index_case all found.
  all: try exact (args_id sig _); try exact (inhabits (disk_pasting _)); try apply disk_args; try (now apply boundary_args).
  all: try (cbn [sub_len]; rewrite disk_len, boundary_size; lia).
Qed.
End IndIndex.

Section SlotIndex.
Context (sig : Signature).
Local Notation K := (constants sig).

Lemma slot_index view ix r : slot_rule view ix = Some r ->
  Forall (premise_args sig ix) (premises r) -> coh_args_data ix /\ coh_args_ty (result r).
Proof. intros found all. unfold slot_rule in found. index_case all found. Qed.
End SlotIndex.

(* BREP at a cone target. The pieces of a diagram are judged by the premises of
   the former ∀, which every other head's premises contain. *)
Section PhiIndex.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (phi : phi_name -> K).
Local Notation eqbK := (eqb_const sig).
Local Notation judged ix := (Forall (premise_args sig ix)).

Lemma args_of_list (ts : list (Tm K)) acc : coh_args_sub (sub_of_list ts acc) -> Forall coh_args_tm ts /\ coh_args_sub acc.
Proof.
  revert acc. induction ts as [|t ts IH]; intros acc args; [now split|]. cbn [sub_of_list] in args.
  destruct (IH _ args) as [rest [here t_args]]. split; [now constructor|exact here].
Qed.
Lemma args_of_terms (s : Sub K) : Forall coh_args_tm (sub_terms s) -> coh_args_sub s.
Proof.
  induction s as [|s IH t]; intros args; [exact I|]. cbn [sub_terms] in args. apply Forall_app in args as [here last].
  inversion last. now split; [apply IH|].
Qed.
Lemma args_of_terms_over (s acc : Sub K) : coh_args_sub (sub_of_list (sub_terms s) acc) -> coh_args_sub s.
Proof. intros args. apply args_of_terms. exact (proj1 (args_of_list _ _ args)). Qed.

(* The diagram's context is a part of its cone's. *)
Lemma cone_part fs (Q : Ctx K) : coh_args_ctx (cone_ctx eqbK fs Q) -> coh_args_ctx Q.
Proof.
  unfold cone_ctx. set (n := len Q).
  assert (go : forall l C i, coh_args_ctx (fst (fold_left (fun '(C, i) T => (extend C (p_ty eqbK fs C n i T), S i)) l (C, i))) ->
    coh_args_ctx C).
  { induction l as [|T l IH]; intros C i args; [exact args|]. cbn [fold_left] in args. exact (proj1 (IH _ _ args)). }
  intros args. exact (proj1 (go _ _ _ args)).
Qed.

(* Every piece of the table of fillers is judged by the table's premises. *)
Fixpoint table_judged whole fs ix (d : Data K) {struct d} : read_fillers d = Some fs ->
  judged ix (flat_map (entry_premises eqbK whole) fs) -> coh_args_data d.
Proof.
  destruct d as [|Q ms d|A d|t d|s d]; cbn [read_fillers]; try discriminate; [intros; exact I|].
  destruct d as [|Q' ms' d'|B d'|t' d'|s' d']; try discriminate.
  destruct d' as [|Q'' ms'' d''|B'' d''|P d''|s'' d'']; try discriminate.
  destruct (read_fillers d'') as [rest|] eqn:read; [|discriminate]. cbn [option_map]. intros [= <-] all.
  cbn [flat_map] in all. apply Forall_app in all as [here all]. unfold entry_premises in here.
  inversion here as [|? ? key here1]; subst. inversion here1 as [|? ? cone here2]; subst. inversion here2 as [|? ? filler _]; subst.
  cbn [premise_args] in key, cone, filler. destruct key as [(_ & B_args & _) _].
  exact (conj (cone_part _ _ cone) (conj B_args (conj (proj1 filler) (table_judged whole rest ix d'' read all)))).
Qed.

(* Every boundary correction occurs in the precomposite cone. *)
Lemma list_size (G : Ctx K) : length (ctx_list G) = len G.
Proof. induction G as [|H IH A]; [reflexivity|]. cbn [ctx_list len]. rewrite length_app, IH. cbn. lia. Qed.

Lemma list_lookup (G : Ctx K) t : t < len G -> lookup G t = Some (nth t (ctx_list G) star).
Proof.
  induction G as [|G IH A]; cbn [len lookup ctx_list]; [lia|]. intros bound.
  destruct (Nat.eqb_spec t (len G)) as [->|off].
  - rewrite app_nth2; rewrite list_size; [|lia]. now rewrite Nat.sub_diag.
  - rewrite app_nth1 by (rewrite list_size; lia). apply IH. lia.
Qed.
Lemma nth_selected {A} (p : A -> bool) d l k : k < length (filter p l) ->
  exists t, t < length l /\ p (nth t l d) = true /\ length (filter p (firstn t l)) = k.
Proof.
  revert k. induction l as [|a l IH]; intros k; cbn [filter length]; [lia|].
  destruct (p a) eqn:here.
  - destruct k as [|k]; cbn [length].
    + intros _. exists 0. cbn. repeat split; [lia|exact here].
    + intros bound. destruct (IH k ltac:(lia)) as (t & b & sel & count). exists (S t).
      cbn [nth firstn filter]. rewrite here. cbn [length]. repeat split; [lia|exact sel|now rewrite count].
  - intros bound. destruct (IH k bound) as (t & b & sel & count). exists (S t).
    cbn [nth firstn filter length]. rewrite here. repeat split; [lia|exact sel|exact count].
Qed.

Definition positive_entry (A : Ty K) := match A with star => false | _ => true end.
Lemma precomp_terms_all C n f Ts i qs : length qs = length (filter positive_entry Ts) ->
  Forall coh_args_tm (precomp_terms C n f Ts i qs) -> Forall coh_args_tm qs.
Proof.
  revert i qs. induction Ts as [|T Ts IH]; intros i qs size all.
  - destruct qs; [constructor|discriminate].
  - destruct T as [|A s t]; cbn [precomp_terms filter positive_entry] in *.
    + inversion all as [|? ? _ rest]; subst. exact (IH (S i) qs size rest).
    + destruct qs as [|q qs]; [discriminate|]. injection size as size. inversion all as [|? ? here rest]; subst.
      constructor; [exact here|exact (IH (S i) qs size rest)].
Qed.

Lemma corrections_judged fs Θ (qsd : Sub K) ix : hi_ok eqbK fs Θ (sub_terms qsd) = true ->
  judged ix (pc_premise eqbK fs Θ (sub_terms qsd)) -> coh_args_sub qsd.
Proof.
  intros ok all. apply args_of_terms. unfold hi_ok, pc_premise in *. destruct (low_dim Θ).
  - apply Nat.eqb_eq in ok. destruct (sub_terms qsd); [constructor|discriminate].
  - rewrite !andb_true_iff in ok. destruct ok as [[[[_ size] _] _] _]. apply Nat.eqb_eq in size.
    set (qs := sub_terms qsd) in *. inversion all as [|? ? cone _]; subst. cbn [premise_args] in cone.
    unfold precomp_sub in cone.
    assert (same : forall ts acc, fold_left (@sub_extend K) ts acc = sub_of_list ts acc)
      by (induction ts; intros; [reflexivity|cbn; auto]).
    rewrite same in cone. apply args_of_list in cone as [cone _].
    apply precomp_terms_all in cone.
    2:{ unfold pc_list. rewrite length_map.
        assert (count : forall l d, (forall t, t < length l -> lookup Θ (d + t) = Some (nth t l star)) ->
          length (filter (fun t => match lookup Θ t with Some (arr _ _ _) => true | _ => false end) (seq d (length l))) =
          length (filter positive_entry l)).
        { induction l as [|T l IH]; intros d at_l; [reflexivity|]. cbn [length seq filter].
          pose proof (at_l 0 ltac:(cbn; lia)) as first. rewrite Nat.add_0_r in first. cbn [nth] in first. rewrite first.
          assert (rest : forall t, t < length l -> lookup Θ (S d + t) = Some (nth t l star)).
          { intros t b. specialize (at_l (S t) ltac:(cbn; lia)). cbn [nth] in at_l. rewrite <- at_l. f_equal. lia. }
          destruct T; cbn [positive_entry length]; now rewrite (IH _ rest). }
        rewrite <- (count (ctx_list Θ) 0), list_size; [reflexivity|]. intros t b. apply list_lookup. now rewrite <- list_size. }
    apply Forall_forall. intros q inside. destruct (In_nth _ _ (var 0) inside) as (k & bound & <-).
    rewrite size in bound. destruct (nth_selected is_hi star _ _ bound) as (t & b & hi & count).
    rewrite list_size in b. pose proof (list_lookup Θ t b) as at_t.
    rewrite Forall_forall in cone. specialize (cone (pc_comp eqbK fs Θ qs t)).
    unfold pc_comp in cone. rewrite at_t in cone. unfold hi_index in cone. rewrite count in cone.
    destruct (nth t (ctx_list Θ) star) as [|[|A a a'] s u] eqn:entry; try discriminate hi.
    apply cone. unfold pc_list. apply in_map_iff. exists t. split.
    + unfold pc_comp. rewrite at_t. unfold hi_index. now rewrite count.
    + apply filter_In. split; [apply in_seq; lia|now rewrite at_t].
Qed.

Theorem phi_index n ix r : phi_rule phi eqbK n ix = Some r ->
  Forall (premise_args sig ix) (premises r) -> coh_args_data ix /\ coh_args_ty (result r).
Proof.
  intros found all. unfold phi_rule in found. index_case all found.
  - (* ∀: the table of fillers is judged by its own premises *)
    eapply table_judged; eassumption.
  - (* the legs: ∀ is a premise, and holds the rest of the index *)
    match goal with H : coh_args_tm (all_phi _ _ _ _ _ _ _ _ _) |- _ => apply H end.
  - match goal with H : coh_args_tm (all_phi _ _ _ _ _ _ _ _ _) |- _ => apply H end.
  - match goal with H : coh_args_tm (all_phi _ _ _ _ _ _ _ _ _) |- _ => apply H end.
  - (* Λ: the cone *) eapply args_of_terms_over; eassumption.
  - (* Λ on cells: the corrections, then the cells *)
    eapply corrections_judged; eassumption.
  - eapply args_of_terms_over; eassumption.
  - (* β: the corrections *) eapply corrections_judged; eassumption.
Qed.
End PhiIndex.

(* For a table, the condition at its heads follows from the condition at its
   rules, so the lemmas above give it for any table whose rules are theirs. *)
Lemma index_args_of (sig : Signature) (kit : Worlds.formers (constants sig)) :
  (forall k ix r, Worlds.rule_of kit k ix = Some r ->
     Forall (premise_args sig ix) (premises r) -> coh_args_data ix /\ coh_args_ty (result r)) ->
  forall k ix r, head (Worlds.rule_of kit) k ix = Some r ->
     Forall (premise_args sig ix) (premises r) -> coh_args_data ix /\ coh_args_ty (result r).
Proof. intros at_rules k ix r found. exact (at_rules k ix r (head_rule _ k ix r found)). Qed.
