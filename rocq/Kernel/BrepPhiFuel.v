From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith DesHeads GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Fuel Kernel.Brep Kernel.BrepFuel Kernel.Cones Kernel.BrepPhi.
Import ListNotations.

(* BREP at a general Φ is ranked (Kernel/Fuel.v). A leg, a β component and
   Λ on cells mention their earlier siblings, so their rank grows with the
   entry: leg j has rank 1 + j, β_j rank 3 + j, and Λ on cells, whose name
   carries n = len Θ, rank 2 + n. *)
Definition phi_rank (b : phi_name) : nat :=
  match g_kind b with
  | g_all => 0
  | g_lam => 1
  | g_leg => 1 + g_j b
  | g_lam_cell => 2 + g_j b
  | g_beta => 3 + g_j b
  end.

Section Ranks.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (phi : phi_name -> K) (rank : K -> nat).
Hypothesis phi_ranks : forall b, rank (phi b) = phi_rank b.
Local Notation eqbK := (eqb_const sig).

Local Notation tb := (tm_bound sig rank).
Local Notation yb := (ty_bound sig rank).
Local Notation cb := (ctx_bound sig rank).
Local Notation sb := (sub_bound sig rank).
Local Notation db := (data_bound sig rank).

Lemma pure_bound :
  (forall A, pure_ty A = true -> yb A = 0) /\ (forall t, pure_tm t = true -> tb t = 0) /\
  (forall G, pure_ctx G = true -> cb G = 0) /\ (forall s, pure_sub s = true -> sb s = 0).
Proof.
  apply syntax_ind; intros; cbn [pure_ty pure_tm pure_ctx pure_sub] in *;
    rewrite ?andb_true_iff in *; try discriminate; simpl ty_bound; simpl tm_bound; simpl ctx_bound;
    simpl sub_bound; try reflexivity; intuition auto; repeat match goal with H : _ = 0 |- _ => rewrite H end;
    reflexivity.
Qed.

Lemma pure_ty_bound A : pure_ty A = true -> yb A = 0. Proof. apply pure_bound. Qed.

Lemma lookup_pure (G : Ctx K) i A : pure_ctx G = true -> lookup G i = Some A -> pure_ty A = true.
Proof.
  induction G as [|G IH B]; [discriminate|]. cbn [pure_ctx lookup]. rewrite andb_true_iff.
  intros [pg pb]. destruct (Nat.eqb i (len G)); [now intros [= <-]|now apply IH].
Qed.

Lemma cone_entry_bound fs Θ j : pure_ctx (cone_ctx eqbK fs Θ) = true -> yb (cone_entry eqbK fs Θ j) = 0.
Proof.
  intros p. unfold cone_entry. destruct (lookup _ _) as [T|] eqn:found; [|reflexivity].
  exact (pure_ty_bound _ (lookup_pure _ _ _ p found)).
Qed.

Definition all_le n (ts : list (Tm K)) := Forall (fun t => tb t <= n) ts.

Lemma sub_of_list_le ts acc n : sb acc <= n -> all_le n ts -> sb (sub_of_list ts acc) <= n.
Proof.
  revert acc. induction ts as [|t ts IH]; intros acc small all; [exact small|].
  inversion all as [|? ? first rest]; subst. cbn [sub_of_list]. apply IH; [|exact rest].
  simpl sub_bound. lia.
Qed.

Lemma subs_of_le ts n : all_le n ts -> sb (subs_of ts) <= n.
Proof. intros. apply sub_of_list_le; [cbn; lia|assumption]. Qed.

Lemma sub_terms_le s n : sb s <= n -> all_le n (sub_terms s).
Proof.
  induction s as [|s IH t]; intros small; [constructor|]. cbn [sub_terms]. simpl sub_bound in small.
  apply Forall_app. split; [apply IH; lia|]. constructor; [lia|constructor].
Qed.

Lemma upto_le j f m n : (forall t, t < j -> tb (f t) <= n) -> all_le n (upto j f m).
Proof.
  intros each. unfold upto, all_le. apply Forall_forall. intros u inside.
  apply in_map_iff in inside as (t & <- & _). destruct (Nat.ltb t j) eqn:lt.
  - apply each. now apply Nat.ltb_lt.
  - cbn. lia.
Qed.

Lemma vars_le (f : nat -> nat) l n : all_le n (map (fun t => var (f t)) l).
Proof. unfold all_le. apply Forall_forall. intros u inside. apply in_map_iff in inside as (t & <- & _). cbn. lia. Qed.

Lemma app_le n a b : all_le n a -> all_le n b -> all_le n (a ++ b).
Proof. intros. now apply Forall_app. Qed.
Lemma cons_le n t ts : tb t <= n -> all_le n ts -> all_le n (t :: ts).
Proof. intros. now constructor. Qed.
Lemma nil_le n : all_le n []. Proof. constructor. Qed.
Lemma repeat_le n t k : tb t <= n -> all_le n (repeat t k).
Proof. intros. unfold all_le. apply Forall_forall. intros u inside. apply repeat_spec in inside. now subst. Qed.

Lemma subst_ty_le A s n : yb A <= n -> sb s <= n -> yb (subst_ty A s) <= n.
Proof. intros. pose proof (ty_subst_bound sig rank A s). lia. Qed.

Lemma phi_ext_from_le fs Θ θ' W D j fuel n : pure_ctx (cone_ctx eqbK fs Θ) = true ->
  cb D <= n -> sb θ' <= n -> tb W <= n -> cb (phi_ext_from eqbK fs Θ θ' W D j fuel) <= n.
Proof.
  intros pc. revert D j. induction fuel as [|fuel IH]; intros D j small th w; [exact small|].
  cbn [phi_ext_from]. apply IH; try assumption. simpl ctx_bound. apply Nat.max_lub; [exact small|].
  apply subst_ty_le; [rewrite cone_entry_bound by exact pc; lia|].
  unfold phi_sub. apply sub_of_list_le; [simpl sub_bound; lia|apply vars_le].
Qed.

Lemma beta_ext_from_le (cell : nat -> Ty K) m args D t fuel n :
  (forall t', t <= t' -> t' < t + fuel -> yb (cell t') = 0) ->
  (forall ups, all_le n ups -> sb (args ups) <= n) ->
  cb D <= n -> cb (beta_ext_from cell m args D t fuel) <= n.
Proof.
  intros zero each. revert D t zero. induction fuel as [|fuel IH]; intros D t zero small; [exact small|].
  cbn [beta_ext_from]. apply IH; [intros; apply zero; lia|]. simpl ctx_bound. apply Nat.max_lub; [exact small|].
  apply subst_ty_le; [rewrite zero by lia; lia|]. apply each, vars_le.
Qed.

Lemma sb_extend (s : Sub K) t : sb (sub_extend s t) = Nat.max (sb s) (tb t). Proof. reflexivity. Qed.

Lemma phi_le b ix s n : sb s <= n -> S (phi_rank b + db ix) <= n -> tb (former (phi b) ix s) <= n.
Proof. intros. simpl tm_bound. rewrite phi_ranks. lia. Qed.

Lemma pc_premise_bound fs Θ qs h n : hi_ok eqbK fs Θ qs = true -> In h (pc_premise eqbK fs Θ qs) ->
  premise_bound sig rank n h = 0.
Proof.
  unfold hi_ok, pc_premise. destruct (low_dim Θ); [intros _ H; exact (match H with end)|].
  cbv iota. rewrite !andb_true_iff. intros ok inside. destruct ok as [[[[_ _] C] s] _]. destruct inside as [<-|[]]. unfold premise_bound.
  rewrite (proj1 (proj2 (proj2 pure_bound)) _ C), (proj2 (proj2 (proj2 pure_bound)) _ s). reflexivity.
Qed.

Lemma table_premises_bound Θ fs h n : table_ok eqbK Θ fs = true -> In h (table_premises eqbK fs) ->
  premise_bound sig rank n h = 0.
Proof.
  unfold table_ok, table_premises, pure_fillers. rewrite !andb_true_iff, !forallb_forall. intros [[pure _] cones] inside.
  apply in_flat_map in inside as ([[Q B] P] & at_key & inside).
  specialize (pure _ at_key). specialize (cones _ at_key). cbn beta iota in pure, cones. rewrite !andb_true_iff in pure, cones.
  destruct pure as [qb p], cones as [cone type]. apply andb_true_iff in qb as [q b].
  assert (id0 : forall m, sb (id_sub_n K m) = 0) by (intros; apply id_sub_bound).
  assert (B0 : yb (subst_ty B (id_sub_n K (len Q))) = 0).
  { pose proof (ty_subst_bound sig rank B (id_sub_n K (len Q))) as le. rewrite (pure_ty_bound _ b), id0 in le. cbn in le. lia. }
  unfold entry_premises in inside. cbn [In] in inside.
  destruct inside as [<-|[<-|[<-|[]]]]; unfold premise_bound; simpl tm_bound;
    rewrite ?B0, ?id0, ?(pure_ty_bound _ b), ?(pure_ty_bound _ type), ?(proj1 (proj2 pure_bound) _ p),
      ?(proj1 (proj2 (proj2 pure_bound)) _ q), ?(proj1 (proj2 (proj2 pure_bound)) _ cone); reflexivity.
Qed.

Lemma t_cell_bound fs Θ qs t : t_pure eqbK fs Θ qs = true -> t < len Θ -> yb (t_cell eqbK fs Θ qs t) = 0.
Proof.
  unfold t_pure. rewrite forallb_forall. intros all below. apply pure_ty_bound, all, in_seq. lia.
Qed.
Lemma t_cell2_bound fs Θ qs t : t_pure2 eqbK fs Θ qs = true -> t < len Θ -> yb (t_cell2 eqbK fs Θ qs t) = 0.
Proof.
  unfold t_pure2. rewrite forallb_forall. intros all below. apply pure_ty_bound, all, in_seq. lia.
Qed.

Ltac bound :=
  repeat first
  [ assumption
  | match goal with |- Nat.max _ _ <= _ => apply Nat.max_lub end
  | match goal with |- yb (t_cell _ _ _ _ _) <= _ => rewrite t_cell_bound by (assumption || lia) end
  | match goal with |- yb (subst_ty _ _) <= _ => apply subst_ty_le end
  | apply subs_of_le
  | apply sub_of_list_le
  | apply app_le
  | apply cons_le
  | apply nil_le
  | apply repeat_le
  | apply vars_le
  | apply sub_terms_le
  | apply phi_le
  | match goal with |- yb (cone_entry _ _ _ _) <= _ => rewrite cone_entry_bound by assumption end
  | match goal with |- sb (phi_sub _ _ _ _) <= _ => unfold phi_sub end
  | match goal with |- all_le _ (upto _ _ _) => apply upto_le; intros end
  | match goal with |- context [phi_rank _] => cbn [phi_rank g_kind g_j] end
  | progress rewrite ?db_ctx, ?db_sub, ?db_tm, ?db_nil
  | match goal with |- tb (all_phi _ _ _ _ _ _ _ _) <= _ => unfold all_phi end
  | match goal with |- tb (leg_phi _ _ _ _ _ _ _ _ _) <= _ => unfold leg_phi end
  | match goal with |- cb (instantiate _ _ _ _) <= _ => eapply Nat.le_trans; [apply instantiate_bound|] end
  | match goal with |- cb (take _ _) <= _ => eapply Nat.le_trans; [apply take_bound|] end
  | match goal with |- sb (model _ _ _ _) <= _ => eapply Nat.le_trans; [apply model_bound|] end
  | match goal with |- sb (compose _ _ _) <= _ => eapply Nat.le_trans; [apply compose_bound|] end
  | match goal with |- sb (id_sub_n _ _) <= _ => rewrite id_sub_bound end
  | match goal with |- tb (var _) <= _ => apply var_le end
  | match goal with |- yb star <= _ => apply Nat.le_0_l end
  | match goal with |- yb (arr _ _ _) <= _ => rewrite yb_arr end
  | match goal with |- cb (extend _ _) <= _ => rewrite cb_extend end
  | match goal with |- sb (sub_extend _ _) <= _ => rewrite sb_extend end
  | lia ].

(* Splitting a premise list made of literal lists and pc_premise. *)
Ltac cases inside :=
  repeat match type of inside with
  | In _ (_ ++ _) => apply in_app_iff in inside; destruct inside as [inside|inside]
  | In _ (pc_premise _ _ _ _) =>
      rewrite (pc_premise_bound _ _ _ _ _ ltac:(eassumption) inside); apply Nat.le_0_l
  | In _ (_ :: _) => destruct inside as [<-|inside]
  | In _ [] => destruct inside
  end.

Theorem phi_ranked b ix r : phi_rule phi eqbK b ix = Some r ->
  forall h, In h (premises r) -> premise_bound sig rank ix h <= rank (phi b) + db ix.
Proof.
  rewrite phi_ranks. destruct b as [kind p q j]. unfold phi_rule. cbn [g_kind g_p g_q g_j].
  destruct kind; cbn [phi_rank g_kind g_j].
  - (* ∀ *)
    destruct ix as [|E ms [|Θ ns' [| | | |θ fsd]| | | ]| | | ]; try discriminate.
    destruct (read_fillers fsd) as [fs|]; [|discriminate].
    destruct (_ && _) eqn:ok; [|discriminate]. intros [= <-] h inside.
    apply andb_true_iff in ok as [ok _].
    unfold phi_decl in ok. rewrite !andb_true_iff in ok. destruct ok as [[[[[_ _] _] pΘ] pf] pc].
    cbn [plain_rule premises app In] in inside. rewrite ?db_ctx, ?db_sub, ?db_tm.
    destruct inside as [<-|[<-|[<-|[<-|inside]]]];
      [| | | |apply in_app_iff in inside as [inside|[<-|[]]];
        [rewrite (table_premises_bound _ _ _ _ pf inside); apply Nat.le_0_l|]]; unfold premise_bound; try lia.
    + apply phi_ext_from_le; [exact pc| | |]; bound.
    + bound.
  - (* legs *)
    destruct ix as [|E ms [|Θ ns' [| | | |θ fsd]| | | ]| | | ]; try discriminate.
    destruct (read_fillers fsd) as [fs|]; [|discriminate].
    destruct (_ && _) eqn:ok; [|discriminate]. intros [= <-] h inside.
    apply andb_true_iff in ok as [ok _]. apply andb_true_iff in ok as [ok _].
    unfold phi_decl in ok. rewrite !andb_true_iff in ok. destruct ok as [[[[[_ _] _] _] _] pc].
    cbn [plain_rule premises app In] in inside. rewrite ?db_ctx, ?db_sub, ?db_tm.
    destruct inside as [<-|[<-|[<-|[<-|[]]]]]; unfold premise_bound; try lia.
    + bound.
    + apply phi_ext_from_le; [exact pc| | |]; bound.
    + bound.
  - (* Λ *)
    destruct ix as [|P ns [|E ms [|Θ ns' [| | | |θ [| | | |v [| | |W [| | | |c fsd]|]]]| | |]| | |]| | |]; try discriminate.
    destruct (read_fillers fsd) as [fs|]; [|discriminate].
    destruct (_ && _) eqn:ok; [|discriminate]. intros [= <-] h inside.
    rewrite !andb_true_iff in ok.
    repeat match type of ok with _ /\ _ => let o := fresh "o" in destruct ok as [ok o] end.
    unfold phi_decl in ok. rewrite !andb_true_iff in ok. destruct ok as [[[[[_ _] _] _] _] pc].
    cbn [plain_rule premises app In] in inside. rewrite ?db_ctx, ?db_sub, ?db_tm.
    destruct inside as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; unfold premise_bound; try lia.
    all: try (apply phi_ext_from_le; [exact pc| | |]); bound.
  - (* Λ on cells *)
    destruct ix as [| | | |qsd [|P ns [|E ms [|Θ ns' [| | | |θ [| | | |v [| | |W [| | |f [| | |g [| | | |a fsd]|]|]|]]]| | |]| | |]| | |]]; try discriminate.
    destruct (read_fillers fsd) as [fs|]; [|discriminate].
    destruct (_ && _) eqn:ok; [|discriminate]. intros [= <-] h inside.
    rewrite !andb_true_iff in ok.
    repeat match type of ok with _ /\ _ => let o := fresh "o" in destruct ok as [ok o] end.
    unfold phi_decl in ok. rewrite !andb_true_iff in ok. destruct ok as [[[[[_ _] _] _] _] pc].
    cbn [plain_rule premises] in inside. rewrite ?db_ctx, ?db_sub, ?db_tm.
    apply Nat.eqb_eq in o. subst j.
    cases inside; unfold premise_bound; try lia; bound.
  - (* β *)
    destruct ix as [| | | |qsd [|P ns [|E ms [|Θ ns' [| | | |θ [| | | |v [| | |W [| | | |c fsd]|]]]| | |]| | |]| | |]]; try discriminate.
    destruct (read_fillers fsd) as [fs|]; [|discriminate].
    destruct (_ && _) eqn:ok; [|discriminate]. intros [= <-] h inside.
    rewrite !andb_true_iff in ok.
    repeat match type of ok with _ /\ _ => let o := fresh "o" in destruct ok as [ok o] end.
    unfold phi_decl in ok. rewrite !andb_true_iff in ok. destruct ok as [[[[[_ _] _] _] _] pc].
    cbn [plain_rule premises] in inside. rewrite ?db_ctx, ?db_sub, ?db_tm.
    repeat match goal with H : Nat.ltb _ _ = true |- _ => apply Nat.ltb_lt in H end.
    cases inside; unfold premise_bound; try lia; bound.
    unfold beta_ext. apply beta_ext_from_le; [intros; rewrite t_cell_bound by (assumption || lia); lia| |bound].
    intros ups small. unfold beta_args. bound.
Qed.
End Ranks.
