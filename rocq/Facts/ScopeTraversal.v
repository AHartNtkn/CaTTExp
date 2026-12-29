(* Scope under renaming and partial substitutions, including nested binders. *)
From CaTTExp.Kernel Require Import Syntax Scope.
From CaTTExp.Facts Require Import Substitution.

(* The same structural proof handles preservation and reflection. *)
Local Definition scope_bridge (backwards : bool) (P Q : Prop) :=
  if backwards then Q -> P else P -> Q.

Local Lemma scope_bridge_same backwards P : scope_bridge backwards P P.
Proof. destruct backwards; exact (fun p => p). Qed.

Local Lemma scope_bridge_and backwards P Q R S :
  scope_bridge backwards P R -> scope_bridge backwards Q S ->
  scope_bridge backwards (P /\ Q) (R /\ S).
Proof. destruct backwards; firstorder. Qed.

Section Traversal.
Context {V : Type} (at_var : V -> nat -> tm) (up : nat -> V -> V) (backwards : bool).

Local Definition scope_action (n m : nat) (f : V) :=
  forall i, scope_bridge backwards (i < n) (scoped_tm m (at_var f i)).
Context (under_binder : forall d n m f, scope_action n m f -> scope_action (d + n) (d + m) (up d f)).

Local Definition ty_transfer A := forall n m f, scope_action n m f ->
  scope_bridge backwards (scoped_ty n A) (scoped_ty m (tr_ty V at_var up f A)).
Local Definition tm_transfer t := forall n m f, scope_action n m f ->
  scope_bridge backwards (scoped_tm n t) (scoped_tm m (tr_tm V at_var up f t)).
Local Definition tel_transfer E := forall n m f, scope_action n m f ->
  scope_bridge backwards (scoped_tel n E) (scoped_tel m (tr_tel V at_var up f E)).
Local Definition sg_transfer P := forall n m f, scope_action n m f ->
  scope_bridge backwards (scoped_sg n P) (scoped_sg m (tr_sg V at_var up f P)).
Local Definition entry_transfer e := forall n m f, scope_action n m f ->
  scope_bridge backwards (scoped_entry n e) (scoped_entry m (tr_entry V at_var up f e)).
Local Definition value_transfer w := forall n m f, scope_action n m f ->
  scope_bridge backwards (scoped_value n w) (scoped_value m (tr_value V at_var up f w)).
Local Definition family_transfer F := forall n m f, scope_action n m f ->
  scope_bridge backwards (scoped_fam n F) (scoped_fam m (tr_fam V at_var up f F)).
Local Definition motive_transfer M := forall n m f, scope_action n m f ->
  scope_bridge backwards (scoped_motive n M) (scoped_motive m (tr_motive V at_var up f M)).
Local Definition motive_value_transfer w := forall n m f, scope_action n m f ->
  scope_bridge backwards (scoped_motive_value n w) (scoped_motive_value m (tr_motive_value V at_var up f w)).

Local Lemma scoped_list_transfer n m f ts :
  list_all tm tm_transfer ts -> scope_action n m f ->
  scope_bridge backwards (scoped_all (scoped_tm n) ts)
    (scoped_all (scoped_tm m) (map (tr_tm V at_var up f) ts)).
Proof.
  intros each action. induction each as [|t head ts tail IH]; cbn [map scoped_all].
  - apply scope_bridge_same.
  - apply scope_bridge_and; [now apply head|exact IH].
Qed.

Local Lemma scoped_faces_transfer n m f bs :
  list_all (tm * tm) (fun b => prod_all tm tm_transfer tm tm_transfer b) bs ->
  scope_action n m f ->
  scope_bridge backwards (scoped_faces scoped_tm n bs)
    (scoped_faces scoped_tm m (map (fun b => (tr_tm V at_var up f (fst b), tr_tm V at_var up f (snd b))) bs)).
Proof.
  intros each action. induction each as [|b [t left u right] bs tail IH]; cbn [scoped_faces scoped_all map fst snd].
  - apply scope_bridge_same.
  - apply scope_bridge_and; [apply scope_bridge_and; [now apply left|now apply right]|exact IH].
Qed.

Local Lemma scoped_entries_transfer n m f es :
  list_all entry entry_transfer es -> scope_action n m f ->
  scope_bridge backwards (scoped_bindings (total entry_size) scoped_entry n es)
    (scoped_sg m (tr_sg V at_var up f (Sg First es))).
Proof.
  intros each action. induction each as [|e head es tail IH]; [apply scope_bridge_same|].
  change (scope_bridge backwards
    (scoped_entry (total entry_size es + n) e /\ scoped_bindings (total entry_size) scoped_entry n es)
    (scoped_entry (total entry_size (entries (tr_sg V at_var up f (Sg First es))) + m)
       (tr_entry V at_var up (up (total entry_size es) f) e) /\
     scoped_sg m (tr_sg V at_var up f (Sg First es)))).
  pose proof (total_tr at_var up f es entry_size (entry_size_tr at_var up)) as width.
  change (total entry_size (entries (tr_sg V at_var up f (Sg First es))) = total entry_size es) in width.
  rewrite width.
  apply scope_bridge_and; [now apply head, under_binder|exact IH].
Qed.

Local Lemma traversal_scope :
  (forall A, ty_transfer A) /\ (forall t, tm_transfer t) /\ (forall E, tel_transfer E) /\
  (forall P, sg_transfer P) /\ (forall e, entry_transfer e) /\
  (forall w, value_transfer w) /\ (forall F, family_transfer F) /\
  (forall M, motive_transfer M) /\ (forall w, motive_value_transfer w).
Proof.
  apply syntax_ind;
    unfold ty_transfer, tm_transfer, tel_transfer, sg_transfer, entry_transfer, value_transfer, family_transfer,
      motive_transfer, motive_value_transfer;
    intros.
  all: try solve [apply scoped_entries_transfer; assumption].
  all: simpl.
  all: try lazymatch goal with
    | |- context [tel_size (motive_tel (tr_motive V at_var up ?env ?M))] => rewrite (motive_size_tr at_var up env M)
    | |- context [sg_size (tr_sg V at_var up ?env ?P) + sg_mor (tr_sg V at_var up ?env ?P)] =>
        rewrite (mor_telescope_size_tr at_var up env P)
    end.
  all: try solve [
    repeat (first [apply scope_bridge_same | apply scoped_list_transfer; [assumption | eauto using under_binder] |
      apply scoped_faces_transfer; assumption | apply scope_bridge_and |
      solve [eauto 4 using under_binder] ])].
Qed.
End Traversal.

Local Lemma ren_under_scope backwards d n m (f : nat -> nat) :
  scope_action (fun f i => var (f i)) backwards n m f ->
  scope_action (fun f i => var (f i)) backwards (d + n) (d + m) (up_ren d f).
Proof.
  intros action i. change (scope_bridge backwards (i < d + n) (up_ren d f i < d + m)).
  unfold up_ren. destruct (i <? d) eqn:before.
  - apply Nat.ltb_lt in before. destruct backwards; cbn [scope_bridge]; lia.
  - apply Nat.ltb_ge in before.
    specialize (action (i - d)).
    change (scope_bridge backwards (i - d < n) (f (i - d) < m)) in action.
    destruct backwards; cbn [scope_bridge] in *; intro bound.
    + assert (f (i - d) < m) by lia. specialize (action H). lia.
    + assert (i - d < n) by lia. specialize (action H). lia.
Qed.

Local Lemma renaming_scope backwards :
  (forall A, ty_transfer (fun f i => var (f i)) up_ren backwards A) /\
  (forall t, tm_transfer (fun f i => var (f i)) up_ren backwards t) /\
  (forall E, tel_transfer (fun f i => var (f i)) up_ren backwards E) /\
  (forall P, sg_transfer (fun f i => var (f i)) up_ren backwards P) /\
  (forall e, entry_transfer (fun f i => var (f i)) up_ren backwards e) /\
  (forall w, value_transfer (fun f i => var (f i)) up_ren backwards w) /\
  (forall F, family_transfer (fun f i => var (f i)) up_ren backwards F) /\
  (forall M, motive_transfer (fun f i => var (f i)) up_ren backwards M) /\
  (forall w, motive_value_transfer (fun f i => var (f i)) up_ren backwards w).
Proof. apply traversal_scope, ren_under_scope. Qed.

Lemma rename_ty_scope A n m f :
  (forall i, i < n -> f i < m) -> scoped_ty n A -> scoped_ty m (ren_ty f A).
Proof. exact (proj1 (renaming_scope false) A n m f). Qed.

Lemma rename_tm_scope t n m f :
  (forall i, i < n -> f i < m) -> scoped_tm n t -> scoped_tm m (ren f t).
Proof. exact (proj1 (proj2 (renaming_scope false)) t n m f). Qed.

Lemma rename_entry_scope e n m f :
  (forall i, i < n -> f i < m) -> scoped_entry n e ->
  scoped_entry m (tr_entry (nat -> nat) (fun f i => var (f i)) up_ren f e).
Proof.
  destruct (renaming_scope false) as (_ & _ & _ & _ & entry_scope & _).
  exact (entry_scope e n m f).
Qed.

Lemma rename_value_scope w n m f :
  (forall i, i < n -> f i < m) -> scoped_value n w ->
  scoped_value m (tr_value (nat -> nat) (fun f i => var (f i)) up_ren f w).
Proof.
  destruct (renaming_scope false) as (_ & _ & _ & _ & _ & value_scope & _).
  exact (value_scope w n m f).
Qed.

Lemma wk_ty_scope_iff A n d : scoped_ty (d + n) (wk_ty d A) <-> scoped_ty n A.
Proof.
  split.
  - apply (proj1 (renaming_scope true) A n (d + n) (Nat.add d)).
    intros i. change (d + i < d + n -> i < n). lia.
  - apply rename_ty_scope. intros i. lia.
Qed.

Lemma wk_tm_scope_iff t n d : scoped_tm (d + n) (wk d t) <-> scoped_tm n t.
Proof.
  split.
  - apply (proj1 (proj2 (renaming_scope true)) t n (d + n) (Nat.add d)).
    intros i. change (d + i < d + n -> i < n). lia.
  - apply rename_tm_scope. intros i. lia.
Qed.

Local Lemma sub_under_scope backwards d n m f :
  scope_action (fun f i => f i) backwards n m f ->
  scope_action (fun f i => f i) backwards (d + n) (d + m) (up_sub d f).
Proof.
  intros action i.
  change (scope_bridge backwards (i < d + n) (scoped_tm (d + m) (up_sub d f i))).
  unfold up_sub. destruct (i <? d) eqn:before.
  - apply Nat.ltb_lt in before. cbn [scoped_tm]. destruct backwards; cbn [scope_bridge]; lia.
  - apply Nat.ltb_ge in before. specialize (action (i - d)).
    destruct backwards; cbn [scope_bridge] in *; intro bound.
    + apply wk_tm_scope_iff in bound. specialize (action bound). lia.
    + apply wk_tm_scope_iff, action. lia.
Qed.

Local Lemma substitution_scope backwards :
  (forall A, ty_transfer (fun f i => f i) up_sub backwards A) /\
  (forall t, tm_transfer (fun f i => f i) up_sub backwards t) /\
  (forall E, tel_transfer (fun f i => f i) up_sub backwards E) /\
  (forall P, sg_transfer (fun f i => f i) up_sub backwards P) /\
  (forall e, entry_transfer (fun f i => f i) up_sub backwards e) /\
  (forall w, value_transfer (fun f i => f i) up_sub backwards w) /\
  (forall F, family_transfer (fun f i => f i) up_sub backwards F) /\
  (forall M, motive_transfer (fun f i => f i) up_sub backwards M) /\
  (forall w, motive_value_transfer (fun f i => f i) up_sub backwards w).
Proof. apply traversal_scope, sub_under_scope. Qed.

Lemma substitute_ty_scope A n m f :
  (forall i, i < n -> scoped_tm m (f i)) -> scoped_ty n A -> scoped_ty m (sub_ty f A).
Proof. exact (proj1 (substitution_scope false) A n m f). Qed.

Lemma substitute_tm_scope t n m f :
  (forall i, i < n -> scoped_tm m (f i)) -> scoped_tm n t -> scoped_tm m (sub f t).
Proof. exact (proj1 (proj2 (substitution_scope false)) t n m f). Qed.

Lemma substitute_ty_scope_reflect A n m f :
  (forall i, scoped_tm m (f i) -> i < n) -> scoped_ty m (sub_ty f A) -> scoped_ty n A.
Proof. exact (proj1 (substitution_scope true) A n m f). Qed.

Lemma substitute_tm_scope_reflect t n m f :
  (forall i, scoped_tm m (f i) -> i < n) -> scoped_tm m (sub f t) -> scoped_tm n t.
Proof. exact (proj1 (proj2 (substitution_scope true)) t n m f). Qed.

Lemma scoped_args_nth n s i :
  scoped_args n s -> i < length s -> scoped_tm n (at_ s i).
Proof.
  revert i. induction s as [|t s IH]; intros [|i] scope bound; cbn [length] in bound; try lia.
  - exact (proj1 scope).
  - apply IH; [exact (proj2 scope)|now apply Nat.succ_lt_mono].
Qed.

Lemma scoped_args_wk n k s :
  scoped_args n s -> scoped_args (k+n) (map (wk k) s).
Proof.
  induction s as [|t s IH]; [exact (fun scope => scope)|].
  intros [head tail]. split; [now apply wk_tm_scope_iff|now apply IH].
Qed.

Lemma scoped_args_skipn n k s : scoped_args n s -> scoped_args n (skipn k s).
Proof.
  revert s. induction k as [|k IH]; intros [|t s]; try exact (fun h => h).
  intros [_ tail]. now apply IH.
Qed.

Lemma scoped_sg_skipn n d k es :
  scoped_sg n (Sg d es) -> scoped_sg n (Sg d (skipn k es)).
Proof.
  revert es. induction k as [|k IH]; intros [|e es]; try exact (fun scoped => scoped).
  intros [_ tail]. now apply IH.
Qed.

Lemma partial_substitution_ty_scope n s A :
  scoped_args n s -> (scoped_ty n (A[^ s]) <-> scoped_ty (length s + n) A).
Proof.
  intro args. split.
  - apply substitute_ty_scope_reflect. intros i scope.
    destruct (Nat.lt_ge_cases i (length s)) as [inside|outside]; [lia|].
    unfold at_ in scope. rewrite nth_overflow in scope by exact outside.
    cbn [scoped_tm] in scope. lia.
  - apply substitute_ty_scope. intros i bound.
    destruct (Nat.lt_ge_cases i (length s)) as [inside|outside].
    + now apply scoped_args_nth.
    + unfold at_. rewrite nth_overflow by exact outside.
      cbn [scoped_tm]. lia.
Qed.

Lemma scoped_ctx_app n left right :
  scoped_ctx n (left ++ right) <->
  scoped_ctx (length right + n) left /\ scoped_ctx n right.
Proof.
  induction left as [|A left IH]; [cbn [app scoped_ctx scoped_bindings]; tauto|].
  change (scoped_ty (length (left ++ right) + n) A /\ scoped_ctx n (left ++ right) <->
    (scoped_ty (length left + (length right + n)) A /\ scoped_ctx (length right + n) left) /\
    scoped_ctx n right).
  rewrite length_app, <- Nat.add_assoc, IH. tauto.
Qed.

Lemma scoped_ctx_lookup n Γ i A :
  scoped_ctx n Γ -> nth_error Γ i = Some A -> scoped_ty (length Γ - S i + n) A.
Proof.
  revert i. induction Γ as [|B Γ IH]; intros [|i] scope lookup; try discriminate.
  - change (Some B = Some A) in lookup. injection lookup as <-.
    replace (length (B :: Γ) - 1) with (length Γ) by (cbn [length]; lia).
    exact (proj1 scope).
  - destruct scope as [_ tail]. exact (IH i tail lookup).
Qed.

Lemma scoped_all_iff_Forall {A} (P : A -> Prop) xs :
  scoped_all P xs <-> Forall P xs.
Proof. induction xs; cbn [scoped_all]; [split; constructor|now rewrite Forall_cons_iff, IHxs]. Qed.
