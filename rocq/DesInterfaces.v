From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst DerivedWithBase GraySupport GrayMarks
  DesArity DesHeads DesIdentity DesComposition Kernel.Rules Kernel.Marks Kernel.Typing.
Import ListNotations.

(* (DES) as formers. The arity is a disk with its top cell marked inv, and there
   are no other premises. A side condition reads an application through that cell. *)
Definition des_rule {K} (des : des_name -> K) (p : des_name) : rule K :=
  {| parameters := 0; premises := []; arity := des_arity p; arity_marks := des_parameters p;
     result := des_result des p; declared := des_verdict p; is_lift := false;
     shape := Some (var (des_top p)) |}.

(* The interfaces are well typed in every kernel that has these formers. *)
Section Interfaces.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (rule_of : K -> Data K -> option (rule K)) (des : des_name -> K).
Hypothesis has_des : forall p, head rule_of (des p) d_nil = Some (des_rule des p).
Local Notation des_ctx := (ok_ctx sig rule_of).
Local Notation des_ty := (ok_ty sig rule_of).
Local Notation des_tm := (ok_tm sig rule_of).
Local Notation des_sub ms G s D := (ok_sub sig rule_of ms G s D []).
Local Notation des_side := (kernel_side rule_of).
Local Notation apply_des := (apply_des des).
Local Notation des_result := (des_result des).
Local Notation des_extend := (ok_extend sig rule_of).
Local Notation des_arr := (ok_arr sig rule_of).
Local Notation des_var := (ok_var sig rule_of).
Local Notation des_coh := (ok_coh sig rule_of).
Local Notation identity := (@identity K).
Local Notation composition := (@composition K).

Definition des_nil ms G (w : des_ctx ms G) : des_sub ms G sub_empty empty :=
  ok_nil sig rule_of ms G [] w eq_refl.
Definition des_cons ms G s D t A (ds : des_sub ms G s D) (dt : des_tm ms G t (subst_ty A s)) :
  des_sub ms G (sub_extend s t) (extend D A) := ok_snoc sig rule_of ms G s D t A [] ds dt eq_refl.

(* Requiring a mark only adds its test. *)
Lemma add_required ms G s D ns : des_sub ms G s D ->
  satisfies_marks sig rule_of ms G s ns = true -> ok_sub sig rule_of ms G s D ns.
Proof. intros d marked. inversion d; subst; now constructor. Qed.

Lemma des_apply ms G p s : des_sub ms G s (des_arity p) ->
  satisfies_marks sig rule_of ms G s (des_parameters p) = true ->
  des_tm ms G (apply_des p s) (subst_ty (des_result p) s).
Proof.
  intros args marked.
  exact (ok_former sig rule_of ms G (des p) d_nil (des_rule des p) s (has_des p)
    (add_required ms G s _ _ args marked) (no_premise sig rule_of _ _ _)).
Qed.

(* Disks and composition contexts contain only variables, so their shape is themselves. *)
Lemma shape_disk_ty n : shape_ty rule_of (disk_ty n) = Some (disk_ty n).
Proof. induction n; [reflexivity|]. cbn [disk_ty shape_ty shape_tm]. now rewrite IHn. Qed.

Lemma shape_disk n : shape_ctx rule_of (disk n) = Some (disk n).
Proof. induction n; [reflexivity|]. cbn [disk shape_ctx]. now rewrite IHn, !shape_disk_ty. Qed.

Lemma shape_composition_context n :
  shape_ctx rule_of (composition_context n) = Some (composition_context n).
Proof.
  unfold composition_context. cbn [shape_ctx shape_ty shape_tm].
  now rewrite shape_disk, shape_disk_ty.
Qed.

Theorem des_side_identity n : des_side (disk n) (disk_ty n) (var (n+n)) (var (n+n)) = true.
Proof.
  unfold kernel_side, coherence_case, operation_case, shape_side.
  rewrite shape_disk, shape_disk_ty. apply disk_identity_side.
Qed.

Theorem des_side_composition n :
  des_side (composition_context n) (disk_ty n) (var (n+n)) (var (3+(n+n))) = true.
Proof.
  unfold kernel_side, coherence_case, operation_case, shape_side.
  rewrite shape_composition_context, shape_disk_ty. apply composition_gray_side.
Qed.

Inductive variables_ty (G : Ctx K) : Ty K -> Type :=
| variable_star : variables_ty G star
| variable_arr : forall A i j, lookup G i = Some A -> lookup G j = Some A ->
    variables_ty G (arr A (var i) (var j)).

Lemma variable_type_check ms G A :
  des_ctx ms G -> variables_ty G A -> des_ty ms G A.
Proof.
  intros wf [|B i j found_i found_j].
  - now constructor.
  - apply des_arr; now apply des_var.
Qed.

Lemma variables_weakening G A B :
  variables_ty G A -> variables_ty (extend G B) A.
Proof. destruct 1; constructor; now apply lookup_extend. Qed.

Lemma disk_arrow_variables n :
  variables_ty (extend (disk n) (disk_ty n)) (disk_ty (S n)).
Proof.
  cbn [disk_ty]. apply variable_arr.
  - apply lookup_extend, disk_top_lookup.
  - rewrite <- (disk_len (K:=K) n). apply last_lookup.
Qed.

Lemma disk_variables n : variables_ty (disk n) (disk_ty n).
Proof.
  destruct n as [|n]; [constructor|].
  destruct (disk_arrow_variables n) as [|B i j found_i found_j].
  - constructor.
  - cbn [disk]. apply variable_arr; now apply lookup_extend.
Qed.

Lemma des_disk_context ms n : des_ctx ms (disk n).
Proof.
  induction n as [|n IH].
  - apply des_extend; [constructor|repeat constructor].
  - cbn [disk]. apply des_extend.
    + apply des_extend; [exact IH|now apply variable_type_check, disk_variables].
    + apply variable_type_check; [|apply disk_arrow_variables].
      apply des_extend; [exact IH|now apply variable_type_check, disk_variables].
Qed.

Definition disk_prefix n : Ctx K :=
  match n with 0 => empty | S m => extend (disk m) (disk_ty m) end.

Lemma disk_from_prefix n : extend (disk_prefix n) (disk_ty n) = disk n.
Proof. now destruct n. Qed.

Lemma disk_prefix_len n : len (disk_prefix n) = n + n.
Proof. pose proof (f_equal (@len K) (disk_from_prefix n)) as size. rewrite disk_len in size. simpl in size. lia. Qed.

Lemma disk_prefix_wf ms n : des_ctx ms (disk_prefix n).
Proof.
  destruct n as [|n]; [constructor|]. cbn [disk_prefix].
  apply des_extend; [apply des_disk_context|apply variable_type_check; [apply des_disk_context|apply disk_variables]].
Qed.

Lemma des_id_prefix ms G D :
  des_ctx ms G -> des_ctx ms D ->
  (forall i A, lookup D i = Some A -> lookup G i = Some A) ->
  des_sub ms G (id_sub K D) D.
Proof.
  intros ctx. induction D as [|D IH A]; intros derivation found.
  - exact (des_nil ms G ctx).
  - change (des_sub ms G (sub_extend (id_sub K D) (var (len D))) (extend D A)).
    apply des_cons.
    + apply IH.
      * now inversion derivation.
      * intros i B lookup_i. apply found. now apply lookup_extend.
    + unfold id_sub. rewrite (proj1 (subst_identity (len D)) A).
      exact (des_var ms G (len D) A ctx (found _ _ (last_lookup D A))).
Qed.

Lemma des_disk_boundary_sub ms n :
  des_sub ms (disk (S n)) (id_sub_n K (n+n)) (disk_prefix n).
Proof.
  rewrite <- disk_prefix_len. apply des_id_prefix.
  - apply des_disk_context.
  - apply disk_prefix_wf.
  - intros i A found. cbn [disk]. apply lookup_extend, lookup_extend.
    rewrite <- disk_from_prefix. now apply lookup_extend.
Qed.

Lemma des_disk_top_mark n :
  satisfies_marks sig rule_of [(2+(n+n), inv)] (disk (S n)) (id_sub K (disk (S n)))
    [(2+(n+n), inv)] = true.
Proof.
  unfold satisfies_marks, id_sub. cbn [forallb].
  rewrite id_sub_len, lookup_id_sub, disk_len, andb_true_r. apply andb_true_iff. split.
  - apply Nat.ltb_lt. lia.
  - cbn [satisfies_mark kernel_judge judge jinv]. apply orb_true_iff. left.
    apply has_mark_at. exists inv. now split; [left|].
Qed.

Theorem des_inverse_typed n :
  let ms := [(2+(n+n), inv)] in
  let D := disk (S n) in
  (des_tm ms D (apply_des (Build_des_name left_inverse n) (id_sub K D)) (inverse_result n) *
   des_tm ms D (apply_des (Build_des_name right_inverse n) (id_sub K D)) (inverse_result n))%type.
Proof.
  intros ms D. split.
  - rewrite <- (proj1 (subst_identity (len D)) (inverse_result n)).
    apply des_apply; [|apply des_disk_top_mark].
    apply des_id_prefix; [apply des_disk_context|apply des_disk_context|exact (fun _ _ h => h)].
  - rewrite <- (proj1 (subst_identity (len D)) (inverse_result n)).
    apply des_apply; [|apply des_disk_top_mark].
    apply des_id_prefix; [apply des_disk_context|apply des_disk_context|exact (fun _ _ h => h)].
Qed.

Lemma des_lookup_snoc (s : Sub K) t :
  sub_lookup K (sub_extend s t) (sub_len K s) = t.
Proof. cbn [sub_lookup]. now rewrite Nat.eqb_refl. Qed.

Lemma des_lookup_snoc_earlier (s : Sub K) t i :
  i < sub_len K s -> sub_lookup K (sub_extend s t) i = sub_lookup K s i.
Proof.
  intros earlier. cbn [sub_lookup].
  destruct (Nat.eqb i (sub_len K s)) eqn:eqi; [apply Nat.eqb_eq in eqi; lia|reflexivity].
Qed.

Lemma disk_type_substituted n (args : Sub K) :
  (forall i, i < n + n -> sub_lookup K args i = var i) ->
  subst_ty (disk_ty n) args = disk_ty n.
Proof.
  intros prefix. induction n as [|n IH]; [reflexivity|].
  cbn [disk_ty subst_ty subst_tm].
  rewrite IH by (intros i below; apply prefix; lia).
  now rewrite !prefix by lia.
Qed.

Lemma composition_context_typed ms n : des_ctx ms (composition_context n).
Proof.
  unfold composition_context. apply des_extend.
  - apply des_extend; [apply des_disk_context|].
    apply variable_type_check; [apply des_disk_context|].
    cbn [disk]. apply variables_weakening, variables_weakening, disk_variables.
  - apply variable_type_check.
    + apply des_extend; [apply des_disk_context|].
      apply variable_type_check; [apply des_disk_context|].
      cbn [disk]. apply variables_weakening, variables_weakening, disk_variables.
    + apply variable_arr.
      * cbn [disk]. apply lookup_extend, lookup_extend.
        rewrite <- (disk_len (K:=K) n). apply last_lookup.
      * replace (3+(n+n)) with (len (disk (K:=K) (S n))) by (rewrite disk_len; lia).
        apply last_lookup.
Qed.

Lemma prefix_with_one n G f :
  sub_len K G = n + n ->
  (forall i, i < n+n -> sub_lookup K G i = var i) ->
  forall i, i < n+n -> sub_lookup K (sub_extend G f) i = var i.
Proof. intros size unchanged i below. rewrite des_lookup_snoc_earlier; [now apply unchanged|lia]. Qed.

Lemma base_disk_cell ms G (t : Tm K) n :
  des_sub ms G (id_sub_n K (n+n)) (disk_prefix n) ->
  des_tm ms G t (disk_ty n) ->
  des_sub ms G (sub_extend (id_sub_n K (n+n)) t) (disk n).
Proof.
  intros prefix typed. rewrite <- disk_from_prefix. apply des_cons; [exact prefix|].
  rewrite (proj1 (subst_identity (n+n)) (disk_ty n)). exact typed.
Qed.

Lemma des_identity_typed n ms G bd f :
  des_ctx [] (disk n) ->
  des_side (disk n) (disk_ty n) (var (n+n)) (var (n+n)) = true ->
  (forall i, i < n+n -> sub_lookup K bd i = var i) ->
  sub_len K bd = n+n ->
  des_sub ms G (sub_extend bd f) (disk n) ->
  des_tm ms G (identity n bd f) (arr (disk_ty n) f f).
Proof.
  intros ctx side prefix size args.
  assert (closed_type : des_ty [] (disk n) (arr (disk_ty n) (var (n+n)) (var (n+n)))).
  { apply des_arr; apply des_var; [exact ctx|apply disk_top_lookup|exact ctx|apply disk_top_lookup]. }
  pose proof (des_coh ms G (disk n) (disk_ty n) (var (n+n)) (var (n+n)) (sub_extend bd f)
    (disk_pasting n) ctx closed_type side args) as typed.
  cbn [subst_ty subst_tm] in typed.
  rewrite (disk_type_substituted n _ (prefix_with_one n bd f size prefix)) in typed.
  assert (argument : sub_lookup K (sub_extend bd f) (n+n) = f).
  { rewrite <- size. apply des_lookup_snoc. }
  now rewrite argument in typed.
Qed.

Lemma composition_context_prefix n :
  composition_context n =
  extend (extend (extend (extend (extend (disk_prefix n) (disk_ty n)) (disk_ty n))
    (arr (disk_ty n) (var (n+n)) (var (S (n+n))))) (disk_ty n))
    (arr (disk_ty n) (var (S (n+n))) (var (3+(n+n)))).
Proof. unfold composition_context. cbn [disk disk_ty]. now rewrite disk_from_prefix. Qed.

Local Ltac prefix_types :=
  match goal with
  | size : sub_len _ ?bd = ?n + ?n,
    same : forall i, i < ?n + ?n -> sub_lookup _ ?bd i = var i |- _ =>
    repeat (rewrite disk_type_substituted by
      (intros i below; repeat rewrite des_lookup_snoc_earlier by (cbn [sub_len]; lia); exact (same i below)));
    cbn [subst_tm sub_lookup sub_len];
    rewrite ?size;
    repeat match goal with
      | |- context [Nat.eqb ?a ?b] =>
          first [let e := fresh "same_index" in
                 assert (e : Nat.eqb a b = true) by (apply Nat.eqb_eq; lia); rewrite e; clear e
                |let e := fresh "different_index" in
                 assert (e : Nat.eqb a b = false) by (apply Nat.eqb_neq; lia); rewrite e; clear e]
      end
  end.

Lemma des_composition_arguments n ms G bd p q a v b :
  sub_len K bd = n+n ->
  (forall i, i < n+n -> sub_lookup K bd i = var i) ->
  des_sub ms G bd (disk_prefix n) ->
  des_tm ms G p (disk_ty n) -> des_tm ms G q (disk_ty n) -> des_tm ms G v (disk_ty n) ->
  des_tm ms G a (arr (disk_ty n) p q) ->
  des_tm ms G b (arr (disk_ty n) q v) ->
  des_sub ms G (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend bd p) q) a) v) b)
    (composition_context n).
Proof.
  intros size same prefix p_typed q_typed v_typed a_typed b_typed.
  rewrite composition_context_prefix.
  apply des_cons.
  - apply des_cons.
    + apply des_cons.
      * apply des_cons.
        -- apply des_cons; [exact prefix|prefix_types; exact p_typed].
        -- prefix_types. exact q_typed.
      * cbn [subst_ty]. prefix_types. exact a_typed.
    + prefix_types. exact v_typed.
  - cbn [subst_ty]. prefix_types. exact b_typed.
Qed.

Lemma composition_target_lookup n :
  lookup (composition_context (K:=K) n) (3+(n+n)) = Some (disk_ty n).
Proof.
  unfold composition_context. apply lookup_extend.
  replace (3+(n+n)) with (len (disk (K:=K) (S n))) by (rewrite disk_len; lia).
  apply last_lookup.
Qed.

Lemma composition_source_lookup n :
  lookup (composition_context (K:=K) n) (n+n) = Some (disk_ty n).
Proof. unfold composition_context. cbn [disk]. repeat apply lookup_extend. apply disk_top_lookup. Qed.

Lemma des_composition_typed n ms G bd p q a v b :
  des_side (composition_context n) (disk_ty n) (var (n+n)) (var (3+(n+n))) = true ->
  sub_len K bd = n+n ->
  (forall i, i < n+n -> sub_lookup K bd i = var i) ->
  des_sub ms G bd (disk_prefix n) ->
  des_tm ms G p (disk_ty n) -> des_tm ms G q (disk_ty n) -> des_tm ms G v (disk_ty n) ->
  des_tm ms G a (arr (disk_ty n) p q) ->
  des_tm ms G b (arr (disk_ty n) q v) ->
  des_tm ms G (composition n bd p q a v b) (arr (disk_ty n) p v).
Proof.
  intros side size same prefix p_typed q_typed v_typed a_typed b_typed.
  pose proof (composition_context_typed [] n) as ctx.
  assert (head_ty : des_ty [] (composition_context n)
    (arr (disk_ty n) (var (n+n)) (var (3+(n+n))))).
  { apply des_arr; apply des_var; [exact ctx|apply composition_source_lookup|exact ctx|apply composition_target_lookup]. }
  pose proof (des_coh ms G (composition_context n) (disk_ty n) (var (n+n)) (var (3+(n+n)))
    (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend bd p) q) a) v) b)
    (composition_pasting n) ctx head_ty side
    (des_composition_arguments n ms G bd p q a v b size same prefix p_typed q_typed v_typed a_typed b_typed))
    as typed.
  match type of typed with
  | des_tm _ _ _ ?A => enough (A = arr (disk_ty n) p v) as equal by (now rewrite <- equal)
  end.
  cbn [subst_ty]. prefix_types. reflexivity.
Qed.

Lemma des_disk_cell_arguments ms n :
  (des_tm ms (disk (S n)) (var (n+n)) (disk_ty n) *
   des_tm ms (disk (S n)) (var (S (n+n))) (disk_ty n) *
   des_tm ms (disk (S n)) (var (2+(n+n))) (disk_ty (S n)))%type.
Proof.
  assert (ctx : des_ctx ms (disk (S n))) by apply des_disk_context.
  repeat split; apply des_var; try exact ctx.
  - cbn [disk]. apply lookup_extend, lookup_extend, disk_top_lookup.
  - cbn [disk]. apply lookup_extend. rewrite <- (disk_len (K:=K) n). apply last_lookup.
  - replace (2+(n+n)) with (S n+S n) by lia. apply disk_top_lookup.
Qed.

Theorem des_interfaces_wf name :
  des_ty [(des_top name, inv)] (des_arity name) (des_result name).
Proof.
  destruct name as [kind n].
  set (ms := [(2+(n+n), inv)]).
  set (D := disk (K:=K) (S n)).
  set (base_args := id_sub_n K (n+n)).
  assert (same : forall i, i < n+n -> sub_lookup K base_args i = var i)
    by (intros i _; apply lookup_id_sub).
  assert (len_base : sub_len K base_args = n+n) by apply id_sub_len.
  pose proof (des_disk_boundary_sub ms n) as base_typed.
  destruct (des_disk_cell_arguments ms n) as [[type_f type_g] type_alpha].
  destruct (des_inverse_typed n) as [linv rinv].
  assert (all_args : id_sub K D = id_sub_n K (3+(n+n))).
  { unfold id_sub, D. rewrite disk_len. f_equal. lia. }
  destruct kind.
  - change (des_ty ms D (arr (disk_ty n) (var (S (n+n))) (var (n+n)))).
    exact (des_arr ms D _ _ _ type_g type_f).
  - change (des_ty ms D (arr (disk_ty n) (var (S (n+n))) (var (n+n)))).
    exact (des_arr ms D _ _ _ type_g type_f).
  - change (des_ty ms D (arr (arr (disk_ty n) (var (S (n+n))) (var (S (n+n))))
    (composition n base_args (var (S (n+n))) (var (n+n))
      (apply_des (Build_des_name left_inverse n) (id_sub_n K (3+(n+n))))
      (var (S (n+n))) (var (2+(n+n))))
    (identity n base_args (var (S (n+n)))))).
    rewrite <- all_args. apply des_arr.
    + exact (des_composition_typed n ms D base_args _ _ _ _ _
        (des_side_composition n) len_base same base_typed type_g type_f type_g linv type_alpha).
    + exact (des_identity_typed n ms D base_args _ (des_disk_context [] n)
        (des_side_identity n) same len_base (base_disk_cell ms D _ n base_typed type_g)).
  - change (des_ty ms D (arr (arr (disk_ty n) (var (n+n)) (var (n+n)))
    (composition n base_args (var (n+n)) (var (S (n+n))) (var (2+(n+n)))
      (var (n+n))
      (apply_des (Build_des_name right_inverse n) (id_sub_n K (3+(n+n)))))
    (identity n base_args (var (n+n))))).
    rewrite <- all_args. apply des_arr.
    + exact (des_composition_typed n ms D base_args _ _ _ _ _
        (des_side_composition n) len_base same base_typed type_f type_g type_f type_alpha rinv).
    + exact (des_identity_typed n ms D base_args _ (des_disk_context [] n)
        (des_side_identity n) same len_base (base_disk_cell ms D _ n base_typed type_f)).
Qed.

End Interfaces.
