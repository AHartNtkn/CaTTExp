(* Contract the equality suffix of a unary output-posting template. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionIdentity DirectedUnaryPostPasting EqualityLadderContraction
  PastingRenaming ReflexivityEquality ReflexivityTemplate UnaryPostWhiskSyntax.
Import ListNotations.
Local Abbreviation post_ladder := DirectedUnaryPostPasting.post_ladder.

Local Lemma unary_post_equality_suffix_layout W X g fs eqs :
  Forall (fun f : kind * tm * tm => fst (fst f) = Eq) eqs ->
  let H := Hom (Some ([W],X)) g fs in
  let A := unary_post_generic_type H in
  let tail := tel_ctx (unary_post_generic_levels H) in
  unary_post_generic_type (Hom (Some ([W],X)) g (fs ++ eqs)) =
    equality_ladder_type (length eqs) g A /\
  post_ladder W X g (fs ++ eqs) = equality_ladder_context (length eqs) g A tail.
Proof.
  induction eqs as [|[[kind x] y] eqs IH] using rev_ind.
  - intros _. rewrite app_nil_r. split; [reflexivity|].
    unfold post_ladder,unary_post_generic_context,unary_post_generic_type.
    rewrite tel_ctx_app. reflexivity.
  - intros all. apply Forall_app in all as [short one].
    pose proof (Forall_inv one) as kind_eq. cbn in kind_eq. subst kind.
    cbv zeta. rewrite app_assoc, length_app.
    replace (length eqs + length [(Eq,x,y)]) with (S (length eqs)) by (cbn [length]; lia).
    unfold post_ladder at 1.
    change (Hom (Some ([W],X)) g ((fs ++ eqs) ++ [(Eq,x,y)])) with
      (with_face (Hom (Some ([W],X)) g (fs ++ eqs)) Eq x y).
    rewrite unary_post_generic_type_snoc, unary_post_generic_context_snoc.
    destruct (IH short) as [front context].
    unfold post_ladder in context. cbv zeta in front,context. now rewrite front,context.
Qed.

Local Lemma unary_post_disk_contraction_maximal W X g fs :
  let D := tyat (post_ladder W X g fs) in
  forall i, contraction_dimension (D i) <= contraction_dimension (D 0).
Proof.
  intros D i. set (d := length fs).
  destruct (DirectedUnaryPostPasting.post_ladder_declarations W X g fs)
    as (disk & post & target & middle & source).
  cbv zeta in disk,post,target,middle,source. fold D d in disk,post,target,middle,source.
  assert (positive : forall A, base_of (view A) <> None -> contraction_dimension A = S (levels A)).
  { induction A; cbn [view base_of contraction_dimension levels]; intuition. }
  destruct (disk 0 ltac:(lia)) as (base & _ & _ & degree & _).
  rewrite (positive (D 0) ltac:(rewrite base; discriminate)), (Logic.proj2 degree eq_refl).
  destruct (Nat.le_gt_cases i (2*d)) as [inside|outside].
  - destruct (disk i ltac:(lia)) as (i_base & _ & i_degree & _).
    rewrite positive by (rewrite i_base; discriminate). lia.
  - destruct (Nat.lt_ge_cases i (5+2*d)) as [remaining|past].
    + assert (cases : i = 2*d+1 \/ i = 2*d+2 \/ i = 2*d+3 \/ i = 2*d+4) by lia.
      destruct cases as [equal|[equal|[equal|equal]]]; subst i; rewrite ?post,?target,?middle,?source;
        cbn [contraction_dimension]; lia.
    + unfold D,tyat.
      assert (missing : nth_error (post_ladder W X g fs) i = None).
      { apply nth_error_None. rewrite DirectedUnaryPostPasting.post_ladder_width. exact past. }
      rewrite missing. cbn [contraction_dimension]. lia.
Qed.

Lemma mixed_unary_post_generic_contraction W X g fs eqs :
  g <= 1 ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = Eq) eqs ->
  let C := post_ladder W X g fs in let E := post_ladder W X g (fs ++ eqs) in
  let removed := 2 * length eqs in
  exists finish, ct E finish /\
    rest finish = seq removed (length C) /\
    (forall i, removed <= i -> kappa finish i = var i) /\
    (eqs <> [] -> kappa finish 1 = kappa finish 2) /\
    forall i, i < length C -> now E finish (removed+i) = wk_ty removed (tyat C i).
Proof.
  intros gap directed inverse C E removed.
  set (H := Hom (Some ([W],X)) g fs).
  set (A := unary_post_generic_type H).
  set (D := tel_ctx (unary_post_generic_levels H)).
  assert (ctx : C = A :: D).
  { unfold C,post_ladder,unary_post_generic_context,A,D,unary_post_generic_type.
    now rewrite tel_ctx_app. }
  destruct (unary_post_equality_suffix_layout W X g fs eqs inverse) as [_ shape].
  change (E = equality_ladder_context (length eqs) g A D) in shape.
  destruct (equality_ladder_contract (length eqs) g A D [] var
    ltac:(intros i; rewrite <- ctx; apply unary_post_disk_contraction_maximal)
    ltac:(reflexivity)) as (finish & run & names & fixed & ends_equal).
  cbv zeta in run,names,fixed,ends_equal.
  cbn [app length Nat.add] in run,names,fixed,ends_equal.
  rewrite <- shape in run.
  change (rest finish = seq removed (length (A :: D))) in names.
  rewrite <- ctx in names. fold removed in fixed.
  assert (split_context : exists head, length head = removed /\ E = head ++ C).
  { rewrite shape, ctx. unfold removed. generalize (length eqs). intro n.
    induction n as [|n [head [width layout]]].
    - exists []. now split.
    - exists (equality_ladder_type (S n) g A :: wk_ty 1 (equality_ladder_type n g A) :: head).
      split; [cbn [length]; lia|]. cbn [equality_ladder_context]. now rewrite layout. }
  assert (lookup : forall i, now E finish (removed+i) = wk_ty removed (tyat C i)).
  { intro i. destruct split_context as [head [width layout]].
    rewrite layout, <- width.
    replace finish with (State (kappa finish) (rest finish)) at 1 by now destruct finish.
    rewrite reflexivity_now_fixed by (rewrite width; exact fixed).
    apply reflexivity_prefix_lookup. }
  destruct (directed_post_template_pieces W X g fs gap directed) as [uncontracted _].
  cbv zeta in uncontracted. fold C in uncontracted.
  exists finish. split.
  - split.
    + split; [exact run|]. intros i member.
      rewrite names in member. apply in_seq in member.
      replace i with (removed + (i-removed)) by lia. rewrite lookup.
      pose proof (Logic.proj2 (Logic.proj1 uncontracted) (i-removed)
        ltac:(apply in_seq; lia)) as not_eq.
      unfold now in not_eq. cbn [kappa] in not_eq.
      rewrite Substitution.sub_ty_identity in not_eq by (intro j; reflexivity).
      destruct (tyat C (i-removed)) as [|Xs Z|[|] h T l r]; cbn [is_eq wk_ty ren_ty tr_ty] in *; tauto.
    + assert (pasted : pasting (tyat C) (seq 0 (length C))).
      { eapply ContractionIdentity.pasting_lookup; [|exact (Logic.proj2 uncontracted)].
        intros. unfold now. apply Substitution.sub_ty_identity. intro j; reflexivity. }
      assert (seq_shift : forall n start offset,
        map (Nat.add offset) (seq start n) = seq (offset+start) n).
      { induction n as [|n IH]; intros; [reflexivity|].
        cbn [seq map]. rewrite IH. now replace (offset + S start) with (S (offset+start)) by lia. }
      rewrite names.
      replace (seq removed (length C)) with (map (Nat.add removed) (seq 0 (length C)))
        by now rewrite seq_shift,Nat.add_0_r.
      eapply pasting_rename_on; [exact pasted|].
      intros. apply lookup.
  - split; [exact names|]. split; [exact fixed|]. split.
    + intro positive. apply ends_equal. destruct eqs; [contradiction|discriminate].
    + intros. apply lookup.
Qed.
