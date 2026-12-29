(* Assemble the substitution action on a signature context from its entry parts. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import RuleWidths SourceSubstitution StructureSourceSubstitution Substitution.

Lemma sub_ctx_app f T U :
  sub_ctx f (T ++ U) = sub_ctx (up_sub (length U) f) T ++ sub_ctx f U.
Proof.
  induction T as [|A T IH]; [reflexivity|].
  cbn [app sub_ctx]. rewrite IH, length_app. f_equal.
  apply sub_ty_agree_globally. intros i. symmetry. apply up_sub_nested.
Qed.

Local Lemma sub_ctx_numbered_parts f A n :
  sub_ctx f (map A (rev (seq 0 n))) =
  map (fun j => sub_ty (up_sub j f) (A j)) (rev (seq 0 n)).
Proof.
  induction n as [|n IH]; [reflexivity|].
  rewrite seq_S, rev_app_distr. cbn [rev app map sub_ctx].
  rewrite length_map, length_rev, length_seq, IH. reflexivity.
Qed.

Definition entry_parts_substitution f d e es : Prop :=
  let k := total entry_size es in
  let es' := entries (sub_sg f (Sg d es)) in
  forall j, j < entry_size e ->
    part_ty es' (sub_entry (up_sub k f) e) j =
    sub_ty (up_sub j (up_sub k f)) (part_ty es e j).

Lemma signature_context_substitution_from_parts f d es :
  (forall before e tail, es = before ++ e :: tail -> entry_parts_substitution f d e tail) ->
  sg_ctx (entries (sub_sg f (Sg d es))) = sub_ctx f (sg_ctx es).
Proof.
  induction es as [|e es IH]; intros parts; [reflexivity|].
  set (k := total entry_size es).
  set (e' := sub_entry (up_sub k f) e).
  set (es' := entries (sub_sg f (Sg d es))).
  change (sg_ctx (e' :: es') = sub_ctx f (sg_ctx (e :: es))).
  cbn [sg_ctx]. rewrite sub_ctx_app, (sg_ctx_length es).
  fold k. rewrite sub_ctx_numbered_parts.
  assert (entry_width : entry_size e' = entry_size e) by apply entry_size_tr.
  rewrite entry_width. f_equal.
  - apply map_ext_in. intros j member. apply in_rev in member. apply in_seq in member.
    apply (parts [] e es eq_refl). lia.
  - apply IH. intros before a tail shape. apply (parts (e :: before) a tail).
    cbn [app]. now f_equal.
Qed.

Lemma carrier_parts_substitution f d es : entry_parts_substitution f d carrier es.
Proof. intros j bound. reflexivity. Qed.

Local Lemma up_sub_zero f i : up_sub 0 f i = f i.
Proof. change (up_sub 0 f (0 + i) = f i). rewrite up_sub_shift. apply wk_zero. Qed.

Lemma field_parts_substitution f d es A records :
  entry_parts_substitution f d (field A records) es.
Proof.
  intros j bound. assert (j = 0) by (cbn [entry_size] in bound; lia). subst j.
  cbn [part_ty sub_entry tr_entry]. fold sub_ty.
  symmetry. apply sub_ty_agree_globally, up_sub_zero.
Qed.

Lemma projection_parts_substitution f d es B : 0 < total entry_size es ->
  entry_parts_substitution f d (proj B) es.
Proof.
  intros nonempty j bound. assert (j = 0) by (cbn [entry_size] in bound; lia). subst j.
  cbn [part_ty sub_entry tr_entry]. fold sub.
  rewrite (sub_ty_agree_globally (up_sub 0 _) _ _ (up_sub_zero _)).
  cbn [sub_ty tr_ty map sub tr_tm]. fold sub.
  assert (head : up_sub (total entry_size es) f 0 = var 0).
  { unfold up_sub. apply Nat.ltb_lt in nonempty. now rewrite nonempty. }
  now rewrite head.
Qed.
