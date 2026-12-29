(* Assemble the signature premises at their respective binder depths. *)
From CaTTExp.Kernel Require Import Renaming.
From CaTTExp.Facts Require Import RenamingInduction TypedRenaming NamedTermSubstitution
  RuleWidths SourceSubstitution StructureSourceSubstitution.

Definition signature_context_action f d es : Prop :=
  forall before tail, es = before ++ tail ->
    sg_ctx (entries (sub_sg f (Sg d tail))) = sub_ctx f (sg_ctx tail).

Definition entry_premises_substitution f d e es : Prop :=
  let k := total entry_size es in
  let es' := entries (sub_sg f (Sg d es)) in
  let e' := sub_entry (up_sub k f) e in
  forall Ω target,
    map (substitute_local_judgment (sg_ctx es' ++ target) (up_sub k f))
      (families_ok (sg_ctx es ++ Ω) (entry_families e) ++ inverse_ok (sg_ctx es ++ Ω) es e) =
    map Some (families_ok (sg_ctx es' ++ target) (entry_families e') ++
      inverse_ok (sg_ctx es' ++ target) es' e').

Definition signature_entry_action f d es : Prop :=
  forall before e tail, es = before ++ e :: tail -> entry_premises_substitution f d e tail.

Local Lemma local_judgment_agree Δ f g J :
  (forall i, f i = g i) ->
  substitute_local_judgment Δ f J = substitute_local_judgment Δ g J.
Proof.
  intros agree. destruct J as [Ω|Ω A|Ω t A|Ω s T|Ω s T|guard|Ω P C]; try reflexivity.
  - cbn [substitute_local_judgment]. now rewrite (sub_ty_agree_globally f g A agree).
  - cbn [substitute_local_judgment]. rewrite (sub_ty_agree_globally f g A agree).
    pose proof (sub_ty_agree_globally f g (maps [] t) agree) as same. injection same as same. change (sub f t = sub g t) in same. now rewrite same.
  - destruct guard as [k i A| | | | |]; try reflexivity.
    cbn [substitute_local_judgment]. now rewrite (sub_ty_agree_globally f g A agree).
Qed.

Local Lemma rename_prefixed_local_premises Σ Ω Γ Δ T F ρ ps qs :
  Ω = F ++ Γ -> typed_renaming Σ Γ Δ ρ ->
  Forall (local_premise_in (T ++ Ω)) ps -> Forall (renaming_preserves_at Σ) ps ->
  map (substitute_local_judgment
    (ren_prefix (up_ren (length F) ρ) T ++ ren_prefix ρ F ++ Δ)
    (up_sub (length T) (fun i => var (up_ren (length F) ρ i)))) ps = map Some qs ->
  Forall (derivable Σ) qs.
Proof.
  intros shape typed local IH images.
  eapply (rename_local_premises Σ (T ++ Ω) Γ Δ (T ++ F) ρ ps qs);
    [rewrite shape; apply app_assoc | exact typed | exact local | exact IH |].
  rewrite ren_prefix_app, <- app_assoc.
  rewrite <- images. apply map_ext. intros premise. apply local_judgment_agree.
  intros i. rewrite up_sub_ren_as_sub, length_app, up_ren_plus. reflexivity.
Qed.

Local Lemma local_inverse_premises Ω es e :
  Forall (local_premise_in Ω) (inverse_ok Ω es e).
Proof.
  destruct e; try solve [constructor].
  cbn [inverse_ok]. destruct i as [|i2 [|i1 [|extra rest]]]; try solve [constructor].
  destruct (value_map es w c) as [[P Q] m]. repeat constructor.
Qed.

Lemma transport_signature_entry_premises Σ (motive : judgment -> Prop) Ω target f d es :
  (forall T ps qs, Forall (local_premise_in (T ++ Ω)) ps -> Forall motive ps ->
    map (substitute_local_judgment (sub_ctx f T ++ target) (up_sub (length T) f)) ps = map Some qs ->
    Forall (derivable Σ) qs) ->
  signature_context_action f d es -> signature_entry_action f d es ->
  Forall motive (entry_premises Ω es) ->
  Forall (derivable Σ) (entry_premises target (entries (sub_sg f (Sg d es)))).
Proof.
  intros transport. induction es as [|e es IH]; intros contexts entries_commute premises.
  - constructor.
  - set (k := total entry_size es).
    set (es' := entries (sub_sg f (Sg d es))).
    set (e' := sub_entry (up_sub k f) e).
    change (Forall (derivable Σ) (entry_premises target (e' :: es'))).
    cbn [entry_premises] in premises |- *. rewrite !app_assoc in premises |- *.
    apply Forall_app in premises as [head rest]. apply Forall_app. split.
    + apply (transport (sg_ctx es) (families_ok (sg_ctx es ++ Ω) (entry_families e) ++
        inverse_ok (sg_ctx es ++ Ω) es e)); [|exact head|].
      * apply Forall_app. split; [apply families_ok_local | apply local_inverse_premises].
      * pose proof (contexts [e] es eq_refl) as tail_context. fold es' in tail_context.
        rewrite <- tail_context, sg_ctx_length.
        exact (entries_commute [] e es eq_refl Ω target).
    + apply IH.
      * intros before tail suffix. apply (contexts (e :: before) tail). cbn [app]. now f_equal.
      * intros before x tail suffix. apply (entries_commute (e :: before) x tail).
        cbn [app]. now f_equal.
      * exact rest.
Qed.

Theorem rename_signature_entry_premises Σ Ω Γ Δ F ρ d es :
  Ω = F ++ Γ -> typed_renaming Σ Γ Δ ρ ->
  let f := fun i => var (up_ren (length F) ρ i) in
  signature_context_action f d es -> signature_entry_action f d es ->
  Forall (renaming_preserves_at Σ) (entry_premises Ω es) ->
  Forall (derivable Σ)
    (entry_premises (ren_prefix ρ F ++ Δ) (entries (sub_sg f (Sg d es)))).
Proof.
  intros shape typed f contexts entries_commute premises.
  apply (transport_signature_entry_premises Σ (renaming_preserves_at Σ) Ω (ren_prefix ρ F ++ Δ) f d es);
    try assumption.
  intros T ps qs local IH images. exact (rename_prefixed_local_premises Σ Ω Γ Δ T F ρ ps qs
    shape typed local IH images).
Qed.

Theorem rename_signature_ok Σ Ω Γ Δ F ρ d es :
  Ω = F ++ Γ -> typed_renaming Σ Γ Δ ρ ->
  let f := fun i => var (up_ren (length F) ρ i) in
  signature_context_action f d es -> signature_entry_action f d es ->
  Forall (renaming_preserves_at Σ) (sg_ok Ω (Sg d es)) ->
  Forall (derivable Σ) (sg_ok (ren_prefix ρ F ++ Δ) (sub_sg f (Sg d es))).
Proof.
  intros shape typed f contexts entries_commute premises. constructor.
  - pose proof (Forall_inv premises Γ Δ (sg_ctx es ++ F) ρ) as formed.
    assert (whole : sg_ctx es ++ Ω = (sg_ctx es ++ F) ++ Γ) by now rewrite shape, app_assoc.
    specialize (formed whole typed).
    change (derivable Σ (j_ctx (ren_prefix ρ (sg_ctx es ++ F) ++ Δ))) in formed.
    rewrite ren_prefix_app, <- app_assoc in formed.
    change (ren_prefix (up_ren (length F) ρ) (sg_ctx es)) with (sub_ctx f (sg_ctx es)) in formed.
    rewrite <- (contexts [] es eq_refl) in formed. exact formed.
  - exact (rename_signature_entry_premises Σ Ω Γ Δ F ρ d es shape typed
      contexts entries_commute (Forall_inv_tail premises)).
Qed.
