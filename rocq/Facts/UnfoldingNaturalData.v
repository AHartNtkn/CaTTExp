(* Unfolding the data and guards of the displayed-naturality rule. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingBuilders UnfoldingRules UnfoldingTraversal UnfoldingValues.

Section Data.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation V := (unfold_value h b).
Local Abbreviation Es := (unfold_entries h b).
Local Abbreviation Sg' := (unfold_sg h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation J' := (unfold_judgment h b).
Local Abbreviation D' := (unfold_natural_data h b).
Local Abbreviation MV := (unfold_motive_value h b).

Lemma unfold_motive_source sources : U (motive_source sources) = motive_source (Args sources).
Proof.
  induction sources as [|S rest IH]; [reflexivity|].
  destruct rest; [reflexivity|].
  change (U (tensor S (motive_source (t :: rest))) = tensor (U S) (motive_source (Args (t :: rest)))).
  now rewrite unfold_tensor, IH.
Qed.

Lemma unfold_motive_value_term F : motive_value_term (MV F) = V (motive_value_term F).
Proof. now destruct F. Qed.

Lemma unfold_motive_total S F : U (motive_total S F) = motive_total (U S) (MV F).
Proof.
  destruct F; cbn [motive_total unfold_motive_value].
  - apply unfold_val_total.
  - now rewrite unfold_pull, unfold_val_total, unfold_val_source, unfold_val_map.
Qed.

Lemma unfold_natural_families D : natural_families (D' D) = map (unfold_fibration h b) (natural_families D).
Proof.
  destruct D; [reflexivity|]. cbn [unfold_natural_data natural_families].
  now rewrite map_app, !unfold_motive_value_term, !unfold_value_families.
Qed.

Local Lemma unfold_natural_vis P :
  Es (dummies (sg_mor P) ++ entries P) = dummies (sg_mor (Sg' P)) ++ entries (Sg' P).
Proof.
  unfold unfold_entries. rewrite map_app, unfold_sg_mor. unfold dummies. rewrite map_repeat.
  now destruct P.
Qed.

Local Lemma unfold_family_motive_type S W W' C :
  family_motive_type S W W' C -> family_motive_type (U S) (U W) (U W') (T C).
Proof.
  unfold family_motive_type. intros [displayed | [only_eq [left | right]]].
  - left. now rewrite unfold_equality_of, displayed.
  - right. split; [now apply unfold_only_eq|]. left. now rewrite unfold_base_type, left.
  - right. split; [now apply unfold_only_eq|]. right. now rewrite unfold_base_type, right.
Qed.

Theorem unfold_displayed_natural_from_placement :
  (forall vis t, cov vis [] None t -> cov (Es vis) [] None (U t)) ->
  (forall vis w, star_term vis [] None w -> star_term (Es vis) [] None (V w)) ->
  forall P C D, displayed_natural P C D -> displayed_natural (Sg' P) (T C) (D' D).
Proof.
  intros covariant star P C D valid.
  assert (sources_fixed : forall vis sources,
    Forall (over_ctx (total entry_size vis)) sources ->
    Forall (over_ctx (total entry_size (Es vis))) (Args sources)).
  { intros vis sources fixed. unfold unfold_entries. rewrite unfold_total by apply unfold_entry_size.
    unfold unfold_args. apply Forall_map. eapply Forall_impl; [|exact fixed].
    intros t. apply unfold_over_ctx. }
  assert (motive_value : forall vis S F, motive_value_ok vis S F ->
    motive_value_ok (Es vis) (U S) (MV F)).
  { intros vis S F [valid_value endpoint]. unfold motive_value_ok.
    rewrite unfold_motive_value_term. split; [now apply star|].
    destruct F as [w|w f]; [|exact I].
    change (val_source (V w) = U S). change (val_source w = S) in endpoint.
    now rewrite <- unfold_val_source, endpoint. }
  destruct valid as [vis maps sources target|sources d F G vis g h' S fixed left right signs sign_left sign_right ends].
  - apply displayed_maps; [now apply unfold_maps| |].
    + rewrite unfold_base_type. cbn [fst]. rewrite <- unfold_natural_vis. now apply sources_fixed.
    + rewrite unfold_base_type. cbn [snd]. rewrite <- unfold_natural_vis. now apply covariant.
  - cbn [unfold_natural_data]. apply displayed_values.
    + rewrite <- unfold_natural_vis. now apply sources_fixed.
    + rewrite <- unfold_natural_vis, <- unfold_motive_source. now apply motive_value.
    + rewrite <- unfold_natural_vis, <- unfold_motive_source. now apply motive_value.
    + now rewrite !unfold_motive_value_term, !unfold_value_sign.
    + now rewrite unfold_motive_value_term, unfold_value_sign.
    + now rewrite unfold_motive_value_term, unfold_value_sign.
    + rewrite <- unfold_motive_source, <- !unfold_motive_total. now apply unfold_family_motive_type.
Qed.
Section Premises.
Hypothesis fibration_type : forall v s X G i,
  T (fib_ty_at v s X G i) = fib_ty_at v s (U X) (Args G) i.

Lemma unfold_families_ok Γ fs :
  families_ok (Ctx Γ) (map (unfold_fibration h b) fs) = map J' (families_ok Γ fs).
Proof.
  induction fs as [|[X v s G] fs IH]; [reflexivity|].
  cbn [families_ok flat_map map unfold_fibration base variance its_side data].
  fold (families_ok (Ctx Γ) (map (unfold_fibration h b) fs)) (families_ok Γ fs).
  rewrite map_app, IH. apply (f_equal (fun prefix => prefix ++ map J' (families_ok Γ fs))).
  rewrite map_map. apply map_ext. intro i. cbn [unfold_judgment].
  now rewrite unfold_part_of, fibration_type.
Qed.

Lemma unfold_natural_data_ok Γ D :
  natural_data_ok (Ctx Γ) (D' D) = map J' (natural_data_ok Γ D).
Proof.
  unfold natural_data_ok. rewrite unfold_natural_families, unfold_families_ok, map_app.
  f_equal. destruct D; [reflexivity|].
  cbn [unfold_natural_data]. rewrite map_app, map_map, <- unfold_motive_source.
  unfold unfold_args. rewrite map_map. cbn [map unfold_judgment].
  now rewrite !unfold_motive_total.
Qed.
End Premises.
End Data.
