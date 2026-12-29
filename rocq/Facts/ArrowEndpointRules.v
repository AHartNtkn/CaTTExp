(* Formation of the two endpoint rows of the arrow rule. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowEndpointResultFormation
  ArrowEndpointTyping ArrowIntervalFormation CompleteSubstitution EqualityTelescopeFormation
  Presupposition ReflexivityTemplate ContractionReflexivityTyping SubstitutionJudgment WhiskScope
  NullaryWhiskTemplateSC.
Import ListNotations.

Local Definition directed_face (f : kind * tm * tm) := fst (fst f) = To.

Local Lemma endpoint_directed_faces Xs Z g fs :
  Forall directed_face fs -> directed (ty_of (Hom (Some (Xs,Z)) g fs)).
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind; [exact (fun _ => I)|].
  change (Hom _ _ (fs ++ [(k,t,u)])) with (with_face (Hom (Some (Xs,Z)) g fs) k t u).
  rewrite reflexivity_type_add_face. intros directed_fs.
  apply Forall_app in directed_fs as [prefix last].
  cbn [directed]. split; [exact (Forall_inv last)|now apply IH].
Qed.

Local Lemma endpoint_template_result_formed Σ Γ left X right Z fs :
  definitions_ok Σ -> Forall directed_face fs ->
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ty (nullary_template_A H :: nullary_template_D H) (nullary_template_result H)).
Proof.
  intro checked. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - intros _. apply nullary_template_result_base_formed.
  - intros directed_fs. cbn zeta. intros formed.
    apply Forall_app in directed_fs as [prefix _].
    change (Hom (Some (left ++ X :: right,Z)) (length left) (fs ++ [(k,t,u)])) with
      (with_face (Hom (Some (left ++ X :: right,Z)) (length left) fs) k t u) in formed |- *.
    apply (nullary_template_result_step_formed Σ Γ left X right Z fs k t u checked).
    + now apply endpoint_directed_faces.
    + exact formed.
    + apply (IH prefix). rewrite reflexivity_type_add_face in formed.
      exact (Logic.proj1 (reflexivity_cell_premises _ _ _ _ _ _ _ formed)).
    + now apply nullary_whisk_template_coherent.
Qed.

Theorem nullary_whisk_typed Σ Γ left X right Z fs f t :
  definitions_ok Σ -> Forall directed_face fs ->
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ t (ty_of H)) ->
  derivable Σ (j_tm Γ f (maps [] X)) ->
  derivable Σ (j_ty Γ (ty_of (nullary_end_hom left X right Z fs f))) /\
  derivable Σ (j_tm Γ (term (whisk (one_plug (length left) (length right) [] f) None (Cel H t)))
    (ty_of (nullary_end_hom left X right Z fs f))).
Proof.
  cbn zeta. intros checked directed_fs type typed plug.
  pose proof (endpoint_template_result_formed Σ Γ left X right Z fs checked directed_fs type) as result.
  pose proof (nullary_whisk_template_coherent left X right Z fs directed_fs) as side.
  split.
  - rewrite <- (nullary_template_result_instantiated left X right Z fs f t).
    eapply (substitute_complete_type Σ checked); [|exact result].
    destruct (nullary_template_typed_arguments Σ Γ left X right Z fs f type plug) as (args & inst).
    apply substitution_iff. split.
    + exact (type_context Σ _ _ result).
    + apply arguments_ext_iff. now rewrite inst.
  - exact (nullary_whisk_typing_from_template Σ Γ left X right Z fs f t type typed plug result side).
Qed.

Local Lemma arrow_end_as_whisk Xs Ys Z bs c (b : bool) :
  let H := arr_hom Xs Ys Z bs in
  at_end (the_I (length Xs)) b (Cel H c) =
  whisk (one_plug (length Xs) (length Ys) [] (Iend b)) None (Cel H c).
Proof.
  cbn zeta. unfold at_end, the_I, arr_hom, one_plug.
  cbn [I_at I_0 I_1 hom_of inputs base_of]. rewrite length_app.
  replace (length Xs + length (I_ :: Ys) - S (length Xs)) with (length Ys) by (cbn [length]; lia).
  now destruct b.
Qed.

Theorem arrow_at_end_typed Σ Γ Xs Ys Z bs c (b : bool) :
  let H := arr_hom Xs Ys Z bs in
  definitions_ok Σ -> derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_tm Γ c (ty_of H)) ->
  derivable Σ (j_ty Γ (ty_of (arr_end (length Xs) H b))) /\
  derivable Σ (j_tm Γ (term (at_end (the_I (length Xs)) b (Cel H c))) (ty_of (arr_end (length Xs) H b))).
Proof.
  cbn zeta. intros checked formed typed.
  pose proof (type_context Σ Γ _ formed) as ctx.
  destruct (free_arrow_typed Σ Γ ctx) as (_ & endpoints & _).
  set (fs := map (fun pair => (To, fst pair, snd pair)) bs).
  assert (directed_fs : Forall directed_face fs).
  { unfold fs. apply Forall_map, Forall_forall. intros; reflexivity. }
  destruct (nullary_whisk_typed Σ Γ Xs I_ Ys Z fs (Iend b) c checked directed_fs formed typed (endpoints b))
    as [end_type end_typed].
  unfold arr_end.
  change (arr_hom Xs Ys Z bs) with (Hom (Some (Xs ++ I_ :: Ys,Z)) (length Xs) fs) at 1 3.
  rewrite !arrow_endpoint_nullary_shape, !ArrowEndpointTyping.nullary_end_type_gap.
  rewrite arrow_end_as_whisk. now split.
Qed.

Theorem arrow_endpoint_parts_formed Σ Γ Xs Ys Z bs p q r c k0 k1 :
  let H := arr_hom Xs Ys Z bs in
  definitions_ok Σ -> derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_tm Γ c (ty_of H)) ->
  derivable Σ (j_tm Γ p (ty_of (arr_end (length Xs) H false))) ->
  derivable Σ (j_tm Γ q (ty_of (arr_end (length Xs) H true))) ->
  derivable Σ (j_ty Γ (arr_part Xs Ys Z bs p q r 1 c k0 k1)) /\
  derivable Σ (j_ty Γ (arr_part Xs Ys Z bs p q r 2 c k0 k1)).
Proof.
  cbn zeta. intros checked formed typed start finish.
  destruct (arrow_at_end_typed Σ Γ Xs Ys Z bs c false checked formed typed) as (start_type & start_c).
  destruct (arrow_at_end_typed Σ Γ Xs Ys Z bs c true checked formed typed) as (finish_type & finish_c).
  split; unfold arr_part; now apply equality_type_formation_at_last_gap.
Qed.

Theorem arrow_rule_formation_first_three Σ Γ Xs Ys Z bs p q r i A ps :
  definitions_ok Σ -> i < 3 ->
  rule_tm Σ Γ (arr Xs Ys Z bs p q r i) = Some (ps,A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked before row premises.
  assert (in_range : (i <? 4) = true) by (apply Nat.ltb_lt; lia).
  cbn [rule_tm] in row. rewrite in_range in row.
  injection row as <- <-.
  set (H := arr_hom Xs Ys Z bs).
  set (c := arr Xs Ys Z bs p q r 0).
  set (k0 := arr Xs Ys Z bs p q r 1).
  set (k1 := arr Xs Ys Z bs p q r 2).
  pose proof (Forall_inv premises) as formed.
  pose proof (Forall_inv (Forall_inv_tail premises)) as start.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail premises))) as finish.
  assert (typed : derivable Σ (j_tm Γ c (ty_of H))).
  { eapply derive; [apply r_tm; reflexivity|exact premises]. }
  destruct (arrow_endpoint_parts_formed Σ Γ Xs Ys Z bs p q r c k0 k1 checked formed typed start finish)
    as (first & second).
  destruct i as [|[|[|i]]]; try lia; assumption.
Qed.
