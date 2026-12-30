(* Typed choices for the projections of a formed first or last slice. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import DisplayedSliceProjectionTyping PlacesAmbientCommaShape
  PlacesAmbientSyntax Presupposition TypedSliceConeProjection.
Import ListNotations.

Local Definition projection_judgment Σ Γ Z es Xs q :=
  derivable Σ (j_tm (sg_ctx es ++ Γ) q (maps Xs (core_at es Z))).

Inductive typed_slice Σ Γ hid Z vis : list entry -> Prop :=
| typed_slice_nil : typed_slice Σ Γ hid Z vis []
| typed_slice_carrier es p :
    typed_slice Σ Γ hid Z vis es ->
    (p = proj (core_at (carrier :: es ++ vis) Z) \/
      exists r, p = field (maps [var 0] (core_at (carrier :: es ++ vis) Z)) r) ->
    typed_slice Σ Γ hid Z vis (p :: carrier :: es)
| typed_slice_star es e :
    (match e with el _ _ | over_value _ _ | over_cell _ _ _ _ => True | _ => False end) ->
    typed_slice Σ Γ hid Z vis es -> typed_slice Σ Γ hid Z vis (e :: es)
| typed_slice_first es A r Xs i q q' w :
    typed_slice Σ Γ hid Z vis es ->
    base_type A = (Xs, var i) -> carrier_at es i ->
    list_over hid Z (es ++ vis) Xs q ->
    lies_over hid Z (es ++ vis) (var i) q' ->
    right_base A (core_at (es ++ vis) Z) q' q w ->
    projection_judgment Σ Γ Z (es ++ vis) Xs q ->
    projection_judgment Σ Γ Z (es ++ vis) [var i] q' ->
    typed_slice Σ Γ hid Z vis (over w :: field A r :: es)
| typed_slice_fixed es A r Xs T q :
    typed_slice Σ Γ hid Z vis es ->
    base_type A = (Xs, T) -> fixed_in (es ++ vis) hid T ->
    list_over hid Z (es ++ vis) Xs q ->
    projection_judgment Σ Γ Z (es ++ vis) Xs q ->
    typed_slice Σ Γ hid Z vis (field A r :: es)
| typed_slice_last es A r r' Xs T q q' w :
    typed_slice Σ Γ hid Z vis es ->
    base_type A = (Xs, T) ->
    list_over hid Z (es ++ vis) Xs q ->
    lies_over hid Z (es ++ vis) T q' ->
    let C := core_at (es ++ vis) Z in
    right_base A C q' q w ->
    projection_judgment Σ Γ Z (es ++ vis) Xs q ->
    projection_judgment Σ Γ Z (es ++ vis) [T] q' ->
    let c := followed A C q' in
    typed_slice Σ Γ hid Z vis (field (eqT (ty_of (hom_of c)) (term c) w) r' :: field A r :: es)
| typed_slice_cone es k F G r bs q :
    typed_slice Σ Γ hid Z vis es ->
    star_term (es ++ vis) hid (Some Z) F ->
    lies_over hid Z (es ++ vis) (val_source F) q ->
    projection_judgment Σ Γ Z (es ++ vis) [val_source F] q ->
    typed_slice Σ Γ hid Z vis (star_cell k F G r bs :: es).

Local Lemma formed_slice_tail Σ Γ e es :
  derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ)) ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)).
Proof.
  intro formed. cbn [sg_ctx] in formed. rewrite <- app_assoc in formed.
  exact (context_suffix Σ _ _ formed).
Qed.

Local Lemma slice_entry_tail m vis hid bz e es :
  all_entries m vis hid bz (e :: es) ->
  all_entries m vis hid bz es /\ entry_ok m vis hid bz es e.
Proof. intro formed; now inversion formed. Qed.

Local Lemma placed_slice_field_of_maps m vis hid bz es A r :
  entry_ok m vis hid bz es (field A r) -> of_maps A.
Proof. intro placed; now inversion placed. Qed.

Local Lemma first_slice_target_not_fixed vis hid Z es A r Xs T :
  entry_ok FirstOnly vis hid (Some Z) es (field A r) ->
  base_type A = (Xs, T) -> ~ fixed_in (es ++ vis) hid T.
Proof.
  intros placed base fixed. inversion placed; subst.
  match goal with
  | H : between FirstOnly _ _ _ _ _ _ |- _ => rewrite base in H; cbn [fst snd] in H; inversion H; subst; try discriminate
  end.
  eapply protected_variable_not_fixed; [|exact fixed].
  rewrite !total_entry_size_app.
  match goal with
  | H : carrier_at _ _ |- _ => apply carrier_at_inside in H; lia
  end.
Qed.

(* The first and last comparisons read their projections from the typed
   entry, including [lies_fixed]. The two undisplayed last cases recover a
   carrier projection independently of the original witness. *)
Theorem formed_slice_has_typed_projections Σ Γ hid Z vis es m :
  definitions_ok Σ ->
  (m = FirstOnly \/ m = LastOnly) ->
  sliced hid Z vis es ->
  all_entries m vis hid (Some Z) es ->
  derivable Σ (j_ctx (sg_ctx (es ++ vis) ++ Γ)) ->
  typed_slice Σ Γ hid Z vis es.
Proof.
  intros checked mode slice.
  induction slice as
    [hid Z vis
    |hid Z vis es p slice IH
    |hid Z vis es e allowed slice IH
    |hid Z vis es A r Xs i q q' w slice IH base carrier sources target right
    |hid Z vis es A r Xs T q slice IH base fixed sources
    |hid Z vis es A r r' Xs T q q' w slice IH base sources target C right c
    |hid Z vis es k F G r bs q slice IH value source];
    intros placed formed.
  - constructor.
  - destruct (slice_entry_tail _ _ _ _ _ _ placed) as [carrier_tail _].
    destruct (slice_entry_tail _ _ _ _ _ _ carrier_tail) as [tail _].
    apply typed_slice_carrier; [|assumption].
    exact (IH tail (formed_slice_tail _ _ _ _ (formed_slice_tail _ _ _ _ formed))).
  - destruct (slice_entry_tail _ _ _ _ _ _ placed) as [tail _].
    exact (typed_slice_star _ _ _ _ _ _ _ allowed
      (IH tail (formed_slice_tail _ _ _ _ formed))).
  - destruct (slice_entry_tail _ _ _ _ _ _ placed) as [field_tail over_entry].
    destruct (slice_entry_tail _ _ _ _ _ _ field_tail) as [tail field_entry].
    pose proof (placed_slice_field_of_maps _ _ _ _ _ _ _ field_entry) as maps.
    destruct (typed_first_displayed_projections Σ Γ hid Z vis es A r Xs i q q' w m
      checked maps base carrier target right over_entry formed) as [source_typed target_typed].
    eapply typed_slice_first; [|exact base|exact carrier|exact sources|exact target|exact right|
      exact source_typed|exact target_typed].
    exact (IH tail (formed_slice_tail _ _ _ _ (formed_slice_tail _ _ _ _ formed))).
  - destruct (slice_entry_tail _ _ _ _ _ _ placed) as [tail field_entry].
    destruct mode as [first | last]; subst m.
    + exfalso. exact (first_slice_target_not_fixed _ _ _ _ _ _ _ _ field_entry base fixed).
    + assert (over : list_over hid Z (es ++ vis) (fst (base_type A)) q) by now rewrite base.
      destruct (sliced_last_field_projection Σ Γ vis hid Z es A r q
        checked slice field_entry over formed) as (p & selected & typed).
      rewrite base in selected, typed.
      eapply typed_slice_fixed; [|exact base|exact fixed|exact selected|exact typed].
      exact (IH tail (formed_slice_tail _ _ _ _ formed)).
  - destruct (slice_entry_tail _ _ _ _ _ _ placed) as [field_tail _].
    destruct (slice_entry_tail _ _ _ _ _ _ field_tail) as [tail field_entry].
    pose proof (placed_slice_field_of_maps _ _ _ _ _ _ _ field_entry) as maps.
    destruct (typed_last_displayed_projections Σ Γ (es ++ vis) A r r' Xs T C q q' w
      checked maps base right formed) as [source_typed target_typed].
    eapply typed_slice_last; [|exact base|exact sources|exact target|exact right|
      exact source_typed|exact target_typed].
    exact (IH tail (formed_slice_tail _ _ _ _ (formed_slice_tail _ _ _ _ formed))).
  - destruct (slice_entry_tail _ _ _ _ _ _ placed) as [tail cone_entry].
    destruct mode as [first | last]; subst m.
    + now inversion cone_entry.
    + destruct (sliced_last_cone_projection Σ Γ vis hid Z es k F G r bs q
        checked slice cone_entry source formed) as (p & selected & typed).
      eapply typed_slice_cone; [|exact value|exact selected|exact typed].
      exact (IH tail (formed_slice_tail _ _ _ _ formed)).
Qed.

Theorem typed_slice_is_slice Σ Γ hid Z vis es :
  typed_slice Σ Γ hid Z vis es -> sliced hid Z vis es.
Proof.
  intro typed. induction typed.
  - apply sliced_nil.
  - now apply sliced_carrier.
  - now apply sliced_star.
  - eapply sliced_first; eassumption.
  - eapply sliced_fixed; eassumption.
  - eapply sliced_last; eassumption.
  - eapply sliced_cone; eassumption.
Qed.

Corollary formed_structure_value_has_typed_slice Σ Γ Z P :
  definitions_ok Σ ->
  star_term [] [] None (structure Z P) ->
  derivable Σ (j_ctx (sg_ctx (entries P) ++ Γ)) ->
  typed_slice Σ Γ [] Z [] (entries P).
Proof.
  intros checked value formed. inversion value; subst.
  match goal with
  | placement : placed _ _ _ _ _ |- _ => inversion placement; subst
  end.
  eapply formed_slice_has_typed_projections; [exact checked| |eassumption|eassumption|].
  - destruct (dir_of P); auto.
  - now rewrite app_nil_r.
Qed.
