(* The ambient base can be changed when no entries are reserved for families. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientPlacement SourceSubstitution.
Import ListNotations.

Local Lemma weakened_over_visible vis t :
  over_ctx (total entry_size (vis ++ [])) (wk (total entry_size vis) t).
Proof. rewrite app_nil_r. now exists t. Qed.

Local Lemma retarget_all {A : Type} (P Q R : A -> Prop) xs (all : Forall P xs) :
  Forall_all A P (fun x _ => Q x) xs all ->
  (forall x, Q x -> R x) -> Forall R xs.
Proof. intros hypotheses each. induction hypotheses; constructor; auto. Qed.

Local Theorem retarget_placement_family :
  (forall vis hid bz t, cov vis hid bz t ->
    hid = [] -> forall Z, cov vis hid (Some Z) t) /\
  (forall vis hid bz t, fixed vis hid bz t ->
    hid = [] -> forall Z, fixed vis hid (Some Z) t) /\
  (forall m vis hid bz P, placed m vis hid bz P ->
    hid = [] -> forall Z, placed m vis hid (Some Z) P) /\
  (forall m vis hid bz es, all_entries m vis hid bz es ->
    hid = [] -> forall Z, all_entries m vis hid (Some Z) es) /\
  (forall m vis hid bz es e, entry_ok m vis hid bz es e ->
    hid = [] -> forall Z, entry_ok m vis hid (Some Z) es e) /\
  (forall m vis hid bz es Xs T, between m vis hid bz es Xs T ->
    hid = [] -> forall Z, between m vis hid (Some Z) es Xs T) /\
  (forall vis hid bz es t, from_carrier vis hid bz es t ->
    hid = [] -> forall Z, from_carrier vis hid (Some Z) es t) /\
  (forall vis hid bz N P n, fixed_map vis hid bz N P n ->
    hid = [] -> forall Z, fixed_map vis hid (Some Z) N P n) /\
  (forall vis hid bz w, star_term vis hid bz w ->
    hid = [] -> forall Z, star_term vis hid (Some Z) w) /\
  (forall vis hid bz N F, family_ok vis hid bz N F ->
    hid = [] -> forall Z, family_ok vis hid (Some Z) N F) /\
  (forall hid Z vis S_ q, lies_over hid Z vis S_ q -> True) /\
  (forall hid Z vis Xs q, list_over hid Z vis Xs q -> True) /\
  (forall hid Z vis es, sliced hid Z vis es -> True) /\
  (forall hid Z N E p, slice_value_origin hid Z N E p -> True).
Proof.
  apply ambient_placement_ind; try solve [intros; exact I].
  - intros vis hid bz t fixed IH empty Z. now apply cov_fixed, IH.
  - intros vis hid bz i carrier empty Z. now apply cov_carrier.
  - intros vis hid bz b P i m carrier index direction _ placed IH empty Z.
    eapply cov_form with (b := Some Z); eauto.
  - intros vis hid bz t ambient empty Z. now apply fixed_over.
  - intros vis hid X N E p origin IH -> Z. apply fixed_over, weakened_over_visible.
  - intros vis hid X -> Z. apply fixed_over, weakened_over_visible.
  - intros m vis hid bz P entries IH full closed empty Z. apply placed_sg; auto.
  - intros m vis hid bz empty Z. apply no_entries.
  - intros m vis hid bz e es all allIH head headIH empty Z.
    apply more_entries; auto.
  - intros m vis hid bz es closed empty Z. now apply ok_carrier.
  - intros m vis hid bz es B mode fixed IH empty Z. apply ok_proj; auto.
  - intros m vis hid bz es v s mode shape empty Z.
    apply ok_el; [exact mode|]. destruct es as [|[] es]; try exact shape; discriminate.
  - intros m vis hid bz es A r closed maps records sides IH target empty Z.
    apply ok_field; auto.
  - intros m vis hid bz es A r w mode projection earlier empty Z. now apply ok_over.
  - intros m vis hid bz es w r X v s G mode earlier unprojected declaration
      term IH sign record empty Z.
    eapply ok_over_value; eauto.
  - intros m vis hid bz es w c i r k g A t u v s G mode earlier unprojected declaration
      family gap inverse records empty Z.
    eapply ok_over_cell; eauto.
  - intros m vis hid bz es k F G r bs mode closed Fterm FIH Gterm GIH source signs
      last lastIH other otherIH target targetIH boundaries record empty Z.
    eapply ok_star_cell; eauto.
  - intros vis hid bz es w r X v s G earlier unprojected declaration term IH sign record empty Z.
    eapply ok_over_value_first; eauto.
  - intros vis hid bz es w r k g A t u v s G earlier unprojected declaration family gap records empty Z.
    eapply ok_over_cell_first; eauto.
  - intros vis hid bz es F G r bs closed Fterm FIH Gterm GIH source signs
      cov_source sourceIH cov_target targetIH record empty Z.
    eapply ok_star_cell_first; eauto.
  - intros m vis hid bz es Xs T mode sources sourcesIH target targetIH nontotal empty Z.
    apply between_any; [exact mode| |now apply targetIH|exact nontotal].
    eapply retarget_all; [exact sourcesIH|]. intros X IH. now apply IH.
  - intros m vis hid bz es Xs i mode sources sourcesIH carrier empty Z.
    apply between_first; [exact mode| |exact carrier].
    eapply retarget_all; [exact sourcesIH|]. intros X IH. now apply IH.
  - intros m vis hid bz es Ks X Ks' T mode before beforeIH source sourceIH after afterIH
      target targetIH nontotal empty Z.
    apply between_last; [exact mode| |now apply sourceIH| |now apply targetIH|exact nontotal].
    + eapply retarget_all; [exact beforeIH|]. intros N IH. now apply IH.
    + eapply retarget_all; [exact afterIH|]. intros N IH. now apply IH.
  - intros vis hid bz es i carrier empty Z. now apply from_X.
  - intros vis hid bz es i N P n x flip g carrier gap fixedN NIH fixedP PIH fixedn nIH empty Z.
    apply from_XN; auto.
  - intros vis hid bz es i N F x M G flip r carrier absent fixedN NIH familyF FIH familyG GIH empty Z.
    apply from_XN_star; auto.
  - intros vis hid bz N P n fixed empty Z. now apply fixed_map_over.
  - intros vis hid X N E p origin IH k -> Z. apply fixed_map_over, weakened_over_visible.
  - intros vis hid bz S t N F family IH empty Z. now apply pulled_ok, IH.
  - intros vis hid bz N F family IH empty Z. now apply itself_ok, IH.
  - intros vis hid bz X P m mode base baseIH placement IH over slice sliceIH -> Z.
    eapply structure_ok; [exact mode| |exact placement|exact over|exact slice].
    left. destruct baseIH as [_ retarget | equality _].
    + apply retarget; reflexivity.
    + destruct bz as [B|]; cbn [option_map] in equality; [|discriminate].
      injection equality as <-. apply cov_fixed, fixed_over, weakened_over_visible.
  - intros vis hid bz N v s G ambient data width empty Z. now apply family_over.
  - intros vis hid bz i F lookup empty Z. now apply family_el.
  - intros vis hid bz w some term IH k empty Z. apply family_value; [discriminate|now apply IH].
Qed.

Theorem placed_retarget_empty_hidden m vis bz P Z :
  placed m vis [] bz P -> placed m vis [] (Some Z) P.
Proof.
  destruct retarget_placement_family as (_ & _ & placed & _).
  intros valid. exact (placed m vis [] bz P valid eq_refl Z).
Qed.

Lemma fixed_retarget_empty_hidden vis bz t Z :
  fixed vis [] bz t -> fixed vis [] (Some Z) t.
Proof.
  destruct retarget_placement_family as (_ & fixed & _).
  intros valid. exact (fixed vis [] bz t valid eq_refl Z).
Qed.

Lemma fixed_map_retarget_empty_hidden vis bz N P n Z :
  fixed_map vis [] bz N P n -> fixed_map vis [] (Some Z) N P n.
Proof.
  destruct retarget_placement_family as (_ & _ & _ & _ & _ & _ & _ & map & _).
  intros valid. exact (map vis [] bz N P n valid eq_refl Z).
Qed.
