(* Reclassify a detached hidden suffix as ambient parameters while leaving
   every de Bruijn index and displayed entry unchanged. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import ErasedHiddenFamilies PlacesAmbientFrame PlacesAmbientPlacement PlacesAmbientSyntax RelativePlaceLookup RelativePlacementViews
  SignatureContextSubstitution SourceSubstitution.
Import ListNotations.

Local Definition erased vis hid (condition : list entry -> Prop) :=
  forall kept rest, hid = kept ++ rest -> detached_prefix (vis ++ kept) -> condition kept.

Local Lemma erase_visible_scope vis kept rest t :
  fixed_in vis (kept ++ rest) t -> fixed_in vis kept t.
Proof.
  unfold fixed_in. rewrite app_assoc. apply scope_after_erasing_suffix.
Qed.

Local Lemma detached_tail before es :
  detached_prefix (before ++ es) -> detached_prefix es.
Proof.
  destruct es as [|e es]; [intros _; exact I|].
  apply (Logic.proj1 (detached_prefix_nonempty_suffix before (e :: es) ltac:(discriminate))).
Qed.

Local Lemma detached_under es vis kept :
  detached_prefix es -> detached_prefix (vis ++ kept) -> detached_prefix ((es ++ vis) ++ kept).
Proof. rewrite <- app_assoc. apply detached_prefix_append. Qed.


(* Keep the origin disjunct through pullbacks. A removed El lookup contributes
   the ambient pair to the next pullback, or an ambient lies_fixed witness
   when it is used directly by lies_value. *)
Local Definition erase_origin hid Z N E p :=
  erased [] hid (fun kept => slice_value_origin kept Z N E p \/
    (over_ctx (total entry_size kept) N /\ over_ctx (total entry_size kept) E /\
      over_ctx (total entry_size kept) p)).

Local Lemma erase_scope_apply_weakening E vis hid :
  over_ctx (total entry_size hid) E -> fixed_in vis hid (wk (total entry_size vis) E).
Proof.
  intros [t <-]. unfold fixed_in. rewrite total_entry_size_app, wk_add. now exists t.
Qed.

Theorem erase_hidden_placement :
  (forall vis hid bz t, cov vis hid bz t -> erased vis hid (fun kept => cov vis kept bz t)) /\
  (forall vis hid bz t, fixed vis hid bz t -> erased vis hid (fun kept => fixed vis kept bz t)) /\
  (forall m vis hid bz P, placed m vis hid bz P -> erased vis hid (fun kept => placed m vis kept bz P)) /\
  (forall m vis hid bz es, all_entries m vis hid bz es -> erased vis hid (fun kept => all_entries m vis kept bz es)) /\
  (forall m vis hid bz es e, entry_ok m vis hid bz es e -> detached_prefix es ->
    erased vis hid (fun kept => entry_ok m vis kept bz es e)) /\
  (forall m vis hid bz es Xs Z, between m vis hid bz es Xs Z -> detached_prefix es ->
    erased vis hid (fun kept => between m vis kept bz es Xs Z)) /\
  (forall vis hid bz es t, from_carrier vis hid bz es t -> detached_prefix es ->
    erased vis hid (fun kept => from_carrier vis kept bz es t)) /\
  (forall vis hid bz N P n, fixed_map vis hid bz N P n ->
    erased vis hid (fun kept => fixed_map vis kept bz N P n)) /\
  (forall vis hid bz w, star_term vis hid bz w -> erased vis hid (fun kept => star_term vis kept bz w)) /\
  (forall vis hid bz N F, family_ok vis hid bz N F -> erased vis hid (fun kept => family_ok vis kept bz N F)) /\
  (forall hid Z vis S q, lies_over hid Z vis S q -> erased vis hid (fun kept => lies_over kept Z vis S q)) /\
  (forall hid Z vis Xs q, list_over hid Z vis Xs q -> erased vis hid (fun kept => list_over kept Z vis Xs q)) /\
  (forall hid Z vis es, sliced hid Z vis es -> detached_prefix es ->
    erased vis hid (fun kept => sliced kept Z vis es)) /\
  (forall hid Z N E p, slice_value_origin hid Z N E p -> erase_origin hid Z N E p).
Proof.
  apply (ambient_placement_ind
    (fun vis hid bz t => erased vis hid (fun kept => cov vis kept bz t))
    (fun vis hid bz t => erased vis hid (fun kept => fixed vis kept bz t))
    (fun m vis hid bz P => erased vis hid (fun kept => placed m vis kept bz P))
    (fun m vis hid bz es => erased vis hid (fun kept => all_entries m vis kept bz es))
    (fun m vis hid bz es e => detached_prefix es -> erased vis hid (fun kept => entry_ok m vis kept bz es e))
    (fun m vis hid bz es Xs Z => detached_prefix es -> erased vis hid (fun kept => between m vis kept bz es Xs Z))
    (fun vis hid bz es t => detached_prefix es -> erased vis hid (fun kept => from_carrier vis kept bz es t))
    (fun vis hid bz N P n => erased vis hid (fun kept => fixed_map vis kept bz N P n))
    (fun vis hid bz w => erased vis hid (fun kept => star_term vis kept bz w))
    (fun vis hid bz N F => erased vis hid (fun kept => family_ok vis kept bz N F))
    (fun hid Z vis S q => erased vis hid (fun kept => lies_over kept Z vis S q))
    (fun hid Z vis Xs q => erased vis hid (fun kept => list_over kept Z vis Xs q))
    (fun hid Z vis es => detached_prefix es -> erased vis hid (fun kept => sliced kept Z vis es))
    erase_origin).
  - intros vis hid bz t data IH kept extra -> detached. now apply cov_fixed, (IH kept extra).
  - intros vis hid bz i point kept extra -> detached. exact (cov_carrier _ _ _ _ point).
  - intros vis hid bz b P i m carrier index direction based placed IH kept extra -> detached.
    eapply cov_form; [exact carrier|exact index|exact direction|exact based|now apply (IH kept extra)].
  - intros vis hid bz t data kept extra -> detached. now apply fixed_over, (erase_visible_scope vis kept extra).
  - intros vis hid Z N E p origin IH kept extra -> detached.
    destruct (IH kept extra eq_refl (detached_tail vis kept detached)) as [value|(_ & total & _)].
    + now apply (fixed_total vis kept Z N E p).
    + now apply fixed_over, erase_scope_apply_weakening.
  - intros vis hid Z kept extra -> detached. apply fixed_core.
  - intros m vis hid bz P entries IH full closed kept extra -> detached.
    now apply placed_sg; [apply (IH kept extra)| |].
  - intros m vis hid bz kept extra -> detached. apply no_entries.
  - intros m vis hid bz e es all allIH head headIH kept extra -> detached.
    apply more_entries; [now apply (allIH kept extra)|].
    apply (headIH (placed_entries_detached _ _ _ _ _ all) kept extra eq_refl detached).
  - intros m vis hid bz es enclosed safe kept extra -> detached. now apply ok_carrier.
  - intros m vis hid bz es B mode fixed IH safe kept extra -> detached.
    apply ok_proj; [exact mode|exact (IH kept extra eq_refl (detached_under (carrier :: es) vis kept safe detached))].
  - intros m vis hid bz es v s mode shape safe kept extra -> detached. now apply ok_el.
  - intros m vis hid bz es A r closed maps records sides IH target safe kept extra -> detached.
    apply ok_field; [exact closed|exact maps|exact records|now apply (IH safe kept extra)|exact target].
  - intros m vis hid bz es A r w mode projection earlier safe kept extra -> detached.
    now apply ok_over.
  - intros m vis hid bz es w r X v s G mode earlier unprojected declaration term IH sign record safe kept extra -> detached.
    eapply ok_over_value; try eassumption. apply (IH kept extra eq_refl), detached_under; assumption.
  - intros m vis hid bz es w c i r k g A t u v s G mode earlier unprojected declaration family gap inverse records safe kept extra -> detached.
    eapply ok_over_cell; eassumption.
  - intros m vis hid bz es k F G r bs mode closed Fterm FIH Gterm GIH source signs
      last lastIH other otherIH target targetIH boundaries record safe kept extra -> detached.
    pose proof (detached_under es vis kept safe detached) as local.
    eapply ok_star_cell; try eassumption.
    + exact (FIH kept extra eq_refl local).
    + exact (GIH kept extra eq_refl local).
    + intros is_last. exact (lastIH is_last safe kept extra eq_refl detached).
    + intros not_last. exact (otherIH not_last kept extra eq_refl local).
  - intros vis hid bz es w r X v s G earlier unprojected declaration term IH sign record safe kept extra -> detached.
    eapply ok_over_value_first; try eassumption. apply (IH kept extra eq_refl), detached_under; assumption.
  - intros vis hid bz es w r k g A t u v s G earlier unprojected declaration family gap records safe kept extra -> detached.
    eapply ok_over_cell_first; eassumption.
  - intros vis hid bz es F G r bs closed Fterm FIH Gterm GIH source signs cov IH target targetIH record safe kept extra -> detached.
    pose proof (detached_under es vis kept safe detached) as local.
    eapply ok_star_cell_first; try eassumption.
    + exact (FIH kept extra eq_refl local).
    + exact (GIH kept extra eq_refl local).
    + exact (IH kept extra eq_refl local).
  - intros m vis hid bz es Xs Z mode sources sourceIH target targetIH pure safe kept extra -> detached.
    pose proof (detached_under es vis kept safe detached) as local.
    apply between_any; [exact mode| |exact (targetIH kept extra eq_refl local)|exact pure].
    induction sourceIH as [|X Xs source XIH rest restProof IH]; [constructor|].
    constructor; [exact (XIH kept extra eq_refl local)|exact IH].
  - intros m vis hid bz es Xs i mode sources sourceIH carrier safe kept extra -> detached.
    pose proof (detached_under es vis kept safe detached) as local.
    apply between_first; [exact mode| |exact carrier].
    induction sourceIH as [|X Xs source XIH rest restProof IH]; [constructor|].
    constructor; [exact (XIH kept extra eq_refl local)|exact IH].
  - intros m vis hid bz es Ks X Ks' Z mode before beforeIH source sourceIH after afterIH
      target targetIH pure safe kept extra -> detached.
    pose proof (detached_under es vis kept safe detached) as local.
    apply between_last; [exact mode| |exact (sourceIH safe kept extra eq_refl detached)| | |exact pure].
    + induction beforeIH as [|K children fixed KIH rest restProof IH]; [constructor|].
      constructor; [exact (KIH kept extra eq_refl local)|exact IH].
    + induction afterIH as [|K children fixed KIH rest restProof IH]; [constructor|].
      constructor; [exact (KIH kept extra eq_refl local)|exact IH].
    + exact (targetIH kept extra eq_refl local).
  - intros vis hid bz es i carrier safe kept extra -> detached. now apply from_X.
  - intros vis hid bz es i N P n x flip g carrier gap fixedN NIH fixedP PIH fixedn nIH safe kept extra -> detached.
    pose proof (detached_under es vis kept safe detached) as local.
    apply from_XN; [exact carrier|exact gap|exact (NIH kept extra eq_refl local)|
      exact (PIH kept extra eq_refl local)|exact (nIH kept extra eq_refl local)].
  - intros vis hid bz es i N F x M G flip r carrier absent fixedN NIH familyF FIH familyG GIH safe kept extra -> detached.
    pose proof (detached_under es vis kept safe detached) as local.
    apply from_XN_star; [exact carrier|exact absent|exact (NIH kept extra eq_refl local)|
      exact (FIH kept extra eq_refl local)|exact (GIH kept extra eq_refl local)].
  - intros vis hid bz N P n data kept extra -> detached.
    now apply fixed_map_over, (erase_visible_scope vis kept extra).
  - intros vis hid Z N E p origin IH k kept extra -> detached.
    destruct (IH kept extra eq_refl (detached_tail vis kept detached)) as [value|(_ & _ & projection)].
    + now apply fixed_map_total.
    + now apply fixed_map_over, erase_scope_apply_weakening.
  - intros vis hid bz S t N F family IH kept extra -> detached. now apply pulled_ok, (IH kept extra).
  - intros vis hid bz N F family IH kept extra -> detached. now apply itself_ok, (IH kept extra).
  - intros vis hid bz Z P m mode base baseIH placement IH over slice sliceIH kept extra -> detached.
    assert (cut : vis ++ kept ++ extra = (vis ++ kept) ++ extra) by apply app_assoc.
    assert (local : detached_prefix (entries P)).
    { inversion placement. eapply placed_entries_detached; eassumption. }
    apply (structure_ok _ _ _ _ _ m); [exact mode| | |exact over|].
    + destruct baseIH as [original covIH|base_eq _]; [left; now apply (covIH kept extra)|right; exact base_eq].
    + exact (IH (vis ++ kept) extra cut detached).
    + exact (sliceIH local (vis ++ kept) extra cut detached).
  - intros vis hid bz N v s G fixed parts size kept extra -> detached.
    apply family_over; [| |exact size]; rewrite app_assoc in fixed, parts.
    + now apply (scope_after_erasing_suffix (vis ++ kept) extra).
    + eapply Forall_impl; [|exact parts]. intros t. apply scope_after_erasing_suffix.
  - intros vis hid bz i F found kept extra -> detached.
    rewrite app_assoc in found.
    destruct (erased_suffix_el_data _ _ _ _ detached found) as [recorded|(v & s & G & -> & source & parts & width)].
    + now apply family_el.
    + now apply family_over.
  - intros vis hid bz w some term IH k kept extra -> detached.
    apply family_value; [exact some|]. apply (IH kept extra eq_refl). now apply detached_tail in detached.
  - intros hid Z vis kept extra -> detached. apply lies_core.
  - intros hid Z vis S q core source projection kept extra -> detached.
    apply lies_fixed; [now apply (scope_after_erasing_suffix kept extra)| |];
      now apply (erase_visible_scope vis kept extra).
  - intros hid Z vis i A carrier lookup shape kept extra -> detached.
    now apply lies_carrier with A.
  - intros hid Z vis i F q found source IH kept extra -> detached.
    apply lies_el; [exact found|now apply (IH kept extra)].
  - intros hid Z vis E p origin originIH k kept extra -> detached.
    destruct (originIH kept extra eq_refl (detached_tail vis kept detached)) as [value|(core & total & projection)].
    + now apply lies_value.
    + apply lies_fixed; [exact core|now apply erase_scope_apply_weakening|now apply erase_scope_apply_weakening].
  - intros hid Z vis flip S k q source IH kept extra -> detached.
    now apply lies_disk, (IH kept extra).
  - intros hid Z vis P over placement placementIH slice sliceIH kept extra -> detached.
    assert (local : detached_prefix (entries P)).
    { inversion placement. eapply placed_entries_detached; eassumption. }
    apply lies_structure; [exact over|now apply (placementIH kept extra)|now apply (sliceIH local kept extra)].
  - intros hid Z vis flip g N X P n x q source sourceIH data dataIH A kept extra -> detached.
    apply lies_comma; [now apply (sourceIH kept extra)|].
    destruct dataIH as [fixed _|fibre_data fibre].
    + left. destruct fixed as (Nfixed & Pfixed & nfixed).
      repeat split; now apply (erase_visible_scope vis kept extra).
    + destruct fibre as [base _ rest tail]. destruct tail as [same _ original IH].
      right. repeat split; [exact base|exact same|now apply (IH kept extra)].
  - intros hid Z vis flip N X F x M G r q source IH fixed A kept extra -> detached.
    apply lies_star_comma; [now apply (IH kept extra)|now apply (erase_visible_scope vis kept extra)].
  - intros hid Z vis S q source IH kept extra -> detached. now apply over_one, (IH kept extra).
  - intros hid Z vis flip S k q source IH kept extra -> detached. now apply over_disk, (IH kept extra).
  - intros hid Z vis safe kept extra -> detached. apply sliced_nil.
  - intros hid Z vis es p tail IH C projection safe kept extra -> detached.
    apply sliced_carrier; [|exact projection].
    apply (IH (detached_tail [p; carrier] es safe) kept extra eq_refl detached).
  - intros hid Z vis es e shape tail IH safe kept extra -> detached.
    apply sliced_star; [exact shape|].
    apply (IH (detached_tail [e] es safe) kept extra eq_refl detached).
  - intros hid Z vis es A r Xs i q q' w tail tailIH base carrier sources sourcesIH target targetIH right safe kept extra -> detached.
    pose proof (detached_tail [over w; field A r] es safe) as tail_safe.
    pose proof (detached_under es vis kept tail_safe detached) as local.
    eapply sliced_first; try eassumption.
    + exact (tailIH tail_safe kept extra eq_refl detached).
    + exact (sourcesIH kept extra eq_refl local).
    + exact (targetIH kept extra eq_refl local).
  - intros hid Z vis es A r Xs T q tail tailIH base fixed sources sourcesIH safe kept extra -> detached.
    pose proof (detached_tail [field A r] es safe) as tail_safe.
    eapply sliced_fixed; try eassumption.
    + exact (tailIH tail_safe kept extra eq_refl detached).
    + now apply (erase_visible_scope (es ++ vis) kept extra).
    + exact (sourcesIH kept extra eq_refl (detached_under es vis kept tail_safe detached)).
  - intros hid Z vis es A r r' Xs T q q' w tail tailIH base sources sourcesIH target targetIH C right c safe kept extra -> detached.
    assert (tail_safe : detached_prefix es) by (eapply (detached_tail [_; _]); exact safe).
    pose proof (detached_under es vis kept tail_safe detached) as local.
    eapply sliced_last; try eassumption.
    + exact (tailIH tail_safe kept extra eq_refl detached).
    + exact (sourcesIH kept extra eq_refl local).
    + exact (targetIH kept extra eq_refl local).
  - intros hid Z vis es k F G r bs q tail tailIH value valueIH source sourceIH safe kept extra -> detached.
    pose proof (detached_tail [star_cell k F G r bs] es safe) as tail_safe.
    pose proof (detached_under es vis kept tail_safe detached) as local.
    eapply sliced_cone; try eassumption.
    + exact (tailIH tail_safe kept extra eq_refl detached).
    + exact (valueIH kept extra eq_refl local).
    + exact (sourceIH kept extra eq_refl local).
  - intros hid Z i F found kept extra -> detached.
    destruct (erased_suffix_el_data kept extra i F detached found) as [local|(v & s & G & -> & variable & data & width)].
    + left. now apply slice_origin_el.
    + right. split; [exact variable|]. split; cbn [fam_total fam_map]; unfold part_of;
      apply (Logic.proj1 (Forall_forall _ _) data); apply nth_In; unfold fib_size in width; lia.
  - intros hid Z B P term IH kept extra -> detached.
    left. now apply slice_origin_structure, (IH kept extra).
  - intros hid Z S t N E p source sourceIH kept extra -> detached.
    left. apply slice_origin_pull.
    destruct sourceIH as [original IH|original _].
    + exact (IH kept extra eq_refl detached).
    + right. destruct original as (base & total & projection).
      repeat split; now apply (scope_after_erasing_suffix kept extra).
Qed.

Theorem structured_value_has_ambient_placement vis bz Z P :
  star_term vis [] bz (structure Z P) -> star_term [] [] None (structure Z P).
Proof.
  intros valid.
  inversion valid as [| |vis' hid' bz' Z' P' mode direction base placed over slice]; subst.
  rewrite app_nil_r in placed, slice.
  destruct erase_hidden_placement as (_ & _ & erase_placed & _ & _ & _ & _ & _ & _ & _ & _ & _ & erase_slice & _).
  assert (detached : detached_prefix (entries P)).
  { inversion placed. eapply placed_entries_detached; eassumption. }
  apply structure_ok with (m := match dir_of P with First => FirstOnly | Last => LastOnly end).
  - reflexivity.
  - left. apply cov_fixed, fixed_over. exists Z. apply wk_zero.
  - exact (erase_placed _ _ _ _ _ placed [] vis eq_refl I).
  - exact over.
  - exact (erase_slice _ _ _ _ slice detached [] vis eq_refl I).
Qed.

Theorem structured_value_instance_placement vis bz Z P f :
  star_term vis [] bz (structure Z P) -> star_term [] [] None (sub_value f (structure Z P)).
Proof.
  intro value.
  pose proof (structured_value_has_ambient_placement vis bz Z P value) as ambient.
  pose proof (Logic.proj2 covariance_and_star_terms_ambient f [] _ ambient) as instance.
  assert (normal : sub_value (up_sub 0 f) (structure Z P) = sub_value f (structure Z P)).
  {
    apply PlacesAmbientFrame.sub_value_everywhere. intro i.
    apply SignatureContextSubstitution.up_sub_zero.
  }
  change (star_term [] [] None (sub_value (up_sub 0 f) (structure Z P))) in instance.
  now rewrite normal in instance.
Qed.
