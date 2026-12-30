(* Transport actual placement through replacement at a declaration boundary. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import CarrierProjectionStep DiskProjectionSubstitution NaturalityAmbient
  PasteSubstitution PlacesAmbientComma PlacesAmbientFamilies PlacesAmbientFrame
  PlacesAmbientPlacement PlacesAmbientSliceSyntax PlacesAmbientSyntax PlacesAmbientTransportInputs
  PostcompositionSubstitution PullConeSubstitution RelativeElFamily RelativePlaceLookup RelativePlacementFrame RelativePlacementViews
  RenamingSyntax SignaturePartsSubstitution SignatureScope SliceProjectionSteps SourceMap SourceSubstitution StructureSourceSubstitution Substitution.
From CaTTExp.Facts Require Import RelativePlacementSupport RelativeProjectionSupport.
Import ListNotations.

Section Transport.
Context (removed pad : list entry).

Local Abbreviation lift es f := (up_sub (total entry_size es) f).
Local Abbreviation Es := substitute_entries.
Local Abbreviation ins := (placement_replacement removed pad).
Local Definition cov_image vis hid bz t :=
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' -> observed_term f t -> cov vis' hid' bz' (sub f t).
Local Definition fixed_image vis hid bz t :=
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' -> observed_term f t -> fixed vis' hid' bz' (sub f t).
Local Definition placed_image m vis hid bz P :=
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' -> observed_signature f P -> placed m vis' hid' bz' (sub_sg f P).
Local Definition entries_image m vis hid bz es :=
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' -> observed_entries f es -> all_entries m vis' hid' bz' (Es f es).
Local Definition entry_image m vis hid bz es e :=
  detached_prefix es ->
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' ->
    observed_entry (lift es f) e -> entry_ok m vis' hid' bz' (Es f es) (sub_entry (lift es f) e).
Local Definition between_image m vis hid bz es Xs Z :=
  detached_prefix es ->
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' ->
    Forall (observed_term (lift es f)) Xs -> observed_term (lift es f) Z -> between m vis' hid' bz' (Es f es) (sub_args (lift es f) Xs) (sub (lift es f) Z).
Local Definition carrier_image vis hid bz es t :=
  detached_prefix es ->
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' ->
    observed_term (lift es f) t -> from_carrier vis' hid' bz' (Es f es) (sub (lift es f) t).
Local Definition fixed_map_image vis hid bz N P n :=
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' ->
    observed_term f N -> observed_term f P -> observed_term f n -> fixed_map vis' hid' bz' (sub f N) (sub f P) (sub f n).
Local Definition value_projections_image f vis' hid' bz' w :=
  exists w', star_term vis' hid' bz' w' /\
    val_source w' = sub f (val_source w) /\
    val_total w' = sub f (val_total w) /\
    val_map w' = sub f (val_map w).

Local Definition value_total_image f vis' hid' bz' w :=
  exists w', star_term vis' hid' bz' w' /\ val_total w' = sub f (val_total w).

Local Definition observed_star_image_at f vis' hid' bz' w :=
  (observed_value f w -> star_term vis' hid' bz' (sub_value f w)) /\
  (observed_term f (val_total w) -> value_total_image f vis' hid' bz' w) /\
  (observed_term f (val_source w) -> observed_term f (val_total w) ->
    observed_term f (val_map w) -> value_projections_image f vis' hid' bz' w).

Local Definition star_image vis hid bz w :=
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' ->
    observed_star_image_at f vis' hid' bz' w.

Local Definition family_projections_image f vis' hid' bz' N F :=
  exists F', family_ok vis' hid' bz' (sub f N) F' /\
    fam_total F' = sub f (fam_total F) /\ fam_map F' = sub f (fam_map F).

Local Definition family_image vis hid bz N F :=
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' ->
    (observed_family f F -> family_ok vis' hid' bz' (sub f N) (sub_fam f F)) /\
    (observed_term f (fam_total F) -> value_total_image f vis' hid' bz' (itself N F)) /\
    (observed_term f N -> observed_term f (fam_total F) -> observed_term f (fam_map F) ->
      family_projections_image f vis' hid' bz' N F).

Local Definition slice_frame hid Z vis f vis' hid' Z' :=
  (exists g, (forall i, f i = lift vis g i) /\ Z' = sub g Z /\ Es g vis = vis') /\
  ins f vis hid (Some Z) vis' hid' (Some Z') /\
  detached_prefix vis /\ sliced hid' Z' [] vis'.
Local Definition lies_image hid Z vis S_ q :=
  forall f vis' hid' Z', slice_frame hid Z vis f vis' hid' Z' -> observed_term f S_ ->
    lies_over hid' Z' vis' (sub f S_) (sub f q).
Local Definition list_image hid Z vis Xs q :=
  forall f vis' hid' Z', slice_frame hid Z vis f vis' hid' Z' -> Forall (observed_term f) Xs ->
    list_over hid' Z' vis' (sub_args f Xs) (sub f q).
Local Definition slice_image hid Z vis es :=
  detached_prefix es ->
  forall f vis' hid' Z', slice_frame hid Z vis f vis' hid' Z' -> observed_entries f es ->
    sliced hid' Z' vis' (Es f es).
Local Definition origin_image hid Z N E p :=
  forall f hid' Z', ins f [] hid (Some Z) [] hid' (Some Z') ->
    observed_term f E ->
    slice_value_origin hid' Z' (sub f N) (sub f E) (sub f p).

Local Lemma observed_family_of_value f N F :
  observed_value f (itself N F) -> observed_family f F.
Proof.
  intro observed.
  exact (f_equal (fun w => match w with itself _ G => G | _ => F end) observed).
Qed.

Local Lemma observed_family_of_pulled f S t N F :
  observed_value f (pulled S t N F) -> observed_family f F.
Proof.
  intro observed.
  exact (f_equal (fun w => match w with pulled _ _ _ G => G | _ => F end) observed).
Qed.

Local Lemma observed_value_of_family f w :
  observed_family f (Val w) -> observed_value f w.
Proof.
  intro observed.
  exact (f_equal (fun F => match F with Val v => v | _ => w end) observed).
Qed.

Local Lemma observed_field_type f A r :
  observed_entry f (field A r) -> observed_type f A.
Proof.
  intro observed.
  exact (f_equal (fun e => match e with field B _ => B | _ => star end) observed).
Qed.

Local Definition over_value_term e :=
  match e with
  | over_value w _ | over_value_first w _ => Some w
  | _ => None
  end.

Local Lemma over_value_term_substitution f e :
  over_value_term (sub_entry f e) = option_map (sub_value f) (over_value_term e).
Proof. now destruct e. Qed.

Local Lemma observed_over_value f e w :
  over_value_term e = Some w -> observed_entry f e -> observed_value f w.
Proof.
  intros value observed. apply (f_equal over_value_term) in observed.
  rewrite over_value_term_substitution, value in observed.
  now injection observed.
Qed.

Local Lemma family_image_from_exact f vis hid bz vis' hid' bz' N F :
  family_ok vis hid bz N F -> family_ok vis' hid' bz' (sub f N) (sub_fam f F) ->
  value_total_image f vis' hid' bz' (itself N F) /\ family_projections_image f vis' hid' bz' N F.
Proof.
  intros original image.
  assert (old : star_term vis hid bz (itself N F)) by now constructor.
  destruct (star_term_projections_substitution _ _ _ _ old f) as [total_eq map_eq].
  split.
  - exists (sub_value f (itself N F)). split; [now constructor|exact total_eq].
  - exists (sub_fam f F). now repeat split.
Qed.

Local Lemma projected_image_total f vis hid bz w :
  value_projections_image f vis hid bz w -> value_total_image f vis hid bz w.
Proof. intros (w' & term & _ & total_eq & _). now exists w'. Qed.

Local Lemma observed_star_image_below f vis hid bz vis' hid' bz' w :
  ins f vis hid bz vis' hid' bz' ->
  star_term [] hid bz w -> star_image [] hid bz w ->
  exists g, observed_star_image_at g [] hid' bz' w /\
    bz' = option_map (sub g) bz /\
    (forall i, f (total entry_size vis + i) = wk (total entry_size vis') (g i)).
Proof.
  intros replacement original IH.
  destruct (placement_replacement_under_visible _ _ _ _ _ _ _ _ _ replacement)
    as (g & view & base & shift).
  destruct view as [(hidden & base_eq & same)|hidden].
  - subst hid' bz'. exists g. split; [|now split].
    unfold observed_star_image_at. split.
    + intros _. destruct traverse_identity as (_ & _ & _ & _ & _ & value_identity & _).
      now rewrite (value_identity w g same).
    + split.
      * intros _. exists w. split; [exact original|symmetry; now apply sub_tm_identity].
      * intros _ _ _. exists w. repeat split; try assumption; symmetry; now apply sub_tm_identity.
  - exists g. split; [exact (IH g _ _ _ hidden)|now split].
Qed.

Local Lemma observed_origin_image_below f vis hid Z vis' hid' bz' N E p :
  ins f vis hid (Some Z) vis' hid' bz' ->
  slice_value_origin hid Z N E p -> origin_image hid Z N E p ->
  exists g, bz' = Some (sub g Z) /\
    (forall i, f (total entry_size vis + i) = wk (total entry_size vis') (g i)) /\
    (observed_term g E ->
      slice_value_origin hid' (sub g Z) (sub g N) (sub g E) (sub g p)).
Proof.
  intros replacement original IH.
  destruct (placement_replacement_under_visible _ _ _ _ _ _ _ _ _ replacement)
    as (g & view & base & shift).
  exists g. split; [exact base|]. split; [exact shift|].
  destruct view as [(-> & _ & same)|hidden].
  - intros _. now rewrite !(fun t => sub_tm_identity t g same).
  - rewrite base in hidden. exact (IH g _ _ hidden).
Qed.

Local Lemma projected_pulled_image f vis hid bz vis' hid' bz' S t N F :
  family_ok vis hid bz N F ->
  (observed_term f N -> observed_term f (fam_total F) -> observed_term f (fam_map F) ->
    family_projections_image f vis' hid' bz' N F) ->
  observed_term f (val_total (pulled S t N F)) ->
  value_projections_image f vis' hid' bz' (pulled S t N F).
Proof.
  intros original projected observed.
  change (observed_term f (gen (pull_sg (fam_total F) S N (fam_map F) t) 0)) in observed.
  destruct (observed_pull_arguments _ _ _ _ _ _ _ observed) as (obsE & _ & obsN & obsMap & _).
  destruct (projected obsN obsE obsMap) as (F' & image & total_eq & map_eq).
  exists (pulled (sub f S) (sub f t) (sub f N) F'). split; [now constructor|].
  split; [reflexivity|].
  change (pull (fam_total F') (sub f S) (sub f N) (fam_map F') (sub f t) =
    sub f (gen (pull_sg (fam_total F) S N (fam_map F) t) 0) /\
    gen (pull_sg (fam_total F') (sub f S) (sub f N) (fam_map F') (sub f t)) 2 =
    sub f (gen (pull_sg (fam_total F) S N (fam_map F) t) 2)).
  rewrite total_eq, map_eq, !subst_pull_part. now split.
Qed.

Local Lemma observed_forall_image (P Q R : tm -> Prop) f xs (origin : Forall P xs) :
  Forall_all tm P (fun x _ => Q x) xs origin ->
  Forall (observed_term f) xs ->
  (forall x, Q x -> observed_term f x -> R (sub f x)) -> Forall R (sub_args f xs).
Proof.
  intros all observed each. induction all.
  - constructor.
  - constructor.
    + apply each; [assumption|exact (Forall_inv observed)].
    + apply IHall. exact (Forall_inv_tail observed).
Qed.

Local Lemma placement_recorded_list f es Xs rs :
  Forall2 (recorded es) Xs rs ->
  Forall2 (recorded (Es f es)) (sub_args (lift es f) Xs) rs.
Proof.
  induction 1; cbn [sub_args map]; constructor; auto using recorded_substituted_entries.
Qed.

Local Lemma from_declaration_substitution f es :
  from_declaration (Es f es) = from_declaration es.
Proof.
  unfold from_declaration. rewrite declared_substituted_entries.
  now destruct (declared es) as [[A rs] o].
Qed.

Local Lemma over_ctx_declaration f es t :
  fst (fst (declared es)) <> star ->
  over_ctx (from_declaration es) t ->
  over_ctx (from_declaration (Es f es)) (sub (lift es f) t).
Proof.
  intros proper [u <-]. pose proof (declaration_inside _ proper) as inside.
  rewrite from_declaration_substitution.
  replace (total entry_size es) with
    (from_declaration es + (total entry_size es - from_declaration es)) by lia.
  rewrite sub_wk_across. now eexists.
Qed.

Local Lemma value_over_ctx_declaration f es w :
  fst (fst (declared es)) <> star ->
  value_over_ctx (from_declaration es) w ->
  value_over_ctx (from_declaration (Es f es)) (sub_value (lift es f) w).
Proof.
  intros proper [u <-]. pose proof (declaration_inside _ proper) as inside.
  rewrite from_declaration_substitution.
  replace (total entry_size es) with
    (from_declaration es + (total entry_size es - from_declaration es)) by lia.
  rewrite sub_weakened_value. now eexists.
Qed.

Local Lemma unprojected_substitution f es :
  (match es with field A _ :: rest => proj_of rest (target_of A) = None | _ => True end) ->
  match Es f es with field A _ :: rest => proj_of rest (target_of A) = None | _ => True end.
Proof.
  destruct es as [|e es]; [intro; exact I|].
  rewrite substitute_entries_cons. destruct e; try exact id.
  apply target_projection_of_substituted_entries.
Qed.

Local Lemma cell_declaration_substitution f es k g A t u :
  fst (fst (declared es)) = cell k g A t u ->
  fst (fst (declared (Es f es))) = cell k g (sub_ty (lift es f) A)
    (sub (lift es f) t) (sub (lift es f) u).
Proof.
  rewrite declared_substituted_entries. destruct (declared es) as [[B rs] o].
  cbn [fst]. now intros ->.
Qed.

Local Lemma star_value_declaration_substitution f es vis hid bz w X v s G :
  star_term (es ++ vis) hid bz w ->
  (let '(A, _, _) := declared es in A = maps [val_source w] (var X) /\ el_of es X = Some (Fam v s G)) ->
  let '(A, _, _) := declared (Es f es) in
  A = maps [val_source (sub_value (lift es f) w)] (var X) /\ el_of (Es f es) X = Some (Fam v s G).
Proof.
  intros term declaration. rewrite declared_substituted_entries.
  destruct (declared es) as [[A rs] o]. destruct declaration as [-> found].
  split; [|now rewrite el_of_substituted_entries].
  rewrite (star_term_source_substitution _ _ _ _ term).
  change (maps [sub (lift es f) (val_source w)] (lift es f X) =
    maps [sub (lift es f) (val_source w)] (var X)).
  destruct (protected_el_substitution f es X (Fam v s G) found) as [kept _].
  exact (f_equal (maps [sub (lift es f) (val_source w)]) kept).
Qed.

Local Lemma star_target_substitution f F G vis hid bz :
  star_term vis hid bz F -> star_term vis hid bz G ->
  val_total (snd (star_ends (sub_value f F) (sub_value f G))) =
    sub f (val_total (snd (star_ends F G))).
Proof.
  intros left right.
  assert (ends : snd (star_ends (sub_value f F) (sub_value f G)) = sub_value f (snd (star_ends F G))).
  { unfold star_ends, star_sign. rewrite !value_sign_substitution.
    destruct (value_sign F) as [[[] s]|], (value_sign G) as [[[] s']|]; reflexivity. }
  assert (term : star_term vis hid bz (snd (star_ends F G))).
  { unfold star_ends. now destruct (star_sign F G). }
  rewrite ends. exact (Logic.proj1 (star_term_projections_substitution _ _ _ _ term f)).
Qed.

Local Lemma observed_star_source f vis hid bz w :
  star_term vis hid bz w -> observed_value f w -> observed_term f (val_source w).
Proof.
  intros placed observed. unfold observed_term.
  rewrite <- (star_term_source_substitution _ _ _ _ placed), observed. reflexivity.
Qed.

Local Lemma observed_star_target f vis hid bz F G :
  star_term vis hid bz F -> star_term vis hid bz G ->
  observed_value f F -> observed_value f G ->
  observed_term f (val_total (snd (star_ends F G))).
Proof.
  intros left right obsF obsG. unfold observed_term.
  rewrite <- (star_target_substitution _ _ _ _ _ _ left right), obsF, obsG. reflexivity.
Qed.

Local Definition star_cell_values e :=
  match e with
  | star_cell _ F G _ _ | star_cell_first F G _ _ => Some (F,G)
  | _ => None
  end.

Local Lemma star_cell_values_substitution f e :
  star_cell_values (sub_entry f e) =
  option_map (fun '(F,G) => (sub_value f F, sub_value f G)) (star_cell_values e).
Proof. now destruct e. Qed.

Local Lemma observed_star_cell_values f e F G :
  star_cell_values e = Some (F,G) -> observed_entry f e ->
  observed_value f F /\ observed_value f G.
Proof.
  intros values observed. unfold observed_entry in observed.
  apply (f_equal star_cell_values) in observed.
  rewrite star_cell_values_substitution, values in observed. cbn [option_map] in observed.
  now injection observed.
Qed.

Local Lemma star_record_substitution f es vis hid bz F G r :
  star_term (es ++ vis) hid bz F -> star_term (es ++ vis) hid bz G ->
  recorded es (val_total (fst (star_ends F G))) r ->
  recorded (Es f es) (val_total (fst (star_ends (sub_value (lift es f) F) (sub_value (lift es f) G)))) r.
Proof.
  intros left right record. rewrite place_star_ends.
  assert (term : star_term (es ++ vis) hid bz (fst (star_ends F G))).
  { unfold star_ends. now destruct (star_sign F G). }
  rewrite (Logic.proj1 (star_term_projections_substitution _ _ _ _ term _)).
  now apply recorded_substituted_entries.
Qed.

Local Lemma slice_frame_extend hid Z vis f vis' hid' Z' es :
  slice_frame hid Z vis f vis' hid' Z' -> detached_prefix es ->
  sliced hid' Z' vis' (Es f es) ->
  slice_frame hid Z (es ++ vis) (lift es f) (Es f es ++ vis') hid' Z'.
Proof.
  intros ((g & agree & -> & <-) & frame & safe_vis & visible) safe_es prefix.
  split.
  - exists g. split.
    + intro i. rewrite total_entry_size_app, <- up_sub_nested.
      unfold up_sub. now rewrite agree.
    + split; [reflexivity|]. rewrite substitute_entries_app.
      now rewrite (substitute_entries_ext _ _ es agree).
  - split; [now apply placement_replacement_under|].
    split; [now apply detached_prefix_append|now apply sliced_append_visible].
Qed.

Local Lemma slice_frame_core hid Z vis f vis' hid' Z' :
  slice_frame hid Z vis f vis' hid' Z' ->
  sub f (core_at vis Z) = core_at vis' Z'.
Proof.
  intros ((g & agree & -> & <-) & _).
  rewrite (SourceSubstitution.sub_agree _ _ _ agree).
  apply core_at_substituted_entries.
Qed.

Local Lemma slice_frame_keeps hid Z vis f vis' hid' Z' i :
  slice_frame hid Z vis f vis' hid' Z' ->
  i < total entry_size vis -> f i = var i.
Proof.
  intros ((g & agree & _) & _) inside. rewrite agree.
  now apply up_sub_keeps.
Qed.

Local Lemma cons_detached_tail e es :
  detached_prefix (e :: es) -> detached_prefix es.
Proof.
  destruct es as [|a es]; [intros; exact I|].
  exact (Logic.proj1 (detached_prefix_nonempty_suffix [e] (a :: es) ltac:(discriminate))).
Qed.

Local Lemma slice_core_at_local f es vis Z g :
  (forall i, f i = lift vis g i) ->
  sub (lift es f) (core_at (es ++ vis) Z) = core_at (Es f es ++ Es g vis) (sub g Z).
Proof.
  intros agree.
  rewrite (substitute_entries_ext _ _ es agree), <- substitute_entries_app.
  rewrite <- core_at_substituted_entries.
  apply SourceSubstitution.sub_agree. intro i.
  rewrite total_entry_size_app, <- up_sub_nested. unfold up_sub. now rewrite agree.
Qed.

Local Lemma star_cov_frame f vis hid bz vis' hid' bz' t :
  placement_replacement removed pad f vis hid bz vis' hid' bz' ->
  (forall vis'' hid'' bz'', placement_replacement removed pad f vis [] bz vis'' hid'' bz'' ->
    cov vis'' hid'' bz'' (sub f t)) ->
  cov vis [] bz t ->
  cov vis' [] bz' (sub f t).
Proof.
  intros frame IH base.
  destruct frame as [before after hid bz f safe eqf|before after vis bz f safe eqf].
  - apply IH. now apply replace_visible.
  - assert (same : forall i, up_sub 0 (replacement_sub before removed pad) i = replacement_sub before removed pad i)
      by apply SignatureContextSubstitution.up_sub_zero.
    destruct placement_ambient_transport as (covariant & _).
    specialize (covariant vis [] bz t base (replacement_sub before removed pad)).
    unfold PlacesAmbientPlacement.cov_after_substitution in covariant.
    unfold place_visible, place_visible_sub, place_hidden, place_base in covariant.
    rewrite app_nil_r, (substitute_entries_ext _ _ _ same) in covariant.
    assert (base_same :
      option_map (sub (up_sub 0 (replacement_sub before removed pad))) bz =
      option_map (sub (replacement_sub before removed pad)) bz).
    { destruct bz as [Z|]; [|reflexivity]. cbn [option_map].
      f_equal. now apply SourceSubstitution.sub_agree. }
    cbn [total] in covariant. rewrite base_same in covariant.
    unfold replaced_entries.
    now rewrite (SourceSubstitution.sub_agree _ _ _ eqf).
Qed.

Local Lemma relative_family_value vis hid bz w :
  bz <> None -> star_term [] hid bz w -> star_image [] hid bz w ->
  let k := total entry_size vis in
  family_image vis hid bz (wk k (val_source w)) (Val (wkv k w)).
Proof.
  intros exists_base term IH k f vis' hid' bz' replacement.
  destruct (observed_star_image_below _ _ _ _ _ _ _ _ replacement term IH)
    as (g & (exact_value & projected_total & projected) & base & shift).
  set (l := total entry_size vis').
  pose proof (star_term_weakened_projections _ _ _ _ term k) as (total_eq & map_eq & _).
  change (val_total (wk_value k w) = wk k (val_total w)) in total_eq.
  change (val_map (wk_value k w) = wk k (val_map w)) in map_eq.
  assert (target_base : bz' <> None) by eauto using placement_replacement_base_present.
  split.
  + intro observation. apply observed_value_of_family in observation.
    apply (Logic.proj1 (observed_value_lowered _ _ _ _ _ shift)) in observation.
    specialize (exact_value observation).
    change (family_ok vis' hid' bz' (sub f (wk k (val_source w))) (Val (sub_value f (wk_value k w)))).
    rewrite (weaken_through_replacement _ _ _ _ _ shift), (weaken_value_through_replacement _ _ _ _ _ shift).
    rewrite <- (star_term_source_substitution _ _ _ _ term g).
    now apply family_value.
  + split.
    * change (observed_term f (val_total (wk_value k w)) ->
        value_total_image f vis' hid' bz' (itself (wk k (val_source w)) (Val (wk_value k w)))).
      rewrite total_eq. intro observation.
      apply (Logic.proj1 (observed_term_lowered _ _ _ _ _ shift)) in observation.
      destruct (projected_total observation) as (u & valid & target_total).
      exists (itself (wk l (val_source u)) (Val (wk_value l u))). split.
      -- apply itself_ok. unfold l. now apply family_value.
      -- change (val_total (wk_value l u) = sub f (val_total (wk_value k w))).
         pose proof (Logic.proj1 (star_term_weakened_projections _ _ _ _ valid l)) as total_u.
         change (val_total (wk_value l u) = wk l (val_total u)) in total_u.
         rewrite total_u, total_eq, target_total, (weaken_through_replacement _ _ _ _ _ shift). reflexivity.
    * change (observed_term f (wk k (val_source w)) ->
        observed_term f (val_total (wk_value k w)) -> observed_term f (val_map (wk_value k w)) ->
        family_projections_image f vis' hid' bz' (wk k (val_source w)) (Val (wk_value k w))).
      rewrite total_eq, map_eq. intros obsN obsE obsMap.
      apply (Logic.proj1 (observed_term_lowered _ _ _ _ _ shift)) in obsN, obsE, obsMap.
      destruct (projected obsN obsE obsMap) as (u & valid & new_source & new_total & new_map).
      exists (Val (wk_value l u)).
      pose proof (star_term_weakened_projections _ _ _ _ valid l) as (total_u & map_u & _).
      change (val_total (wk_value l u) = wk l (val_total u)) in total_u.
      change (val_map (wk_value l u) = wk l (val_map u)) in map_u.
      change (family_ok vis' hid' bz' (sub f (wk k (val_source w))) (Val (wk_value l u)) /\
        val_total (wk_value l u) = sub f (val_total (wk_value k w)) /\
        val_map (wk_value l u) = sub f (val_map (wk_value k w))).
      rewrite total_u, map_u, total_eq, map_eq, !(weaken_through_replacement _ _ _ _ _ shift).
      repeat split.
      -- rewrite <- new_source. unfold l. now apply family_value.
      -- now rewrite new_total.
      -- now rewrite new_map.
Qed.

Local Lemma relative_structure vis hid bz Z P m :
  m = match dir_of P with First => FirstOnly | Last => LastOnly end ->
  (cov_image vis hid bz Z \/ option_map (wk (total entry_size vis)) bz = Some Z) ->
  placed m [] (vis ++ hid) (Some Z) P ->
  placed_image m [] (vis ++ hid) (Some Z) P ->
  over_core Z (entries P) -> slice_image (vis ++ hid) Z [] (entries P) ->
  star_image vis hid bz (structure Z P).
Proof.
  intros mode baseIH placement IH over sliceIH f vis' hid' bz' frame.
  assert (exact_star : observed_term f Z -> observed_signature f P ->
    star_term vis' hid' bz' (structure (sub f Z) (sub_sg f P))).
  {
    intros obsZ obsP.
    pose proof (placement_replacement_hidden _ _ _ _ _ _ _ _ _ Z frame) as hidden.
    apply structure_ok with (m := m).
    - now destruct P.
    - destruct baseIH as [covIH | base_eq].
      + left. now apply covIH.
      + right. destruct bz as [B|]; [|discriminate].
      cbn [option_map] in base_eq. injection base_eq as <-.
      destruct (placement_replacement_under_visible _ _ _ _ _ _ _ _ _ frame) as (g & _ & base & shift).
      rewrite base, (weaken_through_replacement _ _ _ _ _ shift). reflexivity.
    - now apply IH.
    - rewrite substitute_entries_direction. now apply over_core_substituted_entries.
    - rewrite substitute_entries_direction.
      apply sliceIH.
      + inversion placement. eapply placed_entries_detached; eassumption.
      + repeat split; [exists f; repeat split; try reflexivity; intros j; symmetry; apply SignatureContextSubstitution.up_sub_zero|exact hidden|constructor].
      + now apply observed_signature_entries.
  }
  assert (from_total : observed_term f (gen P 0) ->
    star_term vis' hid' bz' (structure (sub f Z) (sub_sg f P))).
  { intro observed. apply exact_star; [now apply (observed_structure_base f Z P)|now apply observed_generated_signature in observed]. }
  split.
  + change (structure (sub (observation_substitution f) Z) (sub_sg (observation_substitution f) P) =
      structure Z P -> star_term vis' hid' bz' (structure (sub f Z) (sub_sg f P))).
    intro observed. injection observed as obsZ obsP. now apply exact_star.
  + split.
    * intro observed. exists (structure (sub f Z) (sub_sg f P)). split; [now apply from_total|reflexivity].
    * intros _ observed _. exists (structure (sub f Z) (sub_sg f P)). split; [now apply from_total|].
      split; [now apply structure_source_substitution|now split].
Qed.

Local Lemma placement_replacement_nested_base f vis hid bz vis' hid' bz' b :
  ins f vis hid bz vis' hid' bz' -> b = bz \/ bz = None ->
  exists b', (b' = bz' \/ bz' = None) /\ ins f vis hid b vis' hid' b'.
Proof.
  destruct 1 as [before after hid bz f safe eqf|before after vis bz f safe eqf]; intro based.
  - exists b. split; [exact based|now apply replace_visible].
  - exists (option_map (sub (replacement_sub before removed pad)) b). split.
    + destruct based as [->| ->]; [now left|now right].
    + now apply replace_hidden.
Qed.

Local Lemma placement_replacement_family :
  (forall vis hid bz t, cov vis hid bz t -> cov_image vis hid bz t) /\
  (forall vis hid bz t, fixed vis hid bz t -> fixed_image vis hid bz t) /\
  (forall m vis hid bz P, placed m vis hid bz P -> placed_image m vis hid bz P) /\
  (forall m vis hid bz es, all_entries m vis hid bz es -> entries_image m vis hid bz es) /\
  (forall m vis hid bz es e, entry_ok m vis hid bz es e -> entry_image m vis hid bz es e) /\
  (forall m vis hid bz es Xs Z, between m vis hid bz es Xs Z -> between_image m vis hid bz es Xs Z) /\
  (forall vis hid bz es t, from_carrier vis hid bz es t -> carrier_image vis hid bz es t) /\
  (forall vis hid bz N P n, fixed_map vis hid bz N P n -> fixed_map_image vis hid bz N P n) /\
  (forall vis hid bz w, star_term vis hid bz w -> star_image vis hid bz w) /\
  (forall vis hid bz N F, family_ok vis hid bz N F -> family_image vis hid bz N F) /\
  (forall hid Z vis S_ q, lies_over hid Z vis S_ q -> lies_image hid Z vis S_ q) /\
  (forall hid Z vis Xs q, list_over hid Z vis Xs q -> list_image hid Z vis Xs q) /\
  (forall hid Z vis es, sliced hid Z vis es -> slice_image hid Z vis es) /\
  (forall hid Z N E p, slice_value_origin hid Z N E p -> origin_image hid Z N E p).
Proof.
  apply (ambient_placement_ind cov_image fixed_image placed_image entries_image entry_image
    between_image carrier_image fixed_map_image star_image family_image lies_image list_image slice_image origin_image).
  - intros vis hid bz t fixed IH f vis' hid' bz' frame support. now apply cov_fixed, IH.
  - intros vis hid bz i place f vis' hid' bz' frame _.
    change (cov vis' hid' bz' (f i)).
    destruct (placement_replacement_place _ _ _ _ _ _ _ _ _ _ frame place) as [(j & moved & selected) | erased].
    + rewrite moved. now apply cov_carrier.
    + rewrite erased. apply cov_fixed, fixed_over. exists top. reflexivity.
  - intros vis hid bz b P i m carrier index direction based placed IH f vis' hid' bz' frame support.
    apply observed_generated_signature in support.
    destruct (placement_replacement_nested_base _ _ _ _ _ _ _ _ frame based)
      as (b' & based' & nested_frame).
    change (cov vis' hid' bz' (gen (sub_sg f P) i)).
    apply cov_form with (m := m) (b := b').
    + rewrite substituted_signature_entry_size, substitute_entries_direction.
      now apply carrier_at_substituted_entries.
    + now rewrite substituted_signature_entry_size.
    + now destruct P.
    + exact based'.
    + exact (IH f vis' hid' b' nested_frame support).
  - intros vis hid bz t fixed f vis' hid' bz' frame _.
    apply fixed_over. eapply placement_replacement_over_ctx; eassumption.
  - intros vis hid Z N E p origin IH f vis' hid' bz' frame support.
    destruct (observed_origin_image_below _ _ _ _ _ _ _ _ _ _ frame origin IH)
      as (g & base & shift & transport).
    apply (Logic.proj1 (observed_term_lowered _ _ _ _ _ shift)) in support.
    rewrite base, (weaken_through_replacement _ _ _ _ _ shift).
    eapply fixed_total. exact (transport support).
  - intros vis hid Z f vis' hid' bz' frame _.
    destruct (placement_replacement_under_visible _ _ _ _ _ _ _ _ _ frame)
      as (g & _ & base & shift).
    cbn [option_map] in base. rewrite base.
    change (fixed vis' hid' (Some (sub g Z)) (sub f (wk (total entry_size vis) (core Z)))).
    rewrite (weaken_through_replacement _ _ _ _ _ shift), core_ambient_substitution.
    apply fixed_core.
  - intros m vis hid bz P entries IH full closed f vis' hid' bz' frame support.
    apply placed_sg; rewrite substitute_entries_direction.
    + apply IH; [exact frame|now apply observed_signature_entries].
    + now apply full_entries_substitution.
    + now apply closed_substituted_entries.
  - intros m vis hid bz f vis' hid' bz' frame _. apply no_entries.
  - intros m vis hid bz e es all allIH head headIH f vis' hid' bz' frame support.
    apply observed_entries_cons in support as [head_support tail_support].
    change (all_entries m vis' hid' bz' (Es f (e :: es))). rewrite substitute_entries_cons.
    apply more_entries; [now apply allIH|].
    apply headIH; [eapply placed_entries_detached; exact all|exact frame|exact head_support].
  - intros m vis hid bz es closed safe f vis' hid' bz' frame _. apply ok_carrier. now apply closed_substituted_entries.
  - intros m vis hid bz es B mode fixed IH safe f vis' hid' bz' frame support.
    rewrite substitute_entries_cons. apply ok_proj; [exact mode|].
    apply IH; [|now unfold observed_entry, observed_term in *; injection support].
    change (ins (lift (carrier :: es) f) ((carrier :: es) ++ vis) hid bz
      (Es f (carrier :: es) ++ vis') hid' bz').
    now apply placement_replacement_under.
  - intros m vis hid bz es v s mode shape safe f vis' hid' bz' frame _.
    apply ok_el; [exact mode|].
    destruct es as [|e es]; [contradiction|].
    rewrite substitute_entries_cons. destruct e; try contradiction.
    + exact shape.
    + eapply placement_replacement_base_present; eassumption.
  - intros m vis hid bz es A r closed maps records sides IH target safe f vis' hid' bz' frame support.
    pose proof (observed_field_type _ _ _ support) as type_support.
    destruct (observed_map_boundaries _ _ maps type_support) as [inputs_support target_support].
    change (entry_ok m vis' hid' bz' (Es f es) (field (sub_ty (lift es f) A) r)).
    apply ok_field.
    + now apply closed_substituted_entries.
    + now apply of_maps_substitution.
    + rewrite base_type_substitution by exact maps. now apply placement_recorded_list.
    + rewrite base_type_substitution by exact maps. exact (IH safe _ _ _ _ frame inputs_support target_support).
    + rewrite target_el_of_substituted_entries, star_type_substitution, base_type_substitution by exact maps.
      cbn [fst]. unfold sub_args. now rewrite length_map.
  - intros m vis hid bz es A r w mode projection earlier safe f vis' hid' bz' frame _.
    rewrite substitute_entries_cons.
    apply ok_over; [exact mode|now rewrite target_projection_of_substituted_entries|].
    change (over_ctx 1 (sub (lift (field A r :: es) f) w)).
    cbn [total entry_size].
    rewrite (SourceSubstitution.sub_agree _ _ _ (fun j => eq_sym (up_sub_nested f 1 (total entry_size es) j))).
    now apply over_ctx_ambient_substitution.
  - intros m vis hid bz es w r X v s G mode earlier unprojected declaration term IH sign record
      safe f vis' hid' bz' frame support.
    change (entry_ok m vis' hid' bz' (Es f es) (over_value (sub_value (lift es f) w) r)).
    apply ok_over_value with (X := X) (v := v) (s := s) (G := G).
    + exact mode.
    + apply value_over_ctx_declaration; [|exact earlier].
      destruct (declared es) as [[D records] o]. now destruct declaration as [-> _].
    + now apply unprojected_substitution.
    + exact (star_value_declaration_substitution _ _ _ _ _ _ _ _ _ _ term declaration).
    + pose proof (placement_replacement_under _ _ _ _ _ _ _ _ _ _ frame safe) as local_frame.
      apply (Logic.proj1 (IH _ _ _ _ local_frame)).
      exact (observed_over_value _ (over_value w r) w eq_refl support).
    + now rewrite value_sign_substitution.
    + rewrite (Logic.proj1 (star_term_projections_substitution _ _ _ _ term _)).
      now apply recorded_substituted_entries.
  - intros m vis hid bz es w c i r k g A t u v s G mode earlier unprojected declaration family gap inverse records
      safe f vis' hid' bz' frame _.
    change (entry_ok m vis' hid' bz' (Es f es)
      (over_cell (sub (lift es f) w) (sub (lift es f) c) (sub_args (lift es f) i) r)).
    eapply ok_over_cell with (k := k) (g := g) (A := sub_ty (lift es f) A)
      (t := sub (lift es f) t) (u := sub (lift es f) u) (v := v) (s := s) (G := G).
    + exact mode.
    + change (Forall (over_ctx (from_declaration (Es f es))) (sub_args (lift es f) (w :: c :: i))).
      unfold sub_args. rewrite Forall_map. eapply Forall_impl; [|exact earlier].
      intros a. apply over_ctx_declaration. now rewrite declaration.
    + now apply unprojected_substitution.
    + now apply cell_declaration_substitution.
    + now rewrite target_el_of_substituted_entries.
    + exact gap.
    + unfold sub_args. rewrite length_map. now destruct k, A.
    + destruct (declared es) as [[B rs] o] eqn:decl.
      exact (recorded_cell_transport_inputs_substitution _ _ B rs o k g A t u v s G r decl declaration family records).
  - intros m vis hid bz es k F G r bs mode closed Fterm FIH Gterm GIH source signs
      last lastIH other otherIH target targetIH boundaries record safe f vis' hid' bz' frame support.
    destruct (observed_star_cell_values _ (star_cell k F G r bs) F G eq_refl support) as [obsF obsG].
    assert (obsSource : observed_term (lift es f) (val_source F)) by now apply (observed_star_source _ _ _ _ _ Fterm).
    assert (obsTarget : observed_term (lift es f) (val_total (snd (star_ends F G))))
      by now apply (observed_star_target _ _ _ _ _ _ Fterm Gterm).
    change (entry_ok m vis' hid' bz' (Es f es)
      (star_cell k (sub_value (lift es f) F) (sub_value (lift es f) G) r
        (map (fun b => (sub (lift es f) (fst b), sub (lift es f) (snd b))) bs))).
    pose proof (placement_replacement_under _ _ _ _ _ _ _ _ _ _ frame safe) as local_frame.
    apply ok_star_cell.
    + exact mode.
    + now apply closed_substituted_entries.
    + exact (Logic.proj1 (FIH _ _ _ _ local_frame) obsF).
    + exact (Logic.proj1 (GIH _ _ _ _ local_frame) obsG).
    + now rewrite (star_term_source_substitution _ _ _ _ Fterm), (star_term_source_substitution _ _ _ _ Gterm), source.
    + now rewrite !value_sign_substitution.
    + intros last_mode. rewrite (star_term_source_substitution _ _ _ _ Fterm).
      exact (lastIH last_mode safe f vis' hid' bz' frame obsSource).
    + intros not_last. rewrite (star_term_source_substitution _ _ _ _ Fterm).
      now apply (otherIH not_last).
    + rewrite (star_target_substitution _ _ _ _ _ _ Fterm Gterm).
      eapply star_cov_frame; [exact local_frame| |exact target].
      intros Xs Ys B frame'. exact (targetIH _ _ _ _ frame' obsTarget).
    + rewrite length_map. intros nonempty. apply boundaries. now intros ->.
    + exact (star_record_substitution _ _ _ _ _ _ _ _ Fterm Gterm record).
  - intros vis hid bz es w r X v s G earlier unprojected declaration term IH sign record
      safe f vis' hid' bz' frame support.
    change (entry_ok AnySignature vis' hid' bz' (Es f es) (over_value_first (sub_value (lift es f) w) r)).
    apply ok_over_value_first with (X := X) (v := v) (s := s) (G := G).
    + apply value_over_ctx_declaration; [|exact earlier].
      destruct (declared es) as [[D records] o]. now destruct declaration as [-> _].
    + now apply unprojected_substitution.
    + exact (star_value_declaration_substitution _ _ _ _ _ _ _ _ _ _ term declaration).
    + pose proof (placement_replacement_under _ _ _ _ _ _ _ _ _ _ frame safe) as local_frame.
      apply (Logic.proj1 (IH _ _ _ _ local_frame)).
      exact (observed_over_value _ (over_value_first w r) w eq_refl support).
    + now rewrite value_sign_substitution.
    + rewrite (Logic.proj1 (star_term_projections_substitution _ _ _ _ term _)).
      now apply recorded_substituted_entries.
  - intros vis hid bz es w r k g A t u v s G earlier unprojected declaration family gap records
      safe f vis' hid' bz' frame _.
    change (entry_ok AnySignature vis' hid' bz' (Es f es) (over_cell_first (sub (lift es f) w) r)).
    eapply ok_over_cell_first with (k := k) (g := g) (A := sub_ty (lift es f) A)
      (t := sub (lift es f) t) (u := sub (lift es f) u) (v := v) (s := s) (G := G).
    + apply over_ctx_declaration; [now rewrite declaration|exact earlier].
    + now apply unprojected_substitution.
    + now apply cell_declaration_substitution.
    + now rewrite target_el_of_substituted_entries.
    + exact gap.
    + destruct (declared es) as [[B rs] o] eqn:decl.
      exact (recorded_cell_transport_inputs_substitution _ _ B rs o k g A t u v s G r decl declaration family records).
  - intros vis hid bz es F G r bs closed Fterm FIH Gterm GIH source signs cov IH target targetIH record
      safe f vis' hid' bz' frame support.
    destruct (observed_star_cell_values _ (star_cell_first F G r bs) F G eq_refl support) as [obsF obsG].
    assert (obsSource : observed_term (lift es f) (val_source F)) by now apply (observed_star_source _ _ _ _ _ Fterm).
    assert (obsTarget : observed_term (lift es f) (val_total (snd (star_ends F G))))
      by now apply (observed_star_target _ _ _ _ _ _ Fterm Gterm).
    change (entry_ok AnySignature vis' hid' bz' (Es f es)
      (star_cell_first (sub_value (lift es f) F) (sub_value (lift es f) G) r
        (map (fun b => (sub (lift es f) (fst b), sub (lift es f) (snd b))) bs))).
    pose proof (placement_replacement_under _ _ _ _ _ _ _ _ _ _ frame safe) as local_frame.
    apply ok_star_cell_first.
    + now apply closed_substituted_entries.
    + exact (Logic.proj1 (FIH _ _ _ _ local_frame) obsF).
    + exact (Logic.proj1 (GIH _ _ _ _ local_frame) obsG).
    + now rewrite (star_term_source_substitution _ _ _ _ Fterm), (star_term_source_substitution _ _ _ _ Gterm), source.
    + now rewrite !value_sign_substitution.
    + rewrite (star_term_source_substitution _ _ _ _ Fterm). now apply IH.
    + rewrite (star_target_substitution _ _ _ _ _ _ Fterm Gterm).
      eapply star_cov_frame; [exact local_frame| |exact target].
      intros Xs Ys B frame'. exact (targetIH _ _ _ _ frame' obsTarget).
    + exact (star_record_substitution _ _ _ _ _ _ _ _ Fterm Gterm record).
  - intros m vis hid bz es Xs Z mode sources sourceIH target targetIH pure safe f vis' hid' bz' frame inputs_support target_support.
    pose proof (placement_replacement_under _ _ _ _ _ _ _ _ _ _ frame safe) as local_frame.
    apply between_any; [exact mode| | |now apply not_total_ambient_substitution].
    + eapply observed_forall_image; [exact sourceIH|exact inputs_support|].
      intros X IH observation. now apply IH.
    + now apply targetIH.
  - intros m vis hid bz es Xs i mode sources sourceIH carrier safe f vis' hid' bz' frame inputs_support _.
    change (between m vis' hid' bz' (Es f es) (sub_args (lift es f) Xs) (lift es f i)).
    rewrite up_sub_keeps by now apply carrier_at_inside.
    apply between_first; [exact mode| |now apply carrier_at_substituted_entries].
    eapply observed_forall_image; [exact sourceIH|exact inputs_support|].
    intros X IH observation. apply IH; [now apply placement_replacement_under|exact observation].
  - intros m vis hid bz es Ks X Ks' Z mode before beforeIH source sourceIH after afterIH
      target targetIH pure safe f vis' hid' bz' frame inputs_support target_support.
    apply observed_args_app_cons in inputs_support as (before_support & source_support & after_support).
    pose proof (placement_replacement_under _ _ _ _ _ _ _ _ _ _ frame safe) as local_frame.
    change (between m vis' hid' bz' (Es f es) (sub_args (lift es f) (Ks ++ X :: Ks'))
      (sub (lift es f) Z)).
    unfold sub_args. rewrite map_app. cbn [map].
    apply between_last; [exact mode| |now apply sourceIH| | |now apply not_total_ambient_substitution].
    + eapply observed_forall_image; [exact beforeIH|exact before_support|].
      intros Y IH observation. now apply IH.
    + eapply observed_forall_image; [exact afterIH|exact after_support|].
      intros Y IH observation. now apply IH.
    + now apply targetIH.
  - intros vis hid bz es i carrier safe f vis' hid' bz' frame _.
    change (from_carrier vis' hid' bz' (Es f es) (lift es f i)).
    rewrite up_sub_keeps by now apply carrier_at_inside.
    apply from_X. now apply carrier_at_substituted_entries.
  - intros vis hid bz es i N P n x flip g carrier gap fixedN NIH fixedP PIH fixedn nIH
      safe f vis' hid' bz' frame support.
    pose proof (placement_replacement_under _ _ _ _ _ _ _ _ _ _ frame safe) as local_frame.
    destruct (observed_comma_arguments _ _ _ _ _ _ _ _ _ support) as (obsN & _ & obsP & obsn & _).
    change (from_carrier vis' hid' bz' (Es f es)
      (sub (lift es f) (gen (comma_ob_sg flip g N (var i) P n x) 0))).
    rewrite comma_gen_substitution.
    change (from_carrier vis' hid' bz' (Es f es)
      (gen (comma_ob_sg flip g (sub (lift es f) N) (lift es f i)
        (sub (lift es f) P) (sub (lift es f) n) (sub (lift es f) x)) 0)).
    rewrite up_sub_keeps by now apply carrier_at_inside.
    apply from_XN; [now apply carrier_at_substituted_entries|exact gap|now apply NIH|now apply PIH|now apply nIH].
  - intros vis hid bz es i N F x M G flip r carrier absent fixedN NIH familyF FIH familyG GIH
      safe f vis' hid' bz' frame support.
    pose proof (placement_replacement_under _ _ _ _ _ _ _ _ _ _ frame safe) as local_frame.
    destruct (observed_star_comma_objects _ _ _ _ _ _ _ _ _ _ support) as (obsN & _).
    destruct (observed_star_comma_families _ _ _ _ _ _ _ _ _ _ support) as (obsF & obsG).
    change (from_carrier vis' hid' bz' (Es f es)
      (sub (lift es f) (gen (star_comma_sg flip N (var i) F x M G r) 0))).
    rewrite star_comma_gen_substitution.
    assert (kept : sub (lift es f) (var i) = var i) by (apply up_sub_keeps; now apply carrier_at_inside).
    rewrite kept. apply from_XN_star.
    + now apply carrier_at_substituted_entries.
    + destruct x; [discriminate|]. intros _. now rewrite (absent eq_refl), kept.
    + now apply NIH.
    + exact (Logic.proj1 (FIH _ _ _ _ local_frame) obsF).
    + exact (Logic.proj1 (GIH _ _ _ _ local_frame) obsG).
  - intros vis hid bz N P n fixed f vis' hid' bz' frame _ _ _.
    apply fixed_map_over. eapply placement_replacement_over_ctx; eassumption.
  - intros vis hid Z N E p origin IH k f vis' hid' bz' frame obsE _ _.
    destruct (observed_origin_image_below _ _ _ _ _ _ _ _ _ _ frame origin IH)
      as (g & base & shift & transport).
    apply (Logic.proj1 (observed_term_lowered _ _ _ _ _ shift)) in obsE.
    unfold fixed_map_image, k.
    rewrite base, !(weaken_through_replacement _ _ _ _ _ shift).
    apply fixed_map_total. exact (transport obsE).
  - intros vis hid bz S t N F original IH f vis' hid' bz' replacement.
    destruct (IH f vis' hid' bz' replacement) as (exact_family & _ & projected).
    split.
    + intro observed. apply pulled_ok. apply exact_family. now apply observed_family_of_pulled in observed.
    + split.
      * intro observed. apply projected_image_total.
        exact (projected_pulled_image f vis hid bz vis' hid' bz' S t N F original projected observed).
      * intros _ observed _. exact (projected_pulled_image f vis hid bz vis' hid' bz' S t N F original projected observed).
  - intros vis hid bz N F original IH f vis' hid' bz' replacement.
    destruct (IH f vis' hid' bz' replacement) as (exact_family & total & projected).
    split; [intro observed; apply itself_ok; apply exact_family; now apply observed_family_of_value in observed|].
    split; [exact total|].
    intros obsN obsE obsMap. destruct (projected obsN obsE obsMap) as (F' & image & total_eq & map_eq).
    exists (itself (sub f N) F'). split; [now constructor|now repeat split].
  - intros vis hid bz Z P m mode original_base base placement IH over slice sliceIH.
    apply (relative_structure vis hid bz Z P m mode); try assumption.
    now destruct base as [_ original | equal _]; [left|right].
  - intros vis hid bz N v s G fixed parts size f vis' hid' bz' replacement.
    assert (original : family_ok vis hid bz N (Fam v s G)) by now apply family_over.
    assert (image : family_ok vis' hid' bz' (sub f N) (sub_fam f (Fam v s G))).
    {
      apply family_over.
      + eapply placement_replacement_over_ctx; eassumption.
      + change (Forall (over_ctx (total entry_size (vis' ++ hid'))) (sub_args f G)).
        unfold sub_args. rewrite Forall_map. eapply Forall_impl; [|exact parts].
        intros t given. eapply placement_replacement_over_ctx; eassumption.
      + change (length (sub_args f G) = fib_size). unfold sub_args. now rewrite length_map.
    }
    destruct (family_image_from_exact f vis hid bz vis' hid' bz' N (Fam v s G) original image)
      as [total projected].
    now repeat split.
  - intros vis hid bz i F found f vis' hid' bz' replacement.
    assert (original : family_ok vis hid bz (var i) F) by now apply family_el.
    assert (image : observed_term f (fam_total F) ->
      family_ok vis' hid' bz' (sub f (var i)) (sub_fam f F)).
    {
      intro support.
      destruct (placement_replacement_el_at_observed_total _ _ _ _ _ _ _ _ _ _ _
        replacement found support) as (j & location & resolved).
      change (family_ok vis' hid' bz' (f i) (sub_fam f F)). rewrite location. now apply family_el.
    }
    split.
    + intro observed. apply image.
      pose proof (el_of_fibration_width _ _ _ found (var i)) as widths.
      destruct (value_projections_substitution (observation_substitution f) (itself (var i) F) widths)
        as [total_eq _].
      change (fam_total (sub_fam (observation_substitution f) F) =
        sub (observation_substitution f) (fam_total F)) in total_eq.
      unfold observed_term. rewrite <- total_eq. now rewrite observed.
    + split.
      * intro support. exact (Logic.proj1 (family_image_from_exact f vis hid bz vis' hid' bz'
          (var i) F original (image support))).
      * intros _ support _. exact (Logic.proj2 (family_image_from_exact f vis hid bz vis' hid' bz'
          (var i) F original (image support))).
  - exact relative_family_value.
  - intros hid Z vis f vis' hid' Z' frame _.
    unfold lies_image. rewrite subst_identity, (slice_frame_core _ _ _ _ _ _ _ frame).
    apply lies_core.
  - intros hid Z vis S_ q core source projection f vis' hid' Z' frame _.
    destruct frame as (_ & insertion & _). unfold lies_image.
    apply lies_fixed.
    + destruct (placement_replacement_under_visible _ _ _ _ _ _ _ _ _ insertion)
        as (g & [(-> & same & identity)|hidden] & base & shift).
      * injection same as same_base. now subst Z'.
      * cbn [option_map] in base. injection base as new_base. subst Z'.
        rewrite <- core_ambient_substitution.
        exact (placement_replacement_over_ctx _ _ _ [] _ _ [] _ _ _ hidden core).
    + exact (placement_replacement_over_ctx _ _ _ _ _ _ _ _ _ _ insertion source).
    + exact (placement_replacement_over_ctx _ _ _ _ _ _ _ _ _ _ insertion projection).
  - intros hid Z vis i A carrier lookup shape f vis' hid' Z' frame _.
    pose proof (carrier_at_inside _ _ carrier) as inside.
    assert (selected : carrier_at vis' (S i)).
    { destruct frame as ((g & _ & _ & <-) & _). now apply carrier_at_substituted_entries. }
    pose proof frame as geometry. destruct geometry as (_ & _ & _ & visible).
    destruct (sliced_carrier_declaration _ _ _ _ visible _ (Logic.proj2 (is_carrier_iff _ _) selected))
      as (j & B & same & lookup' & equation').
    injection same as <-. rewrite app_nil_r in lookup', equation'.
    change (lies_over hid' Z' vis' (f (S i)) (f i)).
    rewrite !(slice_frame_keeps _ _ _ _ _ _ _ _ frame) by lia.
    exact (lies_carrier _ _ _ _ _ selected lookup' equation').
  - intros hid Z vis i F q found source IH f vis' hid' Z' frame _.
    destruct frame as ((g & agree & base & entries) & insertion & safe & visible).
    destruct (protected_el_substitution g vis i F found) as [kept family].
    assert (frame : slice_frame hid Z vis f vis' hid' Z')
      by (split; [exists g; now repeat split|now repeat split]).
    assert (variable : sub f (var i) = var i).
    { change (f i = var i). now rewrite agree. }
    assert (support : observed_term f (var i)).
    {
      change (f i = var i) in variable. change (observation_substitution f i = var i).
      unfold observation_substitution. now rewrite variable.
    }
    pose proof (IH f _ _ _ frame support) as source'.
    assert (fixed_fam : sub_fam f F = F).
    { rewrite (RelativePlacementViews.sub_fam_agree _ _ _ agree). exact family. }
    pose proof (el_of_fibration_width _ _ _ found (var i)) as widths.
    destruct (value_projections_substitution f (itself (var i) F) widths) as [total_eq map_eq].
    change (fam_total (sub_fam f F) = sub f (fam_total F)) in total_eq.
    change (fam_map (sub_fam f F) = sub f (fam_map F)) in map_eq.
    rewrite fixed_fam in total_eq, map_eq.
    change (lies_over hid' Z' vis' (sub f (fam_total F))
      (sub f (thenm (fam_total F) (var i) (core_at vis Z) (fam_map F) q))).
    rewrite subst_thenm, <- total_eq, <- map_eq, variable, (slice_frame_core _ _ _ _ _ _ _ frame).
    rewrite variable in source'.
    apply lies_el with (i := i); [now rewrite <- entries, el_of_substituted_entries|exact source'].
  - intros hid Z vis E p origin IH k f vis' hid' Z' frame observed.
    destruct frame as (_ & insertion & _).
    destruct (placement_replacement_under_visible _ _ _ _ _ _ _ _ _ insertion)
      as (g & [(-> & same & identity)|hidden] & base & shift).
    + injection same as same_base. subst Z'. unfold lies_image, k.
      rewrite !(weaken_through_replacement _ _ _ _ _ shift).
      rewrite !(sub_tm_identity _ g identity). exact (lies_value _ _ _ _ _ origin).
    + unfold lies_image, k. rewrite !(weaken_through_replacement _ _ _ _ _ shift).
      apply lies_value.
      cbn [option_map] in base. injection base as new_base. subst Z'.
      rewrite <- core_ambient_substitution.
      apply (IH g _ _ hidden).
      change (observed_term f (wk (total entry_size vis) E)) in observed.
      now apply (Logic.proj1 (observed_term_lowered _ _ _ _ _ shift)) in observed.
  - intros hid Z vis flip S_ k q source IH f vis' hid' Z' frame observed.
    apply observed_disk_argument in observed.
    unfold lies_image.
    rewrite with_disk_substitution, disk_proj_substitution, (slice_frame_core _ _ _ _ _ _ _ frame).
    now apply lies_disk, IH.
  - intros hid Z vis P over placement IH slice sliceIH f vis' hid' Z' frame observed.
    apply observed_generated_signature in observed.
    change (lies_over hid' Z' vis' (gen (sub_sg f P) 0) (gen (sub_sg f P) 1)).
    assert (safe : detached_prefix (entries P))
      by (inversion placement; eapply placed_entries_detached; eassumption).
    destruct frame as (base & insertion & safe_vis & visible).
    apply lies_structure.
    + rewrite substitute_entries_direction. apply (over_core_substituted_entries f) in over.
      destruct (placement_replacement_under_visible _ _ _ _ _ _ _ _ _ insertion) as (g & _ & eq & shift).
      cbn [option_map] in eq. injection eq as eq.
      now rewrite (weaken_through_replacement _ _ _ _ _ shift), <- eq in over.
    + destruct P. exact (IH f vis' hid' (Some Z') insertion observed).
    + rewrite substitute_entries_direction. apply sliceIH; [exact safe|now repeat split|now apply observed_signature_entries].
  - intros hid Z vis flip g N X P n x q source IH data dataIH S_ f vis' hid' Z' frame observed.
    destruct (observed_comma_arguments _ _ _ _ _ _ _ _ _ observed) as (obsN & obsX & _).
    unfold lies_image, S_.
    rewrite subst_thenm, !comma_gen_substitution, (slice_frame_core _ _ _ _ _ _ _ frame).
    apply lies_comma; [now apply IH|].
    destruct dataIH as [fixed fixed_unit|fibre_data fibre].
    + left. destruct frame as (_ & insertion & _). destruct fixed as (fixedN & fixedP & fixedn).
      repeat split; eapply placement_replacement_over_ctx; eassumption.
    + destruct fibre as [base base_unit rest tail]. destruct tail as [same same_unit original fibreIH].
      right. rewrite base, same, (slice_frame_core _ _ _ _ _ _ _ frame).
      repeat split; now apply fibreIH.
  - intros hid Z vis flip N X F x M G r q source IH fixed S_ f vis' hid' Z' frame observed.
    destruct (observed_star_comma_objects _ _ _ _ _ _ _ _ _ _ observed) as (_ & obsX).
    unfold lies_image, S_.
    rewrite subst_thenm, !star_comma_gen_substitution, (slice_frame_core _ _ _ _ _ _ _ frame).
    apply lies_star_comma; [now apply IH|].
    destruct frame as (_ & insertion & _). eapply placement_replacement_over_ctx; eassumption.
  - intros hid Z vis S_ q source IH f vis' hid' Z' frame observed.
    change (list_over hid' Z' vis' [sub f S_] (sub f q)).
    apply over_one. exact (IH _ _ _ _ frame (Forall_inv observed)).
  - intros hid Z vis flip S_ k q source IH f vis' hid' Z' frame observed.
    apply observed_disk_list_argument in observed.
    unfold list_image.
    rewrite on_disk_substitution, list_proj_substitution, (slice_frame_core _ _ _ _ _ _ _ frame).
    now apply over_disk, IH.
  - intros hid Z vis safe f vis' hid' Z' frame _. apply sliced_nil.
  - intros hid Z vis es p tail tailIH C projection safe f vis' hid' Z' frame observed.
    apply observed_entries_cons in observed as [_ tail_obs].
    apply observed_entries_cons in tail_obs as [_ tail_obs].
    assert (safe_es : detached_prefix es) by (apply cons_detached_tail in safe; now apply cons_detached_tail in safe).
    change (sliced hid' Z' vis' (Es f (p :: carrier :: es))).
    rewrite !substitute_entries_cons.
    change (sliced hid' Z' vis' (sub_entry (lift (carrier :: es) f) p :: carrier :: Es f es)).
    apply sliced_carrier; [now apply tailIH|].
    destruct frame as ((g & agree & -> & <-) & _).
    unfold C in projection. destruct projection as [->|[r ->]].
    + left.
      change (proj (sub (lift (carrier :: es) f) (core_at ((carrier :: es) ++ vis) Z)) =
        proj (core_at (carrier :: Es f es ++ Es g vis) (sub g Z))).
      rewrite (slice_core_at_local _ _ _ _ _ agree), substitute_entries_cons. reflexivity.
    + right. exists r.
      change (field (maps [lift (carrier :: es) f 0]
          (sub (lift (carrier :: es) f) (core_at ((carrier :: es) ++ vis) Z))) r =
        field (maps [var 0] (core_at (carrier :: Es f es ++ Es g vis) (sub g Z))) r).
      rewrite (slice_core_at_local _ _ _ _ _ agree), substitute_entries_cons.
      rewrite up_sub_keeps; [reflexivity|cbn [total entry_size]; lia].
  - intros hid Z vis es e shape tail tailIH safe f vis' hid' Z' frame observed.
    apply observed_entries_cons in observed as [_ tail_obs].
    change (sliced hid' Z' vis' (Es f (e :: es))). rewrite substitute_entries_cons.
    apply sliced_star; [now destruct e|].
    apply tailIH; [now apply cons_detached_tail in safe|exact frame|exact tail_obs].
  - intros hid Z vis es A r Xs i q q' w tail tailIH base carrier sources sourcesIH target targetIH right
      safe f vis' hid' Z' frame observed.
    apply observed_entries_cons in observed as [_ observed].
    apply observed_entries_cons in observed as [type_obs tail_obs].
    apply cons_detached_tail in safe. apply cons_detached_tail in safe.
    pose proof (tailIH safe f _ _ _ frame tail_obs) as tail'.
    pose proof (slice_frame_extend _ _ _ _ _ _ _ _ frame safe tail') as extended.
    assert (kept : sub (lift es f) (var i) = var i) by (apply up_sub_keeps; now apply carrier_at_inside).
    pose proof (PlacesAmbientPlacement.slice_base_type_maps _ _ _ _ _ _ _ base sources) as maps.
    apply observed_field_type in type_obs.
    destruct (observed_map_boundaries _ _ maps type_obs) as (obsInputs & obsTarget).
    rewrite base in obsInputs, obsTarget. cbn [fst snd] in obsInputs, obsTarget.
    pose proof (sourcesIH (lift es f) _ _ _ extended obsInputs) as sources'.
    pose proof (targetIH (lift es f) _ _ _ extended obsTarget) as target'.
    rewrite kept in target'.
    change (sliced hid' Z' vis' (Es f (over w :: field A r :: es))).
    rewrite !substitute_entries_cons.
    change (sliced hid' Z' vis' (over (sub (up_sub (1 + total entry_size es) f) w) ::
      field (sub_ty (lift es f) A) r :: Es f es)).
    rewrite (SourceSubstitution.sub_agree _ _ _ (fun j => eq_sym (up_sub_nested f 1 (total entry_size es) j))).
    eapply sliced_first with (i := i); [exact tail'| |now apply carrier_at_substituted_entries|exact sources'|exact target'|].
    + rewrite base_type_substitution, base by exact maps. cbn [fst snd]. now rewrite kept.
    + rewrite <- (slice_frame_core _ _ _ _ _ _ _ extended).
      now apply right_base_ambient_substitution.
  - intros hid Z vis es A r Xs T q tail tailIH base fixed sources sourcesIH safe f vis' hid' Z' frame observed.
    apply observed_entries_cons in observed as [entry_obs tail_obs].
    apply cons_detached_tail in safe.
    pose proof (tailIH safe f _ _ _ frame tail_obs) as tail'.
    pose proof (slice_frame_extend _ _ _ _ _ _ _ _ frame safe tail') as extended.
    pose proof (PlacesAmbientPlacement.slice_base_type_maps _ _ _ _ _ _ _ base sources) as maps.
    pose proof (observed_field_type _ _ _ entry_obs) as type_obs.
    destruct (observed_map_boundaries _ _ maps type_obs) as (obsInputs & obsTarget).
    rewrite base in obsInputs, obsTarget. cbn [fst snd] in obsInputs, obsTarget.
    pose proof (sourcesIH (lift es f) _ _ _ extended obsInputs) as sources'.
    change (sliced hid' Z' vis' (Es f (field A r :: es))).
    rewrite substitute_entries_cons.
    eapply sliced_fixed; [exact tail'| | |exact sources'].
    + rewrite base_type_substitution, base by exact maps. reflexivity.
    + destruct extended as (_ & insertion & _). eapply placement_replacement_over_ctx; eassumption.
  - intros hid Z vis es A r r' Xs T q q' w tail tailIH base sources sourcesIH target targetIH C right c
      safe f vis' hid' Z' frame observed.
    apply observed_entries_cons in observed as [_ observed].
    apply observed_entries_cons in observed as [type_obs tail_obs].
    apply cons_detached_tail in safe. apply cons_detached_tail in safe.
    pose proof (tailIH safe f _ _ _ frame tail_obs) as tail'.
    pose proof (slice_frame_extend _ _ _ _ _ _ _ _ frame safe tail') as extended.
    pose proof (PlacesAmbientPlacement.slice_base_type_maps _ _ _ _ _ _ _ base sources) as maps.
    apply observed_field_type in type_obs.
    destruct (observed_map_boundaries _ _ maps type_obs) as (obsInputs & obsTarget).
    rewrite base in obsInputs, obsTarget. cbn [fst snd] in obsInputs, obsTarget.
    pose proof (sourcesIH (lift es f) _ _ _ extended obsInputs) as sources'.
    pose proof (targetIH (lift es f) _ _ _ extended obsTarget) as target'.
    change (sliced hid' Z' vis' (Es f (field (eqT (ty_of (hom_of c)) (term c) w) r' :: field A r :: es))).
    rewrite !substitute_entries_cons.
    change (sliced hid' Z' vis'
      (field (sub_ty (up_sub (1 + total entry_size es) f) (eqT (ty_of (hom_of c)) (term c) w)) r' ::
       field (sub_ty (lift es f) A) r :: Es f es)).
    rewrite (sub_ty_ext _ _ _ (fun j => eq_sym (up_sub_nested f 1 (total entry_size es) j))).
    unfold c, C.
    rewrite PlacesAmbientSliceSyntax.slice_last_annotation_substitution by exact maps.
    rewrite (slice_frame_core _ _ _ _ _ _ _ extended).
    eapply sliced_last; [exact tail'| |exact sources'|exact target'|].
    + rewrite base_type_substitution, base by exact maps. reflexivity.
    + rewrite <- (slice_frame_core _ _ _ _ _ _ _ extended).
      now apply right_base_ambient_substitution.
  - intros hid Z vis es k F G r bs q tail tailIH term valueIH source sourceIH safe f vis' hid' Z' frame observed.
    apply observed_entries_cons in observed as [entry_obs tail_obs].
    apply cons_detached_tail in safe.
    pose proof (tailIH safe f _ _ _ frame tail_obs) as tail'.
    pose proof (slice_frame_extend _ _ _ _ _ _ _ _ frame safe tail') as extended.
    destruct (observed_star_cell_values _ (star_cell k F G r bs) F G eq_refl entry_obs) as [obsF _].
    pose proof (observed_star_source _ _ _ _ _ term obsF) as obsSource.
    pose proof (sourceIH (lift es f) _ _ _ extended obsSource) as source'.
    change (sliced hid' Z' vis' (Es f (star_cell k F G r bs :: es))).
    rewrite substitute_entries_cons.
    eapply sliced_cone; [exact tail'| |].
    + destruct extended as (_ & insertion & _). exact (Logic.proj1 (valueIH _ _ _ _ insertion) obsF).
    + rewrite (star_term_source_substitution _ _ _ _ term). exact source'.
  - intros hid Z i F found f hid' Z' frame observed.
    destruct (placement_replacement_el_at_observed_total _ _ _ [] _ _ [] _ _ _ _
      frame found observed) as (j & location & family).
    pose proof (el_of_fibration_width _ _ _ found (var i)) as widths.
    destruct (value_projections_substitution f (itself (var i) F) widths) as [total_eq map_eq].
    change (fam_total (sub_fam f F) = sub f (fam_total F)) in total_eq.
    change (fam_map (sub_fam f F) = sub f (fam_map F)) in map_eq.
    change (slice_value_origin hid' Z' (f i) (sub f (fam_total F)) (sub f (fam_map F))).
    rewrite location, <- total_eq, <- map_eq. now apply slice_origin_el.
  - intros hid Z B P term IH f hid' Z' frame observed.
    assert (over : over_core B (entries P)) by now inversion term.
    rewrite <- (structure_source_substitution f B P over).
    change (slice_value_origin hid' Z' (val_source (structure (sub f B) (sub_sg f P)))
      (gen (sub_sg f P) 0) (gen (sub_sg f P) 1)).
    apply slice_origin_structure. apply (Logic.proj1 (IH _ _ _ _ frame)).
    unfold observed_value. cbn [sub_value tr_value]. f_equal.
    + now apply (observed_structure_base f B P).
    + now apply observed_generated_signature in observed.
  - intros hid Z S t N E p input inputIH f hid' Z' frame observed.
    change (observed_term f (gen (pull_sg E S N p t) 0)) in observed.
    destruct (observed_pull_arguments _ _ _ _ _ _ _ observed) as (input_total & _).
    unfold pull. change (slice_value_origin hid' Z' (sub f S)
      (gen (sub_sg f (pull_sg E S N p t)) 0) (gen (sub_sg f (pull_sg E S N p t)) 2)).
    rewrite subst_pull_sg. apply slice_origin_pull.
    destruct inputIH as [source sourceIH | (base & total_eq & map_eq) _].
    + left. exact (sourceIH _ _ _ frame input_total).
    + right. split.
      * exact (placement_replacement_over_ctx _ _ _ [] _ _ [] _ _ _ frame base).
      * split.
        -- exact (placement_replacement_over_ctx _ _ _ [] _ _ [] _ _ _ frame total_eq).
        -- exact (placement_replacement_over_ctx _ _ _ [] _ _ [] _ _ _ frame map_eq).
Qed.
End Transport.


Local Lemma replacement_at_prefix removed pad es bz :
  placement_replacement removed pad (replace_variables removed pad)
    (removed ++ es) [] bz (pad ++ es) [] bz.
Proof.
  exact (replace_visible removed pad [] es [] bz _ I
    (fun i => eq_sym (SignatureContextSubstitution.up_sub_zero _ i))).
Qed.

Local Lemma covariance_after_replacing_prefix_at_base removed pad es bz Z :
  cov (removed ++ es) [] bz (wk (total entry_size removed) Z) ->
  cov (pad ++ es) [] bz (wk (total entry_size pad) Z).
Proof.
  intro covariance.
  pose proof (Logic.proj1 (placement_replacement_family removed pad)
    _ _ _ _ covariance _ _ _ _ (replacement_at_prefix removed pad es bz) (weakened_term_observed removed pad Z))
    as relocated.
  rewrite !wk_as_sub in relocated |- *.
  rewrite (sub_tm_comp Z (fun i => var (total entry_size removed + i))
    (replace_variables removed pad) (fun i => var (total entry_size pad + i))
    (replace_variables_at_suffix removed pad)) in relocated.
  exact relocated.
Qed.

Theorem covariance_after_replacing_prefix removed pad es Z :
  cov (removed ++ es) [] None (wk (total entry_size removed) Z) ->
  cov (pad ++ es) [] None (wk (total entry_size pad) Z).
Proof. apply covariance_after_replacing_prefix_at_base. Qed.

Theorem star_term_after_replacing_prefix_at_base removed pad es {bz} w :
  star_term (removed ++ es) [] bz (wk_value (total entry_size removed) w) ->
  star_term (pad ++ es) [] bz (wk_value (total entry_size pad) w).
Proof.
  intro placed.
  destruct (placement_replacement_family removed pad)
    as (_ & _ & _ & _ & _ & _ & _ & _ & star & _).
  pose proof (Logic.proj1 (star _ _ _ _ placed _ _ _ _ (replacement_at_prefix removed pad es bz))
    (weakened_value_observed removed pad w)) as relocated.
  unfold wk_value in relocated |- *. rewrite !ren_value_as_sub in relocated |- *.
  now rewrite (StructureSourceSubstitution.sub_value_comp w
    (fun i => var (total entry_size removed + i)) (replace_variables removed pad)
    (fun i => var (total entry_size pad + i))
    (replace_variables_at_suffix removed pad)) in relocated.
Qed.

Theorem star_term_after_replacing_prefix removed pad es w :
  star_term (removed ++ es) [] None (wk_value (total entry_size removed) w) ->
  star_term (pad ++ es) [] None (wk_value (total entry_size pad) w).
Proof. apply star_term_after_replacing_prefix_at_base. Qed.

Theorem covariance_after_arbitrary_cut_at_base later earlier bz S :
  cov (later ++ earlier) [] bz (wk (total entry_size later) S) ->
  cov earlier [] bz S.
Proof.
  intro covariance.
  pose proof (covariance_after_replacing_prefix_at_base later [] earlier bz S covariance) as lowered.
  cbn [app total] in lowered. now rewrite wk_zero in lowered.
Qed.

Theorem covariance_after_arbitrary_cut later earlier S :
  cov (later ++ earlier) [] None (wk (total entry_size later) S) ->
  cov earlier [] None S.
Proof. apply covariance_after_arbitrary_cut_at_base. Qed.

Theorem star_term_after_arbitrary_cut later earlier w :
  star_term (later ++ earlier) [] None (wk_value (total entry_size later) w) ->
  star_term earlier [] None w.
Proof.
  intro placed.
  pose proof (star_term_after_replacing_prefix later [] earlier w placed) as lowered.
  change (star_term earlier [] None (wkv 0 w)) in lowered.
  now rewrite wk_value_zero in lowered.
Qed.

Theorem covariance_after_prefix pad es Z :
  cov es [] None Z ->
  cov (pad ++ es) [] None (wk (total entry_size pad) Z).
Proof.
  intro covariance.
  apply (covariance_after_replacing_prefix [] pad).
  cbn [app total]. now rewrite wk_zero.
Qed.

Theorem covariance_after_morphism_dummies es Z :
  cov es [] None Z ->
  cov (dummies (total mor_size es) ++ es) [] None (wk (total mor_size es) Z).
Proof.
  intro covariance.
  pose proof (NaturalityAmbient.dummies_entry_size (total mor_size es) []) as width.
  rewrite app_nil_r, Nat.add_0_r in width.
  replace (wk (total mor_size es) Z)
    with (wk (total entry_size (dummies (total mor_size es))) Z)
    by now rewrite width.
  now apply covariance_after_prefix.
Qed.
