(* The point of the structured-value comparison over a varying base map. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping EqualityTelescopeFormation FiniteSubstitution
  JudgmentPresentations MorphismTelescopeFormation ObjectArrowTyping OrdinaryMorphismFormation
  PlacesAmbientSyntax Presupposition ProductProjectionTyping PullbackFormation RecordedSourceActions
  RenamingSound RuleWidths StructureSourceSubstitution StructuredValueInputs StructuredValueProjectionTyping
  ResidualFormation SelfPullReverseComposite SourceSubstitution Substitution SubstitutionJudgment
  TermFormation TypedRenaming.
Import ListNotations.

Local Definition base_map_type Y := maps [Y] Y.
Local Definition base_map_comparison Y :=
  cell Eq 1 (wk_ty 1 (base_map_type Y)) (var 0) (wk 1 (id_ob Y)).
Local Definition pull_point_motive W Y q :=
  eqT star (wk 2 W) (pull (wk 2 W) (wk 2 Y) (wk 2 Y) (wk 2 q) (var 1)).

Local Lemma pull_point_motive_instance W Y q f β :
  (pull_point_motive W Y q)[^ [β;f]] = Inv1 W (pull W Y Y q f).
Proof.
  change (eqT star ((wk 2 W)[! [β;f]])
    ((pull (wk 2 W) (wk 2 Y) (wk 2 Y) (wk 2 q) (var 1))[! [β;f]]) = Inv1 W (pull W Y Y q f)).
  rewrite pull_substitution. now rewrite !(SourceSubstitution.subst_args_cancel_wk [β;f]).
Qed.

Theorem structured_pull_point_typed Σ Γ W Y q f β :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ q (maps [W] Y)) -> derivable Σ (j_tm Γ f (maps [Y] Y)) ->
  derivable Σ (j_tm Γ β (eqT (maps [Y] Y) f (id_ob Y))) ->
  derivable Σ (j_tm Γ
    (con (ordinary_motive (ePt false 1 (maps [Y] Y) (id_ob Y)))
      (eqT star (wk 2 W) (pull (wk 2 W) (wk 2 Y) (wk 2 Y) (wk 2 q) (var 1)))
      (fst (self_pull W Y q)) [β;f])
    (Inv1 W (pull W Y Y q f))).
Proof.
  intros checked total base projection map_typed comparison_typed.
  set (A := base_map_type Y).
  set (I := id_ob Y).
  set (B := base_map_comparison Y).
  set (C := pull_point_motive W Y q).
  set (E := ePt false 1 A I).
  assert (id_typed : derivable Σ (j_tm Γ I A)) by (unfold I, A, base_map_type; now apply object_identity_typed).
  assert (A_formed : derivable Σ (j_ty Γ A)).
  { apply maps_formation_iff. split; [eapply term_context; exact base|]. now repeat constructor. }
  assert (gap : derivable Σ (j_side (s_gap Eq 1 A))).
  { eapply derive; [apply r_side; cbn [side_holds A base_map_type length]; now split|constructor]. }
  assert (T : telescope_contracts Σ Γ E [B; A] [refl (set_gap 1 (view A)) I; I]).
  {
    apply telescope_contracts_iff.
    exists (Contraction [j_ty Γ A; j_tm Γ I A; j_side (s_gap Eq 1 A)] [B; A]
      [refl (set_gap 1 (view A)) I; I] (fun D => j_side (s_cells D))).
    repeat split; try reflexivity. cbn [premises]. now repeat constructor.
  }
  destruct (equality_telescope_formation Σ Γ false 1 A I _ _ checked T) as [frame _].
  assert (total' : derivable Σ (j_tm (B :: A :: Γ) (wk 2 W) star)).
  { exact (weaken_typed_term_aligned Σ Γ [B; A] W star checked frame total). }
  assert (base' : derivable Σ (j_tm (B :: A :: Γ) (wk 2 Y) star)).
  { exact (weaken_typed_term_aligned Σ Γ [B; A] Y star checked frame base). }
  assert (projection' : derivable Σ (j_tm (B :: A :: Γ) (wk 2 q) (maps [wk 2 W] (wk 2 Y)))).
  { exact (weaken_typed_term_aligned Σ Γ [B; A] q (maps [W] Y) checked frame projection). }
  assert (var_typed : derivable Σ (j_tm (B :: A :: Γ) (var 1) (maps [wk 2 Y] (wk 2 Y)))).
  { exact (variable_derivable Σ (B :: A :: Γ) 1 A frame eq_refl). }
  assert (C_formed : derivable Σ (j_ty (B :: A :: Γ) C)).
  {
    unfold C, pull_point_motive. apply equality_type_formation_at_last_gap.
    - eapply derive; [apply r_star|now constructor; [exact frame|constructor]].
    - exact total'.
    - now apply pull_typed.
  }
  assert (allowed : derivable Σ (j_side (s_cells C))).
  { eapply derive; [apply r_side; cbn [side_holds C pull_point_motive]; discriminate|constructor]. }
  assert (point : derivable Σ (j_tm Γ (fst (self_pull W Y q)) (C[^ [refl (set_gap 1 (view A)) I;I]]))).
  { unfold C. rewrite pull_point_motive_instance. exact (Logic.proj1 (self_pull_typed Σ Γ W Y q checked total base projection)). }
  assert (args : derivable Σ (j_args Γ [β;f] [B;A])).
  {
    repeat (apply arguments_ext_iff; split).
    - apply arguments_empty_iff. exact (term_context Σ Γ W star total).
    - replace (A[^ []]) with A; [exact map_typed|].
      symmetry. apply sub_ty_identity. intro i. unfold at_.
      rewrite nth_overflow by (cbn [length]; lia). now rewrite Nat.sub_0_r.
    - unfold B, base_map_comparison, A, I in *.
      change (derivable Σ (j_tm Γ β
        (cell Eq 1 (maps [(wk 1 Y)[! [f]]] ((wk 1 Y)[! [f]])) f ((wk 1 (id_ob Y))[! [f]])))).
      now rewrite !(SourceSubstitution.subst_args_cancel_wk [f]).
  }
  change (derivable Σ (j_tm Γ (con (ordinary_motive E) C (fst (self_pull W Y q)) [β; f])
    (Inv1 W (pull W Y Y q f)))).
  rewrite <- pull_point_motive_instance with (β := β). fold C.
  eapply derive; [apply r_tm; reflexivity|].
  cbn [rule_tm motive_tel contracts_to E premises telescope point_ motive_condition condition app].
  now repeat constructor.
Qed.

Theorem structured_action_from_comparison Σ Γ W V Y X q f κ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ Y star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ q (maps [V] X)) -> derivable Σ (j_tm Γ f (maps [Y] X)) ->
  derivable Σ (j_tm Γ κ (Inv1 W (pull V Y X q f))) ->
  let B := pull_sg V Y X q f in
  derivable Σ (j_tm Γ (thenm W (gen B 0) V (cong_T star W (gen B 0) κ) (gen B 1))
    (maps [W] V)).
Proof.
  intros checked from_total to_total from_base to_base projection base_action comparison B.
  assert (pullback : derivable Σ (j_tm Γ (gen B 0) star)) by now apply pull_typed.
  apply thenm_typed; try assumption.
  - now apply object_arrow_typed.
  - now apply pull_first_projection_typed.
Qed.

Theorem structured_comparison_contraction Σ Γ P σ Z0 P0 Z1 P1 f p args :
  let w0 := structure Z0 P0 in let w1 := structure Z1 P1 in
  let S := val_source w0 in
  let vis := dummies (sg_mor P) ++ entries P in
  let Δ := morphism_frame P σ ++ Γ in
  let C := eqT star (val_total w0) (pull (val_total w1) S (val_source w1) (val_map w1) f) in
  let M := family_motive P σ [S] (Some (Cocart, After)) (motive_direct w0) (motive_after w1 f) in
  telescope_contracts Σ Γ (eMor P σ) (morphism_frame P σ) (morphism_point P σ) ->
  star_term vis [] None w0 -> star_term vis [] None w1 ->
  over_ctx (total entry_size vis) S ->
  derivable Σ (j_tm Δ S star) -> derivable Σ (j_ty Δ C) ->
  derivable Σ (j_tm Γ p (C[^ morphism_point P σ])) ->
  derivable Σ (j_args Γ args (morphism_frame P σ)) ->
  derivable Σ (j_tm Γ (con M C p args) (C[^ args])).
Proof.
  intros w0 w1 S vis Δ C M contract left right outer source formed point actual.
  apply telescope_contracts_iff in contract as (K & computed & frame & at_point & checked).
  assert (natural : displayed_natural P C (motive_data M)).
  {
    unfold M. apply displayed_values; cbn [motive_value_ok motive_value_term w0 w1 value_sign same_sign].
    - now constructor.
    - exact (conj left eq_refl).
    - exact (conj right I).
    - exact I.
    - exact I.
    - exact I.
    - left. reflexivity.
  }
  pose proof (typed_cell_endpoints Σ Δ Eq 0 star _ _ formed) as [initial destination].
  assert (guard : derivable Σ (motive_condition Γ K M C)).
  {
    change (derivable Σ (j_natural (telescope K ++ Γ) P C (motive_data M))).
    rewrite <- frame.
    eapply derive; [apply r_natural; exact natural|].
    change (Forall (derivable Σ) [j_tm Δ S star; j_tm Δ (val_total w0) star;
      j_tm Δ (pull (val_total w1) S (val_source w1) (val_map w1) f) star]).
    now repeat constructor.
  }
  unfold Δ in formed. rewrite frame in formed, actual. rewrite at_point in point.
  eapply derive; [apply r_tm; cbn [rule_tm motive_tel M]; rewrite computed; reflexivity|].
  apply Forall_app. split; [exact checked|].
  constructor; [exact formed|]. constructor; [exact guard|].
  constructor; [exact point|]. constructor; [exact actual|constructor].
Qed.

Definition structured_base_motive d es σ w :=
  let n := sg_size (Sg d es) in let m := sg_mor (Sg d es) in
  maps [val_source (wk_value (n + m) (sub_value (at_ σ) w))]
    (val_source (sub_value (fun i => if i <? n then var (m + i) else var (i + m)) w)).

Lemma structured_base_motive_as_maps d es σ Z P :
  over_core Z (entries P) ->
  let w := structure Z P in let n := sg_size (Sg d es) in let m := sg_mor (Sg d es) in
  structured_base_motive d es σ w =
  maps [wk (n + m) (val_source (sub_value (at_ σ) w))] (wk m (val_source w)).
Proof.
  intros core w n m. unfold structured_base_motive. fold n m. unfold w.
  assert (source : val_source (wk_value (n+m) (sub_value (at_ σ) (structure Z P))) =
    wk (n+m) (val_source (sub_value (at_ σ) (structure Z P)))).
  {
    unfold wk_value. rewrite ren_value_as_sub, StructureSourceSubstitution.structure_source_substitution_after by exact core.
    symmetry. apply wk_as_sub.
  }
  rewrite source.
  rewrite (structure_source_substitution (fun i => if i <? n then var (m + i) else var (i + m)) Z P core).
  now rewrite RecordedSourceActions.object_source_body.
Qed.

Theorem structured_base_identity_typed Σ Γ d es σ Z P :
  definitions_ok Σ -> over_core Z (entries P) ->
  let w := structure Z P in let Q := Sg d es in let m := sg_mor Q in
  let S := val_source w in let Y := val_source (sub_value (at_ σ) w) in
  let C := structured_base_motive d es σ w in
  derivable Σ (j_tm (sg_ctx es ++ Γ) S star) -> derivable Σ (j_args Γ σ (sg_ctx es)) ->
  cov (dummies m ++ es) [] None (wk m S) ->
  telescope_contracts Σ Γ (eMor Q σ) (morphism_frame Q σ) (morphism_point Q σ) ->
  derivable Σ (j_ctx (morphism_frame Q σ ++ Γ)) ->
  derivable Σ (j_args Γ (morphism_point Q σ) (morphism_frame Q σ)) ->
  let Sh := con (ordinary_motive (eMor (wk_sg 0 Q) (map (wk 0) σ)))
    (ren_ty (wk_in (sg_size Q + m) 0) C) (id_ob (wk 0 Y)) (morphism_point Q σ) in
  derivable Σ (j_tm Γ Sh (maps [Y] Y)) /\
  derivable Σ (j_tm Γ (conb (ordinary_motive (eMor Q σ)) C (id_ob Y))
    (eqT (maps [Y] Y) Sh (id_ob Y))).
Proof.
  intros checked core w Q m S Y C source args covariant contract frame point_args Sh.
  assert (Y_typed : derivable Σ (j_tm Γ Y star)).
  {
    unfold Y, w. rewrite structure_source_substitution by exact core.
    exact (substitute_relative_term Σ Γ _ σ S star checked args source).
  }
  assert (σ_width : length σ = sg_size Q).
  { change (length σ = total entry_size es). rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
  assert (width : length (one_mor d es σ) = m) by apply one_mor_length.
  assert (C_maps : C = maps [wk (sg_size Q + m) Y] (wk m S)).
  { exact (structured_base_motive_as_maps d es σ Z P core). }
  assert (inputs : Forall (fun X => derivable Σ (j_tm Γ X star)) [Y]) by now constructor.
  pose proof (morphism_frame_map_motive Σ Γ d es σ [Y] S checked frame
    inputs source covariant) as [formed natural].
  change (derivable Σ (j_ty (morphism_frame Q σ ++ Γ) (maps [wk (sg_size Q+m) Y] (wk m S)))) in formed.
  change (displayed_natural Q (maps [wk (sg_size Q+m) Y] (wk m S)) no_families) in natural.
  rewrite <- C_maps in formed, natural.
  assert (point_type : C[^ morphism_point Q σ] = maps [Y] Y).
  {
    rewrite C_maps. unfold morphism_point. change (dir_of Q) with d. change (entries Q) with es.
    change (maps [sub (at_ (one_mor d es σ ++ σ)) (wk (sg_size Q+m) Y)]
      (sub (at_ (one_mor d es σ ++ σ)) (wk m S)) = maps [Y] Y).
    rewrite (instantiate_shifted_structure_source m σ S (one_mor d es σ) width).
    rewrite instantiate_weakened_telescope_term by (rewrite length_app, σ_width, width; lia).
    unfold Y, w. now rewrite structure_source_substitution by exact core.
  }
  assert (identity : derivable Σ (j_tm Γ (id_ob Y) (C[^ morphism_point Q σ]))).
  { rewrite point_type. now apply object_identity_typed. }
  destruct (ordinary_morphism_contraction_rules Σ Γ Q σ C (id_ob Y)
    contract formed natural identity) as [beta action].
  specialize (action _ point_args). rewrite point_type in beta, action.
  assert (wk_args_zero : forall s, map (wk 0) s = s).
  { induction s as [|t ts IH]; cbn [map]; [reflexivity|now rewrite wk_zero, IH]. }
  unfold Sh. rewrite StructureSourceSubstitution.wk_sg_zero,
    StructureSourceSubstitution.wk_in_zero, wk_zero, wk_args_zero.
  exact (conj action beta).
Qed.

Theorem structured_source_point_from_base_covariance Σ Γ d es σ Z P :
  definitions_ok Σ -> over_core Z (entries P) ->
  let w := structure Z P in let Q := Sg d es in let m := sg_mor Q in
  let S := val_source w in let w0 := sub_value (at_ σ) w in
  let Y := val_source w0 in let W := val_total w0 in let q := val_map w0 in
  let C := structured_base_motive d es σ w in
  derivable Σ (j_tm (sg_ctx es ++ Γ) (val_total w) star) -> derivable Σ (j_args Γ σ (sg_ctx es)) ->
  cov (dummies m ++ es) [] None (wk m S) ->
  telescope_contracts Σ Γ (eMor Q σ) (morphism_frame Q σ) (morphism_point Q σ) ->
  derivable Σ (j_ctx (morphism_frame Q σ ++ Γ)) ->
  derivable Σ (j_args Γ (morphism_point Q σ) (morphism_frame Q σ)) ->
  let Sh := con (ordinary_motive (eMor (wk_sg 0 Q) (map (wk 0) σ)))
    (ren_ty (wk_in (sg_size Q + m) 0) C) (id_ob (wk 0 Y)) (morphism_point Q σ) in
  let β := conb (ordinary_motive (eMor Q σ)) C (id_ob Y) in
  derivable Σ (j_tm Γ
    (con (ordinary_motive (ePt false 1 (maps [Y] Y) (id_ob Y)))
      (eqT star (wk 2 W) (pull (wk 2 W) (wk 2 Y) (wk 2 Y) (wk 2 q) (var 1)))
      (fst (self_pull W Y q)) [β;Sh])
    (Inv1 W (pull W Y Y q Sh))).
Proof.
  intros checked core w Q m S w0 Y W q C typed args covariance contract frame point_args Sh β.
  destruct (StructuredValueProjectionTyping.structured_value_projection_typed Σ
    (sg_ctx es ++ Γ) Z P checked core typed) as [source _].
  destruct (StructuredValueInputs.instantiate_checked_structure_boundary Σ Γ (sg_ctx es) σ Z P
    checked core typed args) as (total & base & projection).
  destruct (structured_base_identity_typed Σ Γ d es σ Z P checked core source args
    covariance contract frame point_args) as [base_action comparison].
  exact (structured_pull_point_typed Σ Γ W Y q Sh β checked total base projection base_action comparison).
Qed.

Lemma instantiate_structured_base_action Q σ C Y args :
  let k := sg_size Q + sg_mor Q in
  length args = k ->
  (con (ordinary_motive (eMor (wk_sg k Q) (map (wk k) σ)))
    (ren_ty (wk_in k k) C) (id_ob (wk k Y)) (vs 0 k))[! args] =
  con (ordinary_motive (eMor Q σ)) C (id_ob Y) args.
Proof.
  intros k width.
  rewrite subst_mor_con.
  assert (signature : sub_sg (at_ args) (wk_sg k Q) = Q).
  {
    pose proof (instantiate_weakened_telescope_term k args (gen Q 0) width) as same.
    now injection same.
  }
  assert (sg_width : sg_size (wk_sg k Q) = sg_size Q).
  { rewrite ConeSubstitution.wk_sg_as_sub. apply substituted_signature_entry_size. }
  assert (mor_width : sg_mor (wk_sg k Q) = sg_mor Q).
  { rewrite ConeSubstitution.wk_sg_as_sub. apply substituted_signature_mor_size. }
  rewrite signature, sg_width, mor_width. fold k.
  assert (motive : sub_ty (up_sub k (at_ args)) (ren_ty (wk_in k k) C) = C).
  {
    rewrite ren_ty_as_sub. transitivity (sub_ty var C); [|now apply sub_ty_identity].
    apply sub_ty_comp. intro i.
    unfold wk_in, up_ren. destruct (i <? k) eqn:inside.
    - change (up_sub k (at_ args) i = var i).
      apply up_sub_keeps. now apply Nat.ltb_lt.
    - apply Nat.ltb_ge in inside.
      change (up_sub k (at_ args) (k + (k + (i-k))) = var i).
      replace (k + (k + (i-k))) with (k + i) by lia.
      assert (ambient : at_ args i = var (i - k)).
      { replace i with (k + (i - k)) at 1 by lia.
        now apply morphism_arguments_lookup_ambient. }
      rewrite up_sub_shift, ambient. change (var (k + (i-k)) = var i). f_equal. lia.
  }
  rewrite motive, instantiate_weakened_telescope_arguments, instantiate_telescope_variables,
    StructureSourceSubstitution.subst_id_ob, instantiate_weakened_telescope_term by exact width.
  reflexivity.
Qed.

Theorem instantiate_structured_comparison_motive d es Z P σ τ h :
  over_core Z (entries P) ->
  let Q := Sg d es in let n := sg_size Q in let m := sg_mor Q in let k := n + m in
  length h = m -> length τ = n ->
  let w := structure Z P in let w0 := sub_value (at_ σ) w in
  let wg := sub_value (fun i => if i <? n then var (m + i) else var (i + m)) w in
  let w1 := sub_value (at_ τ) w in
  let Y := val_source w0 in let W := val_total w0 in
  let C := structured_base_motive d es σ w in
  let f := con (ordinary_motive (eMor (wk_sg k Q) (map (wk k) σ)))
    (ren_ty (wk_in k k) C) (id_ob (wk k Y)) (vs 0 k) in
  (eqT star (val_total (wk_value k w0))
    (pull (val_total wg) (wk k Y) (val_source wg) (val_map wg) f))[^ h ++ τ] =
  Inv1 W (pull (val_total w1) Y (val_source w1) (val_map w1)
    (con (ordinary_motive (eMor Q σ)) C (id_ob Y) (h ++ τ))).
Proof.
  intros core Q n m k morphism_width target_width w w0 wg w1 Y W C f.
  assert (width : length (h ++ τ) = k) by (rewrite length_app, morphism_width, target_width; lia).
  assert (image : sub_value (at_ (h ++ τ)) wg = w1).
  {
    unfold wg, w1. apply StructureSourceSubstitution.sub_value_comp. intro i.
    destruct (i <? n); cbn [sub tr_tm]; rewrite ?(Nat.add_comm i m), <- morphism_width;
      apply AmbientOperationFormation.at_right.
  }
  assert (source_image : sub (at_ (h ++ τ)) (val_source wg) = val_source w1).
  {
    rewrite <- image. unfold wg, w. symmetry.
    now apply StructureSourceSubstitution.structure_source_substitution_after.
  }
  change (eqT star (sub (at_ (h ++ τ)) (wk k W))
    (sub (at_ (h ++ τ)) (pull (val_total wg) (wk k Y) (val_source wg) (val_map wg) f)) =
    Inv1 W (pull (val_total w1) Y (val_source w1) (val_map w1)
      (con (ordinary_motive (eMor Q σ)) C (id_ob Y) (h ++ τ)))).
  rewrite pull_substitution, source_image.
  change (sub (at_ (h ++ τ)) (val_total wg)) with (val_total (sub_value (at_ (h ++ τ)) wg)).
  change (sub (at_ (h ++ τ)) (val_map wg)) with (val_map (sub_value (at_ (h ++ τ)) wg)).
  rewrite !image, !instantiate_weakened_telescope_term by exact width.
  pose proof (instantiate_structured_base_action Q σ C Y (h ++ τ) width) as computed.
  change (sub (at_ (h ++ τ)) f =
    con (ordinary_motive (eMor Q σ)) C (id_ob Y) (h ++ τ)) in computed.
  now rewrite computed.
Qed.
