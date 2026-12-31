From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import CertifiedLiftRow ConeSubstitution GeneratorRenaming LiftAtomSubstitution
  MorphismContractionComputation MorphismContextSubstitution MorphismSourceWeakening MorphismTelescopeFormation MorphismPrefixFormation OrdinaryFieldFormation
  OrdinaryMorphismFormation PlacementDepthComplete FirstPartMorphismPrefix LiftComponentSubstitution PartSourceArity SignaturePrefixes RecordedMorphismSources
  RuleWidths SourceSubstitution StructureSourceSubstitution Substitution SharedArgumentSubstitution.

Local Definition no_post_whisk_hom ps H :=
  if trivial ps None then H
  else whisk_hom (fun i t => term (whisk_ (S (dim H)) ps None (Cel (upto i H) t))) ps None H.

Local Lemma no_post_whisk_hom_exact ps H t :
  no_post_whisk_hom ps H = hom_of (whisk ps None (Cel H t)).
Proof.
  unfold no_post_whisk_hom, whisk.
  cbn [hom_of Nat.add whisk_].
  destruct (trivial ps None) eqn:unchanged; try reflexivity.
  destruct (plug_obs (S (length (inputs H))) ps) as [[D qs] o].
  now destruct (plug_maps o 0 qs) as [[Ds mapped] final].
Qed.

Local Definition morphism_along_type d es a σ τ h ones :=
  ty_of (no_post_whisk_hom
    (map (source_map self_pull d es σ τ h ones) (sources a))
    (view (shared_sub_ty τ (atom_ty a)))).

Local Lemma morphism_along_type_exact d es a σ τ h ones t :
  morphism_along_type d es a σ τ h ones = ty_of (hom_of (along self_pull d es a σ τ h ones t)).
Proof.
  unfold morphism_along_type, along. rewrite shared_sub_ty_eq.
  now rewrite (no_post_whisk_hom_exact _ _ t).
Qed.

Local Lemma instantiated_morphism_frame d es m bz s t ones :
  all_entries m [] [] bz es ->
  length s = total entry_size es -> length t = total entry_size es ->
  length ones = total mor_size es ->
  let P := Sg d es in let k := sg_size P in
  sub_ctx (at_ t) (mor_ctx (wk_sg k P) (wks k s) (vs 0 k) (wks k ones)) =
  mor_ctx P s t ones.
Proof.
  intros placement s_width t_width ones_width P k.
  set (W := wk_sg k P).
  pose proof (morphism_placement_weakening k d es m placement) as shifted.
  fold P W in shifted.
  assert (entry_width : total entry_size (entries W) = k)
    by apply MorphismSourceWeakening.weakened_signature_size.
  assert (component_width : total mor_size (entries W) = total mor_size es)
    by apply MorphismSourceWeakening.weakened_signature_mor_size.
  pose proof (mor_ctx_placed_substitution (at_ t) m d (entries W)
    (wks k s) (vs 0 k) (wks k ones) shifted) as action.
  change (Sg d (entries W)) with W in action.
  unfold wks in action |- *.
  rewrite !length_map, telescope_variables_length, entry_width, component_width in action.
  rewrite action by (assumption || reflexivity).
  unfold W, P.
  rewrite (CertifiedLiftRow.instantiate_shifted_signature t k d es t_width).
  rewrite !CertifiedLiftRow.instantiate_shifted_arguments, CertifiedLiftRow.instantiate_component_variables
    by exact t_width.
  reflexivity.
Qed.

Local Lemma at_app_point h s i :
  length h = i ->
  forall n, sub (at_ h) (up_sub i (at_ s) n) = at_ (h ++ s) n.
Proof.
  intros width n. unfold up_sub. destruct (n <? i) eqn:position.
  - apply Nat.ltb_lt in position.
    change (at_ h n = at_ (h ++ s) n).
    unfold at_. rewrite app_nth1 by lia.
    apply nth_indep. lia.
  - apply Nat.ltb_ge in position.
    rewrite CertifiedLiftRow.instantiate_shifted_term by exact width.
    unfold at_. rewrite app_nth2 by lia.
    rewrite length_app, width.
    now replace (n - (i + length s)) with (n - i - length s) by lia.
Qed.

Local Lemma instantiated_indexed_morphism_frame d es m bz s t h ones j :
  all_entries m [] [] bz es ->
  length s = total entry_size es -> length t = total entry_size es ->
  length h = total mor_size es - S j ->
  length ones = total mor_size es -> j < total mor_size es ->
  let P := Sg d es in let k := sg_size P in
  sub_ty (at_ (h ++ t)) (nth j (mor_ctx (wk_sg k P) (wks k s) (vs 0 k) (wks k ones)) star) =
  mor_ty d es (sg_mor P - S j) s t h ones.
Proof.
  intros placement s_width t_width h_width ones_width bound P k.
  set (W := wk_sg k P).
  set (F := mor_ctx W (wks k s) (vs 0 k) (wks k ones)).
  assert (frame_width : length F = total mor_size es).
  { unfold F, W. rewrite mor_ctx_length. now apply RuleWidths.wk_signature_mor_length. }
  pose proof (instantiated_morphism_frame d es m bz s t ones placement s_width t_width ones_width) as frame.
  cbv zeta in frame. fold P k W F in frame.
  pose proof (GeneratorRenaming.sub_ctx_nth (at_ t) F j) as row.
  rewrite frame, frame_width in row by lia.
  replace (total mor_size es - 1 - j) with (sg_mor P - S j) in row by
    (change (total mor_size es - S j = total mor_size es - 1 - j); lia).
  change (length h = sg_mor P - S j) in h_width.
  rewrite <- (sub_ty_comp (nth j F star) (up_sub (sg_mor P - S j) (at_ t)) (at_ h)
    (at_ (h ++ t))) by now apply at_app_point.
  rewrite <- row, CertifiedLiftRow.lift_component_context by exact bound.
  exact (instantiated_morphism_component m d es s t h ones (sg_mor P - S j) bz
    placement s_width t_width h_width ones_width ltac:(unfold P; change (total mor_size es - S j < total mor_size es); lia)).
Qed.

Local Lemma mor_contraction_frame Γ P s K :
  contracts_to Γ (eMor P s) = Some K ->
  telescope K = morphism_frame P s /\
  point_ K = morphism_point P s /\ length s = sg_size P.
Proof.
  cbn [contracts_to].
  destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:args;
    cbn [option_map]; try discriminate.
  intro selected. injection selected as <-.
  pose proof (subst_ok_length _ _ _ _ args) as width.
  rewrite sg_ctx_length in width. now repeat split.
Qed.

Local Theorem instantiated_prepared_mor_row Γ P s ps width types row suffix j :
  prepare_contraction Γ (eMor P s) = Some (ps, width, types, row, suffix) ->
  any_signature P -> j < sg_mor P ->
  let i := sg_mor P - S j in
  let ones := one_mor (dir_of P) (entries P) s in let h := skipn (S j) ones in
  suffix j = nth j ones (var 0) :: (h ++ s) /\
  shared_sub_ty (h ++ s) (row j) = mor_ty (dir_of P) (entries P) i s s h ones.
Proof.
  intros computed placed bound. cbv zeta.
  pose proof (prepare_contraction_exact Γ (eMor P s)) as exact.
  unfold prepared_contraction_spec, prepared_rows_spec in exact. rewrite computed in exact.
  destruct (compute_contraction Γ (eMor P s)) as [K|] eqn:contracted; [|contradiction].
  destruct exact as [_ [_ [_ pointwise]]].
  destruct (pointwise j) as [actual_row actual_point]. rewrite actual_row, actual_point.
  rewrite compute_contraction_eq in contracted.
  destruct (mor_contraction_frame Γ P s K contracted) as [-> [-> s_width]].
  unfold morphism_frame, morphism_point.
  destruct P as [d es]. cbn [dir_of entries].
  change (j < total mor_size es) in bound.
  rewrite skipn_app, one_mor_length.
  replace (j - total mor_size es) with 0 by lia. cbn [skipn].
  split.
  - remember (one_mor d es s) as ones eqn:same.
    assert (inside : j < length ones) by (subst ones; now rewrite one_mor_length).
    clear -inside.
    revert ones inside. induction j as [|j IH]; intros [|term ones] inside; cbn [length] in *; try lia.
    + reflexivity.
    + apply IH. lia.
  - rewrite app_nth1.
    + rewrite shared_sub_ty_eq.
      destruct (any_signature_entries _ placed) as [bz entries_placed].
      eapply (instantiated_indexed_morphism_frame d es AnySignature bz); try eassumption.
      * change (length (skipn (S j) (one_mor d es s)) = total mor_size es - S j).
        now rewrite length_skipn, one_mor_length.
      * apply one_mor_length.
    + rewrite mor_ctx_length, RuleWidths.wk_signature_mor_length. exact bound.
Qed.


Local Lemma placed_morphism_motive_instance d es a σ τ h ones t :
  base_of (view (atom_ty a)) <> None ->
  Forall (recorded_source_placement es) (sources a) ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length h = total mor_size es ->
  (gen_C self_pull d es a σ ones)[^ h ++ τ] =
  ty_of (hom_of (along self_pull d es a σ τ h ones t)).
Proof.
  intros base scoped widthσ widthτ widthh.
  set (P := Sg d es). set (n0 := total entry_size es). set (m := total mor_size es).
  set (k := n0 + m). set (W := wk_sg k P). set (f := at_ (h ++ τ)).
  assert (width : length (h ++ τ) = k) by (rewrite length_app, widthτ, widthh; unfold k, n0, m; lia).
  assert (sig_w : total entry_size (entries W) = n0) by apply weakened_signature_size.
  assert (mor_w : total mor_size (entries W) = m) by apply weakened_signature_mor_size.
  assert (A_w : base_of (view (atom_ty (wk_atom n0 k a))) <> None).
  { cbn [wk_atom atom_ty]. rewrite ren_ty_as_sub. now apply LiftAtomSubstitution.instantiated_atom_has_base. }
  assert (scoped_w : Forall (recorded_source_placement (entries W)) (sources (wk_atom n0 k a))).
  { now apply placed_atom_sources_weakening. }
  assert (source_w : length (map (wk k) σ) = total entry_size (entries W)) by now rewrite length_map, sig_w.
  assert (target_w : length (vs m n0) = total entry_size (entries W)) by now rewrite telescope_variables_length, sig_w.
  assert (components_w : length (vs 0 m) = total mor_size (entries W)) by now rewrite telescope_variables_length, mor_w.
  pose proof (along_placed_substitution f d (entries W) (wk_atom n0 k a)
    (map (wk k) σ) (vs m n0) (vs 0 m) (map (wk k) ones) (var 0)
    A_w scoped_w source_w target_w components_w) as instance.
  assert (signature : sub_sg f W = P).
  { pose proof (instantiate_weakened_telescope_term k (h ++ τ) (gen P 0) width) as same.
    change (gen (sub_sg f W) 0 = gen P 0) in same.
    exact (f_equal (fun t => match t with gen Q _ => Q | _ => P end) same). }
  destruct (OrdinaryFieldFormation.instantiate_frame_variables h τ) as [components target]. fold f in components, target.
  rewrite widthh in components. rewrite widthh, widthτ in target. fold n0 m in components, target.
  assert (atom_eq : substitute_atom f n0 (wk_atom n0 k a) = a)
    by exact (OrdinaryFieldFormation.instantiate_weakened_atom n0 k (h ++ τ) a width).
  assert (cancel : forall s, sub_args f (map (wk k) s) = s)
    by (intro s; exact (instantiate_weakened_telescope_arguments k (h ++ τ) s width)).
  rewrite sig_w, atom_eq, !cancel, components, target in instance.
  change (Sg d (entries W)) with W in instance. rewrite signature in instance.
  pose proof (f_equal (fun c => ty_of (hom_of c)) instance) as hom.
  cbn beta in hom. unfold sub_cel in hom. cbn [hom_of] in hom.
  rewrite ConeSubstitution.ty_of_substitution in hom.
  rewrite (LiftAtomSubstitution.along_hom_independent _ _ _ _ _ _ _ (sub f (var 0)) t) in hom.
  exact hom.
Qed.


Local Lemma frame_identity_prefix d es s K Γ :
  contracts_to Γ (eMor (Sg d es) s) = Some K ->
  firstn (total mor_size es) (point_ K) = one_mor d es s.
Proof.
  intro selected. destruct (mor_contraction_frame _ _ _ _ selected) as [_ [points _]].
  rewrite points. unfold morphism_point. cbn [dir_of entries].
  rewrite <- one_mor_length with (d := d) (σ := s).
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn].
  apply app_nil_r.
Qed.

(* Use the uninstantiated motive for its type-formation and naturality
   premises, and compute its point type directly from the placed atom. *)
Local Definition prepared_morphism_beta_row Γ d es σ a C p :
    option (list judgment * ty) :=
  option_map (fun K =>
    let ones := firstn (total mor_size es) (point_ K) in
    let at_point := morphism_along_type d es a σ σ ones ones in
    let motive := ordinary_motive (eMor (Sg d es) σ) in
    (premises K ++ [j_ty (telescope K ++ Γ) C; motive_condition Γ K motive C;
      j_tm Γ p at_point], eqT at_point (con motive C p (point_ K)) p))
    (compute_contraction Γ (eMor (Sg d es) σ)).

Local Theorem prepared_morphism_beta_row_exact Σ Γ d es σ a p :
  base_of (view (atom_ty a)) <> None ->
  Forall (recorded_source_placement es) (sources a) ->
  let C := gen_C self_pull d es a σ (one_mor d es σ) in
  prepared_morphism_beta_row Γ d es σ a C p =
  rule_tm Σ Γ (conb (ordinary_motive (eMor (Sg d es) σ)) C p).
Proof.
  intros base recorded C. unfold prepared_morphism_beta_row.
  cbn [rule_tm motive_tel].
  rewrite compute_contraction_eq.
  destruct (contracts_to Γ (eMor (Sg d es) σ)) as [K|] eqn:chosen;
    cbn [option_map]; [|reflexivity].
  rewrite (frame_identity_prefix _ _ _ _ _ chosen).
  rewrite (morphism_along_type_exact _ _ _ _ _ _ _ p).
  destruct (mor_contraction_frame _ _ _ _ chosen) as [_ [point s_width]].
  rewrite point. unfold morphism_point. cbn [dir_of entries].
  unfold C.
  rewrite (placed_morphism_motive_instance d es a σ σ (one_mor d es σ) (one_mor d es σ)
    p base recorded s_width s_width (one_mor_length _ _ _)).
  reflexivity.
Qed.


Record ordinary_identity_origin := OrdinaryIdentityOrigin {
  identity_entries : list entry;
  identity_args : list tm;
  identity_atom : atom;
  identity_input : tm
}.

Local Fixpoint select_ordinary_identity es σ i : option ordinary_identity_origin :=
  match es with
  | [] => None
  | e :: rest =>
      let before := total mor_size rest in
      if i <? before then select_ordinary_identity rest (skipn (entry_size e) σ) i
      else
        let j := i - before in
        match e with
        | carrier | el _ _ => None
        | _ =>
            let k := entry_size e - j in
            Some (OrdinaryIdentityOrigin (cut e j rest) (skipn k σ)
              (cut_atom rest e j) (nth (k - 1) σ (var 0)))
        end
  end.

Local Lemma first_ordinary_component d es e σ j :
  j < mor_size e ->
  nth (mor_size e - S j) (one_mor d (e :: es) σ) (var 0) =
  one_comp d es e j σ (entry_identity_prefix d es e σ j).
Proof.
  intro bound.
  rewrite <- (Nat.add_0_r (mor_size e - S j)) at 1.
  rewrite <- nth_skipn, entry_identity_prefix_is_suffix by lia.
  now rewrite entry_identity_prefix_extend.
Qed.

Local Lemma select_component_here d es e σ j :
  e <> carrier -> mor_size e <= 2 -> j < mor_size e ->
  nth (mor_size e - S j) (one_mor d (e :: es) σ) (var 0) =
    one_at self_pull d (cut e j es) (cut_atom es e j) (skipn (entry_size e - j) σ)
      (one_mor d (cut e j es) (skipn (entry_size e - j) σ))
      (nth (entry_size e - j - 1) σ (var 0)).
Proof.
  intros not_carrier ordinary bound.
  now rewrite first_ordinary_component, ordinary_cut_identity,
    LiftComponentSubstitution.ordinary_one_component.
Qed.

Local Lemma select_component_type_here d es e σ j :
  e <> carrier -> mor_size e <= 2 -> j < mor_size e ->
  let ones := one_mor d (e :: es) σ in
  let prior := one_mor d (cut e j es) (skipn (entry_size e - j) σ) in
  mor_ty d (e :: es) (total mor_size es + j) σ σ (skipn (mor_size e - j) ones) ones =
    comp_at self_pull d (cut e j es) (cut_atom es e j)
      (skipn (entry_size e - j) σ) (skipn (entry_size e - j) σ) prior prior
      (nth (entry_size e - j - 1) σ (var 0)) (nth (entry_size e - j - 1) σ (var 0)).
Proof.
  intros not_carrier ordinary bound ones prior.
  unfold ones, prior.
  rewrite mor_type_at_entry_component, entry_identity_prefix_is_suffix,
    ordinary_cut_identity, LiftComponentSubstitution.ordinary_comp_type.
  all: first [reflexivity | assumption | lia].
Qed.

Local Theorem select_ordinary_identity_exact m bz d es σ i origin :
  select_ordinary_identity es σ i = Some origin ->
  all_entries m [] [] bz es -> i < total mor_size es ->
  let tail := identity_entries origin in let args := identity_args origin in
  let a := identity_atom origin in let x := identity_input origin in
  let ones := one_mor d tail args in let source_ones := one_mor d es σ in
  base_of (view (atom_ty a)) <> None /\
  Forall (recorded_source_placement tail) (sources a) /\
  nth (total mor_size es - S i) source_ones (var 0) =
    one_at self_pull d tail a args ones x /\
  mor_ty d es i σ σ (skipn (total mor_size es - i) source_ones) source_ones =
    comp_at self_pull d tail a args args ones ones x x.
Proof.
  revert σ. induction es as [|e rest IH]; intros σ selected placement bound; [discriminate|].
  cbn [select_ordinary_identity] in selected.
  destruct (i <? total mor_size rest) eqn:before.
  - apply Nat.ltb_lt in before.
    assert (rest_placed : all_entries m [] [] bz rest) by now inversion placement.
    specialize (IH _ selected rest_placed before).
    cbv zeta in IH |- *.
    destruct IH as [base [records [point result]]].
    repeat split; try assumption.
    + cbn [total]. replace (mor_size e + total mor_size rest - S i)
        with (mor_size e + (total mor_size rest - S i)) by lia.
      now rewrite <- nth_skipn, entry_identity_suffix.
    + cbn [total mor_ty].
      rewrite (Logic.proj2 (Nat.leb_gt _ _) before).
      replace (mor_size e + total mor_size rest - i)
        with (mor_size e + (total mor_size rest - i)) by lia.
      now rewrite MorphismPrefixFormation.skipn_sum, entry_identity_suffix.
  - apply Nat.ltb_ge in before.
    set (j := i - total mor_size rest) in *.
    assert (local_bound : j < mor_size e) by (unfold j; cbn [total] in bound; lia).
    assert (position : i = total mor_size rest + j) by (unfold j; lia).
    assert (data : e <> carrier /\ mor_size e <= 2 /\
        match e with carrier | el _ _ => False | _ => True end).
    { destruct e; cbn [mor_size] in *; try discriminate; repeat split; try discriminate; lia. }
    destruct data as [not_carrier [ordinary ordinary_entry]].
    assert (shape : origin = OrdinaryIdentityOrigin (cut e j rest) (skipn (entry_size e - j) σ)
      (cut_atom rest e j) (nth (entry_size e - j - 1) σ (var 0))).
    { destruct e; try discriminate; now injection selected. }
    subst origin. cbn [identity_entries identity_args identity_atom identity_input].
    destruct (part_sources_base _ _ _ _ placement local_bound ordinary_entry) as (Xs & Z & base & _).
    split.
    { cbn [cut_atom atom_ty]. rewrite base. discriminate. }
    split; [now apply (ordinary_component_sources_placed m rest e j (bz := bz))|].
    rewrite position. cbn [total].
    replace (mor_size e + total mor_size rest - S (total mor_size rest + j))
      with (mor_size e - S j) by lia.
    replace (mor_size e + total mor_size rest - (total mor_size rest + j))
      with (mor_size e - j) by lia.
    split; [now apply select_component_here|now apply select_component_type_here].
Qed.


Local Lemma prepared_identity_beta_type Γ d es s a x ps inferred :
  let ones := one_mor d es s in
  let C := gen_C self_pull d es a s ones in
  let p := point_of self_pull d es a s ones x in
  prepared_morphism_beta_row Γ d es s a C p = Some (ps, inferred) ->
  inferred = comp_at self_pull d es a s s ones ones x x.
Proof.
  intros ones C p.
  unfold prepared_morphism_beta_row. rewrite compute_contraction_eq.
  destruct (contracts_to Γ (eMor (Sg d es) s)) as [K|] eqn:contracted;
    cbn [option_map]; try discriminate.
  intro chosen. injection chosen as _ <-.
  rewrite (frame_identity_prefix _ _ _ _ _ contracted).
  destruct (mor_contraction_frame _ _ _ _ contracted) as [_ [point _]].
  rewrite point. unfold morphism_point. cbn [dir_of entries].
  rewrite (morphism_along_type_exact _ _ _ _ _ _ _ x).
  reflexivity.
Qed.

(* Recover the atom from the same index that produced the prepared point.
   Read the motive and point from that term so they keep existing sharing. *)
Definition prepared_mor_point_rule Γ d es s suffix j :=
  let i := total mor_size es - S j in
  match select_ordinary_identity es s i, hd (var 0) (suffix j) with
  | Some origin, conb _ C p =>
      prepared_morphism_beta_row Γ d (identity_entries origin) (identity_args origin)
        (identity_atom origin) C p
  | _, _ => None
  end.

Theorem prepared_mor_point_rule_exact Σ Γ d es s row suffix j ps inferred :
  (exists previous width types,
    prepare_contraction Γ (eMor (Sg d es) s) = Some (previous, width, types, row, suffix)) ->
  any_signature (Sg d es) -> j < total mor_size es ->
  prepared_mor_point_rule Γ d es s suffix j = Some (ps, inferred) ->
  rule_tm Σ Γ (hd (var 0) (suffix j)) = Some (ps, inferred) /\
  inferred = shared_sub_ty (tl (suffix j)) (row j).
Proof.
  intros (previous & width & types & prepared) placement bound.
  pose proof (instantiated_prepared_mor_row Γ (Sg d es) s previous width types row suffix j
    prepared placement bound) as [points result].
  cbn [dir_of entries] in points, result.
  unfold prepared_mor_point_rule.
  destruct (select_ordinary_identity es s (total mor_size es - S j)) as [origin|] eqn:selected.
  2: { destruct (hd (var 0) (suffix j)); discriminate. }
  destruct (any_signature_entries _ placement) as [bz placed].
  pose proof (select_ordinary_identity_exact _ _ d es s _ origin selected placed
    ltac:(lia)) as [base [records [point point_type]]].
  replace (total mor_size es - S (total mor_size es - S j)) with j in point by lia.
  replace (total mor_size es - (total mor_size es - S j)) with (S j) in point_type by lia.
  rewrite points. cbn [hd tl]. rewrite point.
  intro chosen. unfold one_at in chosen |- *. split.
  - now rewrite <- prepared_morphism_beta_row_exact.
  - rewrite result.
    change (inferred = mor_ty d es (total mor_size es - S j) s s
      (skipn (S j) (one_mor d es s)) (one_mor d es s)).
    rewrite point_type.
    exact (prepared_identity_beta_type Γ d (identity_entries origin) (identity_args origin)
      (identity_atom origin) (identity_input origin) ps inferred chosen).
Qed.
