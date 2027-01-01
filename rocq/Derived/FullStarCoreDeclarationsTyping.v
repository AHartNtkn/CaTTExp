(* Formation of the sliced chosen filler with both annotations (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import ElFamilyVariableTyping FibrationUnaryWhiskering FullStarClassifierFormation FullStarCoreBoundaries
  FullStarCoreChosenArrow FullStarCoreChosenArrowPlacement FullStarCoreChosenArrowTyping FullStarCoreChosenArrowVariables FullStarCoreDeclarations FullStarCoreFillerComparison
  FullStarCoreFillerContext FullStarCoreFillerDeclarationPlacement FullStarCoreFillerTyping FullStarCoreProduct
  FullStarCoreProductTyping FullStarFillerComparison HigherTransportAnnotationFormation RelativeElAtCut RelativePlacementFrame
  ResidualFormation RenamingSound ResultTypeFormation SignatureScope SourceSubstitution TypedRenaming.
From CaTTExp.Derived Require Import FullStarCoreFillerValueTyping.
Import ListNotations.

Local Strategy 1 [pre_lift_cell full_star_core_filler_comparison full_star_filler_comparison].

Theorem full_star_core_chosen_filler_context_formed Σ Γ es i C p v s G chosen :
  definitions_ok Σ -> length G = fib_size ->
  proj_of es i = Some (p,C) -> el_of es i = Some (Fam v s G) ->
  full_star_core_chosen_arrow es i = Some chosen ->
  let Δ := sg_ctx es ++ Γ in let X := var i in
  derivable Σ (j_tm Δ C star) -> derivable Σ (j_tm Δ X star) ->
  derivable Σ (j_tm Δ p (mapT X C)) ->
  Forall (derivable Σ) (families_ok Δ [Fibration X v s G]) ->
  derivable Σ (j_ctx (sg_ctx (full_star_core_chosen_filler C X p v s G chosen) ++ Γ)).
Proof.
  intros checked width projection lookup selected Δ X Ct Xt pt family.
  pose proof (full_star_core_chosen_arrow_context_formed Σ Γ es i p C v s G chosen
    checked width projection lookup selected Ct Xt pt family) as chosen_ctx.
  destruct (FullStarCoreChosenArrowVariables.core_chosen_arrow_prefix es i chosen selected)
    as (prefix & layout & width_entries).
  pose proof (full_star_core_chosen_arrow_context_shape es i p C v s G chosen projection lookup selected)
    as layout_types.
  cbv zeta in layout_types.
  lazymatch type of layout_types with
  | context [full_star_core_classifier_value ?H ?X ?F] =>
    destruct (full_star_core_classifier_value H X F) as [d_map d_eq] eqn:chosen_value
  end.
  cbv beta iota zeta in layout_types.
  let prefix_types := lazymatch type of layout_types with
    | _ = ?o1 :: ?o2 :: ?o :: ?d :: _ => constr:([o1;o2;o;d])
    end in
  set (D := prefix_types).
  assert (depth : length D = 4) by reflexivity.
  set (Θ := sg_ctx chosen ++ Γ).
  assert (context_eq : Θ = D ++ Δ).
  { unfold Θ, D, Δ. now rewrite layout_types. }
  assert (frame : derivable Σ (j_ctx (D ++ Δ))) by (rewrite <- context_eq; exact chosen_ctx).
  pose proof (fun t T f => weaken_typed_term_aligned Σ Δ D t T checked frame f) as shift.
  pose proof (shift _ _ Ct) as C_type. pose proof (shift _ _ Xt) as X_type. pose proof (shift _ _ pt) as p_type.
  pose proof (full_star_family_weakening Σ Δ D X v s G checked width frame family) as family_type.
  rewrite <- context_eq, depth in C_type, X_type, p_type, family_type.
  set (C' := wk 4 C). set (X' := wk 4 X). set (p' := wk 4 p).
  set (G' := map (wk 4) G). set (F' := Fam v s G').
  assert (width' : length G' = fib_size) by (unfold G'; now rewrite length_map).
  assert (family' : Forall (derivable Σ) (families_ok Θ [Fibration X' v s G'])) by exact family_type.
  set (H := gen (full_star_core_arrows C' X' p' F')).
  set (Q := gen (full_star_core_fillers C' X' p' v s G')).
  set (M := H 0). set (W := Q 0). set (h := Q 2). set (r := Q 4).
  set (a := H 2). set (b := H 4).
  set (ha := thenm W M X' h a). set (hb := thenm W M X' h b).
  set (d := var 3). set (od := var 2).
  set (u := pre_lift_cell Cocart s W M X' h a b d).
  set (E := eqT (arrv Cocart s W X' ha hb) u r).
  set (posted := followed E C' p').
  set (comparison := full_star_core_filler_comparison s W M X' C' h a b p'
    (Q 1) (H 1) (H 3) (H 5) (Q 3) d od r (Q 5)).
  set (anchor := full_star_core_anchor W M C' X' h a p' (Q 1) (H 1) (H 3) (Q 3)).
  set (ordinary := based (hom_of posted) (wk 1 comparison) (wk 1 (Q 1)) (wk 1 anchor)).
  set (O := eqT (ty_of (hom_of posted)) (term posted) ordinary).
  pose proof (full_star_core_arrows_formed Σ Θ C' X' p' v s G' checked width' C_type X_type p_type family') as Ht.
  pose proof (full_star_core_filler_classifier_formed Σ Θ C' X' p' v s G'
    checked width' C_type X_type p_type family') as Wt.
  destruct (full_star_core_chosen_arrow_variables Σ Γ es i p C v s G chosen projection lookup width selected chosen_ctx)
    as (dt & odt & deltas).
  destruct (full_star_core_filler_context_formed Σ Θ C' X' p' v s G' d od
    checked C_type X_type p_type Ht Wt dt odt) as [Et extended].
  change (derivable Σ (j_ty Θ E)) in Et.
  change (derivable Σ (j_ctx (O :: E :: Θ))) in extended.
  pose proof (variable_derivable Σ (O :: E :: Θ) 1 E extended eq_refl) as et.
  pose proof (full_star_core_filler_el_value_typed Σ Θ C' X' p' v s G' d (var 1) (var 0)
    checked width' X_type family' Ht Wt dt) as el_typing.
  set (field_e := record chosen (field E [])).
  set (next := over ordinary :: field_e :: chosen).
  assert (p_shift : proj_of (field_e :: chosen) (target_of (wk_ty 1 E)) = Some (wk 1 p',wk 1 C')).
  { pose proof (FullStarCoreChosenArrowTyping.projection_lookup_after_prefix (field_e :: prefix) es i p C projection)
      as shifted.
    cbn [total entry_size] in shifted. rewrite width_entries in shifted.
    change (target_of (wk_ty 1 E)) with (5+i).
    unfold p', C'. rewrite !wk_add, layout. exact shifted. }
  assert (next_context : sg_ctx next ++ Γ = O :: E :: Θ).
  { unfold next, O, Θ. unfold field_e in p_shift |- *.
    change (record chosen (field E [])) with (field E [shortest chosen W]) in p_shift |- *.
    rewrite (projected_field_context_after_over chosen E [shortest chosen W] ordinary p' C' p_shift).
    reflexivity. }
  assert (next_el : el_of next (2 + (4+i)) = Some (wk_fam 2 F')).
  { pose proof (el_of_shifted_present (over ordinary :: field_e :: prefix) es i (Fam v s G) lookup) as shifted.
    cbn [total entry_size] in shifted. rewrite width_entries in shifted.
    unfold next. rewrite layout.
    change (wk_fam 2 F') with (wk_fam 2 (wk_fam 4 (Fam v s G))).
    rewrite RelativePlacementFrame.wk_fam_add. exact shifted. }
  assert (transported : cell_transport next = transport 2 (wk_fam 2 F') (view (wk_ty 2 E)) (var 1)).
  { unfold cell_transport. change (declared next) with (wk_ty 2 E,[shortest chosen W],1).
    cbv zeta. unfold target_fam. change (target_of (wk_ty 2 E)) with (2+(4+i)).
    now rewrite next_el. }
  cbv zeta in deltas, el_typing.
  fold X X' C' p' F' H Q M W a b h r d ha hb u E in deltas, el_typing.
  unfold full_star_core_chosen_filler.
  cbv zeta. fold X' C' p' G' F' H Q M W h r a b ha hb d od u E comparison anchor ordinary field_e next.
  destruct v; cbv beta iota zeta in deltas, el_typing |- *.
  all: let variance := eval unfold F' in F' in
    let args := lazymatch variance with
      | Fam Cocart _ _ => constr:((a,b))
      | Fam Cart _ _ => constr:((b,a))
      end in
    let l0 := eval cbv [fst] in (fst args) in
    let r0 := eval cbv [snd] in (snd args) in
    change ((let '(w,c) := full_star_core_classifier_value H X' F' in
      let T := comma_pair F' M X' To l0 r0 d in
      let V := Pair (pT T) (pS T) w c in
      derivable Σ (j_tm Θ (var 1) (eq_fst T V)) /\
      derivable Σ (j_tm Θ (var 0) (eq_snd T V (var 1))))) in deltas.
  all: destruct (full_star_core_classifier_value H X' F') as [w c] eqn:value.
  all: try rewrite value in el_typing; try rewrite value in deltas;
    cbv beta iota zeta in deltas, el_typing |- *.
  all: destruct deltas as [delta delta_eq].
  all: specialize (el_typing delta delta_eq).
  all: lazymatch goal with
    | |- context [full_star_filler_comparison ?v ?s ?G ?X ?H ?W ?h ?a ?b ?d ?r ?g ?c ?l ?lc ?k ?kc] =>
      destruct (full_star_filler_comparison v s G X H W h a b d r g c l lc k kc) as [f fc] eqn:el_value
    end.
  all: try rewrite el_value in el_typing; cbv beta iota zeta in el_typing.
  all: destruct el_typing as [ft fct].
  all: let orient := eval unfold F' in F' in
    lazymatch orient with Fam ?v _ _ =>
      pose proof (higher_transport_annotation_after_prefix Σ Θ [O;E] v s G' W X' ha hb u r f fc (var 1)
        checked width' family' Et et ft fct) as result
    end.
  all: change (derivable Σ (j_ctx (eq_snd_over (cell_transport next)
    (Pair (pT (cell_transport next)) (pS (cell_transport next)) (wk 2 f) (wk 2 fc)) ::
    eq_fst (cell_transport next)
    (Pair (pT (cell_transport next)) (pS (cell_transport next)) (wk 2 f) (wk 2 fc)) ::
    (sg_ctx next ++ Γ)))).
  all: rewrite transported, next_context; exact result.
Qed.

Theorem full_star_core_chosen_entries_exist Σ Γ es hid Z i F :
  definitions_ok Σ ->
  placed FirstOnly [] hid (Some Z) (Sg First es) -> sliced hid Z [] es ->
  Forall (derivable Σ) (sg_ok Γ (Sg First es)) ->
  el_of es i = Some F ->
  exists filled, full_star_core_chosen_entries es i = Some filled /\
    placed FirstOnly [] hid (Some Z) (Sg First filled) /\ sliced hid Z [] filled /\
    Forall (derivable Σ) (sg_ok Γ (Sg First filled)).
Proof.
  intros checked placed_es sliced_es derivations lookup.
  destruct (sliced_el_projection_present hid Z es i F sliced_es lookup) as (p & C & projection).
  destruct (SignatureScope.el_family_shape es i F lookup) as (v & s & G & -> & width).
  destruct (full_star_core_chosen_arrow_exists Σ Γ es hid Z i (Fam v s G)
    checked placed_es sliced_es derivations lookup)
    as (chosen & selected & placed_chosen & _ & checked_chosen).
  inversion placed_es as [mode visible hidden base P valid_es full_es closed_es]; subst.
  destruct (projected_el_family_typed Σ Γ es i v s G p C (Forall_inv derivations) projection lookup)
    as (bound & _ & X_type & family_type & p_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked p_type)) as p_formed.
  apply maps_formation_iff in p_formed as [_ [C_type _]].
  set (filled := full_star_core_chosen_filler C (var i) p v s G chosen).
  exists filled. split.
  - unfold full_star_core_chosen_entries. now rewrite projection, lookup, selected.
  - destruct (full_star_core_filler_placed es hid Z i p C v s G chosen valid_es
      closed_es sliced_es bound projection lookup selected) as (placed_filled & sliced_filled & closed_filled).
    assert (rows : Forall full_entry filled /\ entry_premises Γ filled = entry_premises Γ chosen).
    { inversion placed_chosen as [m vis hid' bz Q val full_chosen closed]; subst.
      destruct (full_star_core_chosen_filler_rows C (var i) p v s G chosen) as (ef & ec & er & o & A & rs & rows).
      unfold filled. rewrite rows. split; [now repeat constructor|reflexivity]. }
    destruct rows as [full_filled same_premises].
    split; [now apply placed_sg|split; [exact sliced_filled|]].
    constructor.
    + exact (full_star_core_chosen_filler_context_formed Σ Γ es i C p v s G chosen checked width
        projection lookup selected C_type X_type p_type family_type).
    + change (Forall (derivable Σ) (entry_premises Γ filled)).
      rewrite same_premises. exact (Forall_inv_tail checked_chosen).
Qed.

Theorem full_star_core_first_declarations_exist Σ Γ es Z i F :
  definitions_ok Σ ->
  placed FirstOnly [] [] (Some Z) (Sg First es) -> over_core Z es -> sliced [] Z [] es ->
  Forall (derivable Σ) (sg_ok Γ (Sg First es)) ->
  el_of es i = Some F ->
  exists filled, full_star_core_chosen_entries es i = Some filled /\ first_signature_over Σ Γ filled.
Proof.
  intros checked placed_es core_es sliced_es derivations lookup.
  destruct (full_star_core_chosen_entries_exist Σ Γ es [] Z i F checked placed_es sliced_es derivations lookup)
    as (filled & selected & placed_filled & sliced_filled & filled_premises).
  assert (core_filled : over_core Z filled).
  { unfold full_star_core_chosen_entries in selected.
    destruct (proj_of es i) as [[p C]|]; [|discriminate].
    destruct F as [v s G|other]; rewrite lookup in selected; try discriminate.
    destruct (full_star_core_chosen_arrow es i) as [chosen|] eqn:chosen_value; [|discriminate].
    injection selected as <-.
    destruct (FullStarCoreChosenArrowVariables.core_chosen_arrow_prefix es i chosen chosen_value)
      as (prefix & layout & _).
    destruct (full_star_core_chosen_filler_rows C (var i) p v s G chosen) as (ef & ec & er & o & A & rs & rows).
    rewrite rows, layout. unfold over_core in *.
    cbn [rev]; rewrite rev_app_distr.
    destruct (rev es) as [|e [|proj_row rest]]; [contradiction|destruct e; contradiction|].
    cbn [app]. exact core_es. }
  exists filled. split; [exact selected|].
  apply signature_formation; [|exact filled_premises].
  exact (core_slice_signature (Sg First filled) Z placed_filled core_filled sliced_filled).
Qed.
