(* Formation of the filler classifier from full fibration data (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import ConeSubstitution Def19FamilyBoundaryShape FamilyCommaTransportTemplate
  FibrationPremiseTyping FullStarClassifierFormation FullStarClassifierTyping FullStarFillerBoundaryFormation
  FullStarFillerPrefix FullStarFillers FullStarTransportValueTyping PlacesAmbientComma Presupposition
  ProductProjectionTyping RenamingSound RelativePlaceLookup RuleWidths SourceSubstitution TransportFamilyRestriction TransportFamilyValueTyping TypedLastStarCovariance.
Import ListNotations.

Local Lemma weaken_classifier n X v s G :
  wk_sg n (full_star_arrows X (Fam v s G)) =
  full_star_arrows (wk n X) (Fam v s (map (wk n) G)).
Proof.
  unfold full_star_arrows. rewrite ConeSubstitution.wk_sg_as_sub, star_comma_sg_ambient_substitution.
  rewrite <- !wk_as_sub. f_equal.
  all: cbn [sub_fam tr_fam]; f_equal; apply map_ext; intro t; symmetry; apply wk_as_sub.
Qed.

Local Lemma filler_context_from_family Σ Γ X v s G :
  definitions_ok Σ -> length G = fib_size -> derivable Σ (j_tm Γ X star) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_ctx (sg_ctx (entries (full_star_fillers v s X G)) ++ Γ)) /\
  Forall (derivable Σ) (families_ok (sg_ctx (full_star_filler_prefix X v s G) ++ Γ)
    [Fibration (wk 3 X) v s (map (wk 3) G)]).
Proof.
  intros checked width X_type family.
  set (es := full_star_filler_prefix X v s G).
  set (D := sg_ctx es). set (Δ := D ++ Γ).
  set (F := Fam v s G).
  set (P := full_star_arrows X F).
  set (H := wk_sg 3 P). set (S_ := gen H 0).
  set (W := var 2). set (h := var 1). set (r := var 0).
  set (X' := wk 3 X). set (G' := map (wk 3) G). set (F' := Fam v s G').
  set (E := fam_total F'). set (p := fam_map F').
  set (a := gen H 1). set (b := gen H 2).
  set (ha := thenm W S_ X' h a). set (hb := thenm W S_ X' h b).
  assert (D_width : length D = 3).
  { unfold D, es. rewrite sg_ctx_length. reflexivity. }
  destruct (full_star_filler_prefix_formed Σ Γ X v s G checked width X_type family)
    as (prefix & W_type & h_type & r_type).
  pose proof (full_star_family_weakening Σ Γ D X v s G checked width prefix family) as family'.
  rewrite D_width in family'.
  split; [|exact family'].
  pose proof (weaken_typed_term_aligned Σ Γ D _ _ checked prefix X_type) as X_type'.
  rewrite D_width in X_type'.
  assert (G_width : length G' = fib_size) by (unfold G'; now rewrite length_map).
  assert (H_shape : H = full_star_arrows X' F') by apply weaken_classifier.
  pose proof (full_star_classifier_formed Σ Δ X' v s G' checked G_width X_type' family') as H_type.
  cbv zeta in H_type. fold X' G' F' in H_type. rewrite <- H_shape in H_type.
  pose proof (full_star_classifier_legs_typed Σ Δ X' F') as legs.
  cbv zeta in legs. rewrite <- H_shape in legs. destruct (legs H_type) as [a_type b_type].
  pose proof (full_star_classifier_value_typed Σ Δ X' v s G' checked G_width X_type' family') as value.
  cbv zeta in value. fold F' E p in value. rewrite <- H_shape in value.
  pose proof (fibration_part_typed Σ Δ X' v s G' 0 family' ltac:(repeat constructor)) as E_type.
  pose proof (fibration_part_typed Σ Δ X' v s G' 1 family' ltac:(repeat constructor)) as p_type.
  pose proof (thenm_typed Σ Δ W S_ X' h a W_type H_type X_type' h_type a_type) as ha_type.
  pose proof (thenm_typed Σ Δ W S_ X' h b W_type H_type X_type' h_type b_type) as hb_type.
  destruct (full_star_classifier_value H X' F') as [f c] eqn:chosen.
  set (chosen_pair := Pair star star f c).
  unfold full_star_fillers. cbv zeta.
  fold es F P H S_ X' G' F' W h r a b ha hb.
  change (wk_fam 3 F) with F'. rewrite chosen.
  destruct v.
  - destruct value as [f_type c_type].
    pose proof (restricted_family_map_typed Σ Δ F' W S_ X' h b a chosen_pair
      checked E_type X_type' H_type W_type p_type h_type b_type a_type f_type c_type) as [l_map l_square].
    pose proof (full_star_transport_value_typed Σ Δ Cocart s G' W X' ha hb r
      checked family' X_type' W_type ha_type hb_type r_type) as [t_map t_square].
    exact (full_star_filler_boundary_context_formed Σ Γ es Cocart s G' W X' hb ha
      (restricted_family_map F' W S_ X' h b a chosen_pair) (comma_pair F' W X' To ha hb r)
      checked G_width E_type X_type' W_type p_type hb_type ha_type l_map l_square t_map t_square).
  - destruct value as [f_type c_type].
    pose proof (restricted_family_map_typed Σ Δ F' W S_ X' h a b chosen_pair
      checked E_type X_type' H_type W_type p_type h_type a_type b_type f_type c_type) as [l_map l_square].
    pose proof (full_star_transport_value_typed Σ Δ Cart s G' W X' hb ha r
      checked family' X_type' W_type hb_type ha_type r_type) as [t_map t_square].
    exact (full_star_filler_boundary_context_formed Σ Γ es Cart s G' W X' ha hb
      (restricted_family_map F' W S_ X' h a b chosen_pair) (comma_pair F' W X' To hb ha r)
      checked G_width E_type X_type' W_type p_type ha_type hb_type l_map l_square t_map t_square).
Qed.

Local Lemma filler_last_entry_placed Σ Γ es v s G W X a b left right :
  all_entries LastOnly [] [] None es -> closed es -> length es = 3 ->
  family_ok es [] None X (Fam v s G) -> from_carrier [] [] None es W ->
  let e := filler_boundary_entry v s G W X a b left right in
  derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ)) ->
  entry_ok LastOnly [] [] None es e.
Proof.
  intros earlier closed_ width family source e formed.
  set (F := Fam v s G).
  set (L := match v with Cart => pulled W a X F | Cocart => pulled W b X F end).
  set (R := match v with Cart => pulled W b X F | Cocart => pulled W a X F end).
  assert (shape : e = star_cell Eq L R (Some 3)
    [family_map_into_pull F W X a b left; family_map_into_pull F W X a b right]).
  { unfold e, filler_boundary_entry, L, R. destruct v; reflexivity. }
  assert (left_star : star_term es [] None L) by (unfold L; destruct v; constructor; exact family).
  assert (right_star : star_term es [] None R) by (unfold R; destruct v; constructor; exact family).
  assert (same : val_source L = val_source R) by (unfold L,R; destruct v; reflexivity).
  assert (from : from_carrier [] [] None es (val_source L)) by (unfold L; destruct v; exact source).
  rewrite shape in formed |- *.
  apply ok_star_cell; try rewrite app_nil_r; try assumption.
  - discriminate.
  - unfold L,R; destruct v; reflexivity.
  - intros _. exact from.
  - intros absurd. contradiction.
  - exact (formed_last_star_entry_implies_covariant_target Σ Γ es None Eq L R _ _
      earlier left_star right_star same from formed).
  - intros _. split; [reflexivity|exists 1; reflexivity].
  - unfold recorded. rewrite width. split; [lia|].
    change (over_ctx 0 (val_total (fst (star_ends L R)))).
    exists (val_total (fst (star_ends L R))). apply wk_zero.
Qed.

Theorem full_star_filler_classifier_formed Σ Γ X v s G :
  definitions_ok Σ -> length G = fib_size ->
  derivable Σ (j_tm Γ X star) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (gen (full_star_fillers v s X G) 0) star).
Proof.
  intros checked width X_type family.
  set (Q := full_star_fillers v s X G).
  set (es := full_star_filler_prefix X v s G).
  set (D := sg_ctx es).
  set (X' := wk 3 X). set (G' := map (wk 3) G).
  destruct (filler_context_from_family Σ Γ X v s G checked width X_type family) as [context family'].
  assert (es_width : length es = 3) by reflexivity.
  assert (G_width : length G' = fib_size) by (unfold G'; now rewrite length_map).
  assert (family_here : family_ok es [] None X' (Fam v s G')).
  { apply family_over.
    - rewrite app_nil_r. change (over_ctx 3 (wk 3 X)). now exists X.
    - unfold G'. rewrite app_nil_r, Forall_map. apply Forall_forall. intro t. intros _.
      change (over_ctx 3 (wk 3 t)). now exists t.
    - exact G_width. }
  pose proof (full_star_filler_prefix_placed X v s G) as es_placed.
  assert (es_closed : closed es).
  { apply no_base_lookups. unfold es, full_star_filler_prefix. repeat constructor. }
  assert (from : from_carrier [] [] None es (var 2)).
  { apply from_X. exact (carrier_at_prefix (firstn 2 es) []). }
  assert (shape : exists a b left right,
    entries Q = filler_boundary_entry v s G' (var 2) X' a b left right :: es).
  { unfold Q, full_star_fillers. cbv zeta.
    destruct v; cbv beta iota; repeat eexists; reflexivity. }
  destruct shape as (a & b & left & right & shape).
  set (e := filler_boundary_entry v s G' (var 2) X' a b left right).
  fold e in shape. fold Q in context. rewrite shape in context.
  apply (derive Σ _ (j_side (s_signature Q) :: sg_ok Γ Q)); [apply r_tm; unfold Q, full_star_fillers; destruct v; reflexivity|].
  constructor.
  { eapply derive; [apply r_side|constructor].
    apply ordinary_signature.
    assert (mode : mode_of Q = LastOnly) by (unfold Q, full_star_fillers; destruct v; reflexivity).
    rewrite mode. apply placed_sg; rewrite shape.
    - apply more_entries; [exact es_placed|].
      exact (filler_last_entry_placed Σ Γ es v s G' (var 2) X' a b left right
        es_placed es_closed es_width family_here from context).
    - unfold e, es, filler_boundary_entry, full_star_filler_prefix. destruct v; repeat constructor.
    - unfold e, filler_boundary_entry. destruct v; exact I. }
  unfold sg_ok. rewrite shape.
  constructor; [exact context|].
  assert (entries : entry_premises Γ (e :: es) =
    families_ok (D ++ Γ) [Fibration X' v s G'] ++ families_ok (D ++ Γ) [Fibration X' v s G']).
  { unfold e, es, filler_boundary_entry, full_star_filler_prefix, D. destruct v.
    all: cbn [entry_premises entry_families value_families family_data inverse_ok].
    all: unfold families_ok; cbn [flat_map]; now rewrite !app_nil_r. }
  rewrite entries. apply Forall_app. now split.
Qed.
