(* Read the first directed entry through a right-cone carrier lift. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeProjectionFormation ConeSubstitution ContractionReflexivityTyping DirectedArrowEquality DirectedEndpointTransportLaws FibrationUnaryWhiskering JudgmentPresentations LaxCommaCellComponent LiftArrowTransformEquations
  LaxCommaProjectionTransport LaxCommaTransport LiftRenaming ProductProjectionTyping PullbackLiftTotalArrow PullbackMorphismFormation Presupposition ResultTypeFormation SourceSubstitution
  PullbackSquarePastingLaws SelfPullPasteFormation SelfPullSupportingCoherences SphereBridgeTyping TermFormation UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConeTyping ChiRightRestrictionNaturality ChiRightRestrictionPoint ChiSourceChange.
Import ListNotations.
Local Opaque thenm.

Section FirstArrow.
Context (variance : sign) (side : side) (E X p T u u' ell W t z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation U := (gen R 0).
Local Abbreviation s := (gen R 1).
Local Abbreviation y := (gen R 2).
Local Abbreviation v := (gen R 3).
Local Abbreviation args := [r;k;m;z;t;W].
Local Abbreviation j := (lft R args 0).
Local Abbreviation j1 := (lft R args 1).
Local Abbreviation j2 := (lft R args 2).
Local Abbreviation start := (thenm W U E j (thenm U T E s u)).
Local Abbreviation finish := (thenm W U E j y).
Local Abbreviation original := (thenm W T E t u).
Local Abbreviation moved := (lax_comma_moved_arrow variance side T E u W t z m U s y j j1 j2).
Local Abbreviation carried := (carried_ (LaxCommaTransport.part variance side T E u W t z m 3) [j2;j1;j;y;s;U]).
Local Abbreviation restricted := (pre_lift_cell variance side W U E j (thenm U T E s u) y v).

Local Definition e1 := field (mapT (var 0) (wk 1 T)) [Some 1].
Local Definition e2 := field (mapT (var 1) (wk 2 E)) [Some 1].
Local Lemma first_shape :
  lift_result_type R args 1 = LaxCommaTransport.first_type variance side T E u W t z m U s j.
Proof.
  change (comp_at self_pull Last [carrier] (atom_of (mapT (var 0) (wk 1 T)) [Some 1])
    [W] [U] [j] (one_mor Last [carrier] [W]) t s = LaxCommaTransport.first_type variance side T E u W t z m U s j).
  pose proof (carrier_cone_morphism_comparison ([] : list entry) ([] : list tm) []
    (mapT (var 0) (wk 1 T)) (wk 1 T) t [W] s [U] [j]
    eq_refl carrier_cone_base eq_refl eq_refl eq_refl) as row.
  assert (image : (mapT (var 0) (wk 1 T))[^ [U]] = mapT U T).
  { change (mapT U ((wk (length [U]) T)[! [U]]) = mapT U T).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  cbv zeta in row. cbn [app] in row. rewrite image in row. rewrite row.
  destruct variance, side; reflexivity.
Qed.
Local Lemma first_carrier_cone : carrier_cone [e1;carrier].
Proof.
  exact (carrier_cone_field [] (mapT (var 0) (wk 1 T)) (wk 1 T)
    carrier_cone_base eq_refl (Nat.le_0_l _) (Nat.le_0_l _)).
Qed.
Local Lemma second_shape :
  lift_result_type R args 2 = LaxCommaTransport.second_type variance side T E u W t z m U s y j j1.
Proof.
  change (comp_at self_pull Last [e1;carrier] (atom_of (mapT (var 1) (wk 2 E)) [Some 1])
    [t;W] [s;U] [j1;j] (one_mor Last [e1;carrier] [t;W]) z y =
    LaxCommaTransport.second_type variance side T E u W t z m U s y j j1).
  pose proof (carrier_cone_morphism_comparison ([] : list entry) ([] : list tm) [e1]
    (mapT (var 1) (wk 2 E)) (wk 2 E) z [t;W] y [s;U] [j1;j]
    eq_refl first_carrier_cone eq_refl eq_refl eq_refl) as row.
  assert (image : (mapT (var 1) (wk 2 E))[^ [s;U]] = mapT U E).
  { change (mapT U ((wk (length [s;U]) E)[! [s;U]]) = mapT U E).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  cbv zeta in row. cbn [app] in row. rewrite image in row. rewrite row.
  destruct variance, side; reflexivity.
Qed.

Local Lemma second_carrier_cone : carrier_cone [e2;e1;carrier].
Proof.
  exact (carrier_cone_field [e1] (mapT (var 1) (wk 2 E)) (wk 2 E)
    first_carrier_cone eq_refl (Nat.le_0_l _) (Nat.le_0_l _)).
Qed.
Local Definition arrow_type :=
  arrv variance side (var 2) (wk 3 E) (thenm (var 2) (wk 3 T) (wk 3 E) (var 1) (wk 3 u)) (var 0).
Local Lemma directed_shape :
  lift_result_type R args 3 = eqT (arrv variance side W E start finish) carried restricted.
Proof.
  unfold lift_result_type.
  change (mor_ty Last (entries R) 3 args (gens R) [j2;j1;j] (one_mor Last (entries R) args) =
    eqT (arrv variance side W E start finish) carried restricted).
  assert (entries_shape : entries R =
    [field (right_cone_comparison_type variance side (wk 5 E) (wk 5 X) (wk 5 p) (wk 5 T)
        (wk 5 u) (wk 5 u') (wk 5 ell) (var 4) (var 3) (var 2) (var 1) (var 0)) [Some 1];
     field (right_cone_base_type variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u')
        (var 3) (var 2) (var 1)) [Some 1];
     field arrow_type [Some 1]; e2; e1; carrier]).
  { now rewrite (right_cone_shape variance side E X p T u u' ell), ChiSourceChange.left_chi_shape. }
  assert (generated : gens R = [gen R 5;gen R 4;v;y;s;U]).
  { destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (width & _).
    unfold gens. now rewrite width. }
  rewrite entries_shape, generated.
  change (comp_at self_pull Last [e2;e1;carrier] (atom_of arrow_type [Some 1])
    [z;t;W] [y;s;U] [j2;j1;j] (one_mor Last [e2;e1;carrier] [z;t;W]) m v =
    eqT (arrv variance side W E start finish) carried restricted).
  assert (base : base_of (view arrow_type) = Some ([var 2], wk 3 E)) by (unfold arrow_type; destruct variance, side; reflexivity).
  pose proof (carrier_cone_morphism_comparison ([] : list entry) ([] : list tm) [e2;e1]
    arrow_type (wk 3 E) m [z;t;W] v [y;s;U] [j2;j1;j]
    eq_refl second_carrier_cone base eq_refl eq_refl) as row.
  assert (image : arrow_type[^ [y;s;U]] = arrv variance side U E (thenm U T E s u) y).
  { unfold arrow_type. destruct variance; cbn [arrv cellT sub_ty tr_ty]; fold sub.
    all: rewrite PasteSubstitution.subst_thenm.
    all: now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  cbv zeta in row. cbn [app] in row. rewrite image in row. rewrite row.
  assert (part_shape : part_at (Sg Last [field arrow_type [Some 1]; e2; e1; carrier]) [m;z;t;W] 3 =
    LaxCommaTransport.part variance side T E u W t z m 3).
  { change (part_at (Sg Last [field arrow_type [Some 1];e2;e1;carrier]) [m;z;t;W] 3 =
      part_at (Lsg variance side T E u) [m;z;t;W] 3).
    now rewrite ChiSourceChange.left_chi_shape. }
  change (eqT (ty_of (hom_of (pre W j (celv variance side U E (thenm U T E s u) y v))))
    (carried_ (part_at (Sg Last [field arrow_type [Some 1]; e2; e1; carrier]) [m;z;t;W] 3)
      [j2;j1;j;y;s;U]) restricted = eqT (arrv variance side W E start finish) carried restricted).
  rewrite part_shape, LaxCommaProjectionTransport.restricted_cell_type. reflexivity.
Qed.

Local Lemma component_typed Sigma Gamma i : i < 6 ->
  derivable Sigma (j_tm Gamma j (mapT W U)) ->
  derivable Sigma (j_tm Gamma (lft R args i) (lift_result_type R args i)).
Proof.
  intros inside typed.
  apply term_derivation_iff in typed as (ps & computed & premises).
  pose proof (f_equal (option_map fst) computed) as premises_eq.
  rewrite LiftRenaming.lift_row in premises_eq.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (_ & width).
  rewrite width in premises_eq. cbn [Nat.ltb option_map fst] in premises_eq.
  injection premises_eq as <-.
  eapply derive; [apply r_tm|exact premises].
  rewrite LiftRenaming.lift_row, width. now rewrite (Logic.proj2 (Nat.ltb_lt _ _) inside).
Qed.

Definition right_first_arrow_readout_type := eqT (arrv variance side W E start finish) restricted moved.
Definition right_first_arrow_readout :=
  LaxCommaProjectionTransport.chain variance side W E start finish carried restricted moved (lft R args 3)
    (lax_comma_natural_arrow variance side T E u W t z m U s y j j1 j2).

Theorem right_first_arrow_readout_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma right_first_arrow_readout right_first_arrow_readout_type).
Proof.
  intros registry T_type E_type u_type signature fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W t z m k r fields)
    as (source & k_type & r_type).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m source)
    as (W_type & t_type & z_type & m_type).
  pose proof (right_cone_lift_typed Sigma Gamma variance side E X p T u u' ell W t z m k r
    signature source k_type r_type) as j_type.
  pose proof (generated_structure_typed Sigma Gamma Last _ signature) as generated.
  change (derivable Sigma (j_args Gamma (gens R) (sg_ctx (entries R)))) in generated.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & _).
  assert (generators : gens R = [gen R 5;gen R 4;v;y;s;U]) by (unfold gens; now rewrite size).
  rewrite generators in generated.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell U s y v (gen R 4) (gen R 5) generated)
    as (target & _).
  destruct (read_left_cone Sigma Gamma variance side E T u U s y v target) as (U_type & s_type & y_type & _).
  pose proof (component_typed Sigma Gamma 1 ltac:(lia) j_type) as i_type.
  pose proof (component_typed Sigma Gamma 2 ltac:(lia) j_type) as h_type.
  pose proof (component_typed Sigma Gamma 3 ltac:(lia) j_type) as n_type.
  rewrite first_shape in i_type. rewrite second_shape in h_type. rewrite directed_shape in n_type.
  pose proof (lax_comma_natural_arrow_typed Sigma Gamma variance side T E u W t z m U s y j j1 j2
    registry T_type E_type u_type W_type t_type z_type m_type U_type s_type y_type j_type i_type h_type) as n.
  pose proof (thenm_typed Sigma Gamma U T E s u U_type T_type E_type s_type u_type) as su_type.
  pose proof (thenm_typed Sigma Gamma W U E j (thenm U T E s u) W_type U_type E_type j_type su_type) as start_type.
  pose proof (thenm_typed Sigma Gamma W U E j y W_type U_type E_type j_type y_type) as finish_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E start finish
    carried restricted _ registry n_type) as (carried_type & restricted_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E start finish
    carried moved _ registry n) as (_ & moved_type).
  unfold right_first_arrow_readout, right_first_arrow_readout_type.
  exact (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W E start finish carried restricted moved _ _
    W_type E_type start_type finish_type carried_type restricted_type moved_type n_type n).
Qed.

Local Abbreviation first := (LaxCommaTransport.part variance side T E u W t z m 1).
Local Abbreviation second := (LaxCommaTransport.part variance side T E u W t z m 2).
Local Abbreviation first_inputs := [j;U].
Local Abbreviation second_inputs := [j1;j;s;U].
Local Abbreviation projected := (thenm W U T j s).
Local Abbreviation first_drop := (drop_ first first_inputs).
Local Abbreviation second_drop := (drop_ second second_inputs).
Definition right_first_arrow_coordinate_beta :=
  span (mH W T) (carried_ first first_inputs) projected t j1 first_drop.
Definition right_first_arrow_total_beta :=
  span (mH W E) (carried_ second second_inputs) finish z j2 second_drop.
Local Abbreviation natural_source := (Lc W U T E j s u (carried_ first first_inputs) t j1 first_drop).
Local Abbreviation source_comparison :=
  (pasted_pullback_leg_comparison W U T E j s u (carried_ first first_inputs) t j1 first_drop).
Local Abbreviation canonical_source :=
  (pasted_pullback_leg W U T E j s u (carried_ first first_inputs) t j1 first_drop).

Local Lemma moved_shape : moved =
  PullbackLiftTotalArrow.move_lift_leg variance side W E original z start finish natural_source right_first_arrow_total_beta m.
Proof.
  unfold lax_comma_moved_arrow, LaxCommaTransport.move_lax, PullbackLiftTotalArrow.move_lift_leg, right_first_arrow_total_beta.
  destruct variance; reflexivity.
Qed.

Definition right_first_arrow_moved :=
  PullbackLiftTotalArrow.move_lift_leg variance side W E original z start finish canonical_source right_first_arrow_total_beta m.
Definition right_first_arrow_normalized :=
  directed_arrow_equality_chain variance side W E start finish restricted moved right_first_arrow_moved
    right_first_arrow_readout
    (directed_endpoint_transport_congruence variance side W E original z start finish
      natural_source right_first_arrow_total_beta canonical_source right_first_arrow_total_beta m m
      source_comparison (reflT (eqm W E finish z) right_first_arrow_total_beta)
      (reflT (arrv variance side W E original z) m)).
Definition right_first_arrow_normalized_type := eqT (arrv variance side W E start finish) restricted right_first_arrow_moved.

Theorem right_first_arrow_normalized_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma right_first_arrow_coordinate_beta (eqm W T projected t)) /\
  derivable Sigma (j_tm Gamma right_first_arrow_total_beta (eqm W E finish z)) /\
  derivable Sigma (j_tm Gamma right_first_arrow_normalized right_first_arrow_normalized_type).
Proof.
  intros registry T_type E_type u_type signature fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W t z m k r fields)
    as (source & k_type & r_type).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m source)
    as (W_type & t_type & z_type & m_type).
  pose proof (right_cone_lift_typed Sigma Gamma variance side E X p T u u' ell W t z m k r
    signature source k_type r_type) as j_type.
  pose proof (generated_structure_typed Sigma Gamma Last _ signature) as generated.
  change (derivable Sigma (j_args Gamma (gens R) (sg_ctx (entries R)))) in generated.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & _).
  assert (generators : gens R = [gen R 5;gen R 4;v;y;s;U]) by (unfold gens; now rewrite size).
  rewrite generators in generated.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell U s y v (gen R 4) (gen R 5) generated)
    as (target & _).
  destruct (read_left_cone Sigma Gamma variance side E T u U s y v target) as (U_type & s_type & y_type & _).
  pose proof (component_typed Sigma Gamma 1 ltac:(lia) j_type) as i_type.
  pose proof (component_typed Sigma Gamma 2 ltac:(lia) j_type) as h_type.
  rewrite first_shape in i_type. rewrite second_shape in h_type.
  destruct (pull_first_part_drop_typed Sigma Gamma T E (var 0) W t z (var 0) U j
    registry T_type W_type t_type U_type j_type) as (first_type & first_drop_type).
  destruct (pull_second_part_drop_typed Sigma Gamma T E (var 0) W t z (var 0) U s j j1
    registry T_type E_type W_type t_type z_type U_type s_type j_type i_type) as (second_type & second_drop_type).
  pose proof (thenm_typed Sigma Gamma W U T j s W_type U_type T_type j_type s_type) as proj_type.
  pose proof (thenm_typed Sigma Gamma W U E j y W_type U_type E_type j_type y_type) as finish_type.
  pose proof (unary_map_span_typed Sigma Gamma W T _ projected t j1 first_drop
    registry W_type T_type first_type proj_type t_type i_type first_drop_type) as coord_beta.
  pose proof (unary_map_span_typed Sigma Gamma W E _ finish z j2 second_drop
    registry W_type E_type second_type finish_type z_type h_type second_drop_type) as total_beta.
  split; [exact coord_beta|]. split; [exact total_beta|].
  pose proof (right_first_arrow_readout_typed Sigma Gamma registry T_type E_type u_type signature fields) as raw.
  pose proof (thenm_typed Sigma Gamma W T E t u W_type T_type E_type t_type u_type) as original_type.
  pose proof (thenm_typed Sigma Gamma U T E s u U_type T_type E_type s_type u_type) as su_type.
  pose proof (thenm_typed Sigma Gamma W U E j (thenm U T E s u) W_type U_type E_type j_type su_type) as start_type.
  pose proof (pasted_pullback_leg_comparison_typed Sigma Gamma W U T E j s u
    (carried_ first first_inputs) t j1 first_drop W_type U_type T_type E_type j_type s_type u_type
    first_type t_type i_type first_drop_type) as compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compared)) as compared_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ compared_formed) as (_ & natural_type & canonical_type & _).
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W E finish z _ registry total_beta) as total_refl.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E original z m registry m_type) as arrow_refl.
  pose proof (directed_endpoint_transport_congruence_typed Sigma Gamma variance side W E original z start finish
    natural_source right_first_arrow_total_beta canonical_source right_first_arrow_total_beta m m
    source_comparison _ _ W_type E_type original_type z_type start_type finish_type natural_type total_beta canonical_type
    total_beta m_type m_type compared total_refl arrow_refl) as normalized.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E start finish
    _ _ _ registry raw) as (pre_type & moved_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E start finish
    _ _ _ registry normalized) as (_ & normalized_type).
  lazymatch type of normalized with
  | derivable _ (j_tm _ ?comparison _) =>
    change (derivable Sigma (j_tm Gamma comparison
      (eqT (arrv variance side W E start finish)
        (PullbackLiftTotalArrow.move_lift_leg variance side W E original z start finish natural_source right_first_arrow_total_beta m)
        right_first_arrow_moved))) in normalized
  end.
  rewrite <- moved_shape in normalized.
  unfold right_first_arrow_normalized, right_first_arrow_normalized_type.
  exact (directed_arrow_equality_chain_typed Sigma Gamma variance side W E start finish
    restricted moved right_first_arrow_moved _ _ registry W_type E_type start_type finish_type
    pre_type moved_type normalized_type raw normalized).
Qed.
End FirstArrow.
