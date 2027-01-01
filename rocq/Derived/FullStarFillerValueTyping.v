(* The chosen filler comparison at its actual generator boundary (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import DependentPairPathTyping FullStarClassifierFormation FullStarClassifierTyping
  FullStarChosenArrowFormation FullStarChosenArrowVariables FullStarFillerBoundaryExactTyping FullStarFillerClassifierFormation FullStarFillerComparison
  FullStarFillers FullStarFillerTypeFormation RenamingSound
  TransportFamilyRestriction Def19FamilyBoundaryShape.
From CaTTExp.Facts Require Import FullStarDirectedSource FullStarFillerComparisonTyping PullbackPairProjection TransportSourcePair.
From CaTTExp.Facts Require Import ElFamilyVariableTyping FullStarDeclarations FullStarFillerAnnotationFormation
  FullStarFillerPlacement FullStarSignatureExtension SignatureScope StructurePairComparisonActions.
From CaTTExp.Derived Require Import FullStarTransportPair.
Import ListNotations.

Theorem full_star_filler_comparison_typed Σ Γ v s G X H W h a b d r g square δ δc κ κc :
  definitions_ok Σ -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ h (mapT W H)) -> derivable Σ (j_tm Γ a (mapT H X)) ->
  derivable Σ (j_tm Γ b (mapT H X)) ->
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  derivable Σ (j_tm Γ d (arrv v s H X b a)) -> derivable Σ (j_tm Γ r (arrv v s W X hb ha)) ->
  let F := Fam v s G in let E := fam_total F in let p := fam_map F in
  let P := gen (pull_sg E H X p b) in let M := P 0 in
  let A := mapT M E in let B := PullbackPairProjection.family_condition M E X (thenm M H X (P 2) a) p in
  let previous := comma_pair F H X To b a d in
  derivable Σ (j_tm Γ g A) -> derivable Σ (j_tm Γ square (B[^ [g]])) ->
  derivable Σ (j_tm Γ δ (eqm M E (fst_ previous) g)) ->
  derivable Σ (j_tm Γ δc (eqT (B[^ [g]]) (moved A B (fst_ previous) (snd_ previous) g δ) square)) ->
  let Q := gen (pull_sg E W X p hb) in let N := Q 0 in
  let T := gen (pull_sg E W X p ha) in let U := T 0 in
  let chosen := Pair A B g square in
  let restricted := restricted_family_map F W H X h a b chosen in
  let supplied := comma_pair F W X To hb ha r in
  let L := into_pull E W X p ha N (fst_ restricted) (Q 2) (snd_ restricted) in
  let R := into_pull E W X p ha N (fst_ supplied) (Q 2) (snd_ supplied) in
  let LC := cone_beta (pull_sg E W X p ha) [snd_ restricted;Q 2;fst_ restricted;N] 2 in
  let RC := cone_beta (pull_sg E W X p ha) [snd_ supplied;Q 2;fst_ supplied;N] 2 in
  let K := mapT N U in let KC := PullbackPairProjection.family_condition N U W (Q 2) (T 2) in
  derivable Σ (j_tm Γ κ (eqm N U L R)) ->
  derivable Σ (j_tm Γ κc (eqT (KC[^ [R]]) (moved K KC L LC R κ) RC)) ->
  let first := comma_pair F W X To hb ha (prefix_oriented v s W H X h b a d) in
  let comparison := full_star_filler_comparison v s G X H W h a b d r g square δ δc κ κc in
  derivable Σ (j_tm Γ (fst comparison) (eq_fst first supplied)) /\
  derivable Σ (j_tm Γ (snd comparison) (eq_snd first supplied (fst comparison))).
Proof.
  intros checked family X_type H_type W_type h_type a_type b_type ha hb d_type r_type F E p P M A B previous
    g_type square_type δ_type δc_type Q N T U chosen restricted supplied L R LC RC K KC κ_type κc_type first comparison.
  destruct (full_star_transport_source_pair_typed Σ Γ v s G H W X a b d h checked family H_type W_type X_type
    a_type b_type d_type h_type) as [source_map source_eq].
  exact (full_star_filler_comparison_from_transport_typed Σ Γ v s G X H W h a b d r g square δ δc κ κc
    (full_star_transport_source_pair v s G H W X a b d h)
    checked family X_type H_type W_type h_type a_type b_type d_type r_type g_type square_type
    δ_type δc_type κ_type κc_type source_map source_eq).
Qed.

Theorem full_star_filler_value_typed Σ Γ D v s G X d δ δc t :
  definitions_ok Σ -> length G = fib_size -> derivable Σ (j_ctx (D ++ Γ)) ->
  derivable Σ (j_tm Γ X star) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  let n := length D in let Δ := D ++ Γ in let X' := wk n X in let G' := map (wk n) G in
  let F := Fam v s G' in let C := wk_sg n (full_star_arrows X (Fam v s G)) in let H := gen C in
  derivable Σ (j_tm Δ d (cell To (gap_at s) (mapT (H 0) X') (H 1) (H 2))) ->
  let '(a,b) := match v with Cart => (H 1,H 2) | Cocart => (H 2,H 1) end in
  let '(g,c) := full_star_classifier_value C X' F in
  let previous := comma_pair F (H 0) X' To b a d in
  let chosen := Pair (pT previous) (pS previous) g c in
  derivable Σ (j_tm Δ δ (eq_fst previous chosen)) ->
  derivable Σ (j_tm Δ δc (eq_snd previous chosen δ)) ->
  let T := transport 2 F (view (full_star_filler_type v s X G n d)) t in
  let V := full_star_filler_value v s G X n d δ δc in
  derivable Σ (j_tm Δ (fst V) (pT T)) /\
  derivable Σ (j_tm Δ (snd V) (ty_at (pS T) (fst V))).
Proof.
  intros checked width frame X_type family n Δ X' G' F C H d_type.
  pose proof (full_star_filler_kappa_in_extension Σ Γ D X v s G checked width frame X_type family) as κ_typed.
  pose proof (full_star_family_weakening Σ Γ D X v s G checked width frame family) as family'.
  pose proof (full_star_classifier_formed Σ Γ X v s G checked width X_type family) as H_type.
  pose proof (full_star_filler_classifier_formed Σ Γ X v s G checked width X_type family) as Q_type.
  destruct (full_star_classifier_legs_typed Σ Γ X (Fam v s G) H_type) as [a_type b_type].
  destruct (full_star_filler_arrow_typed Σ Γ X v s G Q_type) as [h_type r_type].
  pose proof (fun t0 A typed => weaken_typed_term_aligned Σ Γ D t0 A checked frame typed) as shift.
  pose proof (shift _ _ X_type) as X'_type.
  pose proof (shift _ _ H_type) as H'_type.
  pose proof (shift _ _ Q_type) as Q'_type.
  pose proof (shift _ _ a_type) as a'_type.
  pose proof (shift _ _ b_type) as b'_type.
  pose proof (shift _ _ h_type) as h'_type.
  pose proof (shift _ _ r_type) as r'_type.
  assert (width' : length G' = fib_size) by (unfold G'; now rewrite length_map).
  pose proof (full_star_classifier_value_typed Σ Δ X' v s G' checked width' X'_type family') as value.
  assert (weakened : C = full_star_arrows X' F) by apply FullStarFillerClassifierFormation.weaken_classifier.
  cbv zeta in value, κ_typed. fold F in value. rewrite <- weakened in value.
  fold Δ n X' G' F C H in κ_typed.
  set (Q := gen (wk_sg n (full_star_fillers v s X G))) in *.
  pose proof (full_star_filler_transport_boundaries v s G X n d t) as boundary.
  destruct v; cbv beta iota zeta in boundary, value, κ_typed |- *;
    destruct (full_star_classifier_value C X' F) as [g c] eqn:chosen.
  all: cbv beta iota zeta in value, κ_typed |- *.
  all: destruct value as [g_type c_type]; destruct κ_typed as [κ_type κc_type].
  all: intros δ_type δc_type.
  all: unfold full_star_filler_value; cbv beta iota zeta; fold X' G' F C H Q; rewrite chosen.
  all: fold X' G' F C H Q in boundary.
  all: destruct boundary as [T_type S_type]; rewrite T_type, S_type, instantiate_eq_snd_at_first.
  - pose proof (full_star_filler_comparison_typed Σ Δ Cocart s G' X' (H 0) (Q 0) (Q 1) (H 2) (H 1)
      d (Q 2) g c δ δc (Q 3) (Q 4) checked family' X'_type H'_type Q'_type h'_type b'_type a'_type
      d_type r'_type g_type) as comparison.
    cbv zeta in comparison.
    specialize (comparison ltac:(rewrite family_condition_instance; exact c_type)
      δ_type δc_type κ_type κc_type).
    cbv zeta in comparison. destruct comparison as [map_type square_type].
    exact (conj map_type square_type).
  - pose proof (full_star_filler_comparison_typed Σ Δ Cart s G' X' (H 0) (Q 0) (Q 1) (H 1) (H 2)
      d (Q 2) g c δ δc (Q 3) (Q 4) checked family' X'_type H'_type Q'_type h'_type a'_type b'_type
      d_type r'_type g_type) as comparison.
    cbv zeta in comparison.
    specialize (comparison ltac:(rewrite family_condition_instance; exact c_type)
      δ_type δc_type κ_type κc_type).
    cbv zeta in comparison. destruct comparison as [map_type square_type].
    exact (conj map_type square_type).
Qed.

Theorem full_star_declared_filler_typed Σ Γ es i v s G chosen t :
  definitions_ok Σ -> el_of es i = Some (Fam v s G) -> length G = fib_size ->
  full_star_chosen_arrow es i = Some chosen ->
  let Δ := sg_ctx es ++ Γ in
  derivable Σ (j_tm Δ (var i) star) ->
  Forall (derivable Σ) (families_ok Δ [Fibration (var i) v s G]) ->
  let Θ := sg_ctx chosen ++ Γ in
  let A := full_star_filler_type v s (var i) G 3 (var 2) in
  let T := transport 2 (wk_fam 3 (Fam v s G)) (view A) t in
  let value := full_star_filler_value v s G (var i) 3 (var 2) (var 1) (var 0) in
  derivable Σ (j_ty Θ A) /\
  derivable Σ (j_tm Θ (fst value) (pT T)) /\
  derivable Σ (j_tm Θ (snd value) (ty_at (pS T) (fst value))).
Proof.
  intros checked lookup width entries Δ X_type family Θ A T value.
  pose proof (full_star_chosen_arrow_context_formed Σ Γ es i v s G chosen checked lookup width entries X_type family)
    as context.
  pose proof (full_star_chosen_arrow_context_shape es i v s G chosen lookup entries) as shape.
  cbv zeta in shape.
  lazymatch type of shape with
  | context[full_star_classifier_value ?C ?X ?F] =>
      destruct (full_star_classifier_value C X F)
  end.
  cbv beta iota zeta in shape.
  lazymatch type of shape with
  | sg_ctx chosen = ?D ++ sg_ctx es => set (prefix := D) in *
  end.
  assert (frame : derivable Σ (j_ctx (prefix ++ Δ))).
  { unfold Θ in context. unfold Δ. rewrite app_assoc. now rewrite <- shape. }
  pose proof (full_star_chosen_arrow_variables Σ Γ es i v s G chosen lookup width entries context) as variables.
  cbv zeta in variables. change (sg_ctx chosen ++ Γ) with Θ in variables.
  assert (context_eq : Θ = prefix ++ Δ) by (unfold Θ, Δ; rewrite shape, app_assoc; reflexivity).
  rewrite context_eq in variables |- *.
  destruct variables as [d_type rest].
  pose proof (full_star_filler_type_formed Σ Δ prefix v s (var i) G (var 2)
    checked width frame X_type family d_type) as formed.
  split; [exact formed|].
  pose proof (full_star_filler_value_typed Σ Δ prefix v s G (var i) (var 2) (var 1) (var 0) t
    checked width frame X_type family d_type) as fill.
  cbv zeta in fill, rest. change (length prefix) with 3 in fill.
  lazymatch type of fill with
  | context[full_star_classifier_value ?C ?X ?F] =>
      destruct (full_star_classifier_value C X F) eqn:chosen_value;
      try rewrite chosen_value in rest
  end.
  cbv beta iota zeta in fill, rest. destruct v; cbv beta iota zeta in fill, rest;
    destruct rest as [δ_type δc_type]; exact (fill δ_type δc_type).
Qed.

Theorem full_star_declarations_checked Σ Γ es i v s G filled d m :
  definitions_ok Σ ->
  m <> LastOnly -> all_entries m [] [] None es -> closed es -> Forall full_entry es ->
  el_of es i = Some (Fam v s G) -> proj_of es i = None ->
  full_star_chosen_entries es i = Some filled ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  all_entries m [] [] None filled /\ Forall full_entry filled /\ closed filled /\
  Forall (derivable Σ) (sg_ok Γ (Sg d filled)).
Proof.
  intros checked mode placed es_closed full lookup no_proj selected premises.
  destruct (ordinary_el_family_typed Σ Γ es i v s G (Forall_inv premises) no_proj lookup)
    as (width & X_type & family).
  apply (full_star_signature_from_checked_context Σ Γ es i v s G filled d m mode placed es_closed full
    lookup no_proj width selected (Forall_inv_tail premises)).
  unfold full_star_chosen_entries in selected. rewrite lookup in selected.
  destruct (full_star_chosen_arrow es i) as [chosen|] eqn:entries; [|discriminate].
  injection selected as <-.
  pose proof (full_star_declared_filler_typed Σ Γ es i v s G chosen (var 0)
    checked lookup width entries X_type family) as observation.
  cbv zeta in observation.
  destruct (full_star_filler_value v s G (var i) 3 (var 2) (var 1) (var 0)) as [f c] eqn:value.
  cbn [fst snd] in observation.
  destruct observation as (formed & map_type & cell_type).
  exact (full_star_filler_annotation_context_formed Σ Γ es i v s G chosen f c checked
    lookup width entries family formed map_type cell_type value).
Qed.

Theorem full_star_declarations_formed Σ Γ es i v s G filled d :
  definitions_ok Σ ->
  all_entries AnySignature [] [] None es -> closed es -> Forall full_entry es ->
  el_of es i = Some (Fam v s G) -> proj_of es i = None ->
  full_star_chosen_entries es i = Some filled ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  any_signature (Sg d filled) /\ closed filled /\ Forall (derivable Σ) (sg_ok Γ (Sg d filled)).
Proof.
  intros checked placed es_closed full lookup no_proj selected premises.
  destruct (full_star_declarations_checked Σ Γ es i v s G filled d AnySignature checked ltac:(discriminate)
    placed es_closed full lookup no_proj selected premises)
    as (filled_placed & filled_full & filled_closed & checked_filled).
  split; [|exact (conj filled_closed checked_filled)].
  unfold any_signature. cbn [entries]. split; [now left|].
  destruct filled; [exact I|now inversion filled_full].
Qed.

Theorem full_star_declarations_exist Σ Γ es i F d :
  definitions_ok Σ ->
  all_entries AnySignature [] [] None es -> closed es -> Forall full_entry es ->
  el_of es i = Some F ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  exists filled, full_star_chosen_entries es i = Some filled /\
    any_signature (Sg d filled) /\ closed filled /\ Forall (derivable Σ) (sg_ok Γ (Sg d filled)).
Proof.
  intros checked placed es_closed full lookup premises.
  pose proof (ordinary_el_has_no_projection es i F AnySignature placed lookup) as no_proj.
  destruct (SignatureScope.el_family_shape es i F lookup) as (v & s & G & -> & _).
  destruct (full_star_chosen_entries_present es i (Fam v s G) lookup) as [filled selected].
  exists filled. split; [exact selected|].
  exact (full_star_declarations_formed Σ Γ es i v s G filled d
    checked placed es_closed full lookup no_proj selected premises).
Qed.

Theorem full_star_first_declarations_exist Σ Γ es i F :
  definitions_ok Σ ->
  placed FirstOnly [] [] None (Sg First es) ->
  el_of es i = Some F ->
  Forall (derivable Σ) (sg_ok Γ (Sg First es)) ->
  exists filled, full_star_chosen_entries es i = Some filled /\ first_signature_over Σ Γ filled.
Proof.
  intros checked prefix lookup premises.
  inversion prefix as [m vis hid bz P placed_es full closed_es]; subst.
  pose proof (ordinary_el_has_no_projection es i F FirstOnly placed_es lookup) as no_proj.
  destruct (SignatureScope.el_family_shape es i F lookup) as (v & s & G & -> & _).
  destruct (full_star_chosen_entries_present es i (Fam v s G) lookup) as [filled selected].
  destruct (full_star_declarations_checked Σ Γ es i v s G filled First FirstOnly checked ltac:(discriminate)
    placed_es closed_es full lookup no_proj selected premises)
    as (filled_placed & filled_full & filled_closed & checked_filled).
  exists filled. split; [exact selected|].
  apply signature_formation; [|exact checked_filled].
  apply ordinary_signature, placed_sg; assumption.
Qed.
