(* Projection motives for equality contraction of ordinary pullback cones. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientLiftFormation CoherenceSound CompleteSubstitution ConePartsSubstitution
  ConeSubstitution ContractionReflexivity EqualityTelescopeFormation GlueTyping JudgmentPresentations LiftCarrierFormation
  PasteSubstitution PostcompositionSubstitution Presupposition PullbackConeCenterComputation PullbackConeUniqueness
  PullbackFormation PullConeSubstitution RecordedSourceActions RenamingSound ResultTypeFormation RunSound SourceSubstitution
  SphereBridgeTyping SubstitutionContractions SubstitutionInduction SubstitutionJudgment TermFormation TypedRenaming
  UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Definition parameters :=
  [star; star; star; mapT (v 0) (v 2); mapT (v 1) (v 2); star;
   mapT (v 5) (v 0); mapT (v 5) (v 1);
   eqm (v 5) (v 2) (thenm (v 5) (v 0) (v 2) (v 6) (v 3)) (thenm (v 5) (v 1) (v 2) (v 7) (v 4))].
Local Definition e := v 2.
Local Definition x := v 1.
Local Definition W := v 3.
Local Definition S0 := v 7.
Local Definition E := v 8.
Local Definition X := v 6.
Local Definition p := v 5.
Local Definition t := v 4.
Local Definition z := v 0.
Local Definition P := pull_sg E S0 X p t.
Local Definition args := [z; x; e; W].
Local Definition T := mor_ctx P args (gens P) (one_mor Last (entries P) args).
Local Definition frame := T ++ tel_ctx parameters.

Local Definition projection_index first := if first : bool then 1 else 2.
Local Definition projection_target first (E S : tm) := if first : bool then E else S.
Local Definition projection_value first (e x : tm) := if first : bool then e else x.

Local Definition projection_beta (first : bool) E S X p t W e x square k h1 h2 :=
  let P := pull_sg E S X p t in let args := [square; x; e; W] in
  let range := if first then [k; gen P 0] else [h1; k; gen P 1; gen P 0] in
  let D := part_at P args (projection_index first) in
  let Z := projection_target first E S in let end_map := projection_value first e x in
  let path := if first then h1 else h2 in
  span (type_ D) (carried_ D range) (thenm W (gen P 0) Z k (gen P (projection_index first)))
    end_map path (drop_ D range).

Definition pullback_cone_projection_naturality_type first E S X p t W e x square k h1 h2 h3 :=
  let P := pull_sg E S X p t in let args := [square; x; e; W] in
  let U := gen P 0 in let q := gen P (projection_index first) in
  let Z := projection_target first E S in let end_map := projection_value first e x in
  let center := into_pull E S X p t W e x square in
  let from := thenm W U Z center q in let to_ := thenm W U Z k q in
  let alpha := pullback_cone_to_center E S X p t W e x square [h3; h2; h1; k] in
  let beta := projection_beta first E S X p t W e x square k h1 h2 in
  let center_beta := cone_beta P args (projection_index first) in
  let path := term (postc (Cel (Hm W U center k) alpha) Z q) in
  eqq W Z from end_map (glue (mH W Z) [from; to_; end_map] [(0, 1, path); (1, 2, beta)] 0 2) center_beta.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma frame_typed : derivable [] (j_ctx frame).
Proof. apply (run_sound [] 85 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Lemma base_point_context_typed : derivable [] (j_ctx (tel_ctx parameters)).
Proof. apply (run_sound [] 75 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Lemma pullback_parameters_typed :
  derivable [] (j_tm (tel_ctx parameters) E star) /\
  derivable [] (j_tm (tel_ctx parameters) S0 star) /\
  derivable [] (j_tm (tel_ctx parameters) X star) /\
  derivable [] (j_tm (tel_ctx parameters) p (mapT E X)) /\
  derivable [] (j_tm (tel_ctx parameters) t (mapT S0 X)) /\
  derivable [] (j_tm (tel_ctx parameters) W star) /\
  derivable [] (j_tm (tel_ctx parameters) e (mapT W E)) /\
  derivable [] (j_tm (tel_ctx parameters) x (mapT W S0)) /\
  derivable [] (j_tm (tel_ctx parameters) z (eqm W X (thenm W E X e p) (thenm W S0 X x t))).
Proof.
  repeat split.
  all: apply (run_sound [] 80 _ _ base_point_context_typed); vm_compute; reflexivity.
Qed.

Local Definition center := into_pull E S0 X p t W e x z.
Local Definition U := gen P 0.
Local Definition q first := gen P (projection_index first).
Local Definition Z first := projection_target first E S0.
Local Definition endpoint first := projection_value first e x.
Local Definition center_image first := thenm W U (Z first) center (q first).
Local Definition data_point := lifts P args 4.
Local Definition point_path first :=
  term (postc (Cel (Hm W U center center) (pullback_cone_to_center E S0 X p t W e x z data_point)) (Z first) (q first)).
Local Definition beta first := cone_beta P args (projection_index first).
Local Lemma base_center_typed :
  derivable [] (j_tm (tel_ctx parameters) center (mapT W U)).
Proof.
  destruct pullback_parameters_typed as (E_type & S_type & X_type & p_type & t_type & W_type & e_type & x_type & z_type).
  exact (into_pull_typed [] (tel_ctx parameters) E S0 X p t W e x z
    ltac:(constructor) E_type S_type X_type p_type t_type W_type e_type x_type z_type).
Qed.

Local Lemma base_beta_typed first :
  derivable [] (j_tm (tel_ctx parameters) (beta first) (eqm W (Z first) (center_image first) (endpoint first))).
Proof.
  destruct pullback_parameters_typed as (E_type & S_type & X_type & p_type & t_type & W_type & e_type & x_type & z_type).
  exact (pull_projection_beta_typed [] (tel_ctx parameters) E S0 X p t W e x z first
    ltac:(constructor) E_type S_type X_type p_type t_type W_type e_type x_type z_type).
Qed.

Local Definition chain_unit_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 2);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 2) (v 4) (reflT (mapT (v 0) (v 1)) (v 2))].
Local Definition chain_unit_type W S a b h k :=
  eqq W S a b (glue (mH W S) [a; a; b] [(0, 1, h); (1, 2, k)] 0 2) k.
Local Definition chain_unit W S a b h k l :=
  gencoh chain_unit_parameters (chain_unit_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) [W; S; a; b; h; k; l].
Local Definition point first :=
  chain_unit W (Z first) (center_image first) (endpoint first) (point_path first) (beta first)
    (pullback_cone_center_postcomputation E S0 X p t W e x z (Z first) (q first)).

Local Definition actual_args := [v 0; v 1; v 2; v 3].
Local Definition actual_motive first :=
  let w := wk 4 in
  pullback_cone_projection_naturality_type first (w (wk 4 E)) (w (wk 4 S0)) (w (wk 4 X))
    (w (wk 4 p)) (w (wk 4 t)) (w (wk 4 W)) (w (wk 4 e)) (w (wk 4 x)) (w (wk 4 z))
    (v 3) (v 2) (v 1) (v 0).
Local Definition generic_comparison first :=
  con (ordinary_motive (eLift (wk_sg 4 P) (map (wk 4) args))) (actual_motive first) (wk 4 (point first)) actual_args.

Local Definition lifted_signature := wk_sg 4 P.
Local Definition lifted_args := map (wk 4) args.
Local Definition lifted_telescope :=
  mor_ctx lifted_signature lifted_args (gens lifted_signature)
    (one_mor Last (entries lifted_signature) lifted_args).

Local Lemma generic_lift_typed :
  derivable [] (j_tm frame (lft lifted_signature lifted_args 0) (mapT (wk 4 W) (gen lifted_signature 0))).
Proof.
  pose proof (weaken_typed_term_aligned [] (tel_ctx parameters) T center (mapT W U)
    ltac:(constructor) frame_typed base_center_typed) as shifted.
  exact shifted.
Qed.

Local Definition base_motive first :=
  let w := wk 4 in
  pullback_cone_projection_naturality_type first (w E) (w S0) (w X) (w p) (w t) (w W)
    (w e) (w x) (w z) (v 3) (v 2) (v 1) (v 0).

Local Definition motive_carrier first := wk 4 (Z first).
Local Definition motive_target first := wk 4 (endpoint first).
Local Definition motive_center first := thenm (wk 4 W) (wk 4 U) (motive_carrier first) (wk 4 center) (wk 4 (q first)).
Local Definition motive_source first := thenm (wk 4 W) (wk 4 U) (motive_carrier first) (v 3) (wk 4 (q first)).
Local Definition motive_leg_beta first :=
  projection_beta first (wk 4 E) (wk 4 S0) (wk 4 X) (wk 4 p) (wk 4 t) (wk 4 W)
    (wk 4 e) (wk 4 x) (wk 4 z) (v 3) (v 2) (v 1).
Local Definition motive_cone_path := pullback_cone_to_center (wk 4 E) (wk 4 S0) (wk 4 X) (wk 4 p) (wk 4 t)
    (wk 4 W) (wk 4 e) (wk 4 x) (wk 4 z) actual_args.
Local Definition motive_projection_path first :=
  term (postc (Cel (Hm (wk 4 W) (wk 4 U) (wk 4 center) (v 3)) motive_cone_path) (motive_carrier first) (wk 4 (q first))).
Local Definition motive_chain first :=
  glue (mH (wk 4 W) (motive_carrier first)) [motive_center first; motive_source first; motive_target first]
    [(0, 1, motive_projection_path first); (1, 2, motive_leg_beta first)] 0 2.
Local Definition motive_cone_beta first := wk 4 (beta first).
Local Definition motive_path_type first := eqm (wk 4 W) (motive_carrier first) (motive_center first) (motive_target first).

Local Lemma generic_arguments_typed : derivable [] (j_args frame actual_args lifted_telescope).
Proof. apply (run_sound [] 100 _ _ frame_typed). vm_compute. reflexivity. Qed.

Local Lemma lifted_telescope_shape :
  let R := pull_sg (wk 4 E) (wk 4 S0) (wk 4 X) (wk 4 p) (wk 4 t) in
  mor_ctx R lifted_args (gens R) (one_mor Last (entries R) lifted_args) = lifted_telescope.
Proof. vm_compute. reflexivity. Qed.

Local Lemma motive_cone_path_typed :
  derivable [] (j_tm frame motive_cone_path (eqm (wk 4 W) (wk 4 U) (wk 4 center) (v 3))).
Proof.
  apply (pullback_cone_to_center_typed (wk 4 E) (wk 4 S0) (wk 4 X) (wk 4 p) (wk 4 t)
    (wk 4 W) (wk 4 e) (wk 4 x) (wk 4 z) [] frame actual_args).
  - constructor.
  - apply (run_sound [] 85 _ _ frame_typed). vm_compute. reflexivity.
  - apply (run_sound [] 85 _ _ frame_typed). vm_compute. reflexivity.
  - apply (run_sound [] 85 _ _ frame_typed). vm_compute. reflexivity.
  - apply (run_sound [] 85 _ _ frame_typed). vm_compute. reflexivity.
  - apply (run_sound [] 85 _ _ frame_typed). vm_compute. reflexivity.
  - apply (run_sound [] 85 _ _ frame_typed). vm_compute. reflexivity.
  - apply (run_sound [] 85 _ _ frame_typed). vm_compute. reflexivity.
  - apply (run_sound [] 85 _ _ frame_typed). vm_compute. reflexivity.
  - apply (run_sound [] 85 _ _ frame_typed). vm_compute. reflexivity.
  - change (derivable [] (j_args frame actual_args
      (let R := pull_sg (wk 4 E) (wk 4 S0) (wk 4 X) (wk 4 p) (wk 4 t) in
       mor_ctx R lifted_args (gens R) (one_mor Last (entries R) lifted_args)))).
    cbv zeta. rewrite lifted_telescope_shape. exact generic_arguments_typed.
Qed.

Local Lemma motive_projection_path_typed first :
  derivable [] (j_tm frame (motive_projection_path first)
    (eqm (wk 4 W) (motive_carrier first) (motive_center first) (motive_source first))).
Proof.
  assert (registry : definitions_ok []) by constructor.
  pose proof (term_presupposition _ _ _ _ registry motive_cone_path_typed) as (_ & formed).
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [center_typed source_typed].
  apply (SphereBridgeTyping.sphere_post_equation_typed [] frame (wk 4 W) (wk 4 U) (motive_carrier first) (wk 4 center) (v 3)
    motive_cone_path (wk 4 (q first)) registry); try assumption; try exact motive_cone_path_typed.
  - apply (run_sound [] 85 _ _ frame_typed). vm_compute. reflexivity.
  - apply (run_sound [] 85 _ _ frame_typed). vm_compute. reflexivity.
  - destruct first; apply (run_sound [] 85 _ _ frame_typed); vm_compute; reflexivity.
  - destruct first; apply (run_sound [] 85 _ _ frame_typed); vm_compute; reflexivity.
Qed.

Local Lemma motive_leg_beta_typed first :
  derivable [] (j_tm frame (motive_leg_beta first)
    (eqm (wk 4 W) (motive_carrier first) (motive_source first) (motive_target first))).
Proof. destruct first; apply (run_sound [] 94 _ _ frame_typed); vm_compute; reflexivity. Qed.

Local Lemma motive_chain_typed first :
  derivable [] (j_tm frame (motive_chain first) (motive_path_type first)).
Proof.
  assert (registry : definitions_ok []) by constructor.
  pose proof (motive_projection_path_typed first) as projected.
  pose proof (motive_leg_beta_typed first) as beta_typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry projected)) as projection_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ projection_type) as [center_type source_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry beta_typed)))
    as [_ target_type].
  eapply (glue_typed_from_coherent_template [] frame (mH (wk 4 W) (motive_carrier first))).
  - exact (Logic.proj2 (term_presupposition _ _ _ _ registry center_type)).
  - repeat constructor; assumption.
  - constructor.
    + exists (motive_center first), (motive_source first). repeat split. exact projected.
    + constructor; [|constructor].
      exists (motive_source first), (motive_target first). repeat split. exact beta_typed.
  - reflexivity.
  - reflexivity.
  - apply (run_sound [] 32 [] _ empty_context). vm_compute. reflexivity.
  - apply (coherent_b_sound 24). vm_compute. reflexivity.
Qed.

Local Lemma motive_cone_beta_typed first : derivable [] (j_tm frame (motive_cone_beta first) (motive_path_type first)).
Proof.
  pose proof (weaken_typed_term_aligned [] (tel_ctx parameters) T (beta first)
    (eqm W (Z first) (center_image first) (endpoint first))
    ltac:(constructor) frame_typed (base_beta_typed first)) as shifted.
  destruct first; exact shifted.
Qed.

Local Lemma base_motive_typed first : derivable [] (j_ty frame (base_motive first)).
Proof.
  assert (registry : definitions_ok []) by constructor.
  pose proof (motive_cone_beta_typed first) as beta_type.
  assert (shape : base_motive first = eqT (motive_path_type first) (motive_chain first) (motive_cone_beta first)).
  { destruct first; vm_compute; reflexivity. }
  rewrite shape.
  exact (equality_type_formation_at_last_gap [] frame _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry beta_type)) (motive_chain_typed first) beta_type).
Qed.

Local Lemma generic_motive_typed first :
  derivable [] (j_ty (lifted_telescope ++ frame) (actual_motive first)).
Proof.
  pose proof (base_motive_typed first) as base_type.
  assert (registry : definitions_ok []) by constructor.
  pose proof (derivable_renaming_aligned [] registry _ base_type (tel_ctx parameters) frame T
    (Nat.add (length T)) eq_refl (typed_renaming_weaken [] (tel_ctx parameters) T frame_typed)) as renamed.
  replace lifted_telescope with (ren_prefix (Nat.add (length T)) T) by (vm_compute; reflexivity).
  replace (actual_motive first) with (ren_ty (up_ren (length T) (Nat.add (length T))) (base_motive first))
    by (destruct first; vm_compute; reflexivity).
  exact renamed.
Qed.

Local Definition point_type first :=
  chain_unit_type W (Z first) (center_image first) (endpoint first) (point_path first) (beta first).

Local Lemma chain_unit_template :
  let W := v 6 in let Z := v 5 in let a := v 4 in let b := v 3 in
  let h := v 2 in let k := v 1 in let unit := v 0 in
  derivable [] (j_tm (tel_ctx chain_unit_parameters)
    (chain_unit W Z a b h k unit) (chain_unit_type W Z a b h k)).
Proof. cbv zeta. apply (run_sound [] 40 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Lemma chain_unit_arguments Gamma W Z a b h k unit :
  derivable [] (j_tm Gamma W star) -> derivable [] (j_tm Gamma Z star) ->
  derivable [] (j_tm Gamma a (mapT W Z)) -> derivable [] (j_tm Gamma b (mapT W Z)) ->
  derivable [] (j_tm Gamma h (eqm W Z a a)) -> derivable [] (j_tm Gamma k (eqm W Z a b)) ->
  derivable [] (j_tm Gamma unit (eqq W Z a a h (reflT (mapT W Z) a))) ->
  derivable [] (j_sub Gamma [unit; k; h; b; a; Z; W] (tel_ctx chain_unit_parameters)).
Proof.
  intros W_type Z_type a_type b_type h_type k_type unit_type.
  apply substitution_iff. split; [exact (term_context _ _ _ _ chain_unit_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

(* Compare the named projection legs before expanding the raw map syntax. *)
Local Opaque thenm postc cone_beta into_pull.

Local Lemma base_point_typed first :
  derivable [] (j_tm (tel_ctx parameters) (point first) (point_type first)).
Proof.
  set (Gamma := tel_ctx parameters).
  assert (registry : definitions_ok []) by constructor.
  destruct pullback_parameters_typed as (E_type & S_type & X_type & p_type & t_type & W_type & e_type & x_type & z_type).
  assert (Z_type : derivable [] (j_tm Gamma (Z first) star)).
  { unfold Z, projection_target. destruct first; assumption. }
  assert (q_type : derivable [] (j_tm Gamma (q first) (mapT U (Z first)))).
  { destruct first; apply (run_sound [] 80 _ _ base_point_context_typed); vm_compute; reflexivity. }
  pose proof (pullback_cone_center_postcomputation_typed E S0 X p t W e x z [] Gamma (Z first) (q first)
    registry E_type S_type X_type p_type t_type W_type e_type x_type z_type Z_type q_type) as computed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry computed)))
    as [path_type _].
  pose proof (base_beta_typed first) as beta_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry beta_type)))
    as [center_type endpoint_type].
  pose proof (chain_unit_arguments Gamma W (Z first) (center_image first) (endpoint first) (point_path first) (beta first)
    (pullback_cone_center_postcomputation E S0 X p t W e x z (Z first) (q first))
    W_type Z_type center_type endpoint_type path_type beta_type computed) as substitution.
  exact (substitute_complete_term [] registry _ _ _ _ _ substitution chain_unit_template).
Qed.

Local Transparent thenm postc cone_beta into_pull.

Local Lemma generic_point_typed first :
  derivable [] (j_tm frame (wk 4 (point first)) ((actual_motive first)[^ lifts lifted_signature lifted_args 4])).
Proof.
  replace ((actual_motive first)[^ lifts lifted_signature lifted_args 4]) with (wk_ty 4 (point_type first))
    by (destruct first; vm_compute; reflexivity).
  assert (registry : definitions_ok []) by constructor.
  exact (weaken_typed_term_aligned _ _ _ _ _ registry frame_typed (base_point_typed first)).
Qed.

Local Lemma generic_comparison_typed first : derivable [] (j_tm frame (generic_comparison first) ((actual_motive first)[^ actual_args])).
Proof.
  pose proof generic_lift_typed as lifted.
  apply term_derivation_iff in lifted as (ps & row & premises).
  destruct (lift_rule_inputs [] frame lifted_signature lifted_args 0 _ ps row premises) as (_ & _ & signature & actual).
  apply signature_over_iff in signature.
  apply arguments_premises_iff in actual as (ps' & computed & checked).
  unfold generic_comparison.
  fold lifted_signature lifted_args.
  change (subst_ok frame lifted_args (sg_ctx (entries lifted_signature)) = Some ps') in computed.
  eapply derive.
  - apply r_tm. cbn [rule_tm motive_tel contracts_to].
    change (dir_of lifted_signature) with Last.
    rewrite computed. reflexivity.
  - apply Forall_app. split.
    + change (Forall (derivable []) ((j_side (s_signature (Sg Last (entries lifted_signature))) ::
        sg_ok frame (Sg Last (entries lifted_signature))) ++ ps')).
      apply Forall_app. exact (conj signature checked).
    + change (Forall (derivable []) [j_ty (lifted_telescope ++ frame) (actual_motive first);
        j_side (s_maps (actual_motive first));
        j_tm frame (wk 4 (point first)) ((actual_motive first)[^ lifts lifted_signature lifted_args 4]);
        j_args frame actual_args lifted_telescope]).
      constructor; [apply generic_motive_typed|].
      constructor; [eapply derive; [apply r_side; exact I|constructor]|].
      constructor; [apply generic_point_typed|].
      constructor; [exact generic_arguments_typed|constructor].
Qed.

Local Lemma generic_type_shape first :
  (actual_motive first)[^ actual_args] =
  pullback_cone_projection_naturality_type first
    (wk 4 E) (wk 4 S0) (wk 4 X) (wk 4 p) (wk 4 t) (wk 4 W) (wk 4 e) (wk 4 x) (wk 4 z)
    (v 3) (v 2) (v 1) (v 0).
Proof. destruct first; vm_compute; reflexivity. Qed.

Local Lemma generic_contraction :
  telescope_contracts [] (tel_ctx parameters) (eLift P args) T data_point.
Proof.
  destruct (pullback_cone_lift_inputs_typed E S0 X p t W e x z [] (tel_ctx parameters) base_center_typed)
    as [signature actual].
  pose proof (Logic.proj1 (signature_over_iff [] (tel_ctx parameters) Last (entries P)) signature)
    as signature_premises.
  apply arguments_premises_iff in actual as (ps & args_computed & args_checked).
  set (K := Contraction ((j_side (s_signature P) :: sg_ok (tel_ctx parameters) P) ++ ps)
    T data_point (fun C => j_side (s_maps C))).
  apply (telescope_contraction [] (tel_ctx parameters) (eLift P args) K).
  - change (subst_ok (tel_ctx parameters) args (sg_ctx (entries P)) = Some ps) in args_computed.
    change (option_map (fun ps' => Contraction ((j_side (s_signature P) :: sg_ok (tel_ctx parameters) P) ++ ps')
      T data_point (fun C => j_side (s_maps C))) (subst_ok (tel_ctx parameters) args (sg_ctx (entries P))) = Some K).
    now rewrite args_computed.
  - change (Forall (derivable []) ((j_side (s_signature P) :: sg_ok (tel_ctx parameters) P) ++ ps)).
    apply Forall_app. split; assumption.
Qed.

Local Lemma pullback_carrier_map_substitution f E0 S X0 p0 t0 W0 :
  sub_ty f (mapT W0 (gen (pull_sg E0 S X0 p0 t0) 0)) =
  mapT (sub f W0) (gen (pull_sg (sub f E0) (sub f S) (sub f X0) (sub f p0) (sub f t0)) 0).
Proof.
  change (mapT (sub f W0) (sub f (gen (pull_sg E0 S X0 p0 t0) 0)) =
    mapT (sub f W0) (gen (pull_sg (sub f E0) (sub f S) (sub f X0) (sub f p0) (sub f t0)) 0)).
  now rewrite subst_pull_part.
Qed.

Local Lemma cone_to_center_substitution f E0 S X0 p0 t0 W0 e0 x0 z0 h :
  sub f (pullback_cone_to_center E0 S X0 p0 t0 W0 e0 x0 z0 h) =
  pullback_cone_to_center (sub f E0) (sub f S) (sub f X0) (sub f p0) (sub f t0) (sub f W0)
    (sub f e0) (sub f x0) (sub f z0) (sub_args f h).
Proof.
  unfold pullback_cone_to_center, PullbackConeUniqueness.motive.
  rewrite SubstitutionContractions.substitute_con_syntax.
  unfold PullbackConeUniqueness.U, PullbackConeUniqueness.center, PullbackConeUniqueness.P, PullbackConeUniqueness.args.
  replace (sub_motive f (ordinary_motive (eLift (pull_sg E0 S X0 p0 t0) [z0; x0; e0; W0])))
    with (ordinary_motive (eLift (sub_sg f (pull_sg E0 S X0 p0 t0)) (sub_args f [z0; x0; e0; W0]))) by reflexivity.
  change (up_sub (tel_size (motive_tel (ordinary_motive (eLift (pull_sg E0 S X0 p0 t0) [z0; x0; e0; W0])))) f)
    with (up_sub 4 f).
  rewrite subst_pull_sg, subst_eqT, subst_wk_ty, SourceSubstitution.sub_wk_ambient, subst_reflT.
  rewrite !subst_into_pull, !pullback_carrier_map_substitution.
  reflexivity.
Qed.

Local Lemma projection_beta_substitution f first E0 S X0 p0 t0 W0 e0 x0 z0 k h1 h2 :
  sub f (projection_beta first E0 S X0 p0 t0 W0 e0 x0 z0 k h1 h2) =
  projection_beta first (sub f E0) (sub f S) (sub f X0) (sub f p0) (sub f t0) (sub f W0)
    (sub f e0) (sub f x0) (sub f z0) (sub f k) (sub f h1) (sub f h2).
Proof.
  pose proof (pull_part_at_substitution f E0 S X0 p0 t0 [z0; x0; e0; W0] (projection_index first)
    eq_refl ltac:(destruct first; cbn [projection_index]; lia)) as image.
  unfold projection_beta, span. cbv zeta.
  destruct first; cbn [projection_index projection_target projection_value] in image |- *;
    rewrite subst_glue; cbn [sub_args map fst snd];
    rewrite subst_thenm, !subst_pull_part;
    rewrite (carried_substitution _ _ _ image), (drop_substitution _ _ _ image), (cone_part_type_substitution _ _ _ image);
    cbn [sub_args map]; now rewrite !subst_pull_part.
Qed.

Local Lemma unary_post_path_substitution f W0 U0 S q0 a b h :
  sub f (term (postc (Cel (Hm W0 U0 a b) h) S q0)) =
  term (postc (Cel (Hm (sub f W0) (sub f U0) (sub f a) (sub f b)) (sub f h)) (sub f S) (sub f q0)).
Proof.
  pose proof (f_equal term (postc_substitution f (Hm W0 U0 a b) h S q0 ltac:(discriminate))) as image.
  change (sub f (term (postc (Cel (Hm W0 U0 a b) h) S q0)) =
    term (postc (Cel (sub_hom f (Hm W0 U0 a b)) (sub f h)) (sub f S) (sub f q0))) in image.
  now rewrite subst_hm in image.
Qed.

Local Lemma comparison_type_substitution f first E0 S X0 p0 t0 W0 e0 x0 z0 k h1 h2 h3 :
  sub_ty f (pullback_cone_projection_naturality_type first E0 S X0 p0 t0 W0 e0 x0 z0 k h1 h2 h3) =
  pullback_cone_projection_naturality_type first (sub f E0) (sub f S) (sub f X0) (sub f p0) (sub f t0)
    (sub f W0) (sub f e0) (sub f x0) (sub f z0) (sub f k) (sub f h1) (sub f h2) (sub f h3).
Proof.
  unfold pullback_cone_projection_naturality_type. cbv zeta.
  destruct first; cbn [projection_index projection_target projection_value];
    rewrite subst_eqq, subst_glue, subst_mH, !subst_thenm, !subst_into_pull, !subst_pull_part.
  all: rewrite pull_cone_beta_substitution by (try reflexivity; lia).
  all: cbn [sub_args map fst snd].
  all: rewrite unary_post_path_substitution, subst_into_pull, !subst_pull_part, cone_to_center_substitution.
  all: rewrite projection_beta_substitution.
  all: now rewrite !subst_thenm, !subst_into_pull, !subst_pull_part.
Qed.

Section Instantiation.
Context (first : bool) (E0 S1 X0 p0 t0 W0 e0 x0 z0 k h1 h2 h3 : tm).
Local Definition P0 := pull_sg E0 S1 X0 p0 t0.
Local Definition args0 := [z0; x0; e0; W0].
Local Definition T0 := mor_ctx P0 args0 (gens P0) (one_mor Last (entries P0) args0).
Local Definition values := [z0; x0; e0; W0; t0; p0; X0; S1; E0].
Local Definition h := [h3; h2; h1; k].

Definition pullback_cone_projection_naturality :=
  (sub (up_sub 4 (at_ values)) (generic_comparison first))[! h].

Local Lemma actual_type_shape :
  (sub_ty (up_sub 4 (at_ values)) ((actual_motive first)[^ actual_args]))[^ h] =
  pullback_cone_projection_naturality_type first E0 S1 X0 p0 t0 W0 e0 x0 z0 k h1 h2 h3.
Proof.
  rewrite generic_type_shape, comparison_type_substitution.
  rewrite !SourceSubstitution.sub_wk_ambient.
  rewrite comparison_type_substitution.
  change values with [z0; x0; e0; W0; t0; p0; X0; S1; E0].
  change h with [h3; h2; h1; k].
  repeat rewrite SourceSubstitution.subst_args_cancel_wk.
  reflexivity.
Qed.

Theorem pullback_cone_projection_naturality_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E0 star) -> derivable Sigma (j_tm Gamma S1 star) -> derivable Sigma (j_tm Gamma X0 star) ->
  derivable Sigma (j_tm Gamma p0 (mapT E0 X0)) -> derivable Sigma (j_tm Gamma t0 (mapT S1 X0)) ->
  derivable Sigma (j_tm Gamma W0 star) -> derivable Sigma (j_tm Gamma e0 (mapT W0 E0)) -> derivable Sigma (j_tm Gamma x0 (mapT W0 S1)) ->
  derivable Sigma (j_tm Gamma z0 (eqm W0 X0 (thenm W0 E0 X0 e0 p0) (thenm W0 S1 X0 x0 t0))) ->
  derivable Sigma (j_args Gamma h T0) ->
  derivable Sigma (j_tm Gamma pullback_cone_projection_naturality
    (pullback_cone_projection_naturality_type first E0 S1 X0 p0 t0 W0 e0 x0 z0 k h1 h2 h3)).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type e_type x_type z_type h_type.
  assert (template : derivable Sigma (j_tm frame (generic_comparison first) ((actual_motive first)[^ actual_args]))).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension. exact (generic_comparison_typed first). }
  assert (substitution : derivable Sigma (j_sub Gamma values (tel_ctx parameters))).
  { apply substitution_iff. split.
    - exact (derivable_registry_extension [] Sigma _ base_point_context_typed).
    - repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ E_type). }
  assert (contraction : telescope_contracts Sigma (tel_ctx parameters) (eLift P args) T data_point).
  { destruct generic_contraction as [K row premises].
    apply (telescope_contraction Sigma (tel_ctx parameters) (eLift P args) K); [exact row|].
    eapply Forall_impl; [|exact premises]. intros J derives.
    change Sigma with ([] ++ Sigma). now apply derivable_registry_extension. }
  pose proof (substitute_complete_telescope Sigma registry _ _ _ _ _ _ substitution contraction) as instance.
  change (sub_tel (at_ values) (eLift P args)) with (eLift (sub_sg (at_ values) P) (sub_args (at_ values) args)) in instance.
  unfold P in instance. rewrite subst_pull_sg in instance.
  change (eLift (pull_sg E0 S1 X0 p0 t0) args0) with (eLift P0 args0) in instance.
  pose proof (AmbientLiftFormation.lift_contraction_inputs Sigma Gamma Last (entries P0) args0 _ _ instance)
    as (_ & _ & telescope_shape & _).
  change (sub_ctx (at_ values) T = T0) in telescope_shape.
  pose proof (derivable_substitution_aligned Sigma registry _ template (tel_ctx parameters) Gamma T (at_ values)
    eq_refl (complete_substitution_action Sigma _ _ _ substitution)) as comparison.
  change (derivable Sigma (j_tm (sub_ctx (at_ values) T ++ Gamma)
    (sub (up_sub 4 (at_ values)) (generic_comparison first)) (sub_ty (up_sub 4 (at_ values)) ((actual_motive first)[^ actual_args])))) in comparison.
  rewrite telescope_shape in comparison.
  pose proof (substitute_relative_term Sigma Gamma T0 h _ _ registry h_type comparison) as result.
  rewrite actual_type_shape in result. exact result.
Qed.
End Instantiation.
