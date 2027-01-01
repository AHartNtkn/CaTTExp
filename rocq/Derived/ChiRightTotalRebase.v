(* Change the total coordinate of a checked right-cone carrier lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition LiftCarrierFormation CylinderEvaluationPostcomposition MorphismTelescopeFormation ResidualFormation StructureSourceSubstitution ContractionReflexivityTyping LaxCommaProjectionTransport ConeSubstitution EqualityTelescopeFormation
  FibrationSubstitution FibrationUnaryWhiskering JudgmentPresentations PasteSubstitution Presupposition ProductProjectionTyping
  PullbackConeBaseNaturality PullbackEndpointProjectionPasting PullbackLiftTotalArrow ResultTypeFormation
  RenamingSound SourceSubstitution SphereBridgeTyping SubstitutionJudgment TermFormation TypedRenaming UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConeLiftEquality ChiRightConeTopChange
  ChiRestrictionTermSubstitution ChiRightConeTyping ChiRightRestrictionPoint ChiRightTotalRebaseUnit
  ChiRightUnrestriction ChiRightUnrestrictionPathCongruence ChiRightUnrestrictionCongruence ChiSourceChange EqualityMapCongruence LastLiftTopChange.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation w := (wk 2).

Local Lemma point_computation_typed Sigma Gamma g A x C p :
  derivable Sigma (j_ty Gamma A) -> derivable Sigma (j_tm Gamma x A) -> side_holds (s_gap Eq g A) ->
  derivable Sigma (j_ty (equality_path_frame true g A x ++ Gamma) C) -> side_holds (s_cells C) ->
  derivable Sigma (j_tm Gamma p (C[^ equality_path_point g A x])) ->
  derivable Sigma (j_tm Gamma (conb (ordinary_motive (ePt true g A x)) C p)
    (eqT (C[^ equality_path_point g A x])
      (con (ordinary_motive (ePt true g A x)) C p (equality_path_point g A x)) p)).
Proof.
  intros base input gap formed cells point.
  destruct (equality_path_contraction Sigma Gamma true g A x base input gap) as [K computed premises].
  injection computed as <-. eapply derive; [apply r_tm; reflexivity|].
  apply Forall_app. split; [exact premises|].
  change (Forall (derivable Sigma) [j_ty (equality_path_frame true g A x ++ Gamma) C; j_side (s_cells C);
    j_tm Gamma p (C[^ equality_path_point g A x])]).
  constructor; [exact formed|]. constructor.
  - eapply derive; [apply r_side; exact cells|constructor].
  - now constructor.
Qed.

Local Lemma first_moved_substitution f variance side W E a b B q z :
  sub f (right_total_first_moved variance side W E a b B q z) =
  right_total_first_moved variance side (sub f W) (sub f E) (sub f a) (sub f b) (sub f B) (sub f q) (sub f z).
Proof.
  unfold right_total_first_moved. rewrite move_arrow_substitution, subst_reflT, reverse_map_equality_substitution.
  reflexivity.
Qed.

Local Lemma second_moved_substitution f variance side W E X p a b B q z :
  sub f (right_total_second_moved variance side W E X p a b B q z) =
  right_total_second_moved variance side (sub f W) (sub f E) (sub f X) (sub f p) (sub f a) (sub f b)
    (sub f B) (sub f q) (sub f z).
Proof.
  unfold right_total_second_moved, PullbackEndpointProjectionPasting.post_path. cbv zeta.
  rewrite move_arrow_substitution, subst_reflT, PullbackConeBaseNaturality.unary_post_path_substitution,
    reverse_map_equality_substitution, !subst_thenm.
  reflexivity.
Qed.

Section Total.
Context (variance : sign) (side : side) (E X p T u u' ell W t z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation A := (mapT W E).
Local Abbreviation a := (thenm W T E t u).
Local Abbreviation b := (thenm W T E t u').
Local Abbreviation m_moved := (right_total_first_moved variance side W E a z).
Local Abbreviation k_moved := (right_total_second_moved variance side W E X p b z).
Local Definition top B q :=
  right_cone_comparison_type variance side E X p T u u' ell W t B (m_moved B q m) (k_moved B q k).
Local Definition motive :=
  right_cone_comparison_type variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell) (w W) (w t)
    (v 1) (right_total_first_moved variance side (w W) (w E) (w a) (w z) (v 1) (v 0) (w m))
    (right_total_second_moved variance side (w W) (w E) (w X) (w p) (w b) (w z) (v 1) (v 0) (w k)).
Local Definition identity := reflT A z.
Local Definition at_point := right_cone_rebase variance side E X p T u u' ell W t z
  m (m_moved z identity m) k (k_moved z identity k) r
  (right_total_first_unit variance side W E a z m) (right_total_second_unit variance side W E X p b z k).
Definition right_total_rebased_equation B q := con (ordinary_motive (ePt true 1 A z)) motive at_point [q;B].
Local Definition base_path := conb (ordinary_motive (ePt true 1 A z)) motive at_point.
Local Definition lift_moved B q := lft R [right_total_rebased_equation B q;k_moved B q k;m_moved B q m;B;t;W] 0.
Local Abbreviation origin := (lft R [r;k;m;z;t;W] 0).
Local Lemma motive_instance B q : (motive[^ [q;B]]) = top B q.
Proof.
  unfold motive, top. rewrite right_cone_comparison_type_substitution,
    first_moved_substitution, second_moved_substitution.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.
End Total.

Local Lemma rebased_equation_substitution f variance side E X p T u u' ell W t z m k r B q :
  sub f (right_total_rebased_equation variance side E X p T u u' ell W t z m k r B q) =
  right_total_rebased_equation variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u')
    (sub f ell) (sub f W) (sub f t) (sub f z) (sub f m) (sub f k) (sub f r) (sub f B) (sub f q).
Proof.
  unfold right_total_rebased_equation.
  rewrite StructureSourceSubstitution.subst_pt_con.
  unfold motive. rewrite right_cone_comparison_type_substitution, first_moved_substitution, second_moved_substitution,
    !SourceSubstitution.sub_wk_ambient. unfold at_point.
  rewrite ChiRightConeLiftEquality.right_cone_rebase_substitution, first_moved_substitution, second_moved_substitution,
    !subst_thenm, ?subst_reflT. reflexivity.
Qed.

Section Lift.
Context (variance : sign) (side : side) (E X p T u u' ell W t z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation A := (mapT W E).
Local Abbreviation a := (thenm W T E t u).
Local Abbreviation b := (thenm W T E t u').
Local Abbreviation m_moved := (right_total_first_moved variance side W E a z).
Local Abbreviation k_moved := (right_total_second_moved variance side W E X p b z).
Local Abbreviation rebased := (right_total_rebased_equation variance side E X p T u u' ell W t z m k r).
Local Abbreviation rebased_w :=
  (right_total_rebased_equation variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)
    (w W) (w t) (w z) (w m) (w k) (w r)).
Local Abbreviation moved := (lift_moved variance side E X p T u u' ell W t z m k r).
Local Abbreviation origin := (lft R [r;k;m;z;t;W] 0).
Local Definition lift_motive :=
  eqm (w W) (w (gen R 0)) (w origin)
    (lft (Rsg variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell))
      [rebased_w (v 1) (v 0);
       right_total_second_moved variance side (w W) (w E) (w X) (w p) (w b) (w z) (v 1) (v 0) (w k);
       right_total_first_moved variance side (w W) (w E) (w a) (w z) (v 1) (v 0) (w m);
       v 1;w t;w W] 0).
Local Abbreviation center := (at_point variance side E X p T u u' ell W t z m k r).
Local Abbreviation identity := (reflT A z).
Local Abbreviation beta := (base_path variance side E X p T u u' ell W t z m k r).
Local Definition at_center := lft R [center;k_moved z identity k;m_moved z identity m;z;t;W] 0.
Local Definition eq_at_center :=
  top variance side E X p T u u' ell W t z m k z identity.
Local Definition point :=
  cylinder_endpoint_chain W (gen R 0) origin at_center (moved z identity)
    (right_cone_rebase_lift variance side E X p T u u' ell W t z m k r
      (m_moved z identity m) (k_moved z identity k)
      (right_total_first_unit variance side W E a z m) (right_total_second_unit variance side W E X p b z k))
    (reverse_map_equality W (gen R 0) (moved z identity) at_center
      (last_lift_top_change true (gap_at side) R W eq_at_center
        [k_moved z identity k;m_moved z identity m;z;t;W] (rebased z identity) center beta)).
Definition right_total_rebase_lift B q :=
  con (ordinary_motive (ePt true 1 A z)) lift_motive point [q;B].

Local Lemma lift_motive_instance B q :
  (lift_motive[^ [q;B]]) = eqm W (gen R 0) origin (moved B q).
Proof.
  unfold lift_motive, lift_moved. rewrite subst_eqm, !SourceSubstitution.subst_args_cancel_wk.
  change (sub (at_ [q;B])
    (lft (Rsg variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell))
      [rebased_w (v 1) (v 0);
       right_total_second_moved variance side (w W) (w E) (w X) (w p) (w b) (w z) (v 1) (v 0) (w k);
       right_total_first_moved variance side (w W) (w E) (w a) (w z) (v 1) (v 0) (w m);
       v 1;w t;w W] 0)) with
    (lft (sub_sg (at_ [q;B]) (Rsg variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)))
      (sub_args (at_ [q;B])
        [rebased_w (v 1) (v 0);
         right_total_second_moved variance side (w W) (w E) (w X) (w p) (w b) (w z) (v 1) (v 0) (w k);
         right_total_first_moved variance side (w W) (w E) (w a) (w z) (v 1) (v 0) (w m);
         v 1;w t;w W]) 0).
  cbn [sub_args map]. rewrite rsg_substitution, rebased_equation_substitution,
    first_moved_substitution, second_moved_substitution.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.
End Lift.

Section Typing.
Context (Sigma : list opaque) (Gamma : list ty).
Context (variance : sign) (side : side) (E X p T u u' ell W t z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation A := (mapT W E).
Local Abbreviation a := (thenm W T E t u).
Local Abbreviation b := (thenm W T E t u').
Local Abbreviation M := (arrv variance side W E a z).
Local Abbreviation K := (right_cone_base_type variance side E X p T u' W t z).
Local Abbreviation C := (right_cone_comparison_type variance side E X p T u u' ell W t z m k).
Local Abbreviation m_moved := (right_total_first_moved variance side W E a z).
Local Abbreviation k_moved := (right_total_second_moved variance side W E X p b z).
Local Abbreviation rebased := (right_total_rebased_equation variance side E X p T u u' ell W t z m k r).
Local Abbreviation moved := (lift_moved variance side E X p T u u' ell W t z m k r).
Local Abbreviation origin := (lft R [r;k;m;z;t;W] 0).
Local Abbreviation refl_z := (reflT A z).
Local Abbreviation center := (at_point variance side E X p T u u' ell W t z m k r).
Local Abbreviation beta := (base_path variance side E X p T u u' ell W t z m k r).
Local Abbreviation D := (equality_path_frame true 1 A z).
Local Abbreviation frame := (D ++ Gamma).
Local Abbreviation equation_motive := (motive variance side E X p T u u' ell W t z m k).
Local Abbreviation carrier_motive := (lift_motive variance side E X p T u u' ell W t z m k r).
Local Abbreviation body := (top variance side E X p T u u' ell W t z m k).

Context (registry : definitions_ok Sigma)
  (E_type : derivable Sigma (j_tm Gamma E star))
  (X_type : derivable Sigma (j_tm Gamma X star))
  (p_type : derivable Sigma (j_tm Gamma p (mapT E X)))
  (T_type : derivable Sigma (j_tm Gamma T star))
  (u_type : derivable Sigma (j_tm Gamma u (mapT T E)))
  (u'_type : derivable Sigma (j_tm Gamma u' (mapT T E)))
  (ell_type : derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')))
  (W_type : derivable Sigma (j_tm Gamma W star))
  (t_type : derivable Sigma (j_tm Gamma t (mapT W T)))
  (z_type : derivable Sigma (j_tm Gamma z A))
  (m_type : derivable Sigma (j_tm Gamma m M))
  (k_type : derivable Sigma (j_tm Gamma k K))
  (r_type : derivable Sigma (j_tm Gamma r C)).

Local Lemma cone_data Gamma' E' X' p' T' u'1 u'2 ell' W' t' B m' k' :
  derivable Sigma (j_tm Gamma' E' star) -> derivable Sigma (j_tm Gamma' X' star) ->
  derivable Sigma (j_tm Gamma' p' (mapT E' X')) -> derivable Sigma (j_tm Gamma' T' star) ->
  derivable Sigma (j_tm Gamma' u'1 (mapT T' E')) -> derivable Sigma (j_tm Gamma' u'2 (mapT T' E')) ->
  derivable Sigma (j_tm Gamma' ell' (arrv variance side T' E' u'1 u'2)) ->
  derivable Sigma (j_tm Gamma' W' star) -> derivable Sigma (j_tm Gamma' t' (mapT W' T')) ->
  derivable Sigma (j_tm Gamma' B (mapT W' E')) ->
  derivable Sigma (j_tm Gamma' m' (arrv variance side W' E' (thenm W' T' E' t' u'1) B)) ->
  derivable Sigma (j_tm Gamma' k' (right_cone_base_type variance side E' X' p' T' u'2 W' t' B)) ->
  let R' := Rsg variance side E' X' p' T' u'1 u'2 ell' in
  signature_over Sigma Gamma' Last (entries R') /\
  derivable Sigma (j_args Gamma' [m';B;t';W'] (sg_ctx (entries (Lsg variance side T' E' u'1)))) /\
  derivable Sigma (j_ty Gamma' (right_cone_comparison_type variance side E' X' p' T' u'1 u'2 ell' W' t' B m' k')).
Proof.
  intros e x pp tt u1 u2 el ww tm zz mm kk R'.
  destruct (chi_right_structure Sigma Gamma' variance side E' X' p' T' u'1 u'2 ell'
    registry e x pp tt u1 u2 el) as (signature & _).
  pose proof (ChiSourceChange.chi_into_left_typed Sigma Gamma' variance side E' T' u'1 W' t' B m'
    registry e tt u1 ww tm zz mm) as left_lift.
  apply term_derivation_iff in left_lift as (rows & rule & checked).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule checked) as (_ & _ & _ & left_fields).
  refine (conj signature (conj left_fields _)).
  pose proof (right_cone_tail_args Sigma Gamma' variance side E' X' p' T' u'1 u'2 ell' W' t' B m' k'
    left_fields kk) as tail.
  apply signature_over_iff in signature as right_fields.
  pose proof (Forall_inv (Forall_inv_tail right_fields)) as context.
  change (derivable Sigma (j_ctx (sg_ctx (entries R') ++ Gamma'))) in context.
  unfold R' in context.
  rewrite right_cone_context_shape in context.
  pose proof (TypedRenaming.context_head Sigma _ _ context) as head.
  rewrite right_cone_context_shape in tail.
  pose proof (substitute_relative_type Sigma Gamma' _ _ _ registry tail head) as formed.
  rewrite right_cone_comparison_type_substitution, !SourceSubstitution.subst_args_cancel_wk in formed.
  exact formed.
Qed.

Local Lemma moved_arrows_typed G WW EE XX pp aa bb zz B q mm kk :
  derivable Sigma (j_tm G WW star) -> derivable Sigma (j_tm G EE star) ->
  derivable Sigma (j_tm G XX star) -> derivable Sigma (j_tm G pp (mapT EE XX)) ->
  derivable Sigma (j_tm G aa (mapT WW EE)) -> derivable Sigma (j_tm G bb (mapT WW EE)) ->
  derivable Sigma (j_tm G zz (mapT WW EE)) -> derivable Sigma (j_tm G B (mapT WW EE)) ->
  derivable Sigma (j_tm G q (eqm WW EE zz B)) ->
  derivable Sigma (j_tm G mm (arrv variance side WW EE aa zz)) ->
  derivable Sigma (j_tm G kk (arrv variance side WW XX (thenm WW EE XX bb pp) (thenm WW EE XX zz pp))) ->
  derivable Sigma (j_tm G (right_total_first_moved variance side WW EE aa zz B q mm)
    (arrv variance side WW EE aa B)) /\
  derivable Sigma (j_tm G (right_total_second_moved variance side WW EE XX pp bb zz B q kk)
    (arrv variance side WW XX (thenm WW EE XX bb pp) (thenm WW EE XX B pp))).
Proof.
  intros ww ee xx pf af bf zf Bf qf mf kf.
  pose proof (reverse_map_equality_typed Sigma G WW EE zz B q ww ee zf Bf qf) as inverse.
  pose proof (unary_map_refl_typed Sigma G WW EE aa ww ee af) as a_refl.
  split.
  - exact (PullbackLiftTotalArrow.move_lift_leg_typed Sigma G variance side WW EE aa zz aa B _ _ mm
      ww ee af zf af Bf a_refl inverse mf).
  - pose proof (fun h hf => thenm_typed Sigma G WW EE XX h pp ww ee xx hf pf) as on.
    pose proof (unary_map_refl_typed Sigma G WW XX (thenm WW EE XX bb pp) ww xx (on bb bf)) as b_refl.
    pose proof (sphere_post_equation_typed Sigma G WW EE XX B zz _ pp registry ww ee xx Bf zf inverse pf) as posted.
    exact (PullbackLiftTotalArrow.move_lift_leg_typed Sigma G variance side WW XX (thenm WW EE XX bb pp)
      (thenm WW EE XX zz pp) (thenm WW EE XX bb pp) (thenm WW EE XX B pp) _ _ kk
      ww xx (on bb bf) (on zz zf) (on bb bf) (on B Bf) b_refl posted kf).
Qed.

Local Lemma equation_cells : side_holds (s_cells equation_motive).
Proof. destruct variance, side; discriminate. Qed.

Local Lemma frame_motive_typed : derivable Sigma (j_ty frame equation_motive).
Proof.
  pose proof (ChiRightUnrestrictionPathCongruence.maps_equality_frame_typed Sigma Gamma W E z
    registry (Logic.proj2 (term_presupposition _ _ _ _ registry z_type)) z_type ltac:(split; [discriminate|apply Nat.le_refl]))
    as (formed & new_z & path).
  pose proof (fun x B typed => weaken_typed_term_aligned Sigma Gamma D x B registry formed typed) as weaken.
  pose proof (weaken E star E_type) as e.
  pose proof (weaken X star X_type) as x.
  pose proof (weaken p (mapT E X) p_type) as pp.
  pose proof (weaken T star T_type) as tt.
  pose proof (weaken u (mapT T E) u_type) as u1.
  pose proof (weaken u' (mapT T E) u'_type) as u2.
  pose proof (weaken ell (arrv variance side T E u u') ell_type) as el.
  pose proof (weaken W star W_type) as ww.
  pose proof (weaken t (mapT W T) t_type) as tm.
  pose proof (weaken z A z_type) as zz.
  pose proof (weaken m M m_type) as mm.
  pose proof (weaken k K k_type) as kk.
  assert (a_shape : w a = thenm (w W) (w T) (w E) (w t) (w u)).
  { rewrite !wk_as_sub. apply subst_thenm. }
  assert (b_shape : w b = thenm (w W) (w T) (w E) (w t) (w u')).
  { rewrite !wk_as_sub. apply subst_thenm. }
  assert (mw : derivable Sigma (j_tm frame (w m) (arrv variance side (w W) (w E) (w a) (w z)))).
  { destruct variance, side; exact mm. }
  assert (kw : derivable Sigma (j_tm frame (w k)
    (arrv variance side (w W) (w X) (thenm (w W) (w E) (w X) (w b) (w p))
      (thenm (w W) (w E) (w X) (w z) (w p))))).
  { destruct variance, side; exact kk. }
  assert (elw : derivable Sigma (j_tm frame (w ell) (arrv variance side (w T) (w E) (w u) (w u')))).
  { destruct variance, side; exact el. }
  pose proof (thenm_typed Sigma frame (w W) (w T) (w E) (w t) (w u) ww tt e tm u1) as a_wk.
  pose proof (thenm_typed Sigma frame (w W) (w T) (w E) (w t) (w u') ww tt e tm u2) as b_wk.
  rewrite <- a_shape in a_wk. rewrite <- b_shape in b_wk.
  destruct (moved_arrows_typed frame (w W) (w E) (w X) (w p) (w a) (w b) (w z) (v 1) (v 0) (w m) (w k)
    ww e x pp a_wk b_wk zz new_z path mw kw) as (moved_m & moved_k).
  rewrite a_shape in moved_m. rewrite b_shape in moved_k.
  exact (Logic.proj2 (Logic.proj2 (cone_data frame (w E) (w X) (w p) (w T) (w u) (w u') (w ell) (w W) (w t)
    (v 1) _ _ e x pp tt u1 u2 elw ww tm new_z moved_m moved_k))).
Qed.

Local Lemma center_data :
  derivable Sigma (j_tm Gamma center (body z refl_z)) /\
  derivable Sigma (j_tm Gamma
    (right_cone_rebase_lift variance side E X p T u u' ell W t z m k r (m_moved z refl_z m) (k_moved z refl_z k)
      (right_total_first_unit variance side W E a z m) (right_total_second_unit variance side W E X p b z k))
    (eqm W (gen R 0) origin (at_center variance side E X p T u u' ell W t z m k r))).
Proof.
  pose proof (thenm_typed Sigma Gamma W T E t u W_type T_type E_type t_type u_type) as a_type.
  pose proof (thenm_typed Sigma Gamma W T E t u' W_type T_type E_type t_type u'_type) as b_type.
  pose proof (right_total_first_unit_typed Sigma Gamma variance side W E a z m W_type E_type a_type z_type m_type) as mp.
  pose proof (right_total_second_unit_typed Sigma Gamma variance side W E X p b z k registry W_type E_type X_type p_type
    b_type z_type k_type) as kp.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E a z _ _ _
    registry mp) as (_ & m_new).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X
    (thenm W E X b p) (thenm W E X z p) _ _ _ registry kp) as (_ & k_new).
  pose proof (right_cone_rebase_lift_typed Sigma Gamma variance side E X p T u u' ell W t z m k r _ _ _ _ registry
    E_type X_type p_type T_type u_type u'_type ell_type W_type t_type z_type m_type k_type r_type
    m_new k_new mp kp) as compared.
  split; [|exact compared].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compared)) as comparison_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ comparison_type) as (_ & _ & lift_type & _).
  apply term_derivation_iff in lift_type as (ps & row & checked).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row checked) as (_ & _ & _ & fields).
  exact (Logic.proj2 (Logic.proj2 (read_right_cone Sigma Gamma variance side E X p T u u' ell W t z _ _ center fields))).
Qed.

Local Lemma equation_at B q :
  derivable Sigma (j_tm Gamma B A) -> derivable Sigma (j_tm Gamma q (eqm W E z B)) ->
  derivable Sigma (j_tm Gamma (rebased B q) (body B q)).
Proof.
  intros B_type q_type. destruct center_data as [center_type _].
  assert (A_type : derivable Sigma (j_ty Gamma A)) by exact (Logic.proj2 (term_presupposition _ _ _ _ registry z_type)).
  rewrite <- motive_instance. unfold right_total_rebased_equation.
  apply equality_path_eliminate_typed; try assumption.
  - split; [discriminate|apply Nat.le_refl].
  - exact frame_motive_typed.
  - exact equation_cells.
  - change (equality_path_point 1 A z) with [refl_z;z]. now rewrite motive_instance.
Qed.

Local Lemma beta_typed :
  derivable Sigma (j_tm Gamma beta (eqT (body z refl_z) (rebased z refl_z) center)).
Proof.
  destruct center_data as [center_type _].
  assert (A_type : derivable Sigma (j_ty Gamma A)) by exact (Logic.proj2 (term_presupposition _ _ _ _ registry z_type)).
  pose proof (point_computation_typed Sigma Gamma 1 A z equation_motive center A_type z_type ltac:(split; [discriminate|apply Nat.le_refl])
    frame_motive_typed equation_cells) as result.
  specialize (result ltac:(change (equality_path_point 1 A z) with [refl_z;z]; now rewrite motive_instance)).
  change (equality_path_point 1 A z) with [refl_z;z] in result.
  now rewrite motive_instance in result.
Qed.
End Typing.


Section CarrierProof.
Context (Sigma : list opaque) (Gamma : list ty).
Context (variance : sign) (side : side) (E X p T u u' ell W t z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation A := (mapT W E).
Local Abbreviation a := (thenm W T E t u).
Local Abbreviation b := (thenm W T E t u').
Local Abbreviation M := (arrv variance side W E a z).
Local Abbreviation K := (right_cone_base_type variance side E X p T u' W t z).
Local Abbreviation C := (right_cone_comparison_type variance side E X p T u u' ell W t z m k).
Local Abbreviation m_moved := (right_total_first_moved variance side W E a z).
Local Abbreviation k_moved := (right_total_second_moved variance side W E X p b z).
Local Abbreviation rebased := (right_total_rebased_equation variance side E X p T u u' ell W t z m k r).
Local Abbreviation moved := (lift_moved variance side E X p T u u' ell W t z m k r).
Local Abbreviation origin := (lft R [r;k;m;z;t;W] 0).
Local Abbreviation refl_z := (reflT A z).
Local Abbreviation center := (at_point variance side E X p T u u' ell W t z m k r).
Local Abbreviation beta := (base_path variance side E X p T u u' ell W t z m k r).
Local Abbreviation D := (equality_path_frame true 1 A z).
Local Abbreviation frame := (D ++ Gamma).
Local Abbreviation carrier_motive := (lift_motive variance side E X p T u u' ell W t z m k r).
Local Abbreviation body := (top variance side E X p T u u' ell W t z m k).
Context (registry : definitions_ok Sigma)
  (E_type : derivable Sigma (j_tm Gamma E star))
  (X_type : derivable Sigma (j_tm Gamma X star))
  (p_type : derivable Sigma (j_tm Gamma p (mapT E X)))
  (T_type : derivable Sigma (j_tm Gamma T star))
  (u_type : derivable Sigma (j_tm Gamma u (mapT T E)))
  (u'_type : derivable Sigma (j_tm Gamma u' (mapT T E)))
  (ell_type : derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')))
  (W_type : derivable Sigma (j_tm Gamma W star))
  (t_type : derivable Sigma (j_tm Gamma t (mapT W T)))
  (z_type : derivable Sigma (j_tm Gamma z A))
  (m_type : derivable Sigma (j_tm Gamma m M))
  (k_type : derivable Sigma (j_tm Gamma k K))
  (r_type : derivable Sigma (j_tm Gamma r C)).

Local Lemma origin_typed : derivable Sigma (j_tm Gamma origin (mapT W (gen R 0))).
Proof.
  destruct (cone_data Sigma variance side registry Gamma E X p T u u' ell W t z m k
    E_type X_type p_type T_type u_type u'_type ell_type W_type t_type z_type m_type k_type) as (signature & fields & _).
  exact (right_cone_lift_typed Sigma Gamma variance side E X p T u u' ell W t z m k r signature fields k_type r_type).
Qed.

Local Lemma carrier_motive_typed : derivable Sigma (j_ty frame carrier_motive).
Proof.
  pose proof (ChiRightUnrestrictionPathCongruence.maps_equality_frame_typed Sigma Gamma W E z
    registry (Logic.proj2 (term_presupposition _ _ _ _ registry z_type)) z_type ltac:(split; [discriminate|apply Nat.le_refl]))
    as (formed & new_z & path).
  pose proof (fun x B typed => weaken_typed_term_aligned Sigma Gamma D x B registry formed typed) as weaken.
  pose proof (weaken E star E_type) as e.
  pose proof (weaken X star X_type) as x.
  pose proof (weaken p (mapT E X) p_type) as pp.
  pose proof (weaken T star T_type) as tt.
  pose proof (weaken u (mapT T E) u_type) as u1.
  pose proof (weaken u' (mapT T E) u'_type) as u2.
  pose proof (weaken ell (arrv variance side T E u u') ell_type) as el.
  pose proof (weaken W star W_type) as ww.
  pose proof (weaken t (mapT W T) t_type) as tm.
  pose proof (weaken z A z_type) as zz.
  pose proof (weaken m M m_type) as mm.
  pose proof (weaken k K k_type) as kk.
  pose proof (weaken r C r_type) as rr.
  assert (a_shape : w a = thenm (w W) (w T) (w E) (w t) (w u)).
  { rewrite !wk_as_sub. apply subst_thenm. }
  assert (b_shape : w b = thenm (w W) (w T) (w E) (w t) (w u')).
  { rewrite !wk_as_sub. apply subst_thenm. }
  assert (mw : derivable Sigma (j_tm frame (w m) (arrv variance side (w W) (w E) (w a) (w z)))).
  { destruct variance, side; exact mm. }
  assert (kw : derivable Sigma (j_tm frame (w k)
    (arrv variance side (w W) (w X) (thenm (w W) (w E) (w X) (w b) (w p))
      (thenm (w W) (w E) (w X) (w z) (w p))))).
  { destruct variance, side; exact kk. }
  assert (elw : derivable Sigma (j_tm frame (w ell) (arrv variance side (w T) (w E) (w u) (w u')))).
  { destruct variance, side; exact el. }
  pose proof (thenm_typed Sigma frame (w W) (w T) (w E) (w t) (w u) ww tt e tm u1) as a_wk.
  pose proof (thenm_typed Sigma frame (w W) (w T) (w E) (w t) (w u') ww tt e tm u2) as b_wk.
  rewrite <- a_shape in a_wk. rewrite <- b_shape in b_wk.
  destruct (moved_arrows_typed Sigma variance side registry frame (w W) (w E) (w X) (w p) (w a) (w b) (w z) (v 1) (v 0) (w m) (w k)
    ww e x pp a_wk b_wk zz new_z path mw kw) as (moved_m & moved_k).
  rewrite a_shape in moved_m. rewrite b_shape in moved_k.
  assert (rw : derivable Sigma (j_tm frame (w r)
    (right_cone_comparison_type variance side (w E) (w X) (w p) (w T) (w u) (w u')
      (w ell) (w W) (w t) (w z) (w m) (w k)))).
  { pose proof (right_cone_comparison_type_substitution (shift_variables 2) variance side
      E X p T u u' ell W t z m k) as shifted.
    rewrite <- ChiRightUnrestrictionCongruence.wk_ty_as_sub in shifted.
    unfold shift_variables in shifted. rewrite <- !(wk_as_sub 2) in shifted.
    change (wk_ty 2 C = right_cone_comparison_type variance side (w E) (w X) (w p) (w T) (w u) (w u')
      (w ell) (w W) (w t) (w z) (w m) (w k)) in shifted.
    now rewrite <- shifted. }
  rewrite a_shape in mw. rewrite b_shape in kw.
  pose proof (equation_at Sigma frame variance side (w E) (w X) (w p) (w T) (w u) (w u')
    (w ell) (w W) (w t) (w z) (w m) (w k) (w r)
    registry e x pp tt u1 u2 elw ww tm zz mw kw rw (v 1) (v 0) new_z path) as moved_r.
  destruct (cone_data Sigma variance side registry frame (w E) (w X) (w p) (w T) (w u) (w u') (w ell)
    (w W) (w t) (v 1) _ _ e x pp tt u1 u2 elw ww tm new_z moved_m moved_k)
    as (signature & left_fields & _).
  pose proof (right_cone_lift_typed Sigma frame variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)
    (w W) (w t) (v 1) _ _ _ signature left_fields moved_k moved_r) as right_type.
  pose proof (weaken origin (mapT W (gen R 0)) origin_typed) as left_type.
  assert (gen_shift : gen (Rsg variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)) 0 = w (gen R 0)).
  { rewrite !wk_as_sub. change (gen (Rsg variance side (sub (shift_variables 2) E) (sub (shift_variables 2) X)
      (sub (shift_variables 2) p) (sub (shift_variables 2) T) (sub (shift_variables 2) u)
      (sub (shift_variables 2) u') (sub (shift_variables 2) ell)) 0 = gen (sub_sg (shift_variables 2) R) 0).
    rewrite rsg_substitution.
    reflexivity. }
  rewrite gen_shift in right_type. unfold lift_motive.
  exact (equality_type_formation_at_last_gap _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry left_type)) left_type right_type).
Qed.

Local Lemma lift_point_typed :
  derivable Sigma (j_tm Gamma (point variance side E X p T u u' ell W t z m k r)
    (eqm W (gen R 0) origin (moved z refl_z))).
Proof.
  destruct (center_data Sigma Gamma variance side E X p T u u' ell W t z m k r
    registry E_type X_type p_type T_type u_type u'_type ell_type W_type t_type z_type m_type k_type r_type)
    as (center_type & arrow_change).
  pose proof (beta_typed Sigma Gamma variance side E X p T u u' ell W t z m k r
    registry E_type X_type p_type T_type u_type u'_type ell_type W_type t_type z_type m_type k_type r_type)
    as center_beta.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry center_beta)) as beta_formed.
  assert (rebased_type : derivable Sigma (j_tm Gamma (rebased z refl_z) (body z refl_z))).
  { destruct variance, side; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ beta_formed)). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry arrow_change)) as arrow_change_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ arrow_change_formed) as (_ & at_center_type).
  pose proof at_center_type as center_derivation.
  apply term_derivation_iff in center_derivation.
  destruct center_derivation as (ps & row & checked).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row checked) as (_ & _ & signature & fields).
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W t z (m_moved z refl_z m)
    (k_moved z refl_z k) center fields) as (source & base_type & _).
  pose proof (right_cone_tail_args Sigma Gamma variance side E X p T u u' ell W t z _ _ source base_type) as tail.
  pose proof (right_cone_lift_typed Sigma Gamma variance side E X p T u u' ell W t z _ _ _
    signature source base_type rebased_type) as moved_type.
  pose proof (right_cone_top_change_typed Sigma Gamma variance side E X p T u u' ell W t z _ _ _ _ _
    registry signature tail (Logic.proj2 (term_presupposition _ _ _ _ registry center_type))
    rebased_type center_type center_beta) as top_change.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry origin_typed)) as map_type.
  apply maps_formation_iff in map_type as (_ & H_type & _).
  pose proof (reverse_map_equality_typed Sigma Gamma W (gen R 0) (moved z refl_z)
    (at_center variance side E X p T u u' ell W t z m k r) _
    W_type H_type moved_type at_center_type top_change) as top_inverse.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W (gen R 0) origin
    (at_center variance side E X p T u u' ell W t z m k r) (moved z refl_z) _ _
    W_type H_type origin_typed at_center_type moved_type arrow_change top_inverse).
Qed.

Theorem right_total_rebase_lift_typed B q :
  derivable Sigma (j_tm Gamma B A) ->
  derivable Sigma (j_tm Gamma q (eqm W E z B)) ->
  derivable Sigma (j_tm Gamma
    (right_total_rebase_lift variance side E X p T u u' ell W t z m k r B q)
    (eqm W (gen R 0) origin (moved B q))).
Proof.
  intros B_type q_type.
  assert (A_type : derivable Sigma (j_ty Gamma A)) by exact (Logic.proj2 (term_presupposition _ _ _ _ registry z_type)).
  rewrite <- lift_motive_instance. unfold right_total_rebase_lift.
  apply equality_path_eliminate_typed; try assumption.
  - split; [discriminate|apply Nat.le_refl].
  - exact carrier_motive_typed.
  - discriminate.
  - change (equality_path_point 1 A z) with [refl_z;z]. rewrite lift_motive_instance. exact lift_point_typed.
Qed.
End CarrierProof.
