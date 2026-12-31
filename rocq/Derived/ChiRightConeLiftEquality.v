(* Equality of carrier lifts after changing the three right-cone entries. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution EqualityTelescopeFormation FibrationSubstitution FibrationUnaryWhiskering JudgmentPresentations
  GenericTemplateInstantiation PasteSubstitution Presupposition ResidualFormation RunSound SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiRestrictionEquation ChiRightConeRebase ChiRightConeTopChange ChiRightFrameSupport EqualityMapCongruence LastLiftTopChange.
Import ListNotations.
Local Abbreviation v := var.

Section Cone.
Context (variance : sign) (side : side) (E X p T u u' a W t z : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Abbreviation first := (thenm W T E t u).
Local Abbreviation second := (thenm W T E t u').
Local Abbreviation M := (arrv variance side W E first z).
Local Abbreviation K := (right_cone_base_type variance side E X p T u' W t z).
Local Abbreviation prefix := (post_lift_cell variance side W E X first second (pre_lift_cell variance side W T E t u u' a) p).
Definition right_cone_rebase := rebase_right_cone_equation variance side W E X p first second z prefix.
Local Definition right_lift m k r := lft R [r; k; m; z; t; W] 0.
Local Definition lift_change_type m k r m' k' r' := eqm W (gen R 0) (right_lift m k r) (right_lift m' k' r').
Local Definition rebase_at_refl m k r := right_cone_rebase m m k k r (reflT M m) (reflT K k).

Local Definition rebase_unit_type m k r :=
  let C := right_cone_comparison_type variance side E X p T u u' a W t z m k in
  eqT C r (rebase_at_refl m k r).
End Cone.

Local Lemma right_cone_rebase_substitution f variance side E X p T u u' a W t z m m' k k' r mp kp :
  sub f (right_cone_rebase variance side E X p T u u' a W t z m m' k k' r mp kp) =
  right_cone_rebase variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a)
    (sub f W) (sub f t) (sub f z) (sub f m) (sub f m') (sub f k) (sub f k') (sub f r) (sub f mp) (sub f kp).
Proof.
  unfold right_cone_rebase. rewrite rebase_right_cone_equation_substitution.
  rewrite UnaryWhiskeringEquations.post_lift_cell_substitution, UnaryWhiskeringEquations.pre_lift_cell_substitution.
  now rewrite !subst_thenm.
Qed.

Local Definition declarations variance side :=
  [star; star; mapT (v 0) (v 1); star; mapT (v 3) (v 0); mapT (v 3) (v 0);
   arrv variance side (v 3) (v 0) (v 4) (v 5);
   star; mapT (v 7) (v 3); mapT (v 7) (v 0);
   arrv variance side (v 7) (v 0) (thenm (v 7) (v 3) (v 0) (v 8) (v 4)) (v 9);
   right_cone_base_type variance side (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) (v 8) (v 9);
   right_cone_comparison_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
     (v 7) (v 8) (v 9) (v 10) (v 11)].

Local Definition rebase_unit variance side E X p T u u' a W t z m k r :=
  let first := thenm W T E t u in let second := thenm W T E t u' in
  let prefix := post_lift_cell variance side W E X first second (pre_lift_cell variance side W T E t u u' a) p in
  rebase_right_equation_unit variance side W E X p first second z prefix m k r.

Section Eliminate.
Context (variance : sign) (side : side) (E X p T u u' a W t z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Abbreviation M := (arrv variance side W E (thenm W T E t u) z).
Local Abbreviation K := (right_cone_base_type variance side E X p T u' W t z).
Local Definition reflexive_lift :=
  last_lift_top_change true (gap_at side) R W
    (right_cone_comparison_type variance side E X p T u u' a W t z m k) [k; m; z; t; W] r
    (rebase_at_refl variance side E X p T u u' a W t z m k r)
    (rebase_unit variance side E X p T u u' a W t z m k r).
Local Definition lifted_rebase_motive m' k' mp kp :=
  let w := wk 2 in
  lift_change_type variance side (w E) (w X) (w p) (w T) (w u) (w u') (w a) (w W) (w t) (w z)
    (w m) (w k) (w r) m' k' (right_cone_rebase variance side (w E) (w X) (w p) (w T) (w u) (w u') (w a)
      (w W) (w t) (w z) (w m) m' (w k) k' (w r) mp kp).
Local Definition k_change_motive :=
  lifted_rebase_motive (wk 2 m) (v 1) (wk 2 (reflT M m)) (v 0).
Local Definition k_change k' kp :=
  con (ordinary_motive (ePt true (gap_at side) K k)) k_change_motive reflexive_lift [kp; k'].
Local Definition m_change_motive k' kp := lifted_rebase_motive (v 1) (wk 2 k') (v 0) (wk 2 kp).
Definition right_cone_lift_rebase m' k' mp kp :=
  con (ordinary_motive (ePt true (gap_at side) M m)) (m_change_motive k' kp) (k_change k' kp) [mp; m'].
Local Lemma lifted_rebase_motive_instance m' k' mp kp q y :
  (lifted_rebase_motive m' k' mp kp)[^ [q; y]] =
  lift_change_type variance side E X p T u u' a W t z m k r (m'[! [q; y]]) (k'[! [q; y]])
    (right_cone_rebase variance side E X p T u u' a W t z m (m'[! [q; y]]) k (k'[! [q; y]]) r
      (mp[! [q; y]]) (kp[! [q; y]])).
Proof.
  unfold lifted_rebase_motive, lift_change_type, right_lift. cbv zeta.
  rewrite subst_eqm.
  change (wk 2 (gen R 0)) with (gen (wk_sg 2 R) 0) || idtac.
  cbn [sub tr_tm]. fold sub sub_sg.
  rewrite !rsg_substitution. cbn [sub_args map].
  rewrite right_cone_rebase_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q; y]).
Qed.
Local Lemma rebase_from_path_frames Sigma Gamma m' k' mp kp :
  derivable Sigma (j_ty Gamma M) -> derivable Sigma (j_tm Gamma m M) ->
  derivable Sigma (j_ty Gamma K) -> derivable Sigma (j_tm Gamma k K) ->
  derivable Sigma (j_tm Gamma m' M) -> derivable Sigma (j_tm Gamma k' K) ->
  derivable Sigma (j_tm Gamma mp (eqT M m m')) -> derivable Sigma (j_tm Gamma kp (eqT K k k')) ->
  derivable Sigma (j_ty (equality_path_frame true (gap_at side) K k ++ Gamma) k_change_motive) ->
  derivable Sigma (j_ty (equality_path_frame true (gap_at side) M m ++ Gamma) (m_change_motive k' kp)) ->
  derivable Sigma (j_tm Gamma reflexive_lift (lift_change_type variance side E X p T u u' a W t z m k r m k
    (rebase_at_refl variance side E X p T u u' a W t z m k r))) ->
  derivable Sigma (j_tm Gamma (right_cone_lift_rebase m' k' mp kp)
    (lift_change_type variance side E X p T u u' a W t z m k r m' k'
      (right_cone_rebase variance side E X p T u u' a W t z m m' k k' r mp kp))).
Proof.
  intros M_formed m_type K_formed k_type m'_type k'_type mp_type kp_type k_frame m_frame reflexive.
  assert (m_gap : side_holds (s_gap Eq (gap_at side) M)) by apply ChiRightFrameSupport.right_arrow_eq_gap.
  assert (k_gap : side_holds (s_gap Eq (gap_at side) K)) by apply ChiRightFrameSupport.right_arrow_eq_gap.
  assert (m_point : equality_path_point (gap_at side) M m = [reflT M m; m])
    by apply ChiRightFrameSupport.right_arrow_point.
  assert (k_point : equality_path_point (gap_at side) K k = [reflT K k; k])
    by apply ChiRightFrameSupport.right_arrow_point.
  assert (k_result : derivable Sigma (j_tm Gamma (k_change k' kp)
    (lift_change_type variance side E X p T u u' a W t z m k r m k'
      (right_cone_rebase variance side E X p T u u' a W t z m m k k' r (reflT M m) kp)))).
  { assert (instance : k_change_motive[^ [kp; k']] =
      lift_change_type variance side E X p T u u' a W t z m k r m k'
        (right_cone_rebase variance side E X p T u u' a W t z m m k k' r (reflT M m) kp)).
    { unfold k_change_motive. rewrite lifted_rebase_motive_instance.
      now rewrite !(SourceSubstitution.subst_args_cancel_wk [kp; k']). }
    rewrite <- instance. unfold k_change.
    apply equality_path_eliminate_typed; try assumption.
    - discriminate.
    - rewrite k_point. unfold k_change_motive. rewrite lifted_rebase_motive_instance.
      now rewrite !(SourceSubstitution.subst_args_cancel_wk [reflT K k; k]).
    - unfold right_cone_base_type. now rewrite right_arrow_eq_path. }
  assert (instance : (m_change_motive k' kp)[^ [mp; m']] =
    lift_change_type variance side E X p T u u' a W t z m k r m' k'
      (right_cone_rebase variance side E X p T u u' a W t z m m' k k' r mp kp)).
  { unfold m_change_motive. rewrite lifted_rebase_motive_instance.
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [mp; m']). }
  rewrite <- instance. unfold right_cone_lift_rebase.
  apply equality_path_eliminate_typed; try assumption.
  - discriminate.
  - rewrite m_point. unfold m_change_motive. rewrite lifted_rebase_motive_instance.
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [reflT M m; m]).
  - now rewrite right_arrow_eq_path.
Qed.
End Eliminate.

Local Definition change_parameters variance side :=
  let M := arrv variance side (v 7) (v 0) (thenm (v 7) (v 3) (v 0) (v 8) (v 4)) (v 9) in
  let K := right_cone_base_type variance side (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) (v 8) (v 9) in
  declarations variance side ++ [M; eqT M (v 10) (v 13); K; eqT K (v 11) (v 15)].
Local Definition change_context variance side := tel_ctx (change_parameters variance side).
Local Definition empty_context := ChiRestrictionEquation.empty_context.
Local Lemma change_context_typed variance side : derivable [] (j_ctx (change_context variance side)).
Proof. destruct variance, side; apply (run_sound [] 100 [] _ empty_context); vm_compute; reflexivity. Qed.

Section Templates.
Context (variance : sign) (side : side).
Local Definition Γ := change_context variance side.
Local Abbreviation E := (v 16).
Local Abbreviation X := (v 15).
Local Abbreviation p := (v 14).
Local Abbreviation T := (v 13).
Local Abbreviation u := (v 12).
Local Abbreviation u' := (v 11).
Local Abbreviation a := (v 10).
Local Abbreviation W := (v 9).
Local Abbreviation t := (v 8).
Local Abbreviation z := (v 7).
Local Abbreviation m := (v 6).
Local Abbreviation k := (v 5).
Local Abbreviation r := (v 4).
Local Abbreviation m' := (v 3).
Local Abbreviation mp := (v 2).
Local Abbreviation k' := (v 1).
Local Abbreviation kp := (v 0).
Local Abbreviation M := (arrv variance side W E (thenm W T E t u) z).
Local Abbreviation K := (right_cone_base_type variance side E X p T u' W t z).
Local Lemma unit_typed : derivable [] (j_tm Γ (rebase_unit variance side E X p T u u' a W t z m k r)
  (rebase_unit_type variance side E X p T u u' a W t z m k r)).
Proof.
  pose proof (change_context_typed variance side) as context. unfold Γ.
  destruct variance, side; apply (run_sound [] 115 _ _ context); vm_compute; reflexivity.
Qed.
Local Definition refl_lift_judgment := j_tm Γ (reflexive_lift variance side E X p T u u' a W t z m k r)
  (lift_change_type variance side E X p T u u' a W t z m k r m k
    (rebase_at_refl variance side E X p T u u' a W t z m k r)).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Abbreviation C := (right_cone_comparison_type variance side E X p T u u' a W t z m k).
Local Lemma signature_typed : signature_over [] Γ Last (entries R).
Proof.
  assert (registry : definitions_ok []) by constructor.
  pose proof (change_context_typed variance side) as context.
  unshelve eapply (fun e x p' T' f f' a' => Logic.proj1
    (chi_right_structure [] Γ variance side E X p T u u' a registry e x p' T' f f' a')).
  - exact (variable_derivable [] Γ 16 star context eq_refl).
  - exact (variable_derivable [] Γ 15 star context eq_refl).
  - exact (variable_derivable [] Γ 14 (mapT (v 1) (v 0)) context eq_refl).
  - exact (variable_derivable [] Γ 13 star context eq_refl).
  - exact (variable_derivable [] Γ 12 (mapT (v 0) (v 3)) context eq_refl).
  - exact (variable_derivable [] Γ 11 (mapT (v 1) (v 4)) context eq_refl).
  - unfold Γ. destruct variance, side; exact (variable_derivable [] _ 10 _ context eq_refl).
Qed.
Local Lemma refl_lift_inputs :
  let r' := rebase_at_refl variance side E X p T u u' a W t z m k r in
  derivable [] (j_args Γ [k; m; z; t; W] (skipn 1 (sg_ctx (entries R)))) /\
  derivable [] (j_ty Γ C) /\ derivable [] (j_tm Γ r C) /\ derivable [] (j_tm Γ r' C) /\
  derivable [] (j_tm Γ (rebase_unit variance side E X p T u u' a W t z m k r) (eqT C r r')).
Proof.
  cbv zeta. assert (registry : definitions_ok []) by constructor.
  pose proof (change_context_typed variance side) as context.
  pose proof unit_typed as unit.
  unfold rebase_unit_type in unit. cbv zeta in unit. fold Γ in unit.
  pose proof unit as h_type.
  unfold rebase_unit, rebase_right_equation_unit, gencoh in unit.
  apply term_derivation_iff in unit as (ps & row & inputs).
  assert (equality_formed : derivable [] (j_ty Γ
    (eqT C r (rebase_at_refl variance side E X p T u u' a W t z m k r)))).
  { exact (coherence_rule_formation _ _ _ _ _ _ _ registry row inputs). }
  assert (tail : derivable [] (j_args Γ [k; m; z; t; W] (skipn 1 (sg_ctx (entries R))))).
  { unfold Γ. destruct variance, side; apply (run_at_sound [] 36 44 _ _ context); vm_compute; reflexivity. }
  rewrite ChiRightConeTopChange.right_cone_comparison_shape in equality_formed.
  destruct (right_comparison_fields [] Γ variance side _ _ _ _ _ _ _ _ equality_formed) as (formed & source & target).
  rewrite <- ChiRightConeTopChange.right_cone_comparison_shape in formed, source, target.
  exact (conj tail (conj formed (conj source (conj target h_type)))).
Qed.
Local Lemma refl_lift_checked : derivable [] refl_lift_judgment.
Proof.
  assert (registry : definitions_ok []) by constructor.
  destruct refl_lift_inputs as (tail & formed & source & target & h_type).
  exact (right_cone_top_change_typed [] Γ variance side E X p T u u' a W t z m k r _ _
    registry signature_typed tail formed source target h_type).
Qed.
Local Lemma path_inputs :
  derivable [] (j_ty Γ M) /\ derivable [] (j_tm Γ m M) /\ derivable [] (j_ty Γ K) /\ derivable [] (j_tm Γ k K) /\
  derivable [] (j_tm Γ m' M) /\ derivable [] (j_tm Γ k' K) /\
  derivable [] (j_tm Γ mp (eqT M m m')) /\ derivable [] (j_tm Γ kp (eqT K k k')).
Proof.
  pose proof (change_context_typed variance side) as context. unfold Γ.
  repeat split; destruct variance, side; apply (run_at_sound [] 25 50 _ _ context); vm_compute; reflexivity.
Qed.
Local Lemma k_frame_typed :
  derivable [] (j_ty (equality_path_frame true (gap_at side) K k ++ Γ)
    (k_change_motive variance side E X p T u u' a W t z m k r)).
Proof.
  assert (registry : definitions_ok []) by constructor.
  destruct path_inputs as (_ & _ & K_formed & k_type & _).
  pose proof (equality_path_contraction [] Γ true (gap_at side) K k K_formed k_type
    (ChiRightFrameSupport.right_arrow_eq_gap variance side W X _ _)) as contracted.
  destruct (equality_telescope_formation [] Γ true (gap_at side) K k _ _ registry contracted) as (frame & _).
  unfold Γ in *. destruct variance, side; apply (run_at_sound [] 65 95 _ _ frame); vm_compute; reflexivity.
Qed.
Local Lemma m_frame_typed :
  derivable [] (j_ty (equality_path_frame true (gap_at side) M m ++ Γ)
    (m_change_motive variance side E X p T u u' a W t z m k r k' kp)).
Proof.
  assert (registry : definitions_ok []) by constructor.
  destruct path_inputs as (M_formed & m_type & _).
  pose proof (equality_path_contraction [] Γ true (gap_at side) M m M_formed m_type
    (ChiRightFrameSupport.right_arrow_eq_gap variance side W E _ _)) as contracted.
  destruct (equality_telescope_formation [] Γ true (gap_at side) M m _ _ registry contracted) as (frame & _).
  unfold Γ in *. destruct variance, side; apply (run_at_sound [] 65 95 _ _ frame); vm_compute; reflexivity.
Qed.
Local Lemma lift_rebase_template :
  derivable [] (j_tm Γ (right_cone_lift_rebase variance side E X p T u u' a W t z m k r m' k' mp kp)
    (lift_change_type variance side E X p T u u' a W t z m k r m' k'
      (right_cone_rebase variance side E X p T u u' a W t z m m' k k' r mp kp))).
Proof.
  destruct path_inputs as (M_formed & m_type & K_formed & k_type & m'_type & k'_type & mp_type & kp_type).
  exact (rebase_from_path_frames variance side E X p T u u' a W t z m k r [] Γ m' k' mp kp
    M_formed m_type K_formed k_type m'_type k'_type mp_type kp_type k_frame_typed m_frame_typed refl_lift_checked).
Qed.
End Templates.

Definition right_cone_rebase_lift variance side E X p T u u' a W t z m k r m' k' mp kp :=
  (right_cone_lift_rebase variance side (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10)
    (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 1) (v 2) (v 0))[!
      [kp; k'; mp; m'; r; k; m; z; t; W; a; u'; u; T; p; X; E]].

Local Lemma lift_change_type_substitution f variance side E X p T u u' a W t z m k r m' k' r' :
  sub_ty f (lift_change_type variance side E X p T u u' a W t z m k r m' k' r') =
  lift_change_type variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a)
    (sub f W) (sub f t) (sub f z) (sub f m) (sub f k) (sub f r) (sub f m') (sub f k') (sub f r').
Proof.
  unfold lift_change_type, right_lift. rewrite subst_eqm.
  cbn [sub tr_tm]. fold sub sub_sg. now rewrite rsg_substitution.
Qed.

Lemma right_cone_rebase_arguments_typed Sigma Gamma variance side E X p T u u' a W t z m k r m' k' mp kp :
  let M := arrv variance side W E (thenm W T E t u) z in
  let K := right_cone_base_type variance side E X p T u' W t z in
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma t (mapT W T)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) -> derivable Sigma (j_tm Gamma m M) ->
  derivable Sigma (j_tm Gamma k K) ->
  derivable Sigma (j_tm Gamma r (right_cone_comparison_type variance side E X p T u u' a W t z m k)) ->
  derivable Sigma (j_tm Gamma m' M) -> derivable Sigma (j_tm Gamma k' K) ->
  derivable Sigma (j_tm Gamma mp (eqT M m m')) -> derivable Sigma (j_tm Gamma kp (eqT K k k')) ->
  derivable Sigma (j_sub Gamma [kp; k'; mp; m'; r; k; m; z; t; W; a; u'; u; T; p; X; E] (change_context variance side)).
Proof.
  intros M K E_type X_type p_type T_type u_type u'_type a_type W_type t_type z_type m_type k_type r_type
    m'_type k'_type mp_type kp_type.
  apply substitution_iff. split.
  - exact (derivable_registry_extension [] Sigma _ (change_context_typed variance side)).
  - unfold change_context, change_parameters, declarations.
    destruct variance, side.
    all: apply arguments_ext_iff; split; [|exact kp_type].
    all: apply arguments_ext_iff; split; [|exact k'_type].
    all: apply arguments_ext_iff; split; [|exact mp_type].
    all: apply arguments_ext_iff; split; [|exact m'_type].
    all: apply arguments_ext_iff; split; [|
      let args := constr:([E; X; p; T; u; u'; a; W; t; z; m; k]) in
      lazymatch type of r_type with
      | derivable _ (j_tm _ _ (right_cone_comparison_type ?variance ?side _ _ _ _ _ _ _ _ _ _ _ _)) =>
      change (derivable Sigma (j_tm Gamma r
        ((lower_ty (length args) (right_cone_comparison_type variance side (v 0) (v 1) (v 2) (v 3)
          (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))) [^ rev args])));
      rewrite template_lower_instance, right_cone_comparison_type_substitution;
      exact r_type
      end].
    all: apply arguments_ext_iff; split; [|exact k_type].
    all: apply arguments_ext_iff; split; [|exact m_type].
    all: apply arguments_ext_iff; split; [|exact z_type].
    all: apply arguments_ext_iff; split; [|exact t_type].
    all: apply arguments_ext_iff; split; [|exact W_type].
    all: apply arguments_ext_iff; split; [|exact a_type].
    all: apply arguments_ext_iff; split; [|exact u'_type].
    all: apply arguments_ext_iff; split; [|exact u_type].
    all: apply arguments_ext_iff; split; [|exact T_type].
    all: apply arguments_ext_iff; split; [|exact p_type].
    all: apply arguments_ext_iff; split; [|exact X_type].
    all: apply arguments_ext_iff; split; [|exact E_type].
    all: apply arguments_empty_iff; exact (term_context _ _ _ _ E_type).
Qed.

Theorem right_cone_rebase_lift_typed Sigma Gamma variance side E X p T u u' a W t z m k r m' k' mp kp :
  let M := arrv variance side W E (thenm W T E t u) z in
  let K := right_cone_base_type variance side E X p T u' W t z in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma t (mapT W T)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) -> derivable Sigma (j_tm Gamma m M) ->
  derivable Sigma (j_tm Gamma k K) ->
  derivable Sigma (j_tm Gamma r (right_cone_comparison_type variance side E X p T u u' a W t z m k)) ->
  derivable Sigma (j_tm Gamma m' M) -> derivable Sigma (j_tm Gamma k' K) ->
  derivable Sigma (j_tm Gamma mp (eqT M m m')) -> derivable Sigma (j_tm Gamma kp (eqT K k k')) ->
  derivable Sigma (j_tm Gamma (right_cone_rebase_lift variance side E X p T u u' a W t z m k r m' k' mp kp)
    (lift_change_type variance side E X p T u u' a W t z m k r m' k'
      (right_cone_rebase variance side E X p T u u' a W t z m m' k k' r mp kp))).
Proof.
  intros M K registry E_type X_type p_type T_type u_type u'_type a_type W_type t_type z_type m_type k_type r_type
    m'_type k'_type mp_type kp_type.
  pose proof (derivable_registry_extension [] Sigma _ (lift_rebase_template variance side)) as template.
  pose proof (right_cone_rebase_arguments_typed Sigma Gamma variance side E X p T u u' a W t z m k r m' k' mp kp
    E_type X_type p_type T_type u_type u'_type a_type W_type t_type z_type m_type k_type r_type
    m'_type k'_type mp_type kp_type) as input.
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input template) as result.
  rewrite lift_change_type_substitution, right_cone_rebase_substitution in result. exact result.
Qed.
