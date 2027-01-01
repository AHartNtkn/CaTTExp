(* Evaluate the directed base field at a canonical right-cone lift. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ConePartsSubstitution CheckedSignaturePrefixes DirectedArrowEquality RuleScope ScopePremises SignatureScope JudgmentPresentations LiftRenaming LaxCommaProjectionTransport
  MorphismPrefixFormation MorphismTelescopeFormation OrdinaryLastLiftFormation OrdinaryMorphismFormation Presupposition ResultTypeFormation
  SourceSubstitution SubstitutionJudgment TermFormation TypingScope.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConeTyping ChiRightRestrictionNaturality ChiRightRestrictionPoint
  ChiRightSecondArrowReadout ChiRightUpperLiftComponents ChiSourceChange.
Import ListNotations.
Local Abbreviation v := var.

Section SecondArrow.
Context (variance : sign) (side : side) (E X p T u u' ell W t z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation args := [r;k;m;z;t;W].
Local Abbreviation U := (gen R 0).
Local Abbreviation s := (gen R 1).
Local Abbreviation y := (gen R 2).
Local Abbreviation m_R := (gen R 3).
Local Abbreviation k_R := (gen R 4).
Local Abbreviation r_R := (gen R 5).
Local Abbreviation j := (lft R args 0).
Local Abbreviation i1 := (lft R args 1).
Local Abbreviation i2 := (lft R args 2).
Local Abbreviation i3 := (lft R args 3).
Local Abbreviation i4 := (lft R args 4).
Local Abbreviation P := (right_second_arrow_prefix variance side T E u).
Local Abbreviation A := (thenm W U X j (thenm U E X (thenm U T E s u') p)).
Local Abbreviation B := (thenm W U X j (thenm U E X y p)).
Local Definition k_type :=
  right_cone_base_type variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u') (v 3) (v 2) (v 1).
Local Definition r_type :=
  right_cone_comparison_type variance side (wk 5 E) (wk 5 X) (wk 5 p) (wk 5 T) (wk 5 u) (wk 5 u')
    (wk 5 ell) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Abbreviation moved :=
  (right_second_arrow_moved variance side T E X p u' W t z k U s y j i1 i2).
Local Abbreviation comparison :=
  (right_second_arrow_naturality variance side T E X p u u' W t z m k U s y m_R j i1 i2 i3).
Local Abbreviation carried := (carried_ (part_at R args 4) [i3;i2;i1;j;m_R;y;s;U]).
Local Abbreviation pre := (term (right_upper_lift_arrow variance side E X p T u u' ell W t z m k r)).

Local Lemma prefix_frame_arguments Sigma Gamma :
  definitions_ok Sigma -> signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_args Gamma [i3;i2;i1;j;m_R;y;s;U] (morphism_frame P [m;z;t;W])).
Proof.
  intros registry signature source.
  pose proof (lift_points_formation Sigma Gamma Last (entries R) args registry signature source) as supplied.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & mor).
  change (derivable Sigma (j_args Gamma (gens R) (sg_ctx (entries R))) /\
    derivable Sigma (j_args Gamma (lifts R args (sg_mor R))
      (mor_ctx R args (gens R) (one_mor Last (entries R) args)))) in supplied.
  destruct supplied as (target & lift).
  assert (generators : gens R = [r_R;k_R;m_R;y;s;U]) by (unfold gens; now rewrite size).
  rewrite mor, generators in lift. rewrite generators in target.
  assert (shape : entries R =
    field r_type [Some 1] ::
    field k_type [Some 1] :: entries P).
  { rewrite (right_cone_shape variance side E X p T u u' ell), ChiSourceChange.left_chi_shape. reflexivity. }
  assert (sg_shape : Sg Last (entries R) = R) by reflexivity.
  set (er := field r_type [Some 1]) in *.
  set (ek := field k_type [Some 1]) in *.
  pose proof (formed_signature_placement_in_any Sigma Gamma Last (entries R) signature) as any.
  apply signature_over_iff in signature as premises.
  rewrite shape in any, premises.
  apply any_signature_tail in any. apply any_signature_tail in any.
  pose proof (checked_signature_premises_tail _ _ _ _ _ (Forall_inv_tail premises)) as suffix.
  apply checked_signature_premises_tail in suffix.
  assert (scope : scoped_sg (length Gamma) P).
  { apply (any_signature_scoped Gamma P any).
    eapply Forall_impl; [|exact suffix].
    now apply RuleScope.derivable_full_scope, checked_registry_term_results. }
  assert (source_p : derivable Sigma (j_args Gamma [m;z;t;W] (sg_ctx (entries P)))).
  { rewrite shape in source. now apply arguments_ext_iff in source as [source _]; apply arguments_ext_iff in source as [source _]. }
  assert (target_p : derivable Sigma (j_args Gamma [m_R;y;s;U] (sg_ctx (entries P)))).
  { rewrite shape in target. now apply arguments_ext_iff in target as [target _]; apply arguments_ext_iff in target as [target _]. }
  destruct (any_signature_entries _ any) as [base placed].
  destruct (checked_arguments_scope _ registry _ _ _ source_p) as (_ & _ & display & _).
  apply (morphism_frame_arguments_at_placement Sigma Gamma Last (entries P) [m;z;t;W] [m_R;y;s;U] [i3;i2;i1;j] (m := AnySignature) (bz := base)); try assumption.
  - assert (context_shape :
       mor_ctx R args [r_R;k_R;m_R;y;s;U] (one_mor Last (entries R) args) =
       mor_ctx (Sg Last (er :: ek :: entries P)) args [r_R;k_R;m_R;y;s;U]
         (one_mor Last (er :: ek :: entries P) args)).
    { now rewrite <- shape, sg_shape. }
    rewrite context_shape in lift.
    pose proof (arguments_skipn _ _ (mor_size er) _ _ lift) as upper.
    rewrite morphism_context_entry_suffix, entry_identity_suffix in upper.
    change (derivable Sigma (j_args Gamma [i4;i3;i2;i1;j]
      (mor_ctx (Sg Last (ek :: entries P)) [k;m;z;t;W] [k_R;m_R;y;s;U]
        (one_mor Last (ek :: entries P) [k;m;z;t;W])))) in upper.
    pose proof (arguments_skipn _ _ (mor_size ek) _ _ upper) as lower.
    rewrite morphism_context_entry_suffix, entry_identity_suffix in lower.
    exact lower.
Qed.
Definition right_second_canonical_readout := LaxCommaProjectionTransport.chain variance side W X A B
  carried pre moved i4 comparison.
Definition right_second_canonical_readout_type := eqT (arrv variance side W X A B) pre moved.

Theorem right_second_canonical_readout_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma right_second_canonical_readout right_second_canonical_readout_type).
Proof.
  intros registry T_type E_type X_type p_type u_type u'_type signature fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W t z m k r fields)
    as (source & k_typed & r_typed).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m source)
    as (W_type & t_type & z_type & m_type).
  pose proof (right_cone_lift_typed Sigma Gamma variance side E X p T u u' ell W t z m k r
    signature source k_typed r_typed) as j_type.
  assert (base : derivable Sigma (j_args Gamma [k;m;z;t;W;u';u;p;X;E;T]
    (right_second_arrow_parameters variance side))).
  { unfold right_second_arrow_parameters.
    apply arguments_ext_iff. split; [|now rewrite right_cone_base_type_substitution].
    apply arguments_ext_iff. split; [|now destruct variance].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ T_type). }
  pose proof (prefix_frame_arguments Sigma Gamma registry signature fields) as morphism.
  pose proof (right_second_arrow_naturality_typed Sigma Gamma variance side T E X p u u' W t z m k
    U s y m_R j i1 i2 i3 registry base morphism) as normalized.
  assert (part_shape : ChiRightSecondArrowReadoutFrame.last_part variance side T E X p u u' W t z m k =
    part_at R args 4).
  { pose proof (part_at_from_suffix Last [field r_type [Some 1]] [r] (field k_type [Some 1])
      (entries P) k [m;z;t;W] eq_refl) as selected.
    assert (R_shape : Sg Last [field r_type [Some 1];field k_type [Some 1];
        ChiRightSecondArrowReadoutFrame.third_entry variance side T E u;
        ChiRightSecondArrowReadoutFrame.second_entry E;ChiRightSecondArrowReadoutFrame.first_entry T;carrier] = R).
    { rewrite (right_cone_shape variance side E X p T u u' ell), ChiSourceChange.left_chi_shape. reflexivity. }
    rewrite <- R_shape. symmetry. exact selected. }
  unfold right_second_arrow_naturality_type, ChiRightSecondArrowReadoutFrame.arrow_carried in normalized.
  rewrite part_shape in normalized.
  change (derivable Sigma (j_tm Gamma comparison (eqT (arrv variance side W X A B) carried moved))) in normalized.
  destruct (right_upper_lift_components_typed variance side E X p T u u' ell W t z m k r Sigma Gamma j_type)
    as [component _].
  change (derivable Sigma (j_tm Gamma i4
    (eqT (ty_of (hom_of (right_upper_lift_arrow variance side E X p T u u' ell W t z m k r))) carried pre))) in component.
  assert (image : k_type[^ [m_R;y;s;U]] = right_cone_base_type variance side E X p T u' U s y).
  { unfold k_type. rewrite right_cone_base_type_substitution.
    now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  assert (pre_shape :
    ty_of (hom_of (right_upper_lift_arrow variance side E X p T u u' ell W t z m k r)) =
    arrv variance side W X A B).
  { change (ty_of (hom_of (Named.pre W j (Cel (view (k_type[^ [m_R;y;s;U]])) k_R))) =
      arrv variance side W X A B).
    rewrite image.
    now destruct variance, side. }
  rewrite pre_shape in component.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A B
    _ _ _ registry component) as (carried_type & pre_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A B
    _ _ _ registry normalized) as (_ & moved_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry moved_type)) as formed.
  assert (endpoints : derivable Sigma (j_tm Gamma A (mapT W X)) /\ derivable Sigma (j_tm Gamma B (mapT W X))).
  { destruct variance, side; apply typed_cell_endpoints in formed; tauto. }
  destruct endpoints as (A_type & B_type).
  exact (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W X A B carried pre moved i4 comparison
    W_type X_type A_type B_type carried_type pre_type moved_type component normalized).
Qed.
End SecondArrow.
