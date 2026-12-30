(* The core of a covariant object is covariant in the same visible entries. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import AmbientOperationFormation CoreFormation FiniteSubstitution LastCommaCovariance RecordedSignatureSyntax RelativePlacementTransport ScopeReflection StructuredValueInputs
  SliceProjectionSteps SourceSubstitution Substitution.
Import ListNotations.

Local Lemma wk_interval a : wk a I_ = I_.
Proof.
  assert (closed : scoped_tm 0 I_) by (apply check_tm_scope_sound; vm_compute; reflexivity).
  rewrite wk_as_sub. transitivity (sub var I_).
  - apply (sub_tm_agree I_ 0 _ _ closed). intros i outside. lia.
  - apply sub_tm_identity. intro i. reflexivity.
Qed.

Local Lemma wk_top a : wk a top = top.
Proof. reflexivity. Qed.

Local Lemma wk_bang a X : wk a (bang X) = bang (wk a X).
Proof. reflexivity. Qed.

Local Lemma wk_interval_product a : wk a (times (var 0) I_) = times (var a) I_.
Proof.
  unfold times, times_sg.
  rewrite wk_as_sub, comma_gen_substitution.
  rewrite <- !wk_as_sub. rewrite wk_interval, wk_top, !wk_bang, wk_interval.
  change (times (var (a + 0)) I_ = times (var a) I_). now rewrite Nat.add_0_r.
Qed.

Local Lemma fixed_interval vis : fixed vis [] None I_.
Proof. apply fixed_over. exists I_. apply wk_interval. Qed.

Local Lemma interval_covariance vis : cov vis [] None I_.
Proof. apply cov_fixed, fixed_interval. Qed.

Local Lemma tensor_covariance vis A B :
  cov vis [] None A -> cov vis [] None B -> cov vis [] None (tensor A B).
Proof.
  intros left right. change (cov vis [] None (gen (tensor_sg A B) 0)).
  rewrite TensorFormation.tensor_signature_shape.
  eapply cov_form with (m := FirstOnly).
  - exact (carrier_at_prefix [field (maps [wk 1 A; wk 1 B] (var 0)) [None; None]] []).
  - cbn [sg_size entries total entry_size]. lia.
  - reflexivity.
  - apply placed_sg.
    + constructor; [repeat constructor|]. apply ok_field; [exact I|exact I| | |].
      * constructor; [now exists A|]. constructor; [now exists B|constructor].
      * apply between_first; [reflexivity| |exact (carrier_at_prefix [] [])].
        constructor; [exact (covariance_after_detached_prefix [carrier] vis A I left)|].
        constructor; [exact (covariance_after_detached_prefix [carrier] vis B I right)|constructor].
      * intros impossible. exact (False_rect _ (impossible eq_refl)).
    + repeat constructor.
    + now split.
Qed.

Local Lemma interval_product_covariance es i :
  carrier_at es i -> cov es [] None (times (var i) I_).
Proof.
  intro bound. unfold times, times_sg.
  change (cov es [] None (gen (comma_ob_sg true 1 I_ (var i) top (bang I_) (bang (var i))) 0)).
  apply covariance_of_ordinary_comma.
  - exact (covariance_of_carrier_after_prefix [carrier] es None i bound).
  - rewrite wk_interval. apply interval_covariance.
  - rewrite wk_top. apply cov_fixed, fixed_over. exists top. apply wk_top.
Qed.

Local Lemma interval_product_from_carrier vis later :
  from_carrier vis [] None (later ++ [carrier]) (times (var (total entry_size later)) I_).
Proof.
  unfold times, times_sg. apply from_XN.
  - exact (carrier_at_prefix later []).
  - apply Nat.le_refl.
  - apply fixed_interval.
  - apply fixed_over. exists top. apply wk_top.
  - apply fixed_map_over. exists (bang I_). now rewrite wk_bang, wk_interval.
Qed.

Local Lemma core_unary_field vis later A T :
  Forall (fun e => match e with field _ _ => True | _ => False end) later ->
  of_maps A -> base_type A = ([times (var (total entry_size later)) I_], T) ->
  not_total (later ++ [carrier]) T ->
  cov ((later ++ [carrier]) ++ vis) [] None T ->
  entry_ok LastOnly vis [] None (later ++ [carrier]) (field A [Some 1]).
Proof.
  intros fields maps base target covariance.
  apply ok_field; [now apply LastCommaCovariance.closed_plain_fields|exact maps| | |].
  - rewrite base. constructor; [|constructor]. split.
    + rewrite length_app. cbn [length]. lia.
    + replace (length (later ++ [carrier]) - 1) with (length later)
        by (rewrite length_app; cbn [length]; lia).
      rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r.
      exists (times (var 0) I_). apply wk_interval_product.
  - rewrite base.
    change (between LastOnly vis [] None (later ++ [carrier])
      ([] ++ times (var (total entry_size later)) I_ :: []) T).
    eapply between_last; [reflexivity|constructor|apply interval_product_from_carrier|
      constructor|exact covariance|exact target].
  - intros found. exfalso. apply found.
    assert (plain : Forall no_base_entry (later ++ [carrier])).
    { apply Forall_app. split; [|repeat constructor].
      eapply Forall_impl; [|exact fields]. intros e shape. now destruct e. }
    exact (Logic.proj2 (no_base_lookups _ _ plain)).
Qed.

Local Lemma core_mixed_field vis later A T :
  Forall (fun e => match e with field _ _ => True | _ => False end) later ->
  of_maps A -> base_type A = ([var (total entry_size later); I_], T) ->
  not_total (later ++ [carrier]) T ->
  cov ((later ++ [carrier]) ++ vis) [] None T ->
  entry_ok LastOnly vis [] None (later ++ [carrier]) (field A [Some 1; None]).
Proof.
  intros fields maps base target covariance.
  apply ok_field; [now apply LastCommaCovariance.closed_plain_fields|exact maps| | |].
  - rewrite base. constructor; [|constructor; [|constructor]].
    + split.
      * rewrite length_app. cbn [length]. lia.
      * replace (length (later ++ [carrier]) - 1) with (length later)
          by (rewrite length_app; cbn [length]; lia).
        rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r.
        exists (var 0). cbn [wk ren tr_tm]. now rewrite Nat.add_0_r.
    + exists I_. apply wk_interval.
  - rewrite base. change (between LastOnly vis [] None (later ++ [carrier])
      ([] ++ var (total entry_size later) :: [I_]) T).
    eapply between_last; [reflexivity|constructor| | |exact covariance|exact target].
    + apply from_X. exact (carrier_at_prefix later []).
    + constructor; [apply fixed_interval|constructor].
  - intros found. exfalso. apply found.
    assert (plain : Forall no_base_entry (later ++ [carrier])).
    { apply Forall_app. split; [|repeat constructor].
      eapply Forall_impl; [|exact fields]. intros e shape. now destruct e. }
    exact (Logic.proj2 (no_base_lookups _ _ plain)).
Qed.

Local Lemma tensor_at_core_prefix vis later :
  cov ((later ++ [carrier]) ++ vis) [] None (tensor (var (total entry_size later)) I_).
Proof.
  apply tensor_covariance; [|apply interval_covariance].
  apply cov_carrier. apply AmbientOperationFormation.carrier_is_place.
  rewrite <- app_assoc. exact (carrier_at_prefix later vis).
Qed.

Local Lemma times_at_core_prefix vis later :
  cov ((later ++ [carrier]) ++ vis) [] None (times (var (total entry_size later)) I_).
Proof.
  apply interval_product_covariance. rewrite <- app_assoc.
  exact (carrier_at_prefix later vis).
Qed.

Theorem covariance_of_core vis Z :
  cov vis [] None Z -> cov vis [] None (core Z).
Proof.
  intro covariance. unfold core. rewrite CoreFormation.core_signature_shape.
  eapply cov_form with (m := LastOnly).
  - unfold CoreFormation.core_entries. exact (carrier_at_prefix
      [field (CoreFormation.core_right_inverse (var 4) (var 1)) [Some 1; None];
       field (CoreFormation.core_left_inverse (var 3) (var 1)) [Some 1];
       field (CoreFormation.core_inverse (var 2)) [Some 1];
       field (CoreFormation.core_inverse (var 1)) [Some 1]; canonical_first Z] []).
  - unfold CoreFormation.core_entries. cbn [sg_size entries total entry_size]. lia.
  - reflexivity.
  - apply placed_sg.
    + cbn [entries]. unfold CoreFormation.core_entries.
      set (F0 := canonical_first Z).
      set (F1 := field (CoreFormation.core_inverse (var 1)) [Some 1]).
      set (F2 := field (CoreFormation.core_inverse (var 2)) [Some 1]).
      set (F3 := field (CoreFormation.core_left_inverse (var 3) (var 1)) [Some 1]).
      assert (initial : all_entries LastOnly vis [] None [F0; carrier]).
      {
        constructor; [repeat constructor|].
        exact (LastCommaCovariance.field_over_last_carrier vis None [] (maps [var 0] (wk 1 Z)) Z (Forall_nil _) I eq_refl
          (covariance_after_detached_prefix [carrier] vis Z I covariance)).
      }
      assert (first : all_entries LastOnly vis [] None [F1; F0; carrier]).
      {
        constructor; [exact initial|].
        exact (core_unary_field vis [F0] (CoreFormation.core_inverse (var 1)) (tensor (var 1) I_) ltac:(now repeat constructor) I eq_refl I
          (tensor_at_core_prefix vis [F0])).
      }
      assert (second : all_entries LastOnly vis [] None [F2; F1; F0; carrier]).
      {
        constructor; [exact first|].
        exact (core_unary_field vis [F1; F0] (CoreFormation.core_inverse (var 2)) (tensor (var 2) I_) ltac:(now repeat constructor) I eq_refl I
          (tensor_at_core_prefix vis [F1; F0])).
      }
      assert (third : all_entries LastOnly vis [] None [F3; F2; F1; F0; carrier]).
      {
        constructor; [exact second|].
        exact (core_unary_field vis [F2; F1; F0] (CoreFormation.core_left_inverse (var 3) (var 1)) (times (var 3) I_) ltac:(now repeat constructor) I eq_refl I
          (times_at_core_prefix vis [F2; F1; F0])).
      }
      constructor; [exact third|].
      exact (core_mixed_field vis [F3; F2; F1; F0] (CoreFormation.core_right_inverse (var 4) (var 1)) (tensor (var 4) I_) ltac:(now repeat constructor) I eq_refl I
        (tensor_at_core_prefix vis [F3; F2; F1; F0])).
    + unfold CoreFormation.core_entries. repeat constructor.
    + unfold CoreFormation.core_entries.
      exact (LastCommaCovariance.closed_plain_fields
        [field (CoreFormation.core_right_inverse (var 4) (var 1)) [Some 1; None];
         field (CoreFormation.core_left_inverse (var 3) (var 1)) [Some 1];
         field (CoreFormation.core_inverse (var 2)) [Some 1];
         field (CoreFormation.core_inverse (var 1)) [Some 1]; canonical_first Z]
        ltac:(now repeat constructor)).
Qed.

Theorem checked_initial_structured_source_core_covariant Σ Γ d es e Z P r :
  definitions_ok Σ -> any_signature (Sg d (e :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  all_entries AnySignature [] [] None (e :: es) ->
  value_entry e -> part_sources es e 0 = [of_value (structure Z P) (Some r)] ->
  Forall no_base_entry (source_later es r) ->
  let earlier := source_earlier es r in
  let a := total entry_size (source_later es r) in
  let m := total mor_size earlier in
  exists Z0 P0,
    structure Z P = wk_value a (structure Z0 P0) /\ over_core Z0 (entries P0) /\
    derivable Σ (j_tm (sg_ctx earlier ++ Γ) (gen P0 0) star) /\
    derivable Σ (j_tm (sg_ctx earlier ++ Γ) (core Z0) star) /\
    derivable Σ (j_tm (sg_ctx earlier ++ Γ) (gen P0 1) (maps [gen P0 0] (core Z0))) /\
    cov (dummies m ++ earlier) [] None (wk m (core Z0)).
Proof.
  intros checked any premises entries_ok shape sources cut_ok earlier a m.
  assert (placed : entry_ok AnySignature [] [] None es e) by now inversion entries_ok.
  destruct (StructuredValueInputs.placed_initial_structured_value None es e Z P r shape placed sources)
    as [value _].
  assert (covariance : cov es [] None Z).
  {
    inversion value; subst.
    match goal with
    | split : cov es [] None Z \/ _ |- _ => destruct split as [direct|impossible];
      [exact direct|discriminate impossible]
    end.
  }
  destruct (checked_initial_structure_at_record Σ Γ d es e Z P r checked any premises shape sources)
    as (Z0 & P0 & lowered & core & total & base & projection).
  assert (base_shape : Z = wk a Z0).
  {
    exact (f_equal (fun w => match w with structure B _ => B | _ => var 0 end) lowered).
  }
  assert (at_cut : cov earlier [] None Z0).
  {
    apply (covariance_after_companion_free_cut (source_later es r) earlier Z0 cut_ok).
    unfold earlier, source_earlier, source_later. rewrite firstn_skipn.
    change (cov es [] None (wk a Z0)). now rewrite <- base_shape.
  }
  exists Z0, P0. repeat split; try assumption.
  now apply covariance_after_morphism_dummies, covariance_of_core.
Qed.
