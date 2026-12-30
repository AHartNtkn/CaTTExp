(* The lift at the first carrier and its unit at an ordinary last structure. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientLiftFormation CarrierSourceFormation ConeSubstitution ContractionReflexivity
  EqualityTelescopeFormation JudgmentPresentations LiftCarrierFormation LiftRenaming PasteSubstitution Presupposition ProductProjectionTyping
  RecordedSignatureFormation RecordedSignatureSyntax RenamingSound ResidualFormation RuleWidths SourceSubstitution
  SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Section FirstCarrier.
Context (later : list entry).
Let es := later ++ [carrier].
Let P := Sg Last es.
Let n := total entry_size later.
Let m := total mor_size later.

Local Lemma carrier_size : sg_size P = S n.
Proof. unfold P, es, sg_size, n. cbn [entries]. rewrite CarrierSourceFormation.total_app. cbn [entries total entry_size]. lia. Qed.
Local Lemma carrier_mor_size : sg_mor P = S m.
Proof. unfold P, es, sg_mor, m. cbn [entries]. rewrite CarrierSourceFormation.total_app. cbn [entries total mor_size]. lia. Qed.

Local Lemma first_generated_carrier : nth n (gens P) (var 0) = gen P 0.
Proof.
  unfold gens. apply nth_error_nth.
  rewrite nth_error_map, (CarrierSourceFormation.nth_error_reversed_sequence _ _ 0) by (rewrite carrier_size; lia).
  reflexivity.
Qed.

Local Lemma first_lift_carrier s : nth m (lifts P s (sg_mor P)) (var 0) = lft P s 0.
Proof.
  unfold lifts. apply nth_error_nth.
  rewrite nth_error_map, (CarrierSourceFormation.nth_error_reversed_sequence _ _ 0) by (rewrite carrier_mor_size; lia).
  reflexivity.
Qed.

Lemma last_first_carrier_lift_typed Σ Γ s :
  signature_over Σ Γ Last es -> derivable Σ (j_args Γ s (sg_ctx es)) ->
  derivable Σ (j_tm Γ (lft P s 0) (mapT (nth n s (var 0)) (gen P 0))).
Proof.
  intros signature s_typed. apply signature_over_iff in signature.
  assert (result : lift_result_type P s 0 = mapT (nth n s (var 0)) (gen P 0)).
  { unfold lift_result_type, P, es; cbn [dir_of entries].
    rewrite (morphism_carrier_type Last later []). change (mapT (nth n s (var 0)) (nth n (gens P) (var 0)) = mapT (nth n s (var 0)) (gen P 0)). now rewrite first_generated_carrier. }
  eapply derive.
  - apply r_tm. rewrite LiftRenaming.lift_row, carrier_mor_size. now rewrite result.
  - change (Forall (derivable Σ) ((j_side (s_signature P) :: sg_ok Γ P) ++ [j_args Γ s (sg_ctx es)])).
    apply Forall_app. split; [exact signature|now constructor].
Qed.

Local Lemma fold_cons_keeps_suffix {A C} (f : list A -> C -> A) js tail :
  forall prefix, exists result, fold_left (fun acc j => f acc j :: acc) js (prefix ++ tail) = result ++ tail.
Proof.
  induction js as [|j js IH]; intro prefix.
  - exists prefix. reflexivity.
  - cbn [fold_left]. exact (IH (f (prefix ++ tail) j :: prefix)).
Qed.

Local Lemma identity_carrier_suffix d entries s :
  exists prefix, one_mor d (entries ++ [carrier]) s =
    prefix ++ [id_ob (nth (total entry_size entries) s (var 0))].
Proof.
  revert s. induction entries as [|e entries IH]; intro s.
  - exists []. reflexivity.
  - change (exists prefix,
      fold_left (fun ones j => one_comp d (entries ++ [carrier]) e j s ones :: ones)
        (seq 0 (mor_size e)) (one_mor d (entries ++ [carrier]) (skipn (entry_size e) s)) =
      prefix ++ [id_ob (nth (entry_size e + total entry_size entries) s (var 0))]).
    destruct (IH (skipn (entry_size e) s)) as (prefix & ->).
    rewrite nth_skipn.
    apply fold_cons_keeps_suffix.
Qed.

Lemma last_first_carrier_identity s :
  nth m (one_mor Last es s) (var 0) = id_ob (nth n s (var 0)).
Proof.
  destruct (identity_carrier_suffix Last later s) as (prefix & shape).
  fold es n in shape.
  pose proof (one_mor_length Last es s) as width. change (length (one_mor Last es s) = sg_mor P) in width.
  rewrite shape, length_app, carrier_mor_size in width. cbn [length] in width.
  rewrite shape, app_nth2 by lia. now replace (m - length prefix) with 0 by lia.
Qed.

Lemma last_first_morphism_binding σ τ :
  nth_error (mor_ctx P σ τ (one_mor Last es σ)) m = Some (mapT (nth n σ (var 0)) (nth n τ (var 0))).
Proof.
  pose proof (CarrierSourceFormation.mor_ctx_carrier_binding Last later [] σ τ (one_mor Last es σ)) as binding.
  cbn [total] in binding. rewrite !(map_ext (wk 0) (fun x => x)), !map_id in binding by apply wk_zero.
  exact binding.
Qed.

Local Definition self_lifts := lft P (gens P) 0.
Local Definition carrier_object := gen P 0.
Local Definition unit_type :=
  eqm (wk (sg_mor P) carrier_object) (wk (sg_mor P) carrier_object)
    (wk (sg_mor P) self_lifts) (var m).

Definition last_first_carrier_unit :=
  con (ordinary_motive (eLift P (gens P))) unit_type
    (reflT (mapT carrier_object carrier_object) self_lifts) (one_mor Last es (gens P)).

Local Lemma instantiate_first_carrier_unit h :
  length h = sg_mor P ->
  unit_type[^ h] = eqm carrier_object carrier_object self_lifts (nth m h (var 0)).
Proof.
  intro width. unfold unit_type. rewrite subst_eqm, <- width, !SourceSubstitution.subst_args_cancel_wk.
  change (eqm carrier_object carrier_object self_lifts (at_ h m) = eqm carrier_object carrier_object self_lifts (nth m h (var 0))).
  unfold at_. replace (m - length h) with 0 by (rewrite width, carrier_mor_size; lia). reflexivity.
Qed.

Theorem last_first_carrier_unit_typed Σ Γ :
  definitions_ok Σ -> operation_entries es -> signature_over Σ Γ Last es ->
  derivable Σ (j_tm Γ last_first_carrier_unit
    (eqm carrier_object carrier_object self_lifts (id_ob carrier_object))).
Proof.
  intros checked fragment signature.
  set (υ := gens P). set (B := carrier_object). set (t := self_lifts).
  pose proof (generated_structure_typed Σ Γ Last es signature) as source.
  assert (B_typed : derivable Σ (j_tm Γ B star)).
  { unfold B, carrier_object. rewrite <- first_generated_carrier.
    exact (LiftCarrierFormation.signature_carrier_argument Σ Γ later [] _ source). }
  assert (t_typed : derivable Σ (j_tm Γ t (mapT B B))).
  { unfold t, self_lifts, B, carrier_object.
    rewrite <- first_generated_carrier at 1. now apply last_first_carrier_lift_typed. }
  set (ones := one_mor Last es υ).
  set (frame := mor_ctx P υ υ ones).
  set (point := lifts P υ (sg_mor P)).
  apply signature_over_iff in signature.
  change (Forall (derivable Σ) (j_side (s_signature P) :: sg_ok Γ P)) in signature.
  apply arguments_premises_iff in source as (ps & row & premises).
  assert (contract : telescope_contracts Σ Γ (eLift P υ) frame point).
  { apply telescope_contracts_iff. eexists. split.
    - cbn [contracts_to]. change (subst_ok Γ υ (sg_ctx (entries P)) = Some ps) in row.
      rewrite row. reflexivity.
    - split; [reflexivity|]. split; [reflexivity|].
      change (Forall (derivable Σ) ((j_side (s_signature P) :: sg_ok Γ P) ++ ps)).
      now apply Forall_app. }
  destruct (operation_lift_contraction_formation Σ Γ Last es υ frame point checked fragment contract)
    as [frame_formed point_args].
  assert (h : derivable Σ (j_args Γ ones frame)).
  { destruct (operation_morphism_context_and_identity Σ checked es fragment) as [_ identity].
    apply identity; [exact (Forall_inv (Forall_inv_tail signature))|].
    now apply arguments_premises_iff; exists ps. }
  assert (width : length frame = sg_mor P) by apply mor_ctx_length.
  pose proof (weaken_typed_term_aligned Σ Γ frame _ _ checked frame_formed B_typed) as B_frame.
  pose proof (weaken_typed_term_aligned Σ Γ frame _ _ checked frame_formed t_typed) as t_frame.
  rewrite width in B_frame, t_frame.
  assert (h_frame : derivable Σ (j_tm (frame ++ Γ) (var m) (mapT (wk (sg_mor P) B) (wk (sg_mor P) B)))).
  { rewrite carrier_mor_size. change (derivable Σ (j_tm (frame ++ Γ) (var m) (wk_ty (S m) (mapT B B)))).
    apply variable_derivable; [exact frame_formed|].
    rewrite nth_error_app1 by (rewrite width, carrier_mor_size; lia).
    unfold frame, ones, υ. rewrite last_first_morphism_binding, first_generated_carrier. reflexivity. }
  assert (motive : derivable Σ (j_ty (frame ++ Γ) unit_type)).
  { unfold unit_type. fold t B.
    apply equality_type_formation_at_last_gap; [|exact t_frame|exact h_frame].
    apply maps_formation_iff. split; [exact frame_formed|]. split; [exact B_frame|now constructor]. }
  assert (at_point : derivable Σ (j_tm Γ (reflT (mapT B B) t) (unit_type[^ point]))).
  { rewrite instantiate_first_carrier_unit by apply LiftRenaming.lifts_length.
    unfold point. rewrite first_lift_carrier. fold t B.
    apply (refl_at_typed Σ Γ 1 (mapT B B) t t).
    assert (map_formed : derivable Σ (j_ty Γ (mapT B B))).
    { apply maps_formation_iff. split; [exact (term_context _ _ _ _ B_typed)|].
      split; [exact B_typed|now constructor]. }
    exact (equality_type_formation_at_last_gap Σ Γ (mapT B B) t t map_formed t_typed t_typed). }
  assert (witness : derivable Σ (j_tm Γ last_first_carrier_unit (unit_type[^ ones]))).
  { unfold last_first_carrier_unit. fold υ B t ones.
    apply telescope_contracts_iff in contract as (K & exact_row & frame_eq & point_eq & local_premises).
    assert (condition_eq : condition K unit_type = j_side (s_maps unit_type)).
    { pose proof exact_row as computed. cbn [contracts_to] in computed.
      change (subst_ok Γ υ (sg_ctx (entries P)) = Some ps) in row.
      rewrite row in computed. now injection computed as <-. }
    eapply derive.
    - apply r_tm. cbn [rule_tm motive_tel]. rewrite exact_row. reflexivity.
    - apply Forall_app. split; [exact local_premises|].
      change (Forall (derivable Σ) [j_ty (telescope K ++ Γ) unit_type; condition K unit_type;
        j_tm Γ (reflT (mapT B B) t) (unit_type[^ point_ K]); j_args Γ ones (telescope K)]).
      rewrite <- frame_eq, <- point_eq. rewrite condition_eq.
      constructor; [exact motive|]. constructor.
      + eapply derive; [apply r_side; exact I|constructor].
      + now repeat constructor. }
  rewrite instantiate_first_carrier_unit in witness by apply one_mor_length.
  unfold ones, υ in witness. now rewrite last_first_carrier_identity, first_generated_carrier in witness.
Qed.
End FirstCarrier.
