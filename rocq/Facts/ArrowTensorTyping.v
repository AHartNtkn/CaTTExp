(* Recursive typing of tensor spheres and the terms at a typed arrow slot. *)
From Stdlib Require Import Lia Arith.Wf_nat.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowEndpointRules ArrowEndpointTyping ArrowFuel
  ArrowIntervalFormation ArrowMapShape ArrowMoveHigher ArrowTensorBoundaryRows ArrowTensorBoundarySyntax ArrowTensorMapShape
  ArrowTensorMapTyping ArrowTensorScope ArrowTensorTemplate ArrowTensorTemplateFree ArrowTensorTemplateTyping CompositeBoundarySyntax
  CompositeBoundaryTyping CompositeScope CompositeTemplate CompositeTemplateChains CompositeTyping ContractionReflexivityTyping
  Presupposition ReflexivityTemplate ResidualFormation WhiskScope.
Import ListNotations.

Definition arrow_tensor_templates_coherent : Prop :=
  forall left X right Z fs,
    Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
    let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
    coherent (arrow_tensor_template_ctx H) (arrow_tensor_template_result H).

Definition arrow_tensor_slot_typed Σ Γ I :=
  derivable Σ (j_tm Γ (I_0 I) (maps [] (I_ob I))) /\
  derivable Σ (j_tm Γ (I_1 I) (maps [] (I_ob I))) /\
  derivable Σ (j_tm Γ (I_i I) (cell To 0 (maps [] (I_ob I)) (I_0 I) (I_1 I))).

Record tensor_cell_typed Σ Γ c : Prop := {
  tensor_cell_type_formed : derivable Σ (j_ty Γ (ty_of (hom_of c)));
  tensor_cell_term_typed : derivable Σ (j_tm Γ (term c) (ty_of (hom_of c)));
  tensor_cell_directed : all_to (ty_of (hom_of c))
}.

Local Lemma tensor_directed_from_faces H :
  base_of H <> None ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) (faces H) ->
  all_to (ty_of H).
Proof.
  destruct H as [base g fs]. cbn [faces base_of].
  induction fs as [|[[k s] t] fs IH] using rev_ind.
  - now destruct base as [[Xs Z]|].
  - intros based directed. apply Forall_app in directed as [prefix last].
    change (all_to (ty_of (with_face (Hom base g fs) k s t))).
    rewrite reflexivity_type_add_face. split.
    + exact (Forall_inv last).
    + now apply IH.
Qed.

Local Lemma tensor_all_to_directed A : all_to A -> directed A.
Proof. induction A; cbn [all_to directed] in *; tauto. Qed.

Local Lemma tensor_gap_side H :
  all_to (ty_of H) ->
  gap_of H <= length (inputs H) ->
  side_holds (s_gap To (gap_of H) (ty_of H)).
Proof.
  destruct H as [base g fs]. induction fs as [|[[k s] t] fs _] using rev_ind.
  - destruct base as [[Xs Z]|]; [|contradiction].
    intros _ bound. split; [exact (fun _ => I)|exact bound].
  - change (Hom base g (fs ++ [(k,s,t)])) with (with_face (Hom base g fs) k s t).
    rewrite reflexivity_type_add_face. intros directed _.
    split; [intros _; now apply tensor_all_to_directed|reflexivity].
Qed.

Local Lemma tensor_positive_gap Σ Γ H :
  0 < dim H -> all_to (ty_of H) -> derivable Σ (j_ty Γ (ty_of H)) ->
  gap_of H <= length (inputs H).
Proof.
  intros positive directed formed.
  destruct (composite_directed_base H directed) as (Xs & Z & base).
  destruct (composite_typed_face Σ Γ H 0 positive formed) as (_ & _ & _ & gap).
  unfold upto, ty_of in gap. cbn [firstn faces base_of gap_of fold_left] in gap.
  rewrite base in gap.
  unfold inputs. rewrite base. exact (Logic.proj2 gap).
Qed.

Local Lemma tensor_composite_matching after m H F :
  m < dim H -> dim F = S m ->
  all_to (ty_of H) -> all_to (ty_of F) ->
  upto m H = upto m F ->
  arrow_tensor_face_term after H m = arrow_tensor_face_term (negb after) F m ->
  F = composite_matched_partner after m H (arrow_tensor_face_term after F m).
Proof.
  intros inside depth directed_H directed_F prefix joined.
  assert (inside_F : m < dim F) by lia.
  rewrite <- (composite_upto_all F) at 1. rewrite depth, composite_upto_step by exact inside_F.
  unfold composite_matched_partner. rewrite prefix. unfold composite_face_kind.
  rewrite (composite_directed_kind H m directed_H inside).
  rewrite (composite_directed_kind F m directed_F inside_F).
  destruct after; cbn [arrow_tensor_face_term negb] in joined |- *; now rewrite joined.
Qed.

Local Lemma tensor_composite_cell_typed Σ Γ after m t f :
  m < dim (hom_of t) -> dim (hom_of f) = S m ->
  upto m (hom_of t) = upto m (hom_of f) ->
  arrow_tensor_face_term after (hom_of t) m = arrow_tensor_face_term (negb after) (hom_of f) m ->
  tensor_cell_typed Σ Γ t -> tensor_cell_typed Σ Γ f ->
  tensor_cell_typed Σ Γ (cmp_ (S (dim (hom_of t))) after m t f).
Proof.
  destruct t as [H t], f as [F f]; cbn [hom_of].
  intros inside depth prefix joined [H_formed t_typed H_directed] [F_formed f_typed F_directed].
  cbn [hom_of term] in *.
  set (v := arrow_tensor_face_term after F m).
  pose proof (tensor_composite_matching after m H F inside depth H_directed F_directed prefix joined) as shape.
  fold v in shape.
  assert (inside_F : m < dim F) by lia.
  destruct (composite_typed_face Σ Γ F m inside_F F_formed) as (_ & src_typed & tgt_typed & _).
  assert (v_typed : derivable Σ (j_tm Γ v (ty_of (upto m H)))).
  { unfold v, arrow_tensor_face_term. rewrite prefix. now destruct after. }
  pose proof (tensor_positive_gap Σ Γ H ltac:(lia) H_directed H_formed) as bound.
  pose proof (composite_fuel_typed Σ (S (dim H)) Γ after m H t v f ltac:(lia)
    inside H_directed bound H_formed t_typed v_typed
    (eq_ind _ (fun K => derivable Σ (j_tm Γ f (ty_of K))) f_typed _ shape)) as typed.
  rewrite <- shape in typed. destruct typed as [formed result].
  constructor; [exact formed|exact result|].
  rewrite composite_boundary_cmp. apply tensor_directed_from_faces.
  - change (base_of H <> None). destruct (composite_directed_base H H_directed) as (Xs & Z & ->).
    discriminate.
  - apply Forall_forall. intros face inside_face. apply In_nth_error in inside_face as [i found].
    assert (valid : i < length (faces (composite_boundary (dim H) after m H (Cel F f)))).
    { apply nth_error_Some. now rewrite found. }
    change (i < dim (composite_boundary (dim H) after m H (Cel F f))) in valid.
    rewrite composite_boundary_dimension in valid.
    rewrite <- (nth_error_nth _ _ dface found).
    exact (composite_boundary_directed_kind (dim H) after m H (Cel F f) i H_directed valid).
Qed.

Local Lemma tensor_join_typed Σ Γ after m t f :
  m < dim (hom_of t) -> dim (hom_of f) = S m ->
  (after = false -> S m < dim (hom_of t)) ->
  upto m (hom_of t) = upto m (hom_of f) ->
  arrow_tensor_face_term after (hom_of t) m = arrow_tensor_face_term (negb after) (hom_of f) m ->
  tensor_cell_typed Σ Γ t -> tensor_cell_typed Σ Γ f ->
  tensor_cell_typed Σ Γ (arrow_tensor_join after m t f).
Proof.
  intros inside depth not_equal prefix joined t_typed f_typed.
  unfold arrow_tensor_join. destruct after.
  - apply tensor_composite_cell_typed; assumption.
  - unfold pcmp. rewrite (Logic.proj2 (Nat.eqb_neq (dim (hom_of t)) (S m)) ltac:(specialize (not_equal eq_refl); lia)).
    apply tensor_composite_cell_typed; assumption.
Qed.

Local Lemma tensor_remove_slot_map_formed Σ Γ left X right Z :
  derivable Σ (j_ty Γ (maps (left ++ X :: right) Z)) ->
  derivable Σ (j_ty Γ (maps (left ++ right) Z)).
Proof.
  intros formed. apply maps_formation_iff in formed as (ctx & out & inputs).
  apply Forall_app in inputs as [before rest].
  apply maps_formation_iff. split; [exact ctx|]. split; [exact out|].
  apply Forall_app. split; [exact before|exact (Forall_inv_tail rest)].
Qed.

Local Lemma tensor_endpoint_hom I left right Z fs b :
  let H := Hom (Some (left ++ I_ob I :: right,Z)) (length left) fs in
  I_at I = length left ->
  end_hom I b H = nullary_end_hom left (I_ob I) right Z fs (if b then I_1 I else I_0 I).
Proof.
  cbn zeta. intros placement. unfold end_hom.
  rewrite arrow_tensor_at_end_as_whisk by exact placement. apply nullary_end_hom_independent.
Qed.

Local Lemma tensor_nullary_end_directed left X right Z fs f :
  Forall (fun pair : kind * tm * tm => fst (fst pair) = To) fs ->
  all_to (ty_of (nullary_end_hom left X right Z fs f)).
Proof.
  intros directed. apply tensor_directed_from_faces.
  - now rewrite (Logic.proj1 (nullary_end_hom_shape left X right Z fs f)).
  - set (I := Slot X f f (var 0) (length left)).
    set (H := Hom (Some (left ++ X :: right,Z)) (length left) fs).
    pose proof (arrow_tensor_endpoint_directed I H false (var 0) directed) as endpoint.
    change (Forall (fun pair : kind * tm * tm => fst (fst pair) = To)
      (faces (end_hom I false H))) in endpoint.
    pose proof (tensor_endpoint_hom I left right Z fs false eq_refl) as shape.
    change (end_hom I false H = nullary_end_hom left X right Z fs f) in shape.
    now rewrite shape in endpoint.
Qed.

Local Lemma tensor_nullary_end_formed Σ Γ left X right Z fs f :
  definitions_ok Σ ->
  Forall (fun pair : kind * tm * tm => fst (fst pair) = To) fs ->
  derivable Σ (j_tm Γ f (maps [] X)) ->
  derivable Σ (j_ty Γ (ty_of (Hom (Some (left ++ X :: right,Z)) (length left) fs))) ->
  derivable Σ (j_ty Γ (ty_of (nullary_end_hom left X right Z fs f))).
Proof.
  induction fs as [|[[k t] u] fs _] using rev_ind; intros checked directed f_typed formed.
  - pose proof (nullary_end_hom_shape left X right Z [] f) as [base _].
    assert (empty : faces (nullary_end_hom left X right Z [] f) = []).
    { unfold nullary_end_hom, whisk. cbn [hom_of Nat.add]. now rewrite whisk_one_step. }
    unfold ty_of. rewrite empty, base. cbn [fold_left base_ty].
    eapply tensor_remove_slot_map_formed. exact formed.
  - apply Forall_app in directed as [before last].
    pose proof (Forall_inv last) as kind. change (k = To) in kind. subst k.
    change (Hom (Some (left ++ X :: right,Z)) (length left) (fs ++ [(To,t,u)])) with
      (with_face (Hom (Some (left ++ X :: right,Z)) (length left) fs) To t u) in formed.
    rewrite reflexivity_type_add_face in formed.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (prefix & t_typed & u_typed & _).
    destruct (nullary_whisk_typed Σ Γ left X right Z fs f t checked before prefix t_typed f_typed)
      as [endpoint t_endpoint].
    destruct (nullary_whisk_typed Σ Γ left X right Z fs f u checked before prefix u_typed f_typed)
      as [_ u_endpoint].
    assert (gap : side_holds (s_gap To (length left) (ty_of (nullary_end_hom left X right Z fs f)))).
    {
      pose proof (tensor_gap_side (set_gap (length left) (nullary_end_hom left X right Z fs f))) as side.
      rewrite ArrowEndpointTyping.nullary_end_type_gap in side. apply side.
      - now apply tensor_nullary_end_directed.
      - change (length left <= length (inputs (nullary_end_hom left X right Z fs f))).
        unfold inputs. rewrite (Logic.proj1 (nullary_end_hom_shape left X right Z fs f)), length_app. lia.
    }
    rewrite nullary_end_hom_snoc, reflexivity_type_add_face, ArrowEndpointTyping.nullary_end_type_gap.
    now apply reflexivity_cell_formation.
Qed.

Local Lemma tensor_endpoint_formed Σ Γ I left right Z fs (b : bool) u :
  let H := Hom (Some (left ++ I_ob I :: right,Z)) (length left) fs in
  definitions_ok Σ ->
  I_at I = length left ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  arrow_tensor_slot_typed Σ Γ I ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ty Γ (ty_of (hom_of (arrow_tensor_endpoint I H b u)))) /\
  all_to (ty_of (hom_of (arrow_tensor_endpoint I H b u))).
Proof.
  intros H checked at_slot directed slot formed.
  destruct slot as (start & finish & _).
  unfold arrow_tensor_endpoint. cbn [hom_of].
  unfold H at 1 2. rewrite !tensor_endpoint_hom, !at_slot by exact at_slot.
  rewrite !ArrowEndpointTyping.nullary_end_type_gap.
  split; [apply tensor_nullary_end_formed; [exact checked|exact directed| |exact formed]|
    now apply tensor_nullary_end_directed].
  now destruct b.
Qed.

Local Lemma tensor_endpoint_cell_typed Σ Γ I left right Z fs (b : bool) t :
  let H := Hom (Some (left ++ I_ob I :: right,Z)) (length left) fs in
  definitions_ok Σ ->
  I_at I = length left ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  arrow_tensor_slot_typed Σ Γ I ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ t (ty_of H)) ->
  tensor_cell_typed Σ Γ (arrow_tensor_endpoint I H b (term (at_end I b (Cel H t)))).
Proof.
  intros H checked at_slot directed slot formed typed. set (p := if b then I_1 I else I_0 I).
  assert (p_typed : derivable Σ (j_tm Γ p (maps [] (I_ob I)))).
  { destruct slot as [start [finish _]]. unfold p. now destruct b. }
  destruct (nullary_whisk_typed Σ Γ left (I_ob I) right Z fs p t checked directed formed typed p_typed)
    as [end_formed end_typed].
  assert (raw : end_hom I b H = nullary_end_hom left (I_ob I) right Z fs p)
    by exact (tensor_endpoint_hom I left right Z fs b at_slot).
  unfold arrow_tensor_endpoint. constructor; cbn [hom_of term].
  - rewrite raw, at_slot, ArrowEndpointTyping.nullary_end_type_gap. exact end_formed.
  - rewrite raw, at_slot, ArrowEndpointTyping.nullary_end_type_gap.
    unfold H at 1. now rewrite arrow_tensor_at_end_as_whisk by exact at_slot.
  - rewrite raw, at_slot, ArrowEndpointTyping.nullary_end_type_gap. now apply tensor_nullary_end_directed.
Qed.

Local Lemma tensor_map_slot_formed Σ Γ left right Z I p q :
  let H := Hom (Some (left ++ I_ob I :: right,Z)) (length left) [] in
  I_at I = length left ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ p (ty_of (hom_of (arrow_tensor_endpoint I H false p)))) ->
  derivable Σ (j_tm Γ q (ty_of (hom_of (arrow_tensor_endpoint I H true q)))) ->
  derivable Σ (j_ty Γ (ty_of (tens I H p q))) /\ all_to (ty_of (tens I H p q)).
Proof.
  intros H placement formed source target.
  assert (endpoint : forall b u, hom_of (arrow_tensor_endpoint I H b u) =
    Hom (Some (left ++ right,Z)) (length left) []).
  { intros b u. unfold arrow_tensor_endpoint, end_hom, H. cbn [hom_of].
    rewrite nullary_at_end_map_shape by exact placement. now rewrite placement. }
  rewrite endpoint in source, target.
  rewrite arrow_tensor_tens_zero, endpoint, reflexivity_type_add_face by reflexivity.
  cbn [ty_of base_of base_ty faces fold_left gap_of all_to].
  split; [|now split].
  apply reflexivity_cell_formation; [|exact source|exact target|].
  - eapply tensor_remove_slot_map_formed. exact formed.
  - split; [exact (fun _ => Logic.I)|].
    change (length left <= length (left ++ right)). rewrite length_app. lia.
Qed.

Local Definition tensor_formation_in_dimension Σ d : Prop :=
  forall Γ left right Z fs I p q,
    let H := Hom (Some (left ++ I_ob I :: right,Z)) (length left) fs in
    I_at I = length left -> dim H = d ->
    Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
    arrow_tensor_slot_typed Σ Γ I ->
    derivable Σ (j_ty Γ (ty_of H)) ->
    derivable Σ (j_tm Γ p (ty_of (hom_of (arrow_tensor_endpoint I H false p)))) ->
    derivable Σ (j_tm Γ q (ty_of (hom_of (arrow_tensor_endpoint I H true q)))) ->
    derivable Σ (j_ty Γ (ty_of (tens I H p q))) /\ all_to (ty_of (tens I H p q)).

Local Definition tensor_terms_in_dimension Σ d : Prop :=
  forall Γ left right Z fs I t,
    let H := Hom (Some (left ++ I_ob I :: right,Z)) (length left) fs in
    I_at I = length left -> dim H = d ->
    Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
    arrow_tensor_slot_typed Σ Γ I ->
    derivable Σ (j_ty Γ (ty_of H)) ->
    derivable Σ (j_tm Γ t (ty_of H)) ->
    tensor_cell_typed Σ Γ (at_arrow I (Cel H t)).

Local Lemma tensor_at_arrow_from_formation Σ d :
  definitions_ok Σ -> arrow_tensor_templates_coherent ->
  tensor_formation_in_dimension Σ d -> tensor_terms_in_dimension Σ d.
Proof.
  intros checked templates formation Γ left right Z fs I t H placement depth directed slot formed typed.
  pose proof (tensor_endpoint_cell_typed Σ Γ I left right Z fs false t checked placement directed slot formed typed)
    as left_typed.
  pose proof (tensor_endpoint_cell_typed Σ Γ I left right Z fs true t checked placement directed slot formed typed)
    as right_typed.
  pose proof (formation Γ left right Z fs I
    (term (at_end I false (Cel H t))) (term (at_end I true (Cel H t)))
    placement depth directed slot formed
    (tensor_cell_term_typed _ _ _ left_typed) (tensor_cell_term_typed _ _ _ right_typed)) as actual.
  fold H in actual.
  assert (template_result : derivable Σ (j_ty (arrow_tensor_template_ctx H) (arrow_tensor_template_result H))).
  {
    set (C := arrow_tensor_template_ctx H).
    set (J := arrow_tensor_template_local_slot H).
    set (K := arrow_tensor_template_local_hom H).
    set (o := arrow_tensor_template_output H).
    destruct (arrow_tensor_local_slot_presentation left (I_ob I) right Z fs)
      as (L & R & J_place & K_shape & K_dim).
    fold H J K o in J_place, K_shape, K_dim.
    destruct (arrow_tensor_template_local_inputs Σ Γ left (I_ob I) right Z fs formed)
      as (K_formed & K_term & J_start & J_finish & J_arrow).
    fold H C J K in K_formed, K_term, J_start, J_finish, J_arrow.
    pose proof (arrow_tensor_template_local_directed H directed) as K_directed.
    fold K in K_directed.
    assert (J_typed : arrow_tensor_slot_typed Σ C J) by now repeat split.
    assert (base : derivable Σ (j_ty C
      (ty_of (Hom (Some (L ++ I_ob J :: R, var o)) (length L) (faces K))))).
    { now rewrite <- K_shape. }
    assert (local_term : derivable Σ (j_tm C (var 3)
      (ty_of (Hom (Some (L ++ I_ob J :: R, var o)) (length L) (faces K))))).
    { now rewrite <- K_shape. }
    pose proof (tensor_endpoint_cell_typed Σ C J L R (var o) (faces K) false (var 3)
      checked J_place K_directed J_typed base local_term) as K_left.
    pose proof (tensor_endpoint_cell_typed Σ C J L R (var o) (faces K) true (var 3)
      checked J_place K_directed J_typed base local_term) as K_right.
    rewrite <- K_shape in K_left, K_right.
    pose proof (formation C L R (var o) (faces K) J
      (term (at_end J false (Cel K (var 3)))) (term (at_end J true (Cel K (var 3))))
      J_place) as local.
    cbn zeta in local. rewrite <- K_shape in local.
    specialize (local ltac:(now rewrite K_dim) K_directed J_typed K_formed
      (tensor_cell_term_typed _ _ _ K_left) (tensor_cell_term_typed _ _ _ K_right)).
    rewrite arrow_tensor_template_result_local by (unfold H; discriminate).
    rewrite at_arrow_hom. cbn [hom_of]. fold K J.
    exact (Logic.proj1 local).
  }
  destruct slot as (start & finish & arrow).
  constructor; cbn [hom_of term].
  - rewrite at_arrow_hom. exact (Logic.proj1 actual).
  - exact (arrow_tensor_typing_from_template Σ Γ left right Z fs t I
      placement formed typed start finish arrow template_result (templates left (I_ob I) right Z fs directed)).
  - rewrite at_arrow_hom. exact (Logic.proj2 actual).
Qed.

Local Lemma tensor_firstn_directed fs r :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) (firstn r fs).
Proof.
  intros directed. revert r. induction directed as [|f fs directed rest IH]; intros [|r];
    cbn [firstn]; constructor; auto.
Qed.

Local Lemma tensor_pad_typed Σ Γ I H :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) (faces H) ->
  (forall i b, i < dim H -> tensor_cell_typed Σ Γ (at_arrow I (face b i H))) ->
  forall r after t, r < dim H ->
  let c := arrow_tensor_endpoint I H (arrow_tensor_endpoint_side after r) t in
  tensor_cell_typed Σ Γ c ->
  tensor_cell_typed Σ Γ (arrow_tensor_pad I H after r c).
Proof.
  intros directed lower r.
  induction r as [|m IH]; intros after t within c endpoint; [exact endpoint|].
  assert (inside : m < dim H) by lia.
  pose proof (arrow_tensor_endpoint_side_next after m) as choice.
  assert (previous : tensor_cell_typed Σ Γ
    (arrow_tensor_pad I H (negb after) m c)).
  { unfold c in endpoint |- *. rewrite choice in endpoint |- *. exact (IH (negb after) t inside endpoint). }
  assert (c_dim : dim (hom_of c) = dim H).
  { unfold c, arrow_tensor_endpoint. cbn [hom_of]. apply end_hom_dimension. }
  set (main := arrow_tensor_pad I H (negb after) m c).
  assert (main_dim : dim (hom_of main) = dim H) by
    (unfold main; rewrite arrow_tensor_pad_dimension, c_dim by lia; reflexivity).
  set (partner := at_arrow I (face after m H)).
  assert (partner_dim : dim (hom_of partner) = S m).
  { unfold partner. rewrite at_arrow_dimension. cbn [face hom_of].
    rewrite upto_dimension. lia. }
  assert (same_prefix : upto m (hom_of main) = upto m (hom_of partner)).
  {
    exact (arrow_tensor_pad_step_prefix I H after m t inside directed).
  }
  change (tensor_cell_typed Σ Γ (arrow_tensor_join after m main partner)).
  apply tensor_join_typed.
  - now rewrite main_dim.
  - exact partner_dim.
  - intros _. lia.
  - exact same_prefix.
  - exact (arrow_tensor_pad_step_join I H after m t inside).
  - exact previous.
  - exact (lower m after inside).
Qed.

Local Lemma tensor_tens_higher_formed Σ Γ I H p q r :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) (faces H) ->
  dim H = S r ->
  (forall i b, i < dim H -> tensor_cell_typed Σ Γ (at_arrow I (face b i H))) ->
  tensor_cell_typed Σ Γ (arrow_tensor_endpoint I H false p) ->
  tensor_cell_typed Σ Γ (arrow_tensor_endpoint I H true q) ->
  derivable Σ (j_ty Γ (ty_of (tens I H p q))) /\ all_to (ty_of (tens I H p q)).
Proof.
  intros directed depth lower p_typed q_typed.
  assert (inside : r < dim H) by lia.
  set (e := fun after =>
    let z := arrow_tensor_endpoint_side after r in
    arrow_tensor_endpoint I H z (if z then q else p)).
  set (P := fun after => arrow_tensor_pad I H after r (e after)).
  set (F := fun b => at_arrow I (face b r H)).
  assert (pads : forall after, tensor_cell_typed Σ Γ (P after)).
  {
    intros after. apply tensor_pad_typed; try assumption.
    unfold e. now destruct (arrow_tensor_endpoint_side after r).
  }
  assert (F_dim : forall b, dim (hom_of (F b)) = S r).
  { intros b. unfold F. rewrite at_arrow_dimension. cbn [face hom_of].
    rewrite upto_dimension. lia. }
  assert (P_dim : forall b, dim (hom_of (P b)) = S r).
  {
    intros b. unfold P, e.
    assert (endpoint_dim : forall c v, dim (hom_of (arrow_tensor_endpoint I H c v)) = dim H).
    { intros c v. unfold arrow_tensor_endpoint. cbn [hom_of]. apply end_hom_dimension. }
    rewrite arrow_tensor_pad_dimension by (rewrite ?endpoint_dim; lia). now rewrite endpoint_dim.
  }
  assert (F_prefix : forall b, upto r (hom_of (F b)) = arrow_tensor_sphere I H r).
  { intros b. unfold F. now apply arrow_tensor_lower_prefix. }
  assert (P_prefix : forall b, upto r (hom_of (P b)) = arrow_tensor_sphere I H r).
  { intros b. unfold P, e. now apply arrow_tensor_pad_prefix. }
  destruct (arrow_tensor_boundary_joins I H p q r inside) as [first_join second_join].
  fold e P F in first_join, second_join.
  assert (s : tensor_cell_typed Σ Γ (fst (arrow_tensor_boundary I H p q r))).
  {
    change (tensor_cell_typed Σ Γ (arrow_tensor_join true r (F false) (P true))).
    apply tensor_join_typed.
    - rewrite F_dim. lia.
    - exact (P_dim true).
    - discriminate.
    - now rewrite F_prefix, P_prefix.
    - exact first_join.
    - exact (lower r false inside).
    - exact (pads true).
  }
  assert (t : tensor_cell_typed Σ Γ (snd (arrow_tensor_boundary I H p q r))).
  {
    change (tensor_cell_typed Σ Γ (arrow_tensor_join true r (P false) (F true))).
    apply tensor_join_typed.
    - rewrite P_dim. lia.
    - exact (F_dim true).
    - discriminate.
    - now rewrite P_prefix, F_prefix.
    - exact second_join.
    - exact (pads false).
    - exact (lower r true inside).
  }
  pose proof (arrow_tensor_tens_step I H p q r depth) as shape.
  pose proof (arrow_tensor_boundary_parallel I H p q r depth directed) as parallel.
  destruct (arrow_tensor_boundary I H p q r) as [src tgt] eqn:actual.
  cbn beta iota in s, t, parallel, shape. rewrite shape, reflexivity_type_add_face.
  destruct s as [carrier source to_src]. destruct t as [_ target _].
  rewrite <- parallel in target.
  split.
  - apply reflexivity_cell_formation; try assumption.
    apply tensor_gap_side; [exact to_src|].
    apply (tensor_positive_gap Σ Γ); [|exact to_src|exact carrier].
    pose proof (f_equal (fun pair => dim (hom_of (fst pair))) actual) as size.
    cbn [fst] in size. rewrite <- size.
    change (0 < dim (hom_of (cmp r (F false) (P true)))).
    rewrite cmp_dimension, (F_dim false). apply Nat.lt_0_succ.
  - cbn [all_to]. now split.
Qed.

Local Theorem tensor_typing_by_dimension Σ :
  definitions_ok Σ -> arrow_tensor_templates_coherent ->
  forall d, tensor_formation_in_dimension Σ d /\ tensor_terms_in_dimension Σ d.
Proof.
  intros checked templates d. induction d as [d IH] using lt_wf_ind.
  assert (formation : tensor_formation_in_dimension Σ d).
  {
    intros Γ left right Z fs I p q H placement depth directed slot formed p_typed q_typed.
    destruct d as [|r].
    - destruct fs as [|f fs].
      + exact (tensor_map_slot_formed Σ Γ left right Z I p q placement formed p_typed q_typed).
      + discriminate.
    - assert (lower : forall i b, i < dim H -> tensor_cell_typed Σ Γ (at_arrow I (face b i H))).
      {
        intros i b inside.
        destruct (composite_typed_face Σ Γ H i inside formed) as (prefix & source & target & _).
        assert (prefix_dim : dim (upto i H) = i) by (rewrite upto_dimension; lia).
        pose proof (Logic.proj2 (IH i ltac:(lia)) Γ left right Z (firstn i fs) I
          (arrow_tensor_face_term b H i) placement prefix_dim) as typed.
        apply typed; [now apply tensor_firstn_directed|exact slot|exact prefix|].
        unfold arrow_tensor_face_term. now destruct b.
      }
      destruct (tensor_endpoint_formed Σ Γ I left right Z fs false p checked placement directed slot formed)
        as [p_formed p_directed].
      destruct (tensor_endpoint_formed Σ Γ I left right Z fs true q checked placement directed slot formed)
        as [q_formed q_directed].
      apply (tensor_tens_higher_formed Σ Γ I H p q r directed depth lower);
        now constructor.
  }
  split; [exact formation|].
  exact (tensor_at_arrow_from_formation Σ d checked templates formation).
Qed.

Theorem arrow_tensor_callbacks_from_coherence Σ :
  arrow_tensor_templates_coherent ->
  arrow_tensor_types_formed Σ /\ arrow_at_arrow_types_typed Σ.
Proof.
  intros templates. split.
  - intros Γ Xs Ys Z bs p q n H checked formed source target.
    destruct (free_arrow_typed Σ Γ (type_context Σ _ _ formed)) as (_ & ends & arrow).
    set (fs := map (fun pair : tm * tm => (To, fst pair, snd pair)) bs).
    assert (directed : Forall (fun f : kind * tm * tm => fst (fst f) = To) fs)
      by (unfold fs; apply Forall_map, Forall_forall; intros; reflexivity).
    pose proof (Logic.proj1 (tensor_typing_by_dimension Σ checked templates (dim H))
      Γ Xs Ys Z fs (the_I n) p q eq_refl eq_refl directed
      (conj (ends false) (conj (ends true) arrow)) formed source target) as result.
    exact (Logic.proj1 result).
  - intros Γ Xs Ys Z bs c H value checked formed typed.
    destruct (free_arrow_typed Σ Γ (type_context Σ _ _ formed)) as (_ & ends & arrow).
    set (fs := map (fun pair : tm * tm => (To, fst pair, snd pair)) bs).
    assert (directed : Forall (fun f : kind * tm * tm => fst (fst f) = To) fs)
      by (unfold fs; apply Forall_map, Forall_forall; intros; reflexivity).
    pose proof (Logic.proj2 (tensor_typing_by_dimension Σ checked templates (dim H))
      Γ Xs Ys Z fs (the_I (length Xs)) c eq_refl eq_refl directed
      (conj (ends false) (conj (ends true) arrow)) formed typed) as result.
    exact (tensor_cell_term_typed _ _ _ result).
Qed.
