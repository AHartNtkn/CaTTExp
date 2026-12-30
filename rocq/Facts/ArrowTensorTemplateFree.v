(* Operation-freedom of the generic arrow tensor's result type. *)
From Stdlib Require Import Lia Arith.Wf_nat.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowFuel
  ArrowTensorBoundarySyntax ArrowTensorMapShape ArrowTensorTemplate ArrowTensorTemplatePasting
  ArrowTensorTemplateTyping CompositeBoundarySyntax CompositeScope CompositeTemplate ConeSubstitution
  CompositeTemplateCoherence NullaryWhiskTemplateFree ReflexivityTemplate WhiskScope.
Import ListNotations.

Lemma arrow_tensor_at_end_as_whisk I (b : bool) left X right Z fs t :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  I_at I = length left ->
  at_end I b (Cel H t) =
  whisk (one_plug (length left) (length right) [] (if b then I_1 I else I_0 I)) None (Cel H t).
Proof.
  cbn zeta. intros placement. unfold at_end, one_plug. cbn [hom_of inputs base_of].
  rewrite placement, length_app.
  replace (length left + length (X :: right) - S (length left)) with (length right)
    by (cbn [length]; lia).
  reflexivity.
Qed.

Lemma arrow_tensor_local_slot_presentation left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let J := arrow_tensor_template_local_slot H in
  let K := arrow_tensor_template_local_hom H in
  exists L R, I_at J = length L /\
    K = Hom (Some (L ++ I_ob J :: R, var (arrow_tensor_template_output H))) (length L) (faces K)
    /\ dim K = dim H.
Proof.
  intros H J K. set (o := arrow_tensor_template_output H).
  set (l := length left). set (r := length right).
  set (L := map var (arrow_map_left o l r)).
  set (R := map var (arrow_map_right o r)).
  pose proof (arrow_tensor_template_local_slot_indices left X right Z fs) as slot.
  cbn zeta in slot. fold H J o l r in slot.
  destruct (arrow_tensor_template_local_hom_shape left X right Z fs) as (base & gap & depth).
  fold H K o l r in base, gap, depth.
  assert (width : length L = l).
  { unfold L, arrow_map_left. now rewrite length_map, length_rev, length_seq. }
  exists L, R. split; [now rewrite slot, width|]. split; [|exact depth].
  assert (shape : forall T, T = Hom (base_of T) (gap_of T) (faces T)) by now destruct T.
  rewrite (shape K) at 1. rewrite base, gap, width, slot.
  unfold arrow_map_sources, L, R. now rewrite map_app.
Qed.

Local Definition free_tensor_face (f : kind * tm * tm) :=
  let '(_, s, t) := f in operation_free s /\ operation_free t.

Local Definition free_tensor_cell c :=
  operation_free_ty (ty_of (hom_of c)) /\ operation_free (term c).

Local Lemma free_tensor_type H :
  operation_free_ty (ty_of H) <->
  operation_free_ty (base_ty (base_of H)) /\ Forall free_tensor_face (faces H).
Proof.
  destruct H as [base g fs]. unfold ty_of. cbn [faces gap_of base_of].
  generalize (base_ty base) as A. induction fs as [|[[k s] t] fs IH]; intro A.
  - cbn [fold_left]. split; [now split|tauto].
  - cbn [fold_left]. rewrite IH, Forall_cons_iff.
    assert (one : operation_free_ty (cell k g A s t) <->
      operation_free_ty A /\ operation_free s /\ operation_free t).
    { split; [intros formed; inversion formed; now subst|intros (base_formed & source & target); now constructor]. }
    rewrite one. unfold free_tensor_face. tauto.
Qed.

Local Lemma free_tensor_prefix H r :
  operation_free_ty (ty_of H) -> operation_free_ty (ty_of (upto r H)).
Proof.
  rewrite !free_tensor_type. cbn [upto base_of faces]. intros [base faces].
  split; [exact base|]. revert r; induction faces; intros [|r];
    cbn [firstn]; constructor; auto.
Qed.

Local Lemma free_tensor_face_terms H i :
  i < dim H -> operation_free_ty (ty_of H) -> operation_free (src H i) /\ operation_free (tgt H i).
Proof.
  intros inside free. apply free_tensor_type in free as [_ all_faces].
  pose proof (Logic.proj1 (Forall_forall _ _) all_faces _ (nth_In (faces H) dface inside)) as selected.
  unfold src, tgt. now destruct (nth i (faces H) dface) as [[k s] t].
Qed.

Local Lemma free_tensor_face_args H :
  operation_free_ty (ty_of H) -> Forall operation_free (face_args H).
Proof.
  intros free. apply free_tensor_type in free as [_ faces].
  unfold face_args. induction faces as [|[[k s] t] fs [source target] _ IH].
  - constructor.
  - cbn [flat_map app]. now constructor; [|constructor].
Qed.

Local Lemma free_tensor_map_arguments H Xs Z :
  base_of H = Some (Xs,Z) -> operation_free_ty (ty_of H) ->
  Forall operation_free Xs /\ operation_free Z.
Proof.
  intros based free. apply free_tensor_type in free as [base _].
  rewrite based in base. cbn [base_ty] in base. inversion base. now split.
Qed.

Local Lemma free_tensor_shape_args H :
  operation_free_ty (ty_of H) -> Forall operation_free (shape_args H).
Proof.
  intros free. unfold shape_args.
  destruct (base_of H) as [[Xs Z]|] eqn:based; [|now apply free_tensor_face_args].
  destruct (free_tensor_map_arguments H Xs Z based free) as [inputs output].
  apply Forall_app. split; [|now apply free_tensor_face_args].
  apply Forall_app. now split; [|repeat constructor].
Qed.

Local Lemma free_tensor_composite fuel after m t f :
  m < dim (hom_of t) -> m < dim (hom_of f) ->
  free_tensor_cell t -> free_tensor_cell f -> free_tensor_cell (cmp_ fuel after m t f).
Proof.
  revert after t f. induction fuel as [|fuel IH]; intros after [H t] [F f] within partner
    [H_free t_free] [F_free f_free]; [now split|].
  cbn [hom_of term] in within, partner, H_free, F_free, t_free, f_free.
  destruct (free_tensor_face_terms F m partner F_free) as [F_source F_target].
  split.
  - rewrite composite_boundary_cmp, free_tensor_type. split.
    + change (operation_free_ty (base_ty (base_of H))). now apply free_tensor_type.
    + unfold composite_boundary, replace_faces. cbn [faces].
      apply Forall_map, Forall_forall. intros [i [[k s] u]] present.
      pose proof (in_combine_l _ _ _ _ present) as index. apply in_seq in index as [_ inside].
      pose proof (in_combine_r _ _ _ _ present) as member.
      pose proof H_free as nodes. apply free_tensor_type in nodes as [_ free_faces].
      destruct (Logic.proj1 (Forall_forall _ _) free_faces _ member) as [source target].
      destruct (i <? m) eqn:before; [now split|].
      destruct (i =? m) eqn:cut.
      * unfold composite_join. apply Nat.eqb_eq in cut. subst i.
        destruct (free_tensor_face_terms H m within H_free) as [H_source H_target].
        destruct after; now split.
      * apply Nat.ltb_ge in before. apply Nat.eqb_neq in cut.
        assert (depth : m < dim (upto i H)) by (rewrite upto_dimension; lia).
        assert (advance : forall x, operation_free x ->
          operation_free (term (cmp_face (cmp_ fuel) after m i (Cel (upto i H) x) (Cel F f)))).
        {
          intros x x_free.
          assert (prefix : free_tensor_cell (Cel (upto i H) x)).
          { split; [now apply free_tensor_prefix|exact x_free]. }
          assert (other : free_tensor_cell (Cel F f)) by now split.
          unfold cmp_face. destruct after; [exact (Logic.proj2 (IH true (Cel (upto i H) x) (Cel F f) depth partner prefix other))|].
          destruct (i =? S m).
          - exact (Logic.proj2 (IH true (Cel F f) (Cel (upto i H) x) partner depth other prefix)).
          - exact (Logic.proj2 (IH false (Cel (upto i H) x) (Cel F f) depth partner prefix other)).
        }
        split; now apply advance.
  - rewrite composite_template_term. apply free_coh.
    + now apply composite_template_context_free.
    + now apply composite_template_result_free.
    + apply Forall_rev, Forall_app. split.
      * now apply free_tensor_shape_args.
      * cbn [hom_of]. repeat constructor; destruct after; auto.
Qed.

Local Lemma free_tensor_join after m t f :
  m < dim (hom_of t) -> m < dim (hom_of f) ->
  free_tensor_cell t -> free_tensor_cell f -> free_tensor_cell (arrow_tensor_join after m t f).
Proof.
  intros within partner main other. unfold arrow_tensor_join, cmp, pcmp.
  destruct after; [now apply free_tensor_composite|].
  destruct (dim (hom_of t) =? S m); now apply free_tensor_composite.
Qed.

Local Lemma free_tensor_nullary_term left X right Z fs f t :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  operation_free_ty (ty_of H) -> operation_free t -> operation_free f ->
  operation_free (term (whisk (one_plug (length left) (length right) [] f) None (Cel H t))).
Proof.
  intros H H_free t_free f_free.
  destruct (nullary_whisk_template_free left X right Z fs) as [context result].
  unfold H at 1. rewrite nullary_whisk_as_coherence. apply free_coh; [exact context|exact result|].
  constructor; [exact t_free|]. unfold nullary_template_s.
  destruct (free_tensor_map_arguments H (left ++ X :: right) Z eq_refl H_free) as [inputs_free output_free].
  apply Forall_app. split.
  - apply Forall_rev. now apply free_tensor_face_args.
  - cbn [output inputs base_of]. constructor; [exact f_free|].
    constructor; [exact output_free|now apply Forall_rev].
Qed.

Local Lemma free_tensor_set_gap g H :
  operation_free_ty (ty_of H) -> operation_free_ty (ty_of (set_gap g H)).
Proof. now rewrite !free_tensor_type. Qed.

Lemma free_tensor_nullary_hom left X right Z fs f :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  operation_free_ty (ty_of H) -> operation_free f ->
  operation_free_ty (ty_of (nullary_end_hom left X right Z fs f)).
Proof.
  induction fs as [|[[k s] t] fs IH] using rev_ind; intros H H_free f_free.
  - destruct (free_tensor_map_arguments H (left ++ X :: right) Z eq_refl H_free) as [inputs_free output_free].
    apply Forall_app in inputs_free as [left_free rest].
    apply free_tensor_type. split.
    + rewrite (Logic.proj1 (nullary_end_hom_shape left X right Z [] f)). cbn [base_ty].
      apply free_maps; [|exact output_free]. apply Forall_app.
      split; [exact left_free|exact (Forall_inv_tail rest)].
    + unfold nullary_end_hom, whisk. cbn [hom_of Nat.add]. rewrite whisk_one_step. constructor.
  - set (K := Hom (Some (left ++ X :: right,Z)) (length left) fs).
    change (operation_free_ty (ty_of (with_face K k s t))) in H_free.
    rewrite reflexivity_type_add_face in H_free. inversion H_free as [ | | ? ? ? ? ? K_free source target]; subst.
    rewrite nullary_end_hom_snoc, reflexivity_type_add_face.
    apply free_cell; [now apply free_tensor_set_gap, IH|now apply free_tensor_nullary_term|now apply free_tensor_nullary_term].
Qed.

Local Lemma free_tensor_endpoint I left X right Z fs (b : bool) t :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  I_at I = length left ->
  operation_free_ty (ty_of H) ->
  operation_free (if b then I_1 I else I_0 I) ->
  operation_free_ty (ty_of (hom_of (arrow_tensor_endpoint I H b t))).
Proof.
  intros H placement H_free end_free.
  assert (raw : end_hom I b H = nullary_end_hom left X right Z fs (if b then I_1 I else I_0 I)).
  { unfold end_hom, H. rewrite arrow_tensor_at_end_as_whisk by exact placement.
    apply nullary_end_hom_independent. }
  unfold arrow_tensor_endpoint. cbn [hom_of]. rewrite raw.
  now apply free_tensor_set_gap, free_tensor_nullary_hom.
Qed.

Lemma free_tensor_end_term I left X right Z fs (b : bool) t :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  I_at I = length left ->
  operation_free_ty (ty_of H) -> operation_free t ->
  operation_free (if b then I_1 I else I_0 I) ->
  operation_free (term (at_end I b (Cel H t))).
Proof.
  cbn zeta. intros placement H_free t_free end_free.
  rewrite arrow_tensor_at_end_as_whisk by exact placement. now apply free_tensor_nullary_term.
Qed.

Local Lemma free_tensor_pad I H after r c :
  r <= dim H -> r <= dim (hom_of c) -> free_tensor_cell c ->
  (forall i b, i < r -> free_tensor_cell (at_arrow I (face b i H))) ->
  free_tensor_cell (arrow_tensor_pad I H after r c).
Proof.
  revert after. induction r as [|r IH]; intros after within width initial lower; [exact initial|].
  cbn [arrow_tensor_pad]. apply free_tensor_join.
  - rewrite arrow_tensor_pad_dimension by lia. lia.
  - rewrite at_arrow_dimension. cbn [face hom_of]. rewrite upto_dimension. lia.
  - apply IH; try assumption; [lia|lia|]. intros i b inside. apply lower. lia.
  - apply lower. lia.
Qed.

Local Lemma free_tensor_type_from_faces I left X right Z fs p q :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  I_at I = length left ->
  operation_free_ty (ty_of H) ->
  operation_free (I_0 I) -> operation_free (I_1 I) ->
  operation_free p -> operation_free q ->
  (forall i b, i < dim H -> free_tensor_cell (at_arrow I (face b i H))) ->
  operation_free_ty (ty_of (tens I H p q)).
Proof.
  intros H placement H_free start finish p_free q_free lower.
  set (e := fun b => arrow_tensor_endpoint I H b (if b then q else p)).
  assert (endpoints : forall b, free_tensor_cell (e b)).
  { intro b. split.
    - unfold e. eapply free_tensor_endpoint; [exact placement|exact H_free|now destruct b].
    - unfold e. now destruct b. }
  destruct (dim H) as [|r] eqn:depth.
  - rewrite arrow_tensor_tens_zero by exact depth. rewrite reflexivity_type_add_face.
    apply free_cell; [exact (Logic.proj1 (endpoints false))|exact p_free|exact q_free].
  - set (P := fun after => arrow_tensor_pad I H after r (e (arrow_tensor_endpoint_side after r))).
    set (F := fun b => at_arrow I (face b r H)).
    assert (P_dim : forall b, dim (hom_of (P b)) = S r).
    { intro b. unfold P. rewrite arrow_tensor_pad_dimension by
        (unfold e; rewrite ?arrow_tensor_endpoint_dimension; lia).
      unfold e. now rewrite arrow_tensor_endpoint_dimension. }
    assert (F_dim : forall b, dim (hom_of (F b)) = S r).
    { intro b. unfold F. rewrite at_arrow_dimension. cbn [face hom_of].
      rewrite upto_dimension. lia. }
    assert (padded : forall b, free_tensor_cell (P b)).
    { intro b. unfold P. apply free_tensor_pad.
      - lia.
      - unfold e. rewrite arrow_tensor_endpoint_dimension. lia.
      - apply endpoints.
      - intros i side inside. apply lower. lia. }
    assert (source : free_tensor_cell (fst (arrow_tensor_boundary I H p q r))).
    {
      change (free_tensor_cell (arrow_tensor_join true r (F false) (P true))).
      apply free_tensor_join; [rewrite F_dim; lia|rewrite P_dim; lia|apply lower; lia|apply padded].
    }
    assert (target : free_tensor_cell (snd (arrow_tensor_boundary I H p q r))).
    {
      change (free_tensor_cell (arrow_tensor_join true r (P false) (F true))).
      apply free_tensor_join; [rewrite P_dim; lia|rewrite F_dim; lia|apply padded|apply lower; lia].
    }
    pose proof (arrow_tensor_tens_step I H p q r depth) as shape.
    destruct (arrow_tensor_boundary I H p q r) as [s t]. cbn [fst snd] in source, target.
    cbn beta iota in shape. rewrite shape, reflexivity_type_add_face.
    apply free_cell; [exact (Logic.proj1 source)|exact (Logic.proj2 source)|exact (Logic.proj2 target)].
Qed.

Local Definition free_tensor_types_at_dimension d :=
  forall left X right Z fs I p q,
    let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
    I_at I = length left -> dim H = d ->
    operation_free_ty (ty_of H) ->
    operation_free (I_0 I) -> operation_free (I_1 I) -> operation_free (I_i I) ->
    operation_free p -> operation_free q ->
    operation_free_ty (ty_of (tens I H p q)).

Local Definition free_tensor_results_at_dimension d :=
  forall left X right Z fs,
    let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
    dim H = d -> operation_free_ty (arrow_tensor_template_result H).

Local Lemma free_tensor_at_arrow d :
  free_tensor_types_at_dimension d -> free_tensor_results_at_dimension d ->
  forall left X right Z fs I t,
    let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
    I_at I = length left -> dim H = d ->
    operation_free_ty (ty_of H) -> operation_free t ->
    operation_free (I_0 I) -> operation_free (I_1 I) -> operation_free (I_i I) ->
    free_tensor_cell (at_arrow I (Cel H t)).
Proof.
  intros types results left X right Z fs I t H placement depth H_free t_free start finish edge.
  split.
  - rewrite at_arrow_hom.
    refine (types left X right Z fs I _ _ placement depth H_free start finish edge _ _);
      eapply (free_tensor_end_term I left X right Z fs); eassumption.
  - rewrite at_arrow_as_template by exact placement.
    apply free_coh.
    + exact (arrow_tensor_template_free_context left X right Z fs).
    + exact (results left X right Z fs depth).
    + repeat constructor; try assumption. apply Forall_rev. now apply free_tensor_shape_args.
Qed.

Local Lemma free_tensor_result_from_type d :
  free_tensor_types_at_dimension d -> free_tensor_results_at_dimension d.
Proof.
  intros types left X right Z fs H depth.
  set (J := arrow_tensor_template_local_slot H).
  set (K := arrow_tensor_template_local_hom H).
  set (o := arrow_tensor_template_output H).
  destruct (arrow_tensor_local_slot_presentation left X right Z fs) as (L & R & J_place & K_shape & K_dim).
  fold H J K o in J_place, K_shape, K_dim.
  assert (K_free : operation_free_ty (ty_of K)).
  {
    apply free_tensor_type. split.
    - destruct (arrow_tensor_template_local_hom_shape left X right Z fs) as [base _].
      fold H K o in base. rewrite base. cbn [base_ty].
      apply free_maps; [apply Forall_map, Forall_forall; intros; constructor|constructor].
    - unfold K, arrow_tensor_template_local_hom, sub_hom, generic. cbn [faces].
      apply Forall_map, Forall_map, Forall_forall.
      intros [i [[k s] t]] _. split; constructor.
  }
  assert (J_free : operation_free (I_0 J) /\ operation_free (I_1 J) /\ operation_free (I_i J)).
  {
    pose proof (arrow_tensor_template_local_slot_indices left X right Z fs) as slot.
    cbn zeta in slot. fold H J in slot. rewrite slot. now repeat constructor.
  }
  destruct J_free as (start & finish & edge).
  assert (K_shaped_free : operation_free_ty
    (ty_of (Hom (Some (L ++ I_ob J :: R, var o)) (length L) (faces K)))) by now rewrite <- K_shape.
  pose proof (free_tensor_end_term J L (I_ob J) R (var o) (faces K) false (var 3)
    J_place K_shaped_free (free_var 3) start) as p.
  pose proof (free_tensor_end_term J L (I_ob J) R (var o) (faces K) true (var 3)
    J_place K_shaped_free (free_var 3) finish) as q.
  rewrite <- K_shape in p, q.
  pose proof (types L (I_ob J) R (var o) (faces K) J
    (term (at_end J false (Cel K (var 3)))) (term (at_end J true (Cel K (var 3))))) as tensor.
  cbn zeta in tensor. rewrite <- K_shape in tensor.
  specialize (tensor J_place ltac:(now rewrite K_dim) K_free start finish edge p q).
  rewrite arrow_tensor_template_result_local by (unfold H; discriminate).
  rewrite at_arrow_hom. exact tensor.
Qed.

Local Lemma free_tensor_in_dimension d :
  free_tensor_types_at_dimension d /\ free_tensor_results_at_dimension d.
Proof.
  induction d as [d IH] using lt_wf_ind.
  assert (types : free_tensor_types_at_dimension d).
  {
    intros left X right Z fs I p q H placement depth H_free start finish edge p_free q_free.
    apply (free_tensor_type_from_faces I left X right Z fs p q
      placement H_free start finish p_free q_free).
    intros i b inside.
    assert (earlier : i < d) by (rewrite <- depth; exact inside).
    destruct (IH i earlier) as [sub_types sub_results].
    apply (free_tensor_at_arrow i sub_types sub_results left X right Z (firstn i fs) I
      (arrow_tensor_face_term b H i) placement).
    - change (dim (upto i H) = i). rewrite upto_dimension. lia.
    - change (operation_free_ty (ty_of (upto i H))). now apply free_tensor_prefix.
    - destruct (free_tensor_face_terms H i inside H_free) as [source target].
      unfold arrow_tensor_face_term. now destruct b.
    - exact start.
    - exact finish.
    - exact edge.
  }
  split; [exact types|now apply free_tensor_result_from_type].
Qed.

Theorem arrow_tensor_template_result_free left X right Z fs :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  operation_free_ty (arrow_tensor_template_result (Hom (Some (left ++ X :: right,Z)) (length left) fs)).
Proof.
  intros _. exact (Logic.proj2 (free_tensor_in_dimension (length fs)) left X right Z fs eq_refl).
Qed.

Lemma arrow_tensor_display_free left X right Z fs I p q :
  let H := Hom (Some (left ++ X :: right, Z)) (length left) fs in
  I_at I = length left -> operation_free_ty (ty_of H) ->
  operation_free (I_0 I) -> operation_free (I_1 I) -> operation_free (I_i I) ->
  operation_free p -> operation_free q -> operation_free_ty (ty_of (tens I H p q)).
Proof.
  intros H placed form start finish edge src tgt.
  exact (Logic.proj1 (free_tensor_in_dimension (dim H)) left X right Z fs I p q
    placed eq_refl form start finish edge src tgt).
Qed.

Lemma arrow_tensor_local_hom_free left X right Z fs :
  let H := Hom (Some (left ++ X :: right, Z)) (length left) fs in
  operation_free_ty (ty_of (arrow_tensor_template_local_hom H)).
Proof.
  intros H. set (K := arrow_tensor_template_local_hom H).
  apply free_tensor_type. split.
  - destruct (arrow_tensor_template_local_hom_shape left X right Z fs) as [base _].
    fold H K in base. rewrite base. cbn [base_ty].
    apply free_maps; [apply Forall_map, Forall_forall; intros; constructor|constructor].
  - unfold K, arrow_tensor_template_local_hom, sub_hom, generic. cbn [faces].
    apply Forall_map, Forall_map, Forall_forall.
    intros [i [[k s] t]] _. split; constructor.
Qed.
