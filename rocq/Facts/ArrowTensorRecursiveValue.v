(* The value is unchanged by the internal padding and accumulates both final joins. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import ArrowFuel ArrowTensorBoundarySyntax CompositeBoundarySyntax CompositeEvaluation
  CompositeScope CompositeTemplate ReflexivityTemplate.
Import ListNotations.

Record tensor_value (D : look) (ns ins : list nat) (out g : nat) (c : cel) (z : list gcell) : Prop :=
  TensorValue {
    tensor_value_base : base_of (hom_of c) = Some (map var ins, var out);
    tensor_value_gap : gap_of (hom_of c) = g;
    tensor_value_directed : all_to (ty_of (hom_of c));
    tensor_value_faces : evaluable_hom D ns (hom_of c);
    tensor_value_top : value_of D ns (term c) z;
    tensor_value_pieces : Forall (fun G => piece D ns G ins out) z
  }.

Lemma directed_hom_from_faces H :
  base_of H <> None ->
  (forall i, i < dim H -> composite_face_kind H i = To) ->
  all_to (ty_of H).
Proof.
  intros based kinds.
  assert (direct : forall i, i <= dim H -> all_to (ty_of (upto i H))).
  { intros i. induction i as [|i IH]; intros inside.
    - unfold ty_of, upto. cbn [base_of gap_of faces firstn fold_left].
      destruct (base_of H) as [[Xs Z]|]; [exact I|contradiction].
    - rewrite composite_upto_step, reflexivity_type_add_face, kinds by lia.
      split; [reflexivity|apply IH; lia]. }
  specialize (direct (dim H) ltac:(lia)). now rewrite composite_upto_all in direct.
Qed.

Lemma arrow_tensor_join_value D ns ins out g after m t f a b :
  g <= length ins -> Forall (fun x => D x = star) ins ->
  m < dim (hom_of t) -> dim (hom_of f) = S m ->
  (after = true \/ S m < dim (hom_of t)) ->
  tensor_value D ns ins out g t a -> tensor_value D ns ins out g f b ->
  tensor_value D ns ins out g (arrow_tensor_join after m t f)
    (if dim (hom_of t) =? S m then a ++ b else a).
Proof.
  destruct t as [H t], f as [F f]. cbn [hom_of].
  intros arity objects cut partner mode [main_base main_gap H_dir H_faces main main_pieces]
    [other_base other_gap F_dir F_faces other other_pieces].
  cbn [hom_of term] in *.
  assert (syntax : arrow_tensor_join after m (Cel H t) (Cel F f) =
    cmp_ (S (dim H)) after m (Cel H t) (Cel F f)).
  { unfold arrow_tensor_join, cmp, pcmp. destruct after; [reflexivity|].
    destruct mode as [wrong|strict]; [discriminate|].
    cbn [hom_of]. now rewrite (Logic.proj2 (Nat.eqb_neq (dim H) (S m)) ltac:(lia)). }
  rewrite syntax. constructor.
  - now rewrite composite_boundary_cmp.
  - now rewrite composite_boundary_cmp.
  - rewrite composite_boundary_cmp. apply directed_hom_from_faces.
    + change (base_of H <> None). now rewrite main_base.
    + intros i inside. rewrite composite_boundary_dimension in inside.
      now apply composite_boundary_directed_kind.
  - rewrite composite_boundary_cmp. rewrite <- (composite_boundary_cmp (dim H) after m H (var 0)).
    eapply composite_evaluable_hom; try eassumption; try lia.
    + unfold inputs. rewrite main_base, length_map, main_gap. exact arity.
    + unfold inputs. rewrite other_base, length_map, other_gap. exact arity.
    + now exists b.
  - eapply composite_evaluate; try eassumption; try lia.
    + unfold inputs. rewrite main_base, length_map, main_gap. exact arity.
    + destruct (evaluable_hom_face D ns F m F_faces ltac:(lia)) as [s u]. now destruct after.
  - destruct (dim H =? S m); [now apply Forall_app|exact main_pieces].
Qed.

Lemma arrow_tensor_pad_value D ns ins out g I H after r c z :
  r < dim (hom_of c) -> r <= dim H ->
  g <= length ins -> Forall (fun x => D x = star) ins ->
  tensor_value D ns ins out g c z ->
  (forall b i, i < r -> exists w, tensor_value D ns ins out g (at_arrow I (face b i H)) w) ->
  tensor_value D ns ins out g (arrow_tensor_pad I H after r c) z.
Proof.
  revert after. induction r as [|r IH]; intros after enough available arity objects seed partners.
  - exact seed.
  - cbn [arrow_tensor_pad].
    assert (inner : tensor_value D ns ins out g (arrow_tensor_pad I H (negb after) r c) z).
    { apply IH; try assumption; try lia. intros b i smaller. apply partners. lia. }
    destruct (partners after r ltac:(lia)) as (w & member).
    assert (depth : dim (hom_of (arrow_tensor_pad I H (negb after) r c)) = dim (hom_of c)).
    { apply arrow_tensor_pad_dimension; lia. }
    assert (side : dim (hom_of (at_arrow I (face after r H))) = S r).
    { rewrite at_arrow_dimension. cbn [face hom_of]. rewrite upto_dimension. lia. }
    assert (strict : S r < dim (hom_of (arrow_tensor_pad I H (negb after) r c))) by now rewrite depth.
    assert (cut : r < dim (hom_of (arrow_tensor_pad I H (negb after) r c))) by lia.
    pose proof (arrow_tensor_join_value D ns ins out g after r (arrow_tensor_pad I H (negb after) r c) (at_arrow I (face after r H)) z w
      arity objects cut side (or_intror strict) inner member) as joined.
    now rewrite depth, (Logic.proj2 (Nat.eqb_neq (dim (hom_of c)) (S r)) ltac:(lia)) in joined.
Qed.

Lemma tensor_value_with_face D ns ins out g c s t a z :
  hom_of c = with_face (hom_of s) To (term s) t ->
  tensor_value D ns ins out g s a -> evaluable D ns t ->
  value_of D ns (term c) z -> Forall (fun G => piece D ns G ins out) z ->
  tensor_value D ns ins out g c z.
Proof.
  intros equation [base gap dir faces value pieces] endpoint top generated.
  constructor; try assumption; rewrite equation; try assumption.
  - rewrite reflexivity_type_add_face. split; [reflexivity|exact dir].
  - apply evaluable_hom_with_face; [exact faces|now exists a|exact endpoint].
Qed.
