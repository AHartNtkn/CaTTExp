(* Number transport's boundary and family operands, keeping variable zero
   available for missing parts of raw input. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ConeSubstitution ReflexivityTemplate TransportRankInstance
  PostcomposeRank TypingSyntaxRank SyntaxRankActions
  SignatureOverCellPartsSubstitution StructurePairSubstitution.

Local Lemma shape_slots H : length (shape_args H) = shape_size H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; [|reflexivity].
    change (length ((Xs ++ [Z]) ++ []) = S (length Xs) + 0).
    rewrite app_nil_r, length_app. cbn [app length]. lia.
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    rewrite reflexivity_shape_args_add_face, length_app, reflexivity_generic_size_add_face, IH.
    reflexivity.
Qed.

Local Lemma generic_add_face_at offset H k t u :
  generic offset (with_face H k t u) =
  with_face (generic offset H) k (var (offset + shape_size H)) (var (offset + shape_size H + 1)).
Proof.
  destruct H as [[[Xs Z]|] g fs].
  all: unfold generic, with_face, shape_size, dim; cbn [base_of gap_of faces inputs].
  all: rewrite length_app; cbn [length]; rewrite Nat.add_1_r, seq_S.
  all: rewrite ReflexivityTemplate.combine_add_last by now rewrite length_seq.
  all: rewrite map_app; cbn [map fst snd].
  all: repeat first [reflexivity | solve [lia] | progress f_equal].
Qed.

Local Lemma sub_hom_add_face f H k t u :
  sub_hom f (with_face H k t u) = with_face (sub_hom f H) k (sub f t) (sub f u).
Proof. unfold sub_hom, with_face. cbn [base_of gap_of faces]. now rewrite map_app. Qed.

Local Lemma numbered_substitution f start args :
  (forall i t, nth_error args i = Some t -> f (start+i) = t) ->
  sub_args f (vs start (length args)) = args.
Proof.
  revert start. induction args as [|x xs IH]; intros start agree; [reflexivity|].
  change (f start :: sub_args f (vs (S start) (length xs)) = x :: xs).
  f_equal.
  - pose proof (agree 0 x eq_refl) as head. now rewrite Nat.add_0_r in head.
  - apply IH. intros i t found.
    replace (S start + i) with (start + S i) by lia. apply agree. exact found.
Qed.

Lemma instantiate_generic_raw f offset H :
  (forall i t, nth_error (shape_args H) i = Some t -> f (offset+i) = t) ->
  sub_hom f (generic offset H) = H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind; intro images.
  - destruct base as [[Xs Z]|]; [|reflexivity].
    change (Hom (Some (sub_args f (vs offset (length Xs)), f (offset + length Xs))) g [] =
      Hom (Some (Xs,Z)) g []).
    assert (input_eq : sub_args f (vs offset (length Xs)) = Xs).
    { apply numbered_substitution. intros i x found. apply images.
      change (nth_error ((Xs ++ [Z]) ++ []) i = Some x). rewrite app_nil_r, nth_error_app1; [exact found|].
      apply nth_error_Some. now rewrite found. }
    assert (output_eq : f (offset+length Xs) = Z).
    { apply images. change (nth_error ((Xs ++ [Z]) ++ []) (length Xs) = Some Z).
      rewrite app_nil_r, nth_error_app2 by lia. now rewrite Nat.sub_diag. }
    now rewrite input_eq, output_eq.
  - set (H := Hom base g fs) in *.
    change (sub_hom f (generic offset (with_face H k t u)) = with_face H k t u).
    change (forall i x, nth_error (shape_args (with_face H k t u)) i = Some x -> f (offset+i) = x) in images.
    rewrite reflexivity_shape_args_add_face in images.
    rewrite generic_add_face_at, sub_hom_add_face, IH.
    + change (with_face H k (f (offset + shape_size H)) (f (offset + shape_size H + 1)) = with_face H k t u).
      replace (offset + shape_size H + 1) with (offset + (shape_size H + 1)) by lia.
      rewrite (images (shape_size H) t), (images (shape_size H+1) u); [reflexivity| |].
      all: rewrite nth_error_app2 by (rewrite shape_slots; lia); rewrite shape_slots.
      all: replace (shape_size H + 1 - shape_size H) with 1 by lia.
      all: rewrite ?Nat.sub_diag; reflexivity.
    + intros i x found. apply images. rewrite nth_error_app1; [exact found|].
      apply nth_error_Some. now rewrite found.
Qed.

Definition boundary_image (args : list tm) (i : nat) : tm :=
  match i with 0 => var 0 | S i => at_ args i end.

Local Lemma boundary_image_inside args i t : nth_error args i = Some t -> boundary_image args (S i) = t.
Proof. intros found. unfold boundary_image, at_. now apply nth_error_nth. Qed.

Definition transport_boundary_arguments H G r := shape_args H ++ G ++ [r].

Lemma transport_boundary_parameters f H G r :
  (forall j t, nth_error (transport_boundary_arguments H G r) j = Some t -> f (S j) = t) ->
  sub_hom f (generic 1 H) = H /\
  sub_args f (vs (S (shape_size H)) (length G)) = G /\
  sub f (var (S (shape_size H + length G))) = r.
Proof.
  intro applied.
  assert (shape : sub_hom f (generic 1 H) = H).
  { apply instantiate_generic_raw. intros i t found. apply applied.
    unfold transport_boundary_arguments. rewrite nth_error_app1; [exact found|].
    apply nth_error_Some. now rewrite found. }
  assert (family : sub_args f (vs (S (shape_size H)) (length G)) = G).
  { apply numbered_substitution. intros i t found.
    change (f (S (shape_size H+i)) = t). apply applied.
    unfold transport_boundary_arguments.
    rewrite nth_error_app2 by (rewrite shape_slots; lia). rewrite shape_slots.
    replace (shape_size H + i - shape_size H) with i by lia.
    rewrite nth_error_app1; [exact found|]. apply nth_error_Some. now rewrite found. }
  assert (subject : sub f (var (S (shape_size H + length G))) = r).
  { change (f (S (shape_size H + length G)) = r). apply applied.
    unfold transport_boundary_arguments.
    rewrite nth_error_app2 by (rewrite shape_slots; lia). rewrite shape_slots.
    replace (shape_size H + length G - shape_size H) with (length G) by lia.
    rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag. }
  now split.
Qed.

Lemma transport_boundary_substitution f depth v s H G r :
  f 0 = var 0 ->
  (forall j t, nth_error (transport_boundary_arguments H G r) j = Some t -> f (S j) = t) ->
  sub_pair f (transport depth (Fam v s (vs (S (shape_size H)) (length G)))
    (generic 1 H) (var (S (shape_size H + length G)))) = transport depth (Fam v s G) H r.
Proof.
  intros keeps_zero applied.
  destruct (transport_boundary_parameters f H G r applied) as (shape & family & subject).
  rewrite transport_substitution_raw by exact keeps_zero.
  change (transport depth (Fam v s (sub_args f (vs (S (shape_size H)) (length G))))
    (sub_hom f (generic 1 H)) (sub f (var (S (shape_size H + length G)))) =
    transport depth (Fam v s G) H r).
  now rewrite shape, family, subject.
Qed.

Lemma transport_boundary_instance cost n depth v s G H r :
  1 <= n ->
  Forall (fun t => term_rank cost t <= n) (transport_boundary_arguments H G r) ->
  transport_pair_rank cost (transport depth (Fam v s G) H r) <=
  transport_pair_rank cost (transport depth (Fam v s (vs (S (shape_size H)) (length G)))
    (generic 1 H) (var (S (shape_size H + length G)))) * n.
Proof.
  intros positive each. set (args := transport_boundary_arguments H G r) in *.
  set (f := boundary_image args).
  assert (applied : forall j t, nth_error args j = Some t -> f (S j) = t).
  { unfold f. apply boundary_image_inside. }
  destruct (transport_boundary_parameters f H G r applied) as (shape & family & subject).
  assert (images : forall i, term_rank cost (f i) <= n).
  { intros [|i]; [exact positive|]. change (term_rank cost (at_ args i) <= n).
    unfold at_. destruct (Nat.lt_ge_cases i (length args)) as [inside|outside].
    - apply (Logic.proj1 (Forall_forall _ _) each). now apply nth_In.
    - rewrite nth_overflow by exact outside. exact positive. }
  pose proof (transport_instance_rank cost n f depth v s (vs (S (shape_size H)) (length G))
    (generic 1 H) (var (S (shape_size H + length G))) eq_refl positive images) as bound.
  now rewrite family, shape, subject in bound.
Qed.

Lemma generic_hom_parts_rank cost offset H :
  length (inputs (generic offset H)) = length (inputs H) /\
  dim (generic offset H) = dim H /\ hom_parts_rank cost 1 (generic offset H).
Proof.
  unfold generic, hom_parts_rank, inputs, output. cbn [base_of faces gap_of].
  repeat split.
  - destruct (base_of H) as [[Xs Z]|] eqn:base; [|reflexivity].
    unfold vs, inputs. now rewrite length_map, length_seq, ?base.
  - unfold dim at 1. cbn [faces]. rewrite length_map, length_combine, length_seq.
    change (Nat.min (dim H) (dim H) = dim H). apply Nat.min_id.
  - destruct (base_of H) as [[Xs Z]|]; [|constructor].
    unfold vs. rewrite Forall_map. apply Forall_forall. now intros.
  - destruct (base_of H) as [[Xs Z]|]; reflexivity.
  - rewrite Forall_map. apply Forall_forall. intros p _; cbn [fst snd term_rank]; now split.
Qed.

Lemma transport_boundary_arguments_rank cost n H G r :
  hom_parts_rank cost n H -> Forall (fun t => term_rank cost t <= n) G -> term_rank cost r <= n ->
  Forall (fun t => term_rank cost t <= n) (transport_boundary_arguments H G r).
Proof.
  intros (ins & out & faces_) family subject.
  assert (face_args_small : Forall (fun t => term_rank cost t <= n) (face_args H)).
  { unfold face_args. induction faces_ as [|[[k s] t] fs [left right] _ IH]; [constructor|].
    cbn [flat_map app]. now repeat constructor. }
  unfold transport_boundary_arguments. apply Forall_app. split.
  2: { apply Forall_app. split; [exact family|now constructor]. }
  unfold shape_args.
  destruct (base_of H) as [[Xs Z]|] eqn:base; [|exact face_args_small].
  unfold inputs, output in *. rewrite ?base in ins, out.
  apply Forall_app. split; [apply Forall_app; split; [exact ins|now constructor]|exact face_args_small].
Qed.
