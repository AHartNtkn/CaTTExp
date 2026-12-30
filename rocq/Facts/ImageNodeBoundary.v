(* The boundary of a node after choosing an image for every label and child. *)
From Stdlib Require Import Lists.List Bool.Bool Lia ZArith.BinInt setoid_ring.ZArithRing.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex.
From CaTTExp.Facts Require Import BoundarySlots BoundaryFaces GraftBoundary GraftedBoundaryParts
  GraftedHostBoundary CartesianChoices ImageBoundary.
Import ListNotations.
Open Scope Z_scope.

Local Definition choice_sum {A} (xs : list A) (f : A -> Z) : Z :=
  fold_right (fun x z => f x + z) 0 xs.

Local Lemma choice_sum_agree {A} (xs : list A) (f g : A -> Z) :
  (forall x, In x xs -> f x = g x) -> choice_sum xs f = choice_sum xs g.
Proof.
  intros agree. induction xs as [|x xs IH]; [reflexivity|].
  cbn [choice_sum fold_right]. fold (choice_sum xs f) (choice_sum xs g).
  rewrite agree by now left. f_equal. apply IH. intros y member. apply agree. now right.
Qed.

Local Lemma choice_sum_app {A} (xs ys : list A) f :
  choice_sum (xs ++ ys) f = choice_sum xs f + choice_sum ys f.
Proof. unfold choice_sum. induction xs; cbn [app fold_right]; lia. Qed.

Local Lemma choice_sum_permutation {A} (xs ys : list A) f :
  Permutation xs ys -> choice_sum xs f = choice_sum ys f.
Proof. unfold choice_sum. induction 1; cbn [fold_right] in *; lia. Qed.

Local Lemma choice_sum_map {A B} (f : A -> B) xs test :
  choice_sum (map f xs) test = choice_sum xs (fun x => test (f x)).
Proof. unfold choice_sum. induction xs; cbn [map fold_right]; congruence. Qed.

Local Lemma choice_sum_flat_map {A B} (f : A -> list B) xs test :
  choice_sum (flat_map f xs) test = choice_sum xs (fun x => choice_sum (f x) test).
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [flat_map]. rewrite choice_sum_app, IH. reflexivity.
Qed.

Local Lemma choice_sum_factor {A} (xs : list A) test k :
  choice_sum xs (fun x => k * test x) = k * choice_sum xs test.
Proof. unfold choice_sum. induction xs; cbn [fold_right]; [ring|rewrite IHxs; ring]. Qed.

Local Lemma choice_sum_add {A} (xs : list A) f g :
  choice_sum xs (fun x => f x + g x) = choice_sum xs f + choice_sum xs g.
Proof. unfold choice_sum. induction xs; cbn [fold_right]; lia. Qed.

Local Lemma choice_sum_swap {A B} (xs : list A) (ys : list B) f :
  choice_sum xs (fun x => choice_sum ys (f x)) =
  choice_sum ys (fun y => choice_sum xs (fun x => f x y)).
Proof.
  induction xs as [|x xs IH].
  - change (0 = choice_sum ys (fun _ => 0)).
    unfold choice_sum. induction ys; cbn [fold_right]; lia.
  - change (choice_sum ys (f x) + choice_sum xs (fun y => choice_sum ys (f y)) =
      choice_sum ys (fun y => f x y + choice_sum xs (fun b => f b y))).
    now rewrite choice_sum_add, IH.
Qed.

Local Definition face_sign (negative : bool) : Z := if negative then -1 else 1.

Local Definition signed_sum {A} (faces : list (bool * A)) (test : A -> Z) :=
  choice_sum faces (fun '(s,x) => face_sign s * test x).

Local Lemma signed_sum_choice_swap {A B} (faces : list (bool * A)) (xs : list B) test :
  signed_sum faces (fun a => choice_sum xs (test a)) =
  choice_sum xs (fun x => signed_sum faces (fun a => test a x)).
Proof.
  unfold signed_sum.
  transitivity (choice_sum faces
    (fun '(s,a) => choice_sum xs (fun x => face_sign s * test a x))).
  - apply choice_sum_agree. intros [s a] _. symmetry. apply choice_sum_factor.
  - rewrite choice_sum_swap. apply choice_sum_agree. now intros [s a] _.
Qed.

Local Lemma signed_sum_shift q f faces test :
  signed_sum (shift_faces q f faces) test =
    face_sign q * signed_sum faces (fun F => test (f F)).
Proof.
  unfold signed_sum, shift_faces. rewrite choice_sum_map, <- choice_sum_factor.
  apply choice_sum_agree. intros [s F] _. destruct q, s; cbn [xorb face_sign]; ring.
Qed.

Local Definition signed_packet {A} (faces : list (bool * A)) : chain A :=
  map (fun '(s,x) => (x, face_sign s)) faces.

Local Lemma evaluate_signed_packet {A} (faces : list (bool * A)) test :
  evaluate (signed_packet faces) test = signed_sum faces test.
Proof.
  induction faces as [|[s x] faces IH]; [reflexivity|].
  change (face_sign s * test x + evaluate (signed_packet faces) test =
    face_sign s * test x + signed_sum faces test).
  now rewrite IH.
Qed.

Local Lemma evaluate_positive_choices {A} (xs : list A) test :
  evaluate (positive_chain xs) test = choice_sum xs test.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  rewrite evaluate_positive_cons, IH. reflexivity.
Qed.

Local Lemma evaluate_chain_boundary_choices E z test :
  evaluate (chain_boundary E z) test =
    choice_sum z (fun H => signed_sum (boundary E H) test).
Proof.
  unfold chain_boundary. induction z as [|H z IH]; [reflexivity|].
  cbn [flat_map]. rewrite evaluate_app, IH.
  change (evaluate (signed_packet (boundary E H)) test +
    choice_sum z (fun H => signed_sum (boundary E H) test) =
    signed_sum (boundary E H) test + choice_sum z (fun H => signed_sum (boundary E H) test)).
  now rewrite evaluate_signed_packet.
Qed.

Local Lemma evaluate_extend_packet_choices {A B} (faces : list (bool * A)) (v : A -> list B) test :
  evaluate (extend (fun x => positive_chain (v x)) (signed_packet faces)) test =
    signed_sum faces (fun x => choice_sum (v x) test).
Proof.
  rewrite evaluate_extend, evaluate_signed_packet. unfold signed_sum.
  apply choice_sum_agree. intros [s x] _. now rewrite evaluate_positive_choices.
Qed.

Local Definition image_arguments v (Gs : list gcell) :=
  cartesian_choices (map (image v) Gs).

Local Lemma choice_degrees D E v Gs Ks :
  (forall G, In G Gs -> forall K, In K (image v G) -> degree E K = degree D G) ->
  In Ks (image_arguments v Gs) ->
  forall i, sum (degree E) (firstn i Ks) = sum (degree D) (firstn i Gs).
Proof.
  intros degrees chosen. unfold image_arguments in chosen.
  apply cartesian_choice_member in chosen. revert Ks chosen degrees.
  induction Gs as [|G Gs IH]; intros Ks chosen degrees i.
  - inversion chosen. now destruct i.
  - inversion chosen as [|row K rows rest chosen_K chosen_rest]; subst.
    destruct i as [|i]; [reflexivity|].
    change (degree E K + sum (degree E) (firstn i rest) =
      degree D G + sum (degree D) (firstn i Gs))%nat.
    rewrite (degrees G ltac:(now left) K chosen_K).
    rewrite (IH rest chosen_rest); [reflexivity|].
    intros P inside J selected. exact (degrees P (or_intror inside) J selected).
Qed.

Definition local_name_image_boundary D E v c : Prop :=
  chain_eq (chain_boundary E (v c))
    (extend (fun n => positive_chain (v n)) (map (fun '(s,n) => (n, if (s : bool) then -1 else 1))
      (name_boundary D c))).

Local Lemma local_name_image_sum D E v c :
  local_name_image_boundary D E v c ->
  forall test,
  choice_sum (v c) (fun H => signed_sum (boundary E H) test) =
    signed_sum (name_boundary D c) (fun n => choice_sum (v n) test).
Proof.
  intros local test. specialize (local test).
  change (evaluate (chain_boundary E (v c)) test =
    evaluate (extend (fun n => positive_chain (v n)) (signed_packet (name_boundary D c))) test)
    in local.
  now rewrite evaluate_chain_boundary_choices, evaluate_extend_packet_choices in local.
Qed.

Local Lemma child_image_sum D E v G :
  image_generator_boundary D E v G ->
  forall test,
  choice_sum (image v G) (fun K => signed_sum (boundary E K) test) =
    signed_sum (boundary D G) (fun F => choice_sum (image v F) test).
Proof.
  intros commutes test. specialize (commutes test). unfold extend_image in commutes.
  change (evaluate (chain_boundary E (image v G)) test =
    evaluate (extend (fun F => positive_chain (image v F)) (signed_packet (boundary D G))) test)
    in commutes.
  now rewrite evaluate_chain_boundary_choices, evaluate_extend_packet_choices in commutes.
Qed.

Local Lemma signed_sum_app {A} (a b : list (bool * A)) test :
  signed_sum (a ++ b) test = signed_sum a test + signed_sum b test.
Proof. unfold signed_sum. apply choice_sum_app. Qed.

Local Lemma signed_sum_flat_map {A B} (f : A -> list (bool * B)) xs test :
  signed_sum (flat_map f xs) test = choice_sum xs (fun x => signed_sum (f x) test).
Proof. unfold signed_sum. apply choice_sum_flat_map. Qed.

Local Lemma image_node_sum v c Gs test :
  choice_sum (image v (GN c Gs)) test =
    choice_sum (v c) (fun H => choice_sum (image_arguments v Gs)
      (fun Ks => test (fst (graft H Ks)))).
Proof.
  change (image v (GN c Gs)) with
    (flat_map (fun H => map (fun Ks => fst (graft H Ks)) (image_arguments v Gs)) (v c)).
  rewrite choice_sum_flat_map. apply choice_sum_agree. intros H _. now rewrite choice_sum_map.
Qed.

Local Lemma image_node_slot_sum v c pre F post test :
  choice_sum (image v (GN c (pre ++ F :: post))) test =
    choice_sum (v c) (fun H =>
      choice_sum (image_arguments v pre) (fun l =>
        choice_sum (image_arguments v post) (fun r =>
          choice_sum (image v F) (fun K => test (fst (graft H (l ++ K :: r))))))).
Proof.
  rewrite image_node_sum. apply choice_sum_agree. intros H _.
  unfold image_arguments at 1. rewrite map_app, cartesian_choices_app, choice_sum_flat_map.
  apply choice_sum_agree. intros l _.
  change (cartesian_choices (map (image v) (F :: post))) with
    (flat_map (fun K => map (cons K) (image_arguments v post)) (image v F)).
  rewrite choice_sum_map, choice_sum_flat_map.
  rewrite (choice_sum_swap (image_arguments v post) (image v F)).
  apply choice_sum_agree. intros K _. now rewrite choice_sum_map.
Qed.

Local Lemma image_host_faces_sum D E v c Gs test :
  (forall G, In G Gs -> forall K, In K (image v G) -> degree E K = degree D G) ->
  local_name_image_boundary D E v c ->
  choice_sum (v c) (fun H => choice_sum (image_arguments v Gs) (fun Ks =>
    signed_sum (shift_faces (Nat.odd (sum (degree E)
      (firstn (gap_of (view (D c))) Ks))) (fun F => fst (graft F Ks)) (boundary E H)) test)) =
  signed_sum (local_boundary D c Gs) (fun F => choice_sum (image v F) test).
Proof.
  intros degrees local.
  set (h := gap_of (view (D c))).
  set (q := Nat.odd (sum (degree D) (firstn h Gs))).
  rewrite (choice_sum_swap (v c) (image_arguments v Gs)).
  assert (source : signed_sum (local_boundary D c Gs) (fun F => choice_sum (image v F) test) =
    face_sign q * signed_sum (name_boundary D c)
      (fun n => choice_sum (image v (GN n Gs)) test)).
  { unfold signed_sum, local_boundary. fold h q.
    rewrite choice_sum_map, <- choice_sum_factor. apply choice_sum_agree.
    intros [s n] _. destruct q,s; cbn [xorb face_sign]; ring. }
  rewrite source.
  assert (expand : signed_sum (name_boundary D c) (fun n => choice_sum (image v (GN n Gs)) test) =
    choice_sum (image_arguments v Gs) (fun Ks =>
      signed_sum (name_boundary D c) (fun n => choice_sum (v n)
        (fun F => test (fst (graft F Ks)))))).
  { unfold signed_sum at 1. transitivity (signed_sum (name_boundary D c)
      (fun n => choice_sum (image_arguments v Gs) (fun Ks => choice_sum (v n)
        (fun F => test (fst (graft F Ks)))))).
    - unfold signed_sum. apply choice_sum_agree. intros [s n] _.
      rewrite image_node_sum, (choice_sum_swap (v n) (image_arguments v Gs)).
      reflexivity.
    - apply signed_sum_choice_swap. }
  rewrite expand, <- choice_sum_factor.
  apply choice_sum_agree. intros Ks selected.
  transitivity (choice_sum (v c) (fun H =>
    face_sign q * signed_sum (boundary E H) (fun F => test (fst (graft F Ks))))).
  - apply choice_sum_agree. intros H _. rewrite signed_sum_shift.
    now rewrite (choice_degrees D E v Gs Ks degrees selected h).
  - now rewrite choice_sum_factor, (local_name_image_sum D E v c local).
Qed.

Local Lemma image_source_child_sum D v c pre G post test :
  signed_sum (embedded_boundary D c (pre,G,post)) (fun F => choice_sum (image v F) test) =
    choice_sum (v c) (fun H =>
      choice_sum (image_arguments v pre) (fun l =>
        choice_sum (image_arguments v post) (fun r =>
          face_sign (Nat.odd (child_prefix_degree D c pre)) *
          signed_sum (boundary D G) (fun F => choice_sum (image v F)
            (fun K => test (fst (graft H (l ++ K :: r)))))))).
Proof.
  rewrite child_faces_shift, signed_sum_shift.
  set (k := face_sign (Nat.odd (child_prefix_degree D c pre))).
  assert (expand : signed_sum (boundary D G)
      (fun F => choice_sum (image v (GN c (pre ++ F :: post))) test) =
    choice_sum (v c) (fun H =>
      choice_sum (image_arguments v pre) (fun l =>
        choice_sum (image_arguments v post) (fun r =>
          signed_sum (boundary D G) (fun F => choice_sum (image v F)
            (fun K => test (fst (graft H (l ++ K :: r))))))))).
  { transitivity (signed_sum (boundary D G) (fun F =>
      choice_sum (v c) (fun H =>
        choice_sum (image_arguments v pre) (fun l =>
          choice_sum (image_arguments v post) (fun r =>
            choice_sum (image v F) (fun K => test (fst (graft H (l ++ K :: r))))))))).
    - unfold signed_sum. apply choice_sum_agree. intros [s F] _. now rewrite image_node_slot_sum.
    - rewrite signed_sum_choice_swap. apply choice_sum_agree. intros H _.
      rewrite signed_sum_choice_swap. apply choice_sum_agree. intros l _.
      apply signed_sum_choice_swap. }
  rewrite expand, <- choice_sum_factor. apply choice_sum_agree. intros H _.
  rewrite <- choice_sum_factor. apply choice_sum_agree. intros l _.
  now rewrite choice_sum_factor.
Qed.

Local Lemma image_grafted_child_sum D E v c pre G post test :
  (forall H, In H (v c) -> degree E H = levels (D c)) ->
  (forall P, In P pre -> forall K, In K (image v P) -> degree E K = degree D P) ->
  image_generator_boundary D E v G ->
  choice_sum (v c) (fun H =>
    choice_sum (cartesian_slot_choices (map (image v) pre, image v G, map (image v) post))
      (fun slot => signed_sum (grafted_argument_faces E H (gap_of (view (D c))) 0 slot) test)) =
  signed_sum (embedded_boundary D c (pre,G,post)) (fun F => choice_sum (image v F) test).
Proof.
  intros host_degree degrees commutes.
  rewrite image_source_child_sum.
  apply choice_sum_agree. intros H host_seen.
  unfold cartesian_slot_choices. rewrite choice_sum_flat_map.
  fold (image_arguments v pre) (image_arguments v post).
  apply choice_sum_agree. intros l left_seen.
  rewrite choice_sum_flat_map. apply choice_sum_agree. intros r _.
  rewrite choice_sum_map.
  assert (width : length l = length pre).
  { unfold image_arguments in left_seen. apply cartesian_choice_length in left_seen.
    now rewrite length_map in left_seen. }
  pose proof (choice_degrees D E v pre l degrees left_seen (length pre)) as prefix_degree.
  rewrite !firstn_all2 in prefix_degree by lia.
  transitivity (choice_sum (image v G) (fun K =>
    face_sign (Nat.odd (child_prefix_degree D c pre)) *
      signed_sum (boundary E K) (fun F => test (fst (graft H (l ++ F :: r)))))).
  - apply choice_sum_agree. intros K _. cbn [grafted_argument_faces Nat.add].
    rewrite signed_sum_shift, width, prefix_degree, (host_degree H host_seen).
    unfold child_prefix_degree.
    now rewrite Nat.add_comm.
  - now rewrite choice_sum_factor, (child_image_sum D E v G commutes).
Qed.

Local Lemma image_argument_faces_sum D E v c Gs test :
  (forall H, In H (v c) -> degree E H = levels (D c)) ->
  (forall G, In G Gs -> forall K, In K (image v G) -> degree E K = degree D G) ->
  (forall G, In G Gs -> image_generator_boundary D E v G) ->
  choice_sum (v c) (fun H => choice_sum (image_arguments v Gs) (fun Ks =>
    signed_sum (flat_map (grafted_argument_faces E H (gap_of (view (D c))) 0) (list_slots Ks)) test)) =
  signed_sum (flat_map (embedded_boundary D c) (list_slots Gs)) (fun F => choice_sum (image v F) test).
Proof.
  intros host_degree degrees commutes.
  rewrite signed_sum_flat_map.
  transitivity (choice_sum (v c) (fun H =>
    choice_sum (list_slots Gs) (fun '(pre,G,post) =>
      choice_sum (cartesian_slot_choices (map (image v) pre,image v G,map (image v) post))
        (fun slot => signed_sum (grafted_argument_faces E H (gap_of (view (D c))) 0 slot) test)))).
  - apply choice_sum_agree. intros H _.
    transitivity (choice_sum (flat_map list_slots (image_arguments v Gs))
      (fun slot => signed_sum (grafted_argument_faces E H (gap_of (view (D c))) 0 slot) test)).
    + rewrite choice_sum_flat_map. apply choice_sum_agree. intros Ks _. apply signed_sum_flat_map.
    + unfold image_arguments.
      rewrite (choice_sum_permutation _ _ _ (cartesian_choices_slots (map (image v) Gs))).
      rewrite list_slots_map, flat_map_mapped, choice_sum_flat_map.
      apply choice_sum_agree. now intros [[pre G] post].
  - rewrite (choice_sum_swap (v c) (list_slots Gs)).
    apply choice_sum_agree. intros [[pre G] post] occurrence.
    pose proof (list_slot_shape Gs pre G post occurrence) as shape. subst Gs.
    apply image_grafted_child_sum; [exact host_degree| |].
    + intros P in_pre. apply degrees, in_or_app. now left.
    + apply commutes, in_or_app. now right; left.
Qed.

Theorem image_node_boundary D E v c Gs :
  (forall H, In H (v c) ->
    length Gs = leaves H /\ degree E H = levels (D c) /\ stands E (gap_of (view (D c))) 0 H) ->
  (forall G, In G Gs -> forall K, In K (image v G) -> degree E K = degree D G) ->
  (forall G, In G Gs -> image_generator_boundary D E v G) ->
  local_name_image_boundary D E v c ->
  image_generator_boundary D E v (GN c Gs).
Proof.
  intros hosts degrees commutes local test.
  unfold extend_image.
  change (evaluate (chain_boundary E (image v (GN c Gs))) test =
    evaluate (extend (fun F => positive_chain (image v F))
      (signed_packet (boundary D (GN c Gs)))) test).
  rewrite evaluate_chain_boundary_choices, image_node_sum, evaluate_extend_packet_choices.
  rewrite boundary_node_slots, signed_sum_app.
  set (h := gap_of (view (D c))) in *.
  transitivity (choice_sum (v c) (fun H => choice_sum (image_arguments v Gs) (fun Ks =>
    signed_sum (shift_faces (Nat.odd (sum (degree E) (firstn h Ks)))
      (fun F => fst (graft F Ks)) (boundary E H)) test +
    signed_sum (flat_map (grafted_argument_faces E H h 0) (list_slots Ks)) test))).
  - apply choice_sum_agree. intros H in_host.
    destruct (hosts H in_host) as (host_width & _ & fit).
    apply choice_sum_agree. intros Ks in_args. rewrite <- signed_sum_app.
    unfold signed_sum. apply choice_sum_permutation.
    unfold image_arguments in in_args. apply cartesian_choice_length in in_args.
    rewrite length_map, host_width in in_args.
    pose proof (graft_boundary_at_gap E H Ks h 0 in_args fit) as split.
    now rewrite Nat.sub_0_r in split.
  - transitivity
      (choice_sum (v c) (fun H => choice_sum (image_arguments v Gs) (fun Ks =>
          signed_sum (shift_faces (Nat.odd (sum (degree E) (firstn h Ks)))
            (fun F => fst (graft F Ks)) (boundary E H)) test)) +
       choice_sum (v c) (fun H => choice_sum (image_arguments v Gs) (fun Ks =>
          signed_sum (flat_map (grafted_argument_faces E H h 0) (list_slots Ks)) test))).
    + rewrite <- choice_sum_add. apply choice_sum_agree. intros H _. apply choice_sum_add.
    + unfold h. rewrite (image_host_faces_sum D E v c Gs test degrees local).
      rewrite (image_argument_faces_sum D E v c Gs test); [reflexivity| |exact degrees|exact commutes].
      intros H occurs. exact (proj1 (proj2 (hosts H occurs))).
Qed.
