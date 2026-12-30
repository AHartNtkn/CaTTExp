(* Arity conditions for composing images of generators. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundarySlots CartesianChoices CoherenceDomain KernelPieces GraftAssociativity GraftBoundary GraftedBoundaryParts
  PlanarCellImage.
Import ListNotations.

Inductive image_arity (v : nat -> list gcell) : gcell -> Prop :=
| image_arity_edge X Y : v X = [GE Y] -> image_arity v (GE X)
| image_arity_node c Gs :
    Forall (fun H => leaves H = length Gs) (v c) ->
    Forall (image_arity v) Gs ->
    image_arity v (GN c Gs).

Local Definition image_args v Gs := cartesian_choices (map (image v) Gs).

Local Lemma image_args_leaf_count v Gs Ks :
  Forall (fun G => Forall (fun K => leaves K = leaves G) (image v G)) Gs ->
  In Ks (image_args v Gs) ->
  sum leaves Ks = sum leaves Gs.
Proof.
  intros leaves_match choices. unfold image_args in choices.
  apply cartesian_choice_member in choices.
  revert Ks choices. induction leaves_match as [|G Gs head _ tail]; intros Ks choices.
  - inversion choices. reflexivity.
  - inversion choices as [|choices_G K choices_Gs Ks' chosen_K chosen_Ks]; subst.
    change (leaves K + sum leaves Ks' = leaves G + sum leaves Gs).
    rewrite (proj1 (Forall_forall _ _) head K chosen_K).
    now rewrite (tail Ks' chosen_Ks).
Qed.

Theorem image_leaf_count v G :
  image_arity v G -> Forall (fun H => leaves H = leaves G) (image v G).
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; intros arity.
  - inversion arity as [X' Y val|]; subst. cbn [image]. rewrite val. repeat constructor.
  - inversion arity as [|c' Gs' host_width argument_width]; subst.
    assert (argument_leaves : Forall (fun G => Forall (fun K => leaves K = leaves G) (image v G)) Gs).
    { apply Forall_forall. intros G inside. apply (proj1 (Forall_forall _ _) IH G inside).
      exact (proj1 (Forall_forall _ _) argument_width G inside). }
    cbn [image]. fold (image_args v Gs).
    apply Forall_forall. intros H inside.
    apply in_flat_map in inside as (J & chosen_J & filled).
    apply in_map_iff in filled as (Ks & <- & chosen_Ks).
    assert (arity_J : length Ks = leaves J).
    { rewrite (proj1 (Forall_forall _ _) host_width J chosen_J).
      pose proof (cartesian_choice_length _ _ chosen_Ks) as width. now rewrite length_map in width. }
    rewrite graft_result_leaf_count by exact arity_J.
    exact (image_args_leaf_count v Gs Ks argument_leaves chosen_Ks).
Qed.

Lemma piece_has_image_arity D xs E ys rho v :
  generator_image_assignment D xs E ys rho v ->
  (forall G ins out, piece D xs G ins out -> image_arity v G) /\
  (forall Gs ins outs, pieces D xs Gs ins outs -> Forall (image_arity v) Gs).
Proof.
  intros assignment.
  assert (pieces_length : forall Gs ins Xs, pieces D xs Gs ins Xs -> length Xs = length Gs).
  { induction 1; [reflexivity|now cbn [length]; f_equal]. }
  apply piece_pieces_ind.
  - intros X known object.
    destruct (generator_object_image D xs E ys rho v assignment X known object)
      as (_ & _ & val). now apply image_arity_edge with (Y := rho X).
  - intros c Xs out Gs ins declared output base directed formed well_arity.
    apply image_arity_node; [|exact well_arity].
    eapply Forall_impl; [|exact (generator_chain_image D xs E ys rho v assignment c Xs out declared base directed)].
    intros H (piece_H & _ & _).
    rewrite ((proj1 (PlanarCellImage.piece_leaf_count E ys)) _ _ _ piece_H), length_map.
    now apply (pieces_length Gs ins Xs).
  - constructor.
  - intros. now constructor.
Qed.

Local Definition pair_choices {A B} (xs : list A) (ys : list B) :=
  flat_map (fun x => map (fun y => (x,y)) ys) xs.

Local Lemma cartesian_pairs {A B} (rows : list (list A * list B)) :
  Permutation
    (cartesian_choices (map (fun row => pair_choices (fst row) (snd row)) rows))
    (flat_map (fun xs => map (combine xs) (cartesian_choices (map snd rows)))
      (cartesian_choices (map fst rows))).
Proof.
  induction rows as [|[as_ bs_] rows IH]; [reflexivity|].
  set (a_choices := cartesian_choices (map fst rows)).
  set (b_choices := cartesian_choices (map snd rows)).
  set (pairs := fun (x : A) (y : B) (xs : list A) => map (fun ys => (x,y) :: combine xs ys) b_choices).
  transitivity (flat_map (fun p => map (cons p)
    (flat_map (fun xs => map (combine xs) b_choices) a_choices)) (pair_choices as_ bs_)).
  { cbn [map fst snd cartesian_choices fold_right]. fold a_choices b_choices.
    apply CartesianChoices.flat_map_permute_choices. intros p.
    now apply Permutation_map. }
  transitivity (flat_map (fun x => flat_map (fun y => flat_map (pairs x y) a_choices) bs_) as_).
  { unfold pair_choices. rewrite flat_map_flat_map_choices.
    apply Permutation_refl', flat_map_ext. intros x.
    rewrite flat_map_mapped.
    apply flat_map_ext. intros y. unfold pairs. rewrite map_flat_map_choices.
    apply flat_map_ext. intro xs. now rewrite map_map. }
  transitivity (flat_map (fun x => flat_map (fun xs => flat_map (fun y => pairs x y xs) bs_) a_choices) as_).
  { apply CartesianChoices.flat_map_permute_choices. intros x.
    apply CartesianChoices.flat_map_swap_choices. }
  cbn [map fst snd cartesian_choices fold_right]. fold a_choices b_choices.
  rewrite flat_map_flat_map_choices.
  apply Permutation_refl', flat_map_ext. intros x.
  rewrite flat_map_mapped. apply flat_map_ext. intros xs.
  unfold pairs. rewrite map_flat_map_choices.
  apply flat_map_ext. intro y. now rewrite map_map.
Qed.

Local Lemma cartesian_chunks {A B} (f : A -> list B) chunks :
  cartesian_choices (map f (concat chunks)) =
  map (@concat B) (cartesian_choices (map (fun chunk => cartesian_choices (map f chunk)) chunks)).
Proof.
  induction chunks as [|chunk chunks IH]; [reflexivity|].
  cbn [concat map]. rewrite map_app, cartesian_choices_app, IH.
  change (flat_map (fun l => map (app l)
      (map (@concat B) (cartesian_choices (map (fun chunk => cartesian_choices (map f chunk)) chunks))))
      (cartesian_choices (map f chunk)) =
    map (@concat B) (flat_map (fun l => map (cons l)
      (cartesian_choices (map (fun chunk => cartesian_choices (map f chunk)) chunks)))
      (cartesian_choices (map f chunk)))).
  rewrite map_flat_map_choices. apply flat_map_ext. intros l.
  now rewrite !map_map.
Qed.

Local Definition plug_pair (p : gcell * list gcell) := fst (graft (fst p) (snd p)).

Local Lemma graft_forest_chunks Hs Kss :
  Forall2 (fun H Ks => leaves H = length Ks) Hs Kss ->
  forall rest, graft_forest Hs (concat Kss ++ rest) =
    (map plug_pair (combine Hs Kss),rest).
Proof.
  induction 1 as [|H Ks Hs Kss width _ IH]; intros rest; [reflexivity|].
  destruct (filled_graft_all (fun _ => star) H Ks (eq_sym width)) as (G & plugged & _).
  assert (plug : plug_pair (H,Ks) = G).
  { unfold plug_pair. cbn [fst snd]. specialize (plugged []).
    rewrite app_nil_r in plugged. now rewrite plugged. }
  cbn [concat combine map]. rewrite <- app_assoc.
  cbn [graft_forest]. now rewrite plugged, IH, plug.
Qed.

Local Lemma marked_argument_arities w Ts Hs Kss :
  Forall (fun T => image_arity w (graft_host T)) Ts ->
  In Hs (image_args w (map graft_host Ts)) ->
  In Kss (cartesian_choices (map (fun T => image_args w (graft_args T)) Ts)) ->
  Forall2 (fun H Ks => leaves H = length Ks) Hs Kss.
Proof.
  unfold image_args at 1. rewrite map_map.
  intros formed heads arguments.
  apply cartesian_choice_member in heads, arguments.
  revert Hs Kss heads arguments.
  induction formed as [|T Ts arity _ IH]; intros Hs Kss heads arguments.
  - inversion heads; inversion arguments. constructor.
  - inversion heads as [|? H ? tail_H chosen_H chosen_tail_H]; subst.
    inversion arguments as [|? Ks ? tail_Ks chosen_Ks chosen_tail_Ks]; subst.
    constructor; [|now apply IH].
    rewrite (proj1 (Forall_forall _ _) (image_leaf_count w (graft_host T) arity) H chosen_H).
    pose proof (cartesian_choice_length _ _ chosen_Ks) as width.
    rewrite length_map, graft_args_length in width. now symmetry.
Qed.

Local Definition plug_choices w H Ks :=
  flat_map (fun J => map (fun Js => fst (graft J Js)) (image_args w Ks)) (image w H).

Local Lemma cartesian_choices_map {A B} (f : A -> B) rows :
  cartesian_choices (map (map f) rows) = map (map f) (cartesian_choices rows).
Proof.
  induction rows as [|row rows IH]; [reflexivity|].
  change (flat_map (fun x => map (cons x) (cartesian_choices (map (map f) rows))) (map f row) =
    map (map f) (flat_map (fun x => map (cons x) (cartesian_choices rows)) row)).
  rewrite IH, flat_map_mapped, map_flat_map_choices.
  apply flat_map_ext. intros x. rewrite !map_map. reflexivity.
Qed.

Local Lemma cartesian_choices_permrows {A} (rows rows' : list (list A)) :
  Forall2 (@Permutation A) rows rows' ->
  Permutation (cartesian_choices rows) (cartesian_choices rows').
Proof.
  induction 1 as [|row row' rows rows' head _ tail]; [reflexivity|].
  cbn [cartesian_choices fold_right].
  etransitivity.
  - apply Permutation_flat_map, head.
  - apply CartesianChoices.flat_map_permute_choices. intros. now apply Permutation_map.
Qed.

Local Lemma marked_children_choices w Ts :
  Forall (fun T => Permutation (image w (graft_result T))
    (plug_choices w (graft_host T) (graft_args T))) Ts ->
  Permutation (image_args w (map graft_result Ts))
    (map (map plug_pair)
      (flat_map (fun Hs => map (combine Hs)
        (cartesian_choices (map (fun T => image_args w (graft_args T)) Ts)))
        (image_args w (map graft_host Ts)))).
Proof.
  intros comparisons. unfold image_args at 1. rewrite map_map.
  transitivity (cartesian_choices (map (fun T => plug_choices w (graft_host T) (graft_args T)) Ts)).
  { apply cartesian_choices_permrows. induction comparisons; [constructor|now constructor]. }
  set (rows := map (fun T => (image w (graft_host T),image_args w (graft_args T))) Ts).
  replace (map (fun T => plug_choices w (graft_host T) (graft_args T)) Ts)
    with (map (map plug_pair) (map (fun row => pair_choices (fst row) (snd row)) rows)).
  - rewrite cartesian_choices_map. apply Permutation_map.
    unfold image_args. rewrite map_map.
    pose proof (cartesian_pairs rows) as pairs.
    assert (heads : map fst rows = map (fun T => image w (graft_host T)) Ts)
      by (unfold rows; now rewrite map_map).
    assert (arguments : map snd rows = map (fun T => image_args w (graft_args T)) Ts)
      by (unfold rows; now rewrite map_map).
    now rewrite heads, arguments in pairs.
  - unfold rows. rewrite !map_map. apply map_ext. intro T.
    unfold plug_choices, pair_choices. rewrite map_flat_map_choices.
    apply flat_map_ext. intros J. now rewrite map_map.
Qed.

Local Lemma flat_map_perm_in {A B} (f g : A -> list B) xs :
  (forall a, In a xs -> Permutation (f a) (g a)) ->
  Permutation (flat_map f xs) (flat_map g xs).
Proof.
  intros pointwise. induction xs as [|a xs IH]; [reflexivity|].
  cbn [flat_map]. apply Permutation_app.
  - apply pointwise. now left.
  - apply IH. intros b inside. apply pointwise. now right.
Qed.

Local Lemma graft_argument_choices w Ts :
  image_args w (graft_forest_args Ts) =
  map (@concat gcell)
    (cartesian_choices (map (fun T => image_args w (graft_args T)) Ts)).
Proof.
  unfold image_args, graft_forest_args.
  now rewrite cartesian_chunks, map_map.
Qed.

Local Lemma image_marked_graft w T :
  image_arity w (graft_host T) ->
  Permutation (image w (graft_result T)) (plug_choices w (graft_host T) (graft_args T)).
Proof.
  induction T as [X K|c Ts IH] using grafted_tree_ind_nested; intros arity.
  - inversion arity as [X' Y value|]; subst.
    change (Permutation (image w K)
      (flat_map (fun J => map (fun Js => fst (graft J Js)) (image_args w [K])) (w X))).
    rewrite value.
    change (Permutation (image w K)
      (map (fun Ks => fst (graft (GE Y) Ks))
        (flat_map (fun J => [[J]]) (image w K)) ++ [])).
    remember (image w K) as choices eqn:chosen. clear chosen.
    rewrite app_nil_r, map_flat_map_choices.
    apply Permutation_refl'.
    induction choices as [|P rest IH_rest]; [reflexivity|].
    change (P :: rest = P :: flat_map (fun J => map (fun Ks => fst (graft (GE Y) Ks)) [[J]]) rest).
    now f_equal.
  - change (image_arity w (GN c (map graft_host Ts))) in arity.
    inversion arity as [|c' Gs' host_width child_arity]; subst.
    assert (child_conditions : Forall (fun T => image_arity w (graft_host T)) Ts).
    { apply Forall_forall. intros T inside.
      apply (proj1 (Forall_forall _ _) child_arity). now apply in_map. }
    assert (child_comparison : Forall (fun T =>
      Permutation (image w (graft_result T)) (plug_choices w (graft_host T) (graft_args T))) Ts).
    { apply Forall_forall. intros T inside.
      apply (proj1 (Forall_forall _ _) IH T inside).
      exact (proj1 (Forall_forall _ _) child_conditions T inside). }
    change (Permutation
      (flat_map (fun J => map (fun Hs => fst (graft J Hs)) (image_args w (map graft_result Ts))) (w c))
      (flat_map (fun L => map (fun Js => fst (graft L Js)) (image_args w (graft_forest_args Ts)))
        (flat_map (fun J => map (fun Hs => fst (graft J Hs)) (image_args w (map graft_host Ts))) (w c)))).
    rewrite flat_map_flat_map_choices. apply flat_map_perm_in. intros J in_host.
    pose proof (proj1 (Forall_forall _ _) host_width J in_host) as width_J.
    rewrite flat_map_mapped.
    set (heads := image_args w (map graft_host Ts)).
    set (chunks := cartesian_choices (map (fun T => image_args w (graft_args T)) Ts)).
    transitivity (map (fun Hs => fst (graft J Hs))
      (map (map plug_pair) (flat_map (fun Hs => map (combine Hs) chunks) heads))).
    { apply Permutation_map. now apply marked_children_choices. }
    rewrite map_map, map_flat_map_choices, graft_argument_choices. fold chunks.
    apply flat_map_perm_in. intros Hs in_heads. rewrite !map_map.
    apply Permutation_refl', map_ext_in. intros Kss in_chunks.
    pose proof (cartesian_choice_length _ _ in_heads) as width_Hs.
    rewrite !length_map in width_Hs. rewrite length_map in width_J.
    assert (arity_Hs : length Hs = leaves J) by congruence.
    pose proof (marked_argument_arities w Ts Hs Kss child_conditions in_heads in_chunks) as widths.
    pose proof (graft_associative J Hs (concat Kss) arity_Hs) as assoc.
    pose proof (graft_forest_chunks Hs Kss widths []) as grafted.
    rewrite app_nil_r in grafted. rewrite grafted, app_nil_r in assoc.
    now rewrite assoc.
Qed.

Theorem image_graft w H Ks :
  image_arity w H -> length Ks = leaves H ->
  Permutation (image w (fst (graft H Ks))) (plug_choices w H Ks).
Proof.
  intros arity width.
  destruct (grafted_tree_complete H Ks width) as (T & host & args).
  rewrite <- host in arity. rewrite <- args, <- host.
  pose proof (graft_realize T []) as assembled.
  rewrite app_nil_r in assembled. rewrite assembled.
  now apply image_marked_graft.
Qed.

Local Lemma cartesian_flat_map {A B} (f : A -> list B) rows :
  Permutation (flat_map (fun Ks => cartesian_choices (map f Ks)) (cartesian_choices rows))
              (cartesian_choices (map (flat_map f) rows)).
Proof.
  induction rows as [|row rows IH]; [reflexivity|].
  change (Permutation
    (flat_map (fun Ks => cartesian_choices (map f Ks))
      (flat_map (fun x => map (cons x) (cartesian_choices rows)) row))
    (flat_map (fun y => map (cons y) (cartesian_choices (map (flat_map f) rows))) (flat_map f row))).
  rewrite !flat_map_flat_map_choices. apply CartesianChoices.flat_map_permute_choices. intros x.
  rewrite flat_map_mapped.
  change (Permutation
    (flat_map (fun tail => flat_map (fun y => map (cons y) (cartesian_choices (map f tail))) (f x))
      (cartesian_choices rows))
    (flat_map (fun y => map (cons y) (cartesian_choices (map (flat_map f) rows))) (f x))).
  etransitivity; [apply CartesianChoices.flat_map_swap_choices|].
  apply CartesianChoices.flat_map_permute_choices. intros y.
  rewrite <- map_flat_map_choices. now apply Permutation_map.
Qed.

Definition compose_image_assignment (w v : nat -> list gcell) (x : nat) := flat_map (image w) (v x).

Theorem image_compose xs v w G :
  supported xs G -> image_arity v G ->
  (forall x, In x xs -> Forall (image_arity w) (v x)) ->
  Permutation (flat_map (image w) (image v G)) (image (compose_image_assignment w v) G).
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; intros support arity images_arity.
  - reflexivity.
  - inversion support as [|c' Gs' known children]; subst.
    inversion arity as [|c' Gs' host_width child_arity]; subst.
    set (composed := compose_image_assignment w v).
    assert (child_comparison : Forall2 (@Permutation gcell)
      (map (fun G => flat_map (image w) (image v G)) Gs) (map (image composed) Gs)).
    { clear host_width known. unfold composed.
      rewrite Forall_forall in IH, children, child_arity.
      assert (each : forall G, In G Gs ->
        Permutation (flat_map (image w) (image v G)) (image (compose_image_assignment w v) G)).
      { intros G inside. exact (IH G inside (children G inside) (child_arity G inside) images_arity). }
      clear IH children child_arity support arity. revert each.
      induction Gs as [|G Gs tail]; intros each; [constructor|].
      cbn [map]. constructor.
      - apply each. now left.
      - apply tail. intros F inside. apply each. now right. }
    change (Permutation (flat_map (image w)
      (flat_map (fun H => map (fun Ks => fst (graft H Ks)) (image_args v Gs)) (v c)))
      (flat_map (fun J => map (fun choices => fst (graft J choices)) (image_args composed Gs))
        (flat_map (image w) (v c)))).
    rewrite !flat_map_flat_map_choices. apply flat_map_perm_in. intros H in_v.
    pose proof (proj1 (Forall_forall _ _) (images_arity c known) H in_v) as arity_H.
    pose proof (proj1 (Forall_forall _ _) host_width H in_v) as width_H.
    rewrite flat_map_mapped.
    transitivity (flat_map (fun Ks => plug_choices w H Ks) (image_args v Gs)).
    { apply flat_map_perm_in. intros Ks in_args. apply image_graft; [exact arity_H|].
      pose proof (cartesian_choice_length _ _ in_args) as length_Ks.
      now rewrite length_map, <- width_H in length_Ks. }
    unfold plug_choices. etransitivity; [apply CartesianChoices.flat_map_swap_choices|].
    apply CartesianChoices.flat_map_permute_choices. intros J.
    rewrite <- map_flat_map_choices. apply Permutation_map.
    unfold image_args at 1 3.
    etransitivity; [apply cartesian_flat_map|].
    rewrite map_map. apply cartesian_choices_permrows. exact child_comparison.
Qed.

Theorem image_compose_chain xs v w z :
  Forall (fun G => supported xs G /\ image_arity v G) z ->
  (forall x, In x xs -> Forall (image_arity w) (v x)) ->
  Permutation (flat_map (image w) (flat_map (image v) z))
              (flat_map (image (compose_image_assignment w v)) z).
Proof.
  intros formed arity. rewrite flat_map_flat_map_choices.
  apply flat_map_perm_in. intros G inside.
  destruct (proj1 (Forall_forall _ _) formed G inside) as [support fits].
  exact (image_compose xs v w G support fits arity).
Qed.

Theorem image_compose_piece_chain D E F xs ys zs rho sigma v w ins out z :
  pasting D xs ->
  generator_image_assignment D xs E ys rho v ->
  generator_image_assignment E ys F zs sigma w ->
  Forall (fun G => piece D xs G ins out) z ->
  Permutation (flat_map (image w) (flat_map (image v) z))
              (flat_map (image (compose_image_assignment w v)) z).
Proof.
  intros pasted first second chain.
  apply image_compose_chain with (xs := xs).
  - eapply Forall_impl; [|exact chain]. intros G built. split.
    + exact (proj1 (pieces_supported D xs) _ _ _ built).
    + exact (proj1 (piece_has_image_arity D xs E ys rho v first) _ _ _ built).
  - intros c declared.
    destruct (pasting_lookup_classification D xs pasted c declared)
      as [object|(inputs & output & base & directed)].
    + destruct (generator_object_image D xs E ys rho v first c declared object)
        as (known & typed & value).
      destruct (generator_object_image E ys F zs sigma w second (rho c) known typed)
        as (_ & _ & next).
      rewrite value. constructor; [|constructor]. now apply image_arity_edge with (Y := sigma (rho c)).
    + eapply Forall_impl; [|exact (generator_chain_image D xs E ys rho v first
        c inputs output declared base directed)].
      intros H (built & _ & _).
      exact (proj1 (piece_has_image_arity E ys F zs sigma w second) _ _ _ built).
Qed.
