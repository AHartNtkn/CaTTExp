(* The positive linear extension of grafting one named slot. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import TensorTables.
From CaTTExp.Facts Require Import BoundarySlots CartesianChoices ImageAssociativity PlanarCellImage.
Import ListNotations.

Definition graft_one_slot left right H J :=
  fst (graft H (map GE left ++ J :: map GE right)).

Definition graft_slot_rows left right (host arguments : list gcell) :=
  flat_map (fun H => map (graft_one_slot left right H) arguments) host.

Local Lemma image_fixed_edges rho v names :
  (forall X, In X names -> v X = [GE (rho X)]) ->
  cartesian_choices (map (image v) (map GE names)) = [map GE (map rho names)].
Proof.
  induction names as [|X names IH]; intro names_fixed; [reflexivity|].
  change (flat_map (fun K => map (cons K)
    (cartesian_choices (map (image v) (map GE names)))) (v X) =
    [GE (rho X) :: map GE (map rho names)]).
  rewrite names_fixed by now left.
  rewrite IH by (intros Y occurs; apply names_fixed; now right). reflexivity.
Qed.

Local Lemma image_fixed_slot_choices rho v left right J :
  (forall X, In X (left ++ right) -> v X = [GE (rho X)]) ->
  cartesian_choices (map (image v) (map GE left ++ J :: map GE right)) =
    map (fun K => map GE (map rho left) ++ K :: map GE (map rho right)) (image v J).
Proof.
  intro fixed. rewrite map_app, cartesian_choices_app.
  rewrite (image_fixed_edges rho v left) by (intros X occurs; apply fixed, in_or_app; now left).
  change (map (app (map GE (map rho left))) (flat_map (fun K => map (cons K)
    (cartesian_choices (map (image v) (map GE right)))) (image v J)) ++ [] = map (fun K => map GE (map rho left) ++ K :: map GE (map rho right)) (image v J)).
  rewrite (image_fixed_edges rho v right) by (intros X occurs; apply fixed, in_or_app; now right).
  rewrite app_nil_r. induction (image v J) as [|K choices IH]; [reflexivity|].
  cbn [flat_map]. rewrite map_app, IH. reflexivity.
Qed.

Lemma image_graft_one_slot rho v left right H J :
  image_arity v H ->
  leaves H = length left + S (length right) ->
  (forall X, In X (left ++ right) -> v X = [GE (rho X)]) ->
  Permutation (image v (graft_one_slot left right H J))
    (graft_slot_rows (map rho left) (map rho right) (image v H) (image v J)).
Proof.
  intros arity width fixed.
  pose proof (image_graft v H (map GE left ++ J :: map GE right) arity) as graft.
  assert (arity_args : length (map GE left ++ J :: map GE right) = leaves H).
  { rewrite width, length_app. cbn [length]. now rewrite !length_map. }
  specialize (graft arity_args).
  unfold ImageAssociativity.plug_choices, ImageAssociativity.image_args in graft.
  rewrite (image_fixed_slot_choices rho v left right J fixed) in graft.
  unfold graft_slot_rows, graft_one_slot. etransitivity; [exact graft|].
  apply Permutation_refl'.
  apply flat_map_ext. intro G. now rewrite map_map.
Qed.

Lemma graft_slot_rows_respects left right H H' J J' :
  Permutation H H' -> Permutation J J' ->
  Permutation (graft_slot_rows left right H J) (graft_slot_rows left right H' J').
Proof.
  intros hosts inserts. unfold graft_slot_rows.
  transitivity (flat_map (fun G => map (graft_one_slot left right G) J) H').
  - now apply Permutation_flat_map.
  - apply ImageAssociativity.flat_map_perm_in. intros G _. now apply Permutation_map.
Qed.

Theorem image_graft_slot_rows rho v left right hosts inserts :
  Forall (fun H => image_arity v H /\ leaves H = length left + S (length right)) hosts ->
  (forall X, In X (left ++ right) -> v X = [GE (rho X)]) ->
  Permutation (flat_map (image v) (graft_slot_rows left right hosts inserts))
    (graft_slot_rows (map rho left) (map rho right) (flat_map (image v) hosts)
      (flat_map (image v) inserts)).
Proof.
  intros formed fixed. induction formed as [|H hosts [arity width] _ IH]; [reflexivity|].
  unfold graft_slot_rows in *. cbn [flat_map].
  rewrite !flat_map_app. apply Permutation_app; [|exact IH].
  rewrite flat_map_mapped.
  transitivity (flat_map (fun J =>
    graft_slot_rows (map rho left) (map rho right) (image v H) (image v J)) inserts).
  - apply ImageAssociativity.flat_map_perm_in. intros J _. now apply image_graft_one_slot.
  - unfold graft_slot_rows. etransitivity; [apply CartesianChoices.flat_map_swap_choices|].
    apply Permutation_refl', flat_map_ext. intros G. clear IH. induction inserts as [|J inserts IH']; [reflexivity|].
    cbn [flat_map]. now rewrite map_app, IH'.
Qed.

Theorem image_graft_slot_rows_respects rho v left right hosts inserts hosts' inserts' :
  Forall (fun H => image_arity v H /\ leaves H = length left + S (length right)) hosts ->
  (forall X, In X (left ++ right) -> v X = [GE (rho X)]) ->
  Permutation hosts' (flat_map (image v) hosts) ->
  Permutation inserts' (flat_map (image v) inserts) ->
  Permutation (graft_slot_rows (map rho left) (map rho right) hosts' inserts')
    (flat_map (image v) (graft_slot_rows left right hosts inserts)).
Proof.
  intros arity fixed host_image insert_image.
  transitivity (graft_slot_rows (map rho left) (map rho right)
    (flat_map (image v) hosts) (flat_map (image v) inserts)); [now apply graft_slot_rows_respects|].
  symmetry. now apply image_graft_slot_rows.
Qed.

(* The diagonal uses the same Koszul side as the Steiner tensor table. *)
Definition graft_slot_diagonal left right
    (host inserted : nat -> bool -> list gcell) i side :=
  flat_map (fun j => graft_slot_rows left right (host j side)
    (inserted (i - j)%nat (tensor_side j side))) (seq 0 (S i)).

Theorem image_graft_slot_diagonal rho v left right host inserted host' inserted' i side :
  (forall j s, Forall (fun H => image_arity v H /\ leaves H = length left + S (length right))
    (host j s)) ->
  (forall X, In X (left ++ right) -> v X = [GE (rho X)]) ->
  (forall j s, Permutation (host' j s) (flat_map (image v) (host j s))) ->
  (forall j s, Permutation (inserted' j s) (flat_map (image v) (inserted j s))) ->
  Permutation (graft_slot_diagonal (map rho left) (map rho right) host' inserted' i side)
    (flat_map (image v) (graft_slot_diagonal left right host inserted i side)).
Proof.
  intros arities fixed maps_host maps_inserted.
  unfold graft_slot_diagonal.
  rewrite flat_map_flat_map_choices.
  apply ImageAssociativity.flat_map_perm_in. intros j _.
  now apply image_graft_slot_rows_respects.
Qed.

Definition graft_slot_diagonal_insert_first left right
    (host inserted : nat -> bool -> list gcell) i side :=
  flat_map (fun j => graft_slot_rows left right
    (host (i - j)%nat (tensor_side j side)) (inserted j side)) (seq 0 (S i)).

Theorem image_graft_slot_diagonal_insert_first rho v left right host inserted host' inserted' i side :
  (forall j s, Forall (fun H => image_arity v H /\ leaves H = length left + S (length right))
    (host j s)) ->
  (forall X, In X (left ++ right) -> v X = [GE (rho X)]) ->
  (forall j s, Permutation (host' j s) (flat_map (image v) (host j s))) ->
  (forall j s, Permutation (inserted' j s) (flat_map (image v) (inserted j s))) ->
  Permutation (graft_slot_diagonal_insert_first (map rho left) (map rho right) host' inserted' i side)
    (flat_map (image v) (graft_slot_diagonal_insert_first left right host inserted i side)).
Proof.
  intros arities fixed maps_host maps_inserted.
  unfold graft_slot_diagonal_insert_first.
  rewrite flat_map_flat_map_choices.
  apply ImageAssociativity.flat_map_perm_in. intros j _.
  now apply image_graft_slot_rows_respects.
Qed.
