From Stdlib Require Import Arith.PeanoNat Lists.List ZArith.BinInt setoid_ring.ZArithRing.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu BasisTransport TensorComposition PlanarPieces.
Import ListNotations.

Definition tensor_basis_pair K L K' L'
    (f : dc_basis K -> dc_basis K') (g : dc_basis L -> dc_basis L')
    (p : dc_basis (tensor_complex K L)) : dc_basis (tensor_complex K' L') :=
  (f (fst p), g (snd p)).

Lemma tensor_basis_pair_map K L K' L' f g :
  basis_map K K' f -> basis_map L L' g ->
  basis_map (tensor_complex K L) (tensor_complex K' L') (tensor_basis_pair K L K' L' f g).
Proof.
  intros [df af bf] [dg ag bg]. constructor.
  - intros [a b]. change (dc_degree (f a) + dc_degree (g b) = dc_degree a + dc_degree b)%nat.
    now rewrite df, dg.
  - intros [a b]. change (dc_augmentation (f a) * dc_augmentation (g b) =
      dc_augmentation a * dc_augmentation b)%Z. now rewrite af, ag.
  - intros [a b] test.
    change (evaluate (tensor_boundary K' L' (f a, g b)) test =
      evaluate (tensor_boundary K L (a,b)) (fun p => test (f (fst p), g (snd p)))).
    rewrite !evaluate_tensor_boundary, df, bf, bg. reflexivity.
Qed.

(* A fixed vertex contributes its chosen zero basis in every output row,
   so its augmentation is one and its boundary and Koszul sign are trivial. *)
Lemma point_at_zero_basis K (a : dc_basis K) :
  dc_degree a = 0%nat -> dc_augmentation a = 1%Z ->
  basis_map point_complex K (fun _ => a).
Proof.
  intros degree aug. constructor.
  - intros []. exact degree.
  - intros []. exact aug.
  - intros [] test. rewrite (boundary_degree_zero K a degree). reflexivity.
Qed.

Inductive padding : list directed_complex -> list directed_complex -> Type :=
| padding_done : padding [] []
| padding_keep K ks ls : padding ks ls -> padding (K :: ks) (K :: ls)
| padding_relabel K L ks ls (f : dc_basis K -> dc_basis L) :
    basis_map K L f -> padding ks ls -> padding (K :: ks) (L :: ls)
| padding_fixed K ks ls (a : dc_basis K) :
    dc_degree a = 0%nat -> dc_augmentation a = 1%Z ->
    padding ks ls -> padding ks (K :: ls).

Fixpoint pad_basis ks ls (layout : padding ks ls) :
  dc_basis (tensor_product ks) -> dc_basis (tensor_product ls) :=
  match layout with
  | padding_done => fun a => a
  | padding_keep _ _ _ tail => fun a => (fst a, pad_basis _ _ tail (snd a))
  | padding_relabel _ _ _ _ f _ tail => fun a => (f (fst a), pad_basis _ _ tail (snd a))
  | padding_fixed _ _ _ a _ _ tail => fun b => (a, pad_basis _ _ tail b)
  end.

Lemma pad_basis_map ks ls (layout : padding ks ls) :
  basis_map (tensor_product ks) (tensor_product ls) (pad_basis ks ls layout).
Proof.
  induction layout as [|K ks ls layout IH|K L ks ls f preserves layout IH|K ks ls a degree aug layout IH].
  - constructor; reflexivity.
  - exact (tensor_basis_pair_map K _ K _ (fun a => a) _ ltac:(constructor; reflexivity) IH).
  - exact (tensor_basis_pair_map K _ L _ f _ preserves IH).
  - exact (basis_map_compose (tensor_product ks) (tensor_complex point_complex (tensor_product ks)) _ (fun b => (tt,b)) _
      (tensor_left_unit_inverse_basis (tensor_product ks))
      (tensor_basis_pair_map point_complex _ K _ (fun _ => a) _
        (point_at_zero_basis K a degree aug) IH)).
Qed.

(* Concatenating factor lists removes the trailing point of the left block
   and reassociates the tensor. The left block may be empty. *)
Fixpoint append_basis ks ls :
    dc_basis (tensor_complex (tensor_product ks) (tensor_product ls)) ->
    dc_basis (tensor_product (ks ++ ls)) :=
  match ks with
  | [] => snd
  | K :: rest => fun p => (fst (fst p), append_basis rest ls (snd (fst p), snd p))
  end.

Local Lemma basis_map_agree K L (f g : dc_basis K -> dc_basis L) :
  (forall a, f a = g a) -> basis_map K L f -> basis_map K L g.
Proof.
  intros same [degree aug boundary]. constructor.
  - intro a. now rewrite <- same.
  - intro a. now rewrite <- same.
  - intros a test. rewrite <- same, boundary. apply evaluate_agree.
    intros b coefficient occurs. now rewrite same.
Qed.

Lemma append_basis_map ks ls :
  basis_map (tensor_complex (tensor_product ks) (tensor_product ls))
    (tensor_product (ks ++ ls)) (append_basis ks ls).
Proof.
  induction ks as [|K ks IH].
  - apply tensor_left_unit_basis.
  - eapply basis_map_agree. 2: exact (basis_map_compose _ _ _ (tensor_associate K _ _) _
      (tensor_associate_basis K _ _)
      (tensor_basis_pair_map K _ K _ (fun a => a) _ ltac:(constructor; reflexivity) IH)).
    intros [[a b] c]. reflexivity.
Qed.

Definition slot_layout_basis left right output (layout : padding (left ++ right) output) :
    dc_basis (tensor_complex (tensor_product left) (tensor_product right)) ->
    dc_basis (tensor_product output) :=
  fun a => pad_basis _ _ layout (append_basis left right a).

Lemma slot_layout_basis_map left right output (layout : padding (left ++ right) output) :
  basis_map (tensor_complex (tensor_product left) (tensor_product right))
    (tensor_product output) (slot_layout_basis left right output layout).
Proof. exact (basis_map_compose _ _ _ (append_basis left right) _
  (append_basis_map left right) (pad_basis_map _ _ layout)). Qed.

(* The map is defined on all cells of the tensor complex. In particular it
   sends the tensor of input cells to their plugged cell. *)
Definition slot_layout_nu left right output (layout : padding (left ++ right) output) n :=
  transport_nu _ _ _ (slot_layout_basis_map left right output layout) n.

Definition slot_tensor_cells left right output (layout : padding (left ++ right) output)
    n m (x : nu (tensor_product left) n) (y : nu (tensor_product right) m) :
    nu (tensor_product output) (n + m) :=
  slot_layout_nu left right output layout (n + m) (nu_tensor _ _ n m x y).

Lemma slot_layout_nu_respects left right output layout n x y :
  nu_equal (tensor_complex (tensor_product left) (tensor_product right)) n x y ->
  nu_equal (tensor_product output) n
    (slot_layout_nu left right output layout n x)
    (slot_layout_nu left right output layout n y).
Proof. apply transport_nu_respects. Qed.

Lemma slot_layout_nu_faces left right output layout n k s
    (x : nu (tensor_complex (tensor_product left) (tensor_product right)) n) :
  table_eq (tensor_product output)
    (proj1_sig (slot_layout_nu left right output layout k (nu_face _ n k s x)))
    (face (tensor_product output) k s
      (proj1_sig (slot_layout_nu left right output layout n x))).
Proof. apply map_table_face. Qed.

Lemma slot_layout_nu_identity left right output layout n
    (x : nu (tensor_complex (tensor_product left) (tensor_product right)) n) :
  nu_equal (tensor_product output) (S n)
    (slot_layout_nu left right output layout (S n) (nu_identity _ n x))
    (nu_identity _ n (slot_layout_nu left right output layout n x)).
Proof. intros i s test. reflexivity. Qed.

Lemma slot_layout_nu_compose left right output layout n k below
    (x y : nu (tensor_complex (tensor_product left) (tensor_product right)) n)
    (meeting : matches _ k (proj1_sig x) (proj1_sig y)) :
  nu_equal (tensor_product output) n
    (slot_layout_nu left right output layout n (nu_compose _ n k below x y meeting))
    (nu_compose _ n k below
      (slot_layout_nu left right output layout n x)
      (slot_layout_nu left right output layout n y)
      (map_table_matches _ _ (slot_layout_basis left right output layout) k _ _ meeting)).
Proof. apply transport_nu_compose. Qed.

Definition slot_piece_factors D T typed gap :=
  vertex_complexes D (gap_factors T gap) (gap_factors_typed D T gap typed).

(* The ordering of the two arguments is the order of the two groups in
   the composite word. Outside the target gap the output component
   records the fixed choices. *)
Definition plug_piece_cells D A B C
    (atyped : planar D A) (btyped : planar D B) (ctyped : planar D C)
    ga gb gc ba bb bc
    (layout : padding (slot_piece_factors D A atyped ga ++ slot_piece_factors D B btyped gb)
                      (slot_piece_factors D C ctyped gc))
    (fixed : piece_components D C ctyped gc)
    n m (x : piece_cells D A atyped ga ba n) (y : piece_cells D B btyped gb bb m) :
    piece_cells D C ctyped gc bc (n + m) :=
  (fixed, slot_tensor_cells _ _ _ layout n m (snd x) (snd y)).

(* Selected factors keep their relative order. One supplied zero basis is
   consumed for every omitted factor, including a prefix or suffix. *)
Definition selected_factors (selection : list (bool * directed_complex)) :=
  map snd (filter fst selection).
Definition padded_factors (selection : list (bool * directed_complex)) :=
  map snd selection.

Fixpoint unselected_zeroes (selection : list (bool * directed_complex)) : Type :=
  match selection with
  | [] => unit
  | (true, _) :: rest => unselected_zeroes rest
  | (false, K) :: rest =>
      ({a : dc_basis K | dc_degree a = 0%nat /\ dc_augmentation a = 1%Z} *
       unselected_zeroes rest)%type
  end.

Fixpoint selection_padding selection :
  unselected_zeroes selection -> padding (selected_factors selection) (padded_factors selection) :=
  match selection with
  | [] => fun _ => padding_done
  | (true, K) :: rest => fun zeroes =>
      padding_keep K _ _ (selection_padding rest zeroes)
  | (false, K) :: rest => fun zeroes =>
      padding_fixed K _ _ (proj1_sig (fst zeroes))
        (proj1 (proj2_sig (fst zeroes))) (proj2 (proj2_sig (fst zeroes)))
        (selection_padding rest (snd zeroes))
  end.

Fixpoint padding_identity ks : padding ks ks :=
  match ks with
  | [] => padding_done
  | K :: rest => padding_keep K rest rest (padding_identity rest)
  end.

Lemma pad_basis_identity ks (a : dc_basis (tensor_product ks)) :
  pad_basis ks ks (padding_identity ks) a = a.
Proof.
  induction ks as [|K ks IH]; [reflexivity|].
  destruct a as [a rest]. cbn [padding_identity pad_basis fst snd]. now rewrite IH.
Qed.

Corollary slot_tensor_left_unit ks n (x : nu (tensor_product ks) n) :
  nu_equal (tensor_product ks) n
    (slot_tensor_cells [] ks ks (padding_identity ks) 0 n nu_tensor_unit x) x.
Proof.
  intros i s test. unfold slot_tensor_cells, slot_layout_nu, transport_nu.
  cbn [proj1_sig]. rewrite row_map_table.
  etransitivity.
  2: exact (nu_tensor_left_unit (tensor_product ks) n x i s test).
  change (row _ (proj1_sig (nu_tensor _ _ 0 n nu_tensor_unit x)) i s
      (fun a => test (slot_layout_basis [] ks ks (padding_identity ks) a)) =
    row _ (proj1_sig (nu_left_unitor _ n (nu_tensor _ _ 0 n nu_tensor_unit x))) i s test).
  cbn [nu_left_unitor transport_nu proj1_sig]. rewrite row_map_table.
  apply row_test_agree. intro a. unfold slot_layout_basis. now rewrite pad_basis_identity.
Qed.
