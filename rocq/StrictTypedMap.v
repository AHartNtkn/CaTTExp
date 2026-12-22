From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Lia.
From CaTTExp Require Import TypingWith Weakening Subst GraySupport StrictCell StrictComplex StrictInterpret
  StrictSubstitution StrictSupports StrictTensor StrictSigned StrictTensorMap.
Import ListNotations.

Section TypedMap.
Context {K : Type} (D G : Ctx K) (s : Sub K).

Definition cellular := forall i A, lookup D i = Some A ->
  cell_term G (sub_lookup K s i) (subst_ty A s).

Definition vertex_image i := match sub_lookup K s i with var j => j | _ => 0 end.

Lemma dimension_substitution A : dim K (subst_ty A s) = dim K A.
Proof. induction A; simpl; congruence. Qed.

Lemma endpoint_substitution A x y :
  endpoints A = Some (var x, var y) ->
  endpoints (subst_ty A s) = Some (sub_lookup K s x, sub_lookup K s y).
Proof.
  induction A as [|A IH t u]; [discriminate|]. destruct A.
  - cbn [endpoints]. intros e. injection e as -> ->. reflexivity.
  - exact IH.
Qed.

Lemma pasting_object_endpoints : pasting_invariant D ->
  forall i A x y, lookup D i = Some A -> endpoints A = Some (var x, var y) ->
    lookup D x = Some star /\ lookup D y = Some star.
Proof.
  intros pasting_D i A. revert i.
  induction A as [|A IH t u]; intros i x y found ends; [discriminate|].
  destruct (pasting_D i _ found) as (a & b & -> & -> & found_a & found_b).
  destruct A as [|B t u].
  - cbn [endpoints] in ends. injection ends as <- <-. now split.
  - exact (IH a x y found_a ends).
Qed.

Hypothesis pasting_D : pasting_invariant D.
Hypothesis length_s : sub_len K s = len D.
Hypothesis cell_s : cellular.

Lemma object_image i : lookup D i = Some star ->
  sub_lookup K s i = var (vertex_image i) /\ lookup G (vertex_image i) = Some star.
Proof.
  intros found. destruct (cell_s i star found) as (j & image & lookup_j).
  unfold vertex_image. now rewrite image.
Qed.

Lemma map_argument_top i A : lookup D i = Some A ->
  nth i (sub_tops s) [] = top_support (sub_lookup K s i).
Proof.
  intros found. apply sub_tops_lookup. rewrite length_s. exact (lookup_bound D i A found).
Qed.

Lemma map_argument_cell i B t u x y :
  lookup D i = Some (arr B t u) -> endpoints (arr B t u) = Some (var x, var y) ->
  is_cell (tensor_complex G (vertex_image x) (vertex_image y)) (dim K B)
    (tower_of (sub_lookup K s i) (subst_ty (arr B t u) s)).
Proof.
  intros found ends.
  destruct (cell_s i _ found) as (x' & y' & mapped & _ & _ & cell).
  destruct (pasting_object_endpoints pasting_D i _ _ _ found ends) as [ox oy].
  rewrite (endpoint_substitution _ _ _ ends), (proj1 (object_image x ox)),
    (proj1 (object_image y oy)) in mapped.
  injection mapped as -> ->.
  now rewrite dimension_substitution in cell.
Qed.

Lemma endpoints_lookup i x y : variable_endpoints D i = Some (x, y) ->
  exists B t u, lookup D i = Some (arr B t u) /\ endpoints (arr B t u) = Some (var x, var y).
Proof.
  unfold variable_endpoints.
  destruct (lookup D i) as [[|B t u]|]; try discriminate.
  destruct (endpoints (arr B t u)) as [[[a| |] [b| |]]|] eqn:ends; try discriminate.
  intros found. injection found as <- <-. eauto.
Qed.

Lemma generator_mapping_basis i x y :
  variable_endpoints D i = Some (x, y) ->
  Forall (tensor_basis G (vertex_image x) (vertex_image y) (hom_degree D i))
    (nth i (sub_tops s) []).
Proof.
  intros found. destruct (endpoints_lookup i x y found) as (B & t & u & lookup_i & ends).
  unfold hom_degree. rewrite lookup_i, (map_argument_top i _ lookup_i).
  pose proof (is_cell_top _ _ _ (map_argument_cell i B t u x y lookup_i ends)) as top_cell.
  cbn [subst_ty] in top_cell. rewrite top_tower_of in top_cell.
  replace (dim K (arr B t u) - 1) with (dim K B) by (cbn [dim]; lia).
  exact top_cell.
Qed.

Lemma generator_mapping_unit i x y :
  variable_endpoints D i = Some (x, y) -> hom_degree D i = 0 ->
  exists w, bag_eq (nth i (sub_tops s) []) [w].
Proof.
  intros found grade. destruct (endpoints_lookup i x y found) as (B & t & u & lookup_i & ends).
  unfold hom_degree in grade. rewrite lookup_i in grade.
  destruct B as [|B a b]; [|cbn [dim] in grade; lia].
  rewrite (map_argument_top i _ lookup_i).
  destruct (map_argument_cell i star t u x y lookup_i ends) as (w & equal & _).
  now exists w.
Qed.

Lemma zero_tensor_boundary sign w : degree G w = 0 -> tensor_boundary G sign w = [].
Proof.
  revert sign. induction w as [|j w IH]; intros sign grade; [reflexivity|].
  cbn [degree] in grade. apply Nat.eq_add_0 in grade as [head tail].
  cbn [tensor_boundary]. rewrite IH by exact tail.
  unfold coordinate_face, hom_degree in *.
  destruct (lookup G j) as [[|C p q]|]; try reflexivity.
  destruct C; [reflexivity|cbn [dim] in head; lia].
Qed.

Lemma generator_mapping_boundary i x y :
  variable_endpoints D i = Some (x, y) ->
  signed_eq (signed_boundary G (image_tuple (sub_tops s) [i]))
            (signed_map (image_tuple (sub_tops s)) (signed_boundary D [[i]])).
Proof.
  intros found. destruct (endpoints_lookup i x y found) as (B & t & u & lookup_i & ends).
  cbn [image_tuple]. rewrite product_right_unit, (map_argument_top i _ lookup_i).
  pose proof (map_argument_cell i B t u x y lookup_i ends) as cell.
  destruct B as [|B a b].
  - assert (zero : signed_boundary D [[i]] = ([], [])).
    { unfold signed_boundary, linear_boundary.
      cbn [flat_map tensor_boundary map app]. unfold coordinate_face. now rewrite lookup_i. }
    rewrite zero. destruct cell as (w & equal & [_ grade]).
    assert (zero_image : forall sign, bag_eq (linear_boundary G sign
      (top_support (sub_lookup K s i))) []).
    { intros sign. unfold linear_boundary.
      transitivity (flat_map (tensor_boundary G sign) [w]); [now apply bag_map_congr|].
      cbn [flat_map]. now rewrite zero_tensor_boundary. }
    apply signed_components; apply zero_image.
  - destruct (pasting_D i _ lookup_i) as (j & k & -> & -> & source & target).
    cbn [subst_ty tower_of dim is_cell] in cell.
    destruct cell as (_ & _ & _ & equation & _).
    apply signed_balance. unfold signed_boundary, linear_boundary, signed_map.
    cbn [fst snd flat_map tensor_boundary map app].
    unfold coordinate_face. rewrite lookup_i.
    cbn [flat_map image_tuple tensor_boundary map app]. try rewrite !product_right_unit.
    fold (boundary_bag (tensor_complex G (vertex_image x) (vertex_image y)) true
      (top_support (sub_lookup K s i))).
    fold (boundary_bag (tensor_complex G (vertex_image x) (vertex_image y)) false
      (top_support (sub_lookup K s i))).
    rewrite !app_nil_r, (map_argument_top j _ source), (map_argument_top k _ target).
    now destruct (subst_ty B s).
Qed.

Theorem transport_cellular x y n X :
  is_cell (tensor_complex D x y) n X ->
  is_cell (tensor_complex G (vertex_image x) (vertex_image y)) n
    (map_tower (image_tuple (sub_tops s)) X).
Proof.
  apply transport_cell.
  - exact (tensor_map_basis D G vertex_image (sub_tops s) generator_mapping_basis x y).
  - exact (tensor_map_unit D (sub_tops s) generator_mapping_unit x y).
  - intros k w [composes grade].
    pose proof (tensor_map_boundary D G vertex_image (sub_tops s)
      generator_mapping_basis generator_mapping_boundary x y w composes) as commutes.
    apply signed_balance in commutes.
    unfold signed_boundary, linear_boundary, signed_map in commutes.
    cbn [fst snd flat_map] in commutes. rewrite !app_nil_r in commutes. exact commutes.
Qed.

End TypedMap.
