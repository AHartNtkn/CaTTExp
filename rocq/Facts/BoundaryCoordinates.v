(* The differential of a tensor basis, read as changes of its label lists. *)
From Stdlib Require Import ZArith.BinInt setoid_ring.ZArithRing.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundarySlots.
From CaTTExp.FreeStructure Require Import DirectedComplex GlobeComplex PlanarPieces.
Import ListNotations.
Open Scope Z_scope.

Definition boundary_coefficient (negative : bool) : Z := if negative then -1 else 1.

Lemma boundary_coefficient_xor a b :
  boundary_coefficient (xorb a b) = boundary_coefficient a * boundary_coefficient b.
Proof. destruct a, b; reflexivity. Qed.

Local Lemma koszul_sign_odd n : koszul_sign n = boundary_coefficient (Nat.odd n).
Proof.
  induction n as [|n IH]; [reflexivity|].
  cbn [koszul_sign]. rewrite IH, Nat.odd_succ, <- Nat.negb_odd.
  destruct (Nat.odd n); reflexivity.
Qed.

Definition local_coordinate_chain D c :=
  map (fun '(s, x) => (x, boundary_coefficient s)) (name_boundary D c).

Lemma lambda_boundary_names D A P g (typed : globular D g A P)
    (a : dc_basis (lambda_complex D A P g typed)) :
  levels A = O ->
  map (fun '(b, k) => (basis_name b, k)) (dc_boundary a) =
    local_coordinate_chain D (basis_name a).
Proof.
  intros base_degree.
  destruct (Nat.eq_dec (globe_degree D A P a) O) as [zero|positive].
  - change (map (fun '(b, k) => (basis_name b, k)) (globe_boundary D A P a) =
      local_coordinate_chain D (basis_name a)).
    unfold globe_boundary. rewrite zero, Nat.eqb_refl.
    unfold local_coordinate_chain, name_boundary.
    unfold globe_degree in zero. rewrite base_degree, Nat.sub_0_r in zero.
    destruct (D (basis_name a)); [reflexivity|reflexivity|discriminate].
  - destruct (globe_boundary_faces D A P g typed a ltac:(lia))
      as (B & s & t & declaration & _ & _ & _ & _ & boundary).
    change (map (fun '(b, k) => (basis_name b, k)) (globe_boundary D A P a) =
      local_coordinate_chain D (basis_name a)).
    rewrite boundary. unfold local_coordinate_chain, name_boundary. now rewrite declaration.
Qed.

Lemma vertex_boundary_names D V (typed : vertex_globular D V)
    (a : dc_basis (vertex_complex D V typed)) :
  map (fun '(b,k) => (vertex_basis_name D V typed b, k)) (dc_boundary a) =
    local_coordinate_chain D (vertex_basis_name D V typed a).
Proof.
  destruct V as [X|P g Y Ts]; [contradiction|].
  exact (lambda_boundary_names D _ P g typed a eq_refl).
Qed.

Fixpoint coordinate_boundary D (negative : bool) (labels : list nat) : chain (list nat) :=
  match labels with
  | [] => []
  | c :: labels =>
      map (fun '(s,x) => (x :: labels, boundary_coefficient (xorb s negative))) (name_boundary D c) ++
      map (fun '(xs,k) => (c :: xs, k))
        (coordinate_boundary D (xorb negative (Nat.odd (levels (D c)))) labels)
  end.

Local Lemma tensor_right_generator {A B} (x : chain A) (b : B) :
  tensor_chain x (generator b) = map (fun '(a,k) => ((a,b),k)) x.
Proof.
  induction x as [|[a k] x IH]; [reflexivity|].
  change (((a,b),k * (1 * 1)) :: tensor_chain x (generator b) =
          ((a,b),k) :: map (fun '(a,j) => ((a,b),j)) x).
  now rewrite !Z.mul_1_r, IH.
Qed.

Local Lemma tensor_left_generator {A B} (a : A) (y : chain B) :
  tensor_chain (generator a) y = map (fun '(b,k) => ((a,b),k)) y.
Proof.
  unfold tensor_chain. cbn [extend generator flat_map]. rewrite app_nil_r.
  induction y as [|[b k] y IH]; [reflexivity|].
  change (((a,b),1 * (k * 1)) :: scale 1 (extend (fun b => generator (a,b)) y) =
          ((a,b),k) :: map (fun '(b,j) => ((a,b),j)) y).
  now rewrite Z.mul_1_l, Z.mul_1_r, IH.
Qed.

Theorem tensor_boundary_coordinate D vs typed
    (a : dc_basis (tensor_product (vertex_complexes D vs typed))) negative :
  map (fun '(b,k) => (tensor_basis_names D vs typed b, boundary_coefficient negative * k))
      (dc_boundary a) =
  coordinate_boundary D negative (tensor_basis_names D vs typed a).
Proof.
  revert negative. generalize dependent typed. induction vs as [|V vs IH]; intros typed a negative.
  - reflexivity.
  - destruct a as [head tail].
    cbn [vertex_complexes tensor_product tensor_complex dc_boundary tensor_basis_names coordinate_boundary].
    unfold tensor_boundary, scale.
    rewrite tensor_right_generator, tensor_left_generator, map_app, !map_map.
    cbn [fst snd]. f_equal.
    + set (head_name := vertex_basis_name D V (Forall_inv typed)).
      set (tail_names := tensor_basis_names D vs (Forall_inv_tail typed) tail).
      transitivity
        (map (fun '(x,k) => (x :: tail_names, boundary_coefficient negative * k))
          (map (fun '(b,k) => (head_name b,k)) (dc_boundary head))).
      * rewrite map_map. apply map_ext. now intros [b k].
      * rewrite vertex_boundary_names. unfold local_coordinate_chain.
        rewrite map_map. apply map_ext. intros [s x].
        rewrite boundary_coefficient_xor. f_equal. ring.
    + rewrite <- IH, map_map, koszul_sign_odd, vertex_basis_degree.
      apply map_ext. intros [b k].
      rewrite boundary_coefficient_xor. f_equal. ring.
Qed.
