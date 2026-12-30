(* Degree-zero bases of globes and their tensors are connected by degree-one edges. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia ZArith.BinInt setoid_ring.ZArithRing.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu GlobeComplex PlanarPieces PlanarMaps.
Import ListNotations.
Local Close Scope Z_scope.

Definition basis_edge K (x y : dc_basis K) :=
  exists e : dc_basis K, dc_degree e = 1 /\
    forall test, evaluate (dc_boundary e) test = (test y - test x)%Z.

Definition zero_basis_connected K :=
  forall P : dc_basis K -> Prop,
    (forall a b, dc_degree a = 0 -> dc_degree b = 0 -> basis_edge K a b -> (P a <-> P b)) ->
    forall a b, dc_degree a = 0 -> dc_degree b = 0 -> P a -> P b.

Theorem point_zero_basis_connected : zero_basis_connected point_complex.
Proof. intros P _ [] [] _ _ present. exact present. Qed.

Local Lemma zero_basis_boundary K (a : dc_basis K) : dc_degree a = 0 -> dc_boundary a = [].
Proof.
  intro zero. destruct (dc_boundary a) as [|[b coefficient] tail] eqn:boundary; [reflexivity|].
  pose proof (dc_boundary_degree a b coefficient ltac:(rewrite boundary; now left)). lia.
Qed.

Theorem tensor_zero_basis_connected K L :
  zero_basis_connected K -> zero_basis_connected L -> zero_basis_connected (tensor_complex K L).
Proof.
  intros connected_K connected_L P preserve [a b] [c d] ab cd present.
  change (dc_degree a + dc_degree b = 0) in ab.
  change (dc_degree c + dc_degree d = 0) in cd.
  assert (za : dc_degree a = 0) by lia.
  assert (zb : dc_degree b = 0) by lia.
  assert (zc : dc_degree c = 0) by lia.
  assert (zd : dc_degree d = 0) by lia.
  assert (lower : P (c,b)).
  { eapply (connected_K (fun k => P (k,b))); [|exact za|exact zc|exact present].
    intros x y zx zy (e & deg & delta).
    apply preserve.
    - change (dc_degree x + dc_degree b = 0). lia.
    - change (dc_degree y + dc_degree b = 0). lia.
    - exists (e,b). split; [change (dc_degree e + dc_degree b = 1); lia|].
      intros test. change (evaluate (tensor_boundary K L (e,b)) test = (test (y,b) - test (x,b))%Z).
      rewrite evaluate_tensor_boundary, delta, (zero_basis_boundary L b zb). cbn [evaluate]. ring. }
  eapply (connected_L (fun l => P (c,l))); [|exact zb|exact zd|exact lower].
  intros x y zx zy (e & deg & delta).
  apply preserve.
  - change (dc_degree c + dc_degree x = 0). lia.
  - change (dc_degree c + dc_degree y = 0). lia.
  - exists (c,e). split; [change (dc_degree c + dc_degree e = 1); lia|].
    intros test. change (evaluate (tensor_boundary K L (c,e)) test = (test (c,y) - test (c,x))%Z).
    rewrite evaluate_tensor_boundary, delta, (zero_basis_boundary K c zc), zc.
    cbn [evaluate koszul_sign]. ring.
Qed.

Theorem globe_zero_basis_connected D g A G (shape : globular D g A G) :
  zero_basis_connected (lambda_complex D A G g shape).
Proof.
  intros P preserved a b zero_a zero_b at_a.
  set (K := lambda_complex D A G g shape) in *.
  assert (descend : forall x Ps, globulars D g A x Ps -> D x = A ->
    incl (globe_vars (Glob x Ps)) (globe_vars G) ->
    forall initial final : dc_basis K, basis_name initial = x ->
      In (basis_name final) (globe_vars (Glob x Ps)) ->
      dc_degree final = 0 -> (P initial <-> P final)).
  { intros x Ps sequence. induction sequence as [A x|A x Child y Ps branch ty_y tail IH];
      intros type_x included initial final root_name present zero_final.
    - cbn [globe_vars] in present. destruct present as [name|[]].
      assert (same_point : initial = final) by (apply basis_name_injective; congruence).
      now rewrite same_point.
    - apply local_faces_cons in present as [same|[inside|after]].
      + assert (same_point : initial = final) by (apply basis_name_injective; congruence).
        now rewrite same_point.
      + pose proof (globular_local_faces D g (cell To g A (var x) (var y)) Child branch
          _ inside) as lower.
        change (levels (D (basis_name final)) - levels A = 0) in zero_final.
        destruct lower as [base | (B & s & t & equation & _ & _ & _ & _ & smaller)].
        * rewrite base in zero_final. cbn [levels] in zero_final. lia.
        * rewrite equation in zero_final. cbn [levels] in smaller, zero_final. lia.
      + assert (yin : In y (globe_vars G)).
        { apply included, local_faces_cons. right. right. now left. }
        destruct (basis_lookup_present _ _ yin) as (next & _ & name_next).
        assert (next_zero : @dc_degree K next = 0).
        { change (levels (D (basis_name next)) - levels A = 0).
          rewrite name_next, ty_y. lia. }
        assert (initial_zero : dc_degree initial = 0).
        { change (levels (D (basis_name initial)) - levels A = 0).
          rewrite root_name, type_x. lia. }
        assert (edge : basis_edge K initial next).
        { destruct Child as [c children].
          assert (cin : In c (globe_vars G)).
          { apply included, local_faces_cons. right. left. now left. }
          destruct (basis_lookup_present _ _ cin) as (e & _ & name_e).
          assert (type_e : D c = cell To g A (var x) (var y)) by now inversion branch.
          assert (deg_e : @dc_degree K e = 1).
          { change (levels (D (basis_name e)) - levels A = 1).
            rewrite name_e, type_e. cbn [levels]. lia. }
          exists e. split; [exact deg_e|].
          destruct (globe_boundary_faces D A G g shape e ltac:(change (0 < @dc_degree K e); lia))
            as (B & s & t & types & _ & _ & _ & _ & delta).
          rewrite name_e, type_e in types.
          injection types as same_B same_s same_t.
          assert (s = initial) by (apply basis_name_injective; congruence).
          assert (t = next) by (apply basis_name_injective; congruence).
          subst s t. intro test.
          change (evaluate (globe_boundary D A G e) test = (test next - test initial)%Z).
          rewrite delta. cbn [evaluate]. ring. }
        assert (inside_tail : incl (globe_vars (Glob y Ps)) (globe_vars G)).
        { intros k member. apply included, local_faces_cons. now right; right. }
        transitivity (P next).
        * exact (preserved initial next initial_zero next_zero edge).
        * exact (IH shape P preserved a b zero_a zero_b at_a ty_y inside_tail next final name_next after zero_final). }
  destruct G as [x Ps]. inversion shape as [B c branches typed sequence]; subst B c branches.
  destruct (basis_lookup_present (globe_vars (Glob x Ps)) x ltac:(now left)) as (root & _ & label).
  apply (proj1 (descend x Ps sequence typed (incl_refl _) root b label (basis_present _ b) zero_b)).
  exact (proj2 (descend x Ps sequence typed (incl_refl _) root a label (basis_present _ a) zero_a) at_a).
Qed.
