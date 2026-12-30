From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.BinInt Lia.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu ChainFillers.
Import ListNotations.
Open Scope Z_scope.

Definition degree_bound K n :=
  forall b : dc_basis K, (dc_degree b <= n)%nat.
Definition boundary_separates_degree K n :=
  forall f : dc_basis K -> Z, exists g : dc_basis K -> Z,
    forall b, dc_degree b = n -> boundary_test K g b = f b.

Definition degree_boundary_primitive K n :=
  { S : (dc_basis K -> Z) -> dc_basis K -> Z |
    forall f b, dc_degree b = n -> boundary_test K (S f) b = f b }.

Theorem tensor_boundary_primitive_left K L n m :
  degree_bound K n -> degree_bound L m -> degree_boundary_primitive K n ->
  degree_boundary_primitive (tensor_complex K L) (n + m).
Proof.
  intros left right [primitive spec].
  exists (fun f '(a,b) =>
    if Nat.eqb (dc_degree b) m then primitive (fun a' => f (a',b)) a else 0).
  intros f [a b] total.
  change ((dc_degree a + dc_degree b)%nat = (n + m)%nat) in total.
  assert (da : dc_degree a = n) by (pose proof (left a); pose proof (right b); lia).
  assert (db : dc_degree b = m) by lia.
  unfold boundary_test at 1.
  change (evaluate (tensor_boundary K L (a,b))
    (fun '(c,d) => if Nat.eqb (dc_degree d) m
     then primitive (fun c' => f (c',d)) c else 0) = f (a,b)).
  rewrite evaluate_tensor_boundary, db, Nat.eqb_refl.
  unfold boundary_test in spec.
  rewrite (spec _ a da).
  assert (outside : evaluate (dc_boundary b)
    (fun d => if Nat.eqb (dc_degree d) m then primitive (fun c => f (c,d)) a else 0) = 0).
  { transitivity (evaluate (dc_boundary b) (fun _ => 0)); [|apply evaluate_zero].
    apply evaluate_agree. intros d k inside.
    pose proof (dc_boundary_degree b d k inside) as dd.
    assert (diff : dc_degree d <> m) by lia.
    now rewrite (proj2 (Nat.eqb_neq _ _) diff). }
  rewrite outside. lia.
Defined.

Local Lemma koszul_sign_squared n : koszul_sign n * koszul_sign n = 1.
Proof.
  induction n; [reflexivity|]. cbn [koszul_sign]. rewrite Z.mul_opp_opp. exact IHn.
Qed.

Theorem tensor_boundary_primitive_right K L n m :
  degree_bound K n -> degree_bound L m -> degree_boundary_primitive L m ->
  degree_boundary_primitive (tensor_complex K L) (n + m).
Proof.
  intros left right [primitive spec].
  exists (fun f '(a,b) =>
    if Nat.eqb (dc_degree a) n
    then koszul_sign n * primitive (fun b' => f (a,b')) b else 0).
  intros f [a b] total.
  change ((dc_degree a + dc_degree b)%nat = (n + m)%nat) in total.
  assert (da : dc_degree a = n) by (pose proof (left a); pose proof (right b); lia).
  assert (db : dc_degree b = m) by lia.
  unfold boundary_test at 1.
  change (evaluate (tensor_boundary K L (a,b))
    (fun '(c,d) => if Nat.eqb (dc_degree c) n then
      koszul_sign n * primitive (fun d' => f (c,d')) d else 0) = f (a,b)).
  rewrite evaluate_tensor_boundary, da, Nat.eqb_refl.
  assert (outside : evaluate (dc_boundary a)
    (fun c => if Nat.eqb (dc_degree c) n then
      koszul_sign n * primitive (fun d => f (c,d)) b else 0) = 0).
  { transitivity (evaluate (dc_boundary a) (fun _ => 0)); [|apply evaluate_zero].
    apply evaluate_agree. intros c k inside.
    pose proof (dc_boundary_degree a c k inside) as dd.
    assert (diff : dc_degree c <> n) by lia.
    now rewrite (proj2 (Nat.eqb_neq _ _) diff). }
  rewrite outside, evaluate_factor_left, Z.mul_assoc, koszul_sign_squared.
  unfold boundary_test in spec. rewrite (spec _ b db). lia.
Defined.

Theorem tensor_product_degree_bound factors degrees :
  Forall2 degree_bound factors degrees ->
  degree_bound (tensor_product factors) (fold_right Nat.add O degrees).
Proof.
  induction 1 as [|K n Ks ns bound _ tail_bound].
  - intros []; reflexivity.
  - intros [a b]. change ((dc_degree a + dc_degree b <= n + fold_right Nat.add O ns)%nat).
    apply Nat.add_le_mono; [apply bound|apply tail_bound].
Qed.

Theorem tensor_product_boundary_primitive prefix before K n suffix after :
  Forall2 degree_bound prefix before ->
  degree_bound K n ->
  Forall2 degree_bound suffix after ->
  degree_boundary_primitive K n ->
  degree_boundary_primitive (tensor_product (prefix ++ K :: suffix))
    (fold_right Nat.add O (before ++ n :: after)).
Proof.
  revert before. induction prefix as [|J Js IH]; intros [|m ms] matched
    bounded_K bounded_suffix primitive; try solve [exfalso; inversion matched].
  - cbn [app tensor_product fold_right]. apply tensor_boundary_primitive_left.
    + exact bounded_K.
    + now apply tensor_product_degree_bound.
    + exact primitive.
  - assert (bounded_J : degree_bound J m) by now inversion matched.
    assert (bounded_Js : Forall2 degree_bound Js ms) by now inversion matched.
    cbn [app tensor_product fold_right]. apply tensor_boundary_primitive_right.
    + exact bounded_J.
    + apply tensor_product_degree_bound.
      apply Forall2_app; [exact bounded_Js|now constructor].
    + now apply IH.
Defined.

Theorem separated_degree_fillers_unique K
    (decide : forall a b : dc_basis K, {a = b} + {a <> b}) n
    (x y : nu K n) (w w' : nu K (S n)) :
  boundary_separates_degree K (S n) ->
  nu_filler K n x y w -> nu_filler K n x y w' ->
  nu_equal K (S n) w w'.
Proof.
  intros separates left right.
  apply (proj2 (nu_fillers_equal_iff_top_permutation K decide n x y w w' left right)).
  apply (positive_chain_equiv decide).
  destruct (proj1 (nu_filler_top_iff K n x y _) (ex_intro _ w (conj left eq_refl)))
    as [_ [graded balance]].
  destruct (proj1 (nu_filler_top_iff K n x y _) (ex_intro _ w' (conj right eq_refl)))
    as [_ [graded' balance']].
  intro f. destruct (separates f) as [g spec].
  assert (recover : forall bs, Forall (fun b : dc_basis K => dc_degree b = S n) bs ->
      evaluate (positive_chain bs) (boundary_test K g) = evaluate (positive_chain bs) f).
  { induction 1; [reflexivity|]. now rewrite !evaluate_positive_cons, spec, IHForall. }
  rewrite <- (recover _ graded), <- (recover _ graded').
  now rewrite balance, balance'.
Qed.

Fixpoint prefix_weight (weights : nat -> Z) (i : nat) : Z :=
  match i with O => 0 | S p => prefix_weight weights p + weights p end.

(* This applies to a disjoint union of paths as well as to a single
   path. The source-position lookup may skip unused positions. *)
Theorem path_boundary_primitive K n
    (position : dc_basis K -> nat) (at_position : nat -> option (dc_basis K)) :
  (forall a : dc_basis K, dc_degree a = n ->
    exists s t : dc_basis K,
      dc_boundary a = [(t,1);(s,-1)] /\
      position t = S (position s) /\ at_position (position s) = Some a) ->
  degree_boundary_primitive K n.
Proof.
  intro edges.
  exists (fun f b => prefix_weight
    (fun i => match at_position i with Some a => f a | None => 0 end)
    (position b)).
  intros f a graded. destruct (edges a graded) as (s & t & faces & next & found).
  unfold boundary_test. rewrite faces. cbn [evaluate]. rewrite next.
  cbn [prefix_weight]. rewrite found. lia.
Defined.

Theorem primitive_degree_fillers_unique K
    (decide : forall a b : dc_basis K, {a = b} + {a <> b}) n
    (x y : nu K n) (w w' : nu K (S n)) :
  degree_boundary_primitive K (S n) ->
  nu_filler K n x y w -> nu_filler K n x y w' -> nu_equal K (S n) w w'.
Proof.
  intros [primitive spec]. apply separated_degree_fillers_unique; [exact decide|].
  intro f. exists (primitive f). exact (spec f).
Qed.

From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces PlanarComplexOrder.
From CaTTExp.Facts Require Import GeneratorGapUniqueness PieceFillers.
From Stdlib Require Import Sorting.Permutation.

Section ConnectedPieces.
Context (D : look) (T cut : tree) (ambient : planar D T)
  (connected : connected_subtree cut T) (xs : list nat)
  (names : Permutation (tree_vars T) xs) (distinct : NoDup xs)
  (g : nat) (valid_gap : (g <= length (tree_inputs cut))%nat).
Local Abbreviation typed := (proj1 (connected_subtree_properties D T cut connected) ambient).
Local Abbreviation K := (piece_complex D cut typed g).
Local Abbreviation cells := (connected_piece_cells D T ambient cut connected g valid_gap).

Theorem separated_piece_faces_the_cell n (w : cells (S n)) :
  boundary_separates_degree K (S n) ->
  let chain_of := piece_basis_chain D cut typed g (fst w) in
  let source := nu_face K (S n) n false (snd w) in
  let target := nu_face K (S n) n true (snd w) in
  forall A t u,
    base_of (view A) = Some (map var (tree_inputs cut), var (root cut)) ->
    levels A = n ->
    value_of D xs t (chain_of (proj1_sig source n false)) ->
    value_of D xs u (chain_of (proj1_sig target n false)) ->
    the_cell D xs (cell To g A t u) (chain_of (proj1_sig (snd w) (S n) false)).
Proof.
  intro separates. cbv zeta. intros A t u base dimension source_value target_value.
  eapply one_cell; [exact base|exact source_value|exact target_value|].
  rewrite dimension.
  pose proof (connected_subtree_survivors_nodup cut T xs connected names distinct)
    as cut_distinct.
  apply (proj1 (connected_piece_unique_filler_iff D T cut ambient connected xs names distinct
    g valid_gap (fst w) n _ _ _ _
    (piece_basis_chain_spec D cut typed g (fst w) _ cut_distinct)
    (piece_basis_chain_spec D cut typed g (fst w) _ cut_distinct) _)).
  exists w. split.
  - split; [reflexivity|]. split; [reflexivity|]. split; apply table_eq_refl.
  - split; [now apply piece_basis_chain_spec|].
    intros other [component [_ fills]].
    split; [now symmetry|].
    eapply (separated_degree_fillers_unique K (piece_basis_eq_dec D cut typed g));
      [exact separates|split; apply table_eq_refl|exact fills].
Qed.
End ConnectedPieces.

Section PathCells.
Context (K : directed_complex).

Inductive basis_path : dc_basis K -> list (dc_basis K) -> dc_basis K -> Prop :=
| path_here a : basis_path a [] a
| path_step s a t z zs :
    dc_degree a = 1%nat -> dc_boundary a = [(t,1);(s,-1)] ->
    basis_path t zs z -> basis_path s (a :: zs) z.

Local Lemma path_chain_grade s cs t :
  basis_path s cs t -> Forall (fun b : dc_basis K => dc_degree b = 1%nat) cs.
Proof. induction 1; now constructor. Qed.

Local Lemma path_chain_balance s cs t :
  basis_path s cs t ->
  forall f, evaluate (positive_chain cs) (boundary_test K f) = f t - f s.
Proof.
  induction 1 as [a|s a t z zs graded faces tail IH]; intro f.
  - cbn [positive_chain map evaluate]. lia.
  - rewrite evaluate_positive_cons, IH. unfold boundary_test.
    rewrite faces. cbn [evaluate]. lia.
Qed.

Definition path_table (s : dc_basis K) (cs : list (dc_basis K)) (t : dc_basis K) : table K :=
  fun n side => match n with
    | O => [if side then t else s]
    | S O => cs
    | S (S _) => []
    end.

Theorem path_table_cell s cs t :
  dc_degree s = O -> dc_degree t = O ->
  dc_augmentation s = 1 -> dc_augmentation t = 1 ->
  basis_path s cs t -> nu_cell K 1 (path_table s cs t).
Proof.
  intros ds dt aug_s aug_t path. constructor.
  - intros [|[|n]] side; cbn [path_table].
    + destruct side; constructor; auto.
    + exact (path_chain_grade s cs t path).
    + constructor.
  - intros side. unfold row. cbn [path_table]. rewrite evaluate_positive_cons.
    destruct side; rewrite ?aug_s, ?aug_t; reflexivity.
  - intros [|[|n]] side f; unfold row; cbn [path_table].
    + rewrite (path_chain_balance s cs t path), !evaluate_positive_cons.
      cbn [positive_chain map evaluate]. lia.
    + cbn [positive_chain map evaluate]. lia.
    + reflexivity.
  - reflexivity.
  - intros [|[|n]] side higher; [lia|lia|reflexivity].
Qed.
End PathCells.
