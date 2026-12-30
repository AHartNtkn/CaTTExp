(* Tensor products preserve positive augmented chain maps. *)
From Stdlib Require Import Lists.List ZArith.BinInt.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PositiveTransport TensorComposition.
Import ListNotations.
Open Scope Z_scope.

Local Lemma test_product {A B} (xs : list A) (ys : list B) test :
  evaluate (positive_chain (list_prod xs ys)) test =
  evaluate (positive_chain xs) (fun a => evaluate (positive_chain ys) (fun b => test (a,b))).
Proof. apply PositiveTransport.evaluate_positive_product. Qed.

Local Lemma positive_evaluate_agree {A} (xs : list A) (f g : A -> Z) :
  (forall a, In a xs -> f a = g a) ->
  evaluate (positive_chain xs) f = evaluate (positive_chain xs) g.
Proof.
  intros same. apply evaluate_agree. intros a coefficient occurs.
  apply in_map_iff in occurs as (b & eq & inside).
  injection eq as -> _. now apply same.
Qed.

Theorem positive_tensor_chain_map K L M N f g :
  positive_chain_map K M f -> positive_chain_map L N g ->
  positive_chain_map (tensor_complex K L) (tensor_complex M N)
    (positive_tensor_map K L M N f g).
Proof.
  intros [degree_f aug_f delta_f] [degree_g aug_g delta_g]. constructor.
  - intros [a b]. apply Forall_forall. intros [a' b'] occurs.
    unfold positive_tensor_map in occurs. cbn [fst snd] in occurs.
    apply in_prod_iff in occurs as [ha hb].
    change ((dc_degree a' + dc_degree b')%nat = (dc_degree a + dc_degree b)%nat).
    now rewrite (proj1 (Forall_forall _ _) (degree_f a) a' ha),
      (proj1 (Forall_forall _ _) (degree_g b) b' hb).
  - intros [a b]. unfold positive_test, positive_tensor_map.
    cbn [tensor_complex dc_basis dc_augmentation tensor_augmentation fst snd].
    rewrite test_product.
    change (evaluate (positive_chain (f a)) (fun a' => evaluate (positive_chain (g b))
      (fun b' => dc_augmentation a' * dc_augmentation b')) = dc_augmentation a * dc_augmentation b).
    transitivity (evaluate (positive_chain (f a))
      (fun a' => dc_augmentation a' * dc_augmentation b)).
    + apply evaluate_agree. intros a' coefficient _.
      rewrite evaluate_factor_left. unfold positive_test in aug_g. now rewrite (aug_g b).
    + rewrite evaluate_factor_right. unfold positive_test in aug_f. now rewrite (aug_f a).
  - intros [a b] test.
    cbn [tensor_complex dc_basis] in test.
    assert (left_boundary :
      evaluate (positive_chain (list_prod (f a) (g b)))
        (fun ab => evaluate (dc_boundary (fst ab)) (fun c => test (c,snd ab))) =
      evaluate (dc_boundary a) (fun c => evaluate (positive_chain (list_prod (f c) (g b))) test)).
    { rewrite test_product, evaluate_swap.
      transitivity (evaluate (positive_chain (g b))
        (fun b' => evaluate (dc_boundary a) (positive_test f (fun a' => test (a',b'))))).
      - apply evaluate_agree. intros b' coefficient _. exact (delta_f a (fun a' => test (a',b'))).
      - rewrite evaluate_swap. apply evaluate_agree. intros c coefficient _.
        symmetry. rewrite test_product, evaluate_swap. reflexivity. }
    assert (right_boundary :
      evaluate (positive_chain (list_prod (f a) (g b)))
        (fun ab => koszul_sign (dc_degree (fst ab)) *
          evaluate (dc_boundary (snd ab)) (fun c => test (fst ab,c))) =
      koszul_sign (dc_degree a) *
        evaluate (dc_boundary b) (fun c => evaluate (positive_chain (list_prod (f a) (g c))) test)).
    { rewrite test_product.
      transitivity (evaluate (positive_chain (f a))
        (fun a' => koszul_sign (dc_degree a) *
          evaluate (dc_boundary b) (positive_test g (fun b' => test (a', b'))))).
      - apply positive_evaluate_agree. intros a' ha.
        cbn [fst snd].
        rewrite evaluate_factor_left.
        rewrite (proj1 (Forall_forall _ _) (degree_f a) a' ha).
        f_equal. exact (delta_g b (fun b' => test (a', b'))).
      - rewrite evaluate_factor_left, evaluate_swap. f_equal.
        apply evaluate_agree. intros c coefficient _. symmetry. apply test_product. }
    unfold positive_test, positive_tensor_map. cbn [fst snd].
    change (evaluate (positive_chain (list_prod (f a) (g b)))
      (fun ab => evaluate (tensor_boundary M N ab) test) =
      evaluate (tensor_boundary K L (a,b))
        (fun ab => evaluate (positive_chain (list_prod (f (fst ab)) (g (snd ab)))) test)).
    rewrite evaluate_tensor_boundary.
    transitivity (evaluate (positive_chain (list_prod (f a) (g b)))
      (fun ab => evaluate (dc_boundary (fst ab)) (fun c => test (c,snd ab)) +
        koszul_sign (dc_degree (fst ab)) * evaluate (dc_boundary (snd ab)) (fun c => test (fst ab,c)))).
    + apply evaluate_agree. intros [a' b'] coefficient _. apply evaluate_tensor_boundary.
    + rewrite evaluate_sum, left_boundary, right_boundary. reflexivity.
Qed.

Definition positive_tensor_transport K L M N f g
    (preserves_f : positive_chain_map K M f) (preserves_g : positive_chain_map L N g) n
    (x : nu (tensor_complex K L) n) : nu (tensor_complex M N) n :=
  positive_transport_nu _ _ _ (positive_tensor_chain_map K L M N f g preserves_f preserves_g) n x.

Theorem positive_tensor_transport_pure K L M N f g preserves_f preserves_g n m
    (x : nu K n) (y : nu L m) :
  nu_equal (tensor_complex M N) (n+m)
    (positive_tensor_transport K L M N f g preserves_f preserves_g (n+m) (nu_tensor K L n m x y))
    (nu_tensor M N n m (positive_transport_nu K M f preserves_f n x)
      (positive_transport_nu L N g preserves_g m y)).
Proof. apply positive_map_table_tensor. Qed.
