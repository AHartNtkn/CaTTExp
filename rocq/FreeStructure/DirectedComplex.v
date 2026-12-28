From Stdlib Require Import Lists.List Sorting.Permutation ZArith.BinInt ZArith.Znat setoid_ring.ZArithRing Lia.
Import ListNotations.
Open Scope Z_scope.

(* Def 6 (§2). Testing finite formal linear combinations against every
   integer-valued function identifies presentations of the same chain. *)
Definition chain (B : Type) := list (B * Z).

Fixpoint evaluate {B} (x : chain B) (f : B -> Z) : Z :=
  match x with
  | [] => 0
  | (b, k) :: rest => k * f b + evaluate rest f
  end.

Definition chain_eq {B} (x y : chain B) : Prop :=
  forall f, evaluate x f = evaluate y f.

Definition generator {B} (b : B) : chain B := [(b, 1)].

Definition scale {B} (k : Z) (x : chain B) : chain B :=
  map (fun '(b, j) => (b, k * j)) x.

Definition extend {B C} (F : B -> chain C) (x : chain B) : chain C :=
  flat_map (fun '(b, k) => scale k (F b)) x.

Lemma evaluate_app {B} (x y : chain B) f :
  evaluate (x ++ y) f = evaluate x f + evaluate y f.
Proof. induction x as [|[b k] x IH]; cbn [app evaluate]; [ring|rewrite IH; ring]. Qed.

Lemma evaluate_generator {B} (b : B) f :
  evaluate (generator b) f = f b.
Proof. unfold generator. cbn [evaluate]. ring. Qed.

Lemma evaluate_scale {B} k (x : chain B) f :
  evaluate (scale k x) f = k * evaluate x f.
Proof.
  induction x as [|[b j] x IH]; [cbn [scale map evaluate]; ring|].
  change ((k * j) * f b + evaluate (scale k x) f =
          k * (j * f b + evaluate x f)).
  rewrite IH. ring.
Qed.

Lemma evaluate_extend {B C} (F : B -> chain C) x f :
  evaluate (extend F x) f = evaluate x (fun b => evaluate (F b) f).
Proof.
  induction x as [|[b k] x IH]; [reflexivity|].
  change (evaluate (scale k (F b) ++ extend F x) f =
          k * evaluate (F b) f + evaluate x (fun b => evaluate (F b) f)).
  now rewrite evaluate_app, evaluate_scale, IH.
Qed.

Lemma evaluate_agree {B} (x : chain B) f g :
  (forall b k, In (b, k) x -> f b = g b) -> evaluate x f = evaluate x g.
Proof.
  intros agree. induction x as [|[b k] x IH]; [reflexivity|].
  cbn [evaluate]. rewrite (agree b k (or_introl eq_refl)).
  now rewrite IH by (intros c j inside; apply (agree c j (or_intror inside))).
Qed.

Lemma evaluate_sum {B} (x : chain B) f g :
  evaluate x (fun b => f b + g b) = evaluate x f + evaluate x g.
Proof. induction x as [|[b k] x IH]; cbn [evaluate]; [ring|rewrite IH; ring]. Qed.

Lemma evaluate_factor_left {B} (x : chain B) f j :
  evaluate x (fun b => j * f b) = j * evaluate x f.
Proof. induction x as [|[b k] x IH]; cbn [evaluate]; [ring|rewrite IH; ring]. Qed.

Lemma evaluate_factor_right {B} (x : chain B) f j :
  evaluate x (fun b => f b * j) = evaluate x f * j.
Proof. induction x as [|[b k] x IH]; cbn [evaluate]; [ring|rewrite IH; ring]. Qed.

Lemma evaluate_zero {B} (x : chain B) : evaluate x (fun _ => 0) = 0.
Proof. induction x as [|[b k] x IH]; cbn [evaluate]; [reflexivity|rewrite IH; ring]. Qed.

Lemma evaluate_swap {B C} (x : chain B) (y : chain C) (f : B -> C -> Z) :
  evaluate x (fun b => evaluate y (f b)) =
  evaluate y (fun c => evaluate x (fun b => f b c)).
Proof.
  induction x as [|[b k] x IH]; cbn [evaluate].
  - symmetry. apply evaluate_zero.
  - now rewrite evaluate_sum, evaluate_factor_left, IH.
Qed.

Record directed_complex := {
  dc_basis : Type;
  dc_degree : dc_basis -> nat;
  dc_boundary : dc_basis -> chain dc_basis;
  dc_augmentation : dc_basis -> Z;
  dc_boundary_degree : forall a b k, In (b, k) (dc_boundary a) ->
    S (dc_degree b) = dc_degree a;
  dc_boundary_square : forall a f,
    evaluate (dc_boundary a) (fun b => evaluate (dc_boundary b) f) = 0;
  dc_augmentation_degree : forall a, dc_degree a <> O -> dc_augmentation a = 0;
  dc_augmentation_boundary : forall a, evaluate (dc_boundary a) dc_augmentation = 0
}.

Arguments dc_degree {d} _.
Arguments dc_boundary {d} _.
Arguments dc_augmentation {d} _.
Arguments dc_boundary_degree {d} _ _ _ _.
Arguments dc_boundary_square {d} _ _.
Arguments dc_augmentation_degree {d} _ _.
Arguments dc_augmentation_boundary {d} _.

Definition differential (K : directed_complex) : chain (dc_basis K) -> chain (dc_basis K) :=
  extend (@dc_boundary K).

Lemma boundary_degree_zero (K : directed_complex) (a : dc_basis K) :
  dc_degree a = O -> dc_boundary a = [].
Proof.
  intro degree. destruct (dc_boundary a) as [|[b k] tail] eqn:boundary; [reflexivity|].
  assert (occurs : In (b, k) (dc_boundary a)) by (rewrite boundary; now left).
  pose proof (dc_boundary_degree _ _ _ occurs). lia.
Qed.

Lemma differential_square K (x : chain (dc_basis K)) :
  chain_eq (differential K (differential K x)) [].
Proof.
  intro f. unfold differential. rewrite !evaluate_extend.
  transitivity (evaluate x (fun _ => 0)).
  - apply evaluate_agree. intros. apply dc_boundary_square.
  - apply evaluate_zero.
Qed.

Lemma augmentation_differential K (x : chain (dc_basis K)) :
  evaluate (differential K x) dc_augmentation = 0.
Proof.
  unfold differential. rewrite evaluate_extend.
  transitivity (evaluate x (fun _ => 0)).
  - apply evaluate_agree. intros. apply dc_augmentation_boundary.
  - apply evaluate_zero.
Qed.

(* The directed part consists of the nonnegative combinations of basis elements. *)
Definition positive_chain {B} (x : list B) : chain B := map (fun b => (b, 1)) x.

Lemma evaluate_positive_app {B} (x y : list B) f :
  evaluate (positive_chain (x ++ y)) f =
  evaluate (positive_chain x) f + evaluate (positive_chain y) f.
Proof. unfold positive_chain. now rewrite map_app, evaluate_app. Qed.

Lemma evaluate_positive_cons {B} (b : B) x f :
  evaluate (positive_chain (b :: x)) f = f b + evaluate (positive_chain x) f.
Proof.
  change (1 * f b + evaluate (positive_chain x) f = f b + evaluate (positive_chain x) f).
  ring.
Qed.

Lemma evaluate_positive_occ {B} (eq_dec : forall x y : B, {x = y} + {x <> y}) x a :
  evaluate (positive_chain x) (fun b => if eq_dec b a then 1 else 0) =
  Z.of_nat (count_occ eq_dec x a).
Proof.
  induction x as [|b x IH]; [reflexivity|].
  rewrite evaluate_positive_cons, IH. cbn [count_occ].
  destruct (eq_dec b a); [rewrite Nat2Z.inj_succ|]; lia.
Qed.

Lemma positive_chain_equiv {B} (eq_dec : forall x y : B, {x = y} + {x <> y}) (x y : list B) :
  chain_eq (positive_chain x) (positive_chain y) <-> Permutation x y.
Proof.
  split.
  - intro same. apply (Permutation_count_occ eq_dec). intro a.
    specialize (same (fun b => if eq_dec b a then 1 else 0)).
    rewrite !evaluate_positive_occ in same. lia.
  - intros permutation f. induction permutation; repeat rewrite evaluate_positive_cons;
      try rewrite IHpermutation; try rewrite IHpermutation1, IHpermutation2; ring.
Qed.

Definition tensor_chain {B C} (x : chain B) (y : chain C) : chain (B * C) :=
  extend (fun b => extend (fun c => generator (b, c)) y) x.

Lemma evaluate_tensor {B C} (x : chain B) (y : chain C) f :
  evaluate (tensor_chain x y) f =
  evaluate x (fun b => evaluate y (fun c => f (b, c))).
Proof.
  unfold tensor_chain. rewrite evaluate_extend.
  apply evaluate_agree. intros b k _. rewrite evaluate_extend.
  apply evaluate_agree. intros c j _. apply evaluate_generator.
Qed.

Fixpoint koszul_sign (n : nat) : Z :=
  match n with O => 1 | S k => - koszul_sign k end.

Section Tensor.
Context (K L : directed_complex).

Definition tensor_degree (a : dc_basis K * dc_basis L) : nat :=
  dc_degree (fst a) + dc_degree (snd a).

Definition tensor_boundary (a : dc_basis K * dc_basis L) : chain (dc_basis K * dc_basis L) :=
  let '(b, c) := a in
  tensor_chain (dc_boundary b) (generator c) ++
  scale (koszul_sign (dc_degree b)) (tensor_chain (generator b) (dc_boundary c)).

Definition tensor_augmentation (a : dc_basis K * dc_basis L) : Z :=
  dc_augmentation (fst a) * dc_augmentation (snd a).

Lemma evaluate_tensor_boundary b c f :
  evaluate (tensor_boundary (b, c)) f =
  evaluate (dc_boundary b) (fun b' => f (b', c)) +
  koszul_sign (dc_degree b) * evaluate (dc_boundary c) (fun c' => f (b, c')).
Proof.
  unfold tensor_boundary. rewrite evaluate_app, evaluate_scale, !evaluate_tensor.
  rewrite evaluate_generator. f_equal. apply evaluate_agree.
  intros b' k inside. exact (evaluate_generator c (fun c' => f (b', c'))).
Qed.

Lemma in_scale {B} (x : chain B) b k j :
  In (b, k) (scale j x) -> exists l, In (b, l) x.
Proof.
  unfold scale. intros ((c, l) & eq & occurs)%in_map_iff.
  now inversion eq; subst; exists l.
Qed.

Lemma in_extend {B C} (F : B -> chain C) x c k :
  In (c, k) (extend F x) -> exists b i j, In (b, i) x /\ In (c, j) (F b).
Proof.
  unfold extend. intros ((b, i) & occurs & image)%in_flat_map.
  apply in_scale in image as [j inside]. now exists b, i, j.
Qed.

Lemma in_tensor_chain {B C} (x : chain B) (y : chain C) b c k :
  In ((b, c), k) (tensor_chain x y) ->
  exists i j, In (b, i) x /\ In (c, j) y.
Proof.
  unfold tensor_chain.
  intros (b' & i & j & left & (c' & j' & k' & right & inside)%in_extend)%in_extend.
  destruct inside as [eq|[]]. inversion eq; subst. now exists i, j'.
Qed.

Lemma tensor_boundary_degree a b k : In (b, k) (tensor_boundary a) ->
  S (tensor_degree b) = tensor_degree a.
Proof.
  destruct a as [a c], b as [b d]. unfold tensor_boundary, tensor_degree; cbn [fst snd].
  intros [(i & j & occurs & [eq|[]])%in_tensor_chain |
          (l & (i & j & [eq|[]] & occurs)%in_tensor_chain)%in_scale]%in_app_or;
    inversion eq; subst; apply dc_boundary_degree in occurs; lia.
Qed.

Lemma tensor_boundary_square a f :
  evaluate (tensor_boundary a) (fun b => evaluate (tensor_boundary b) f) = 0.
Proof.
  destruct a as [a b]. rewrite evaluate_tensor_boundary.
  assert (expand_left :
    evaluate (dc_boundary a) (fun a' => evaluate (tensor_boundary (a', b)) f) =
    evaluate (dc_boundary a)
      (fun a' => evaluate (dc_boundary a') (fun a'' => f (a'', b)) +
                 koszul_sign (dc_degree a') * evaluate (dc_boundary b) (fun b' => f (a', b')))).
  { apply evaluate_agree. intros. apply evaluate_tensor_boundary. }
  assert (expand_right :
    evaluate (dc_boundary b) (fun b' => evaluate (tensor_boundary (a, b')) f) =
    evaluate (dc_boundary b)
      (fun b' => evaluate (dc_boundary a) (fun a' => f (a', b')) +
                 koszul_sign (dc_degree a) * evaluate (dc_boundary b') (fun b'' => f (a, b'')))).
  { apply evaluate_agree. intros. apply evaluate_tensor_boundary. }
  rewrite expand_left, expand_right, !evaluate_sum, !evaluate_factor_left, !dc_boundary_square.
  destruct (dc_degree a) as [|n] eqn:degree.
  - rewrite (boundary_degree_zero K a degree). cbn [evaluate]. rewrite evaluate_zero. ring.
  - assert (same_sign :
      evaluate (dc_boundary a)
        (fun a' => koszul_sign (dc_degree a') * evaluate (dc_boundary b) (fun b' => f (a', b'))) =
      evaluate (dc_boundary a)
        (fun a' => koszul_sign n * evaluate (dc_boundary b) (fun b' => f (a', b')))).
    { apply evaluate_agree. intros a' i occurs.
      pose proof (dc_boundary_degree _ _ _ occurs) as lower.
      rewrite degree in lower. now injection lower as ->. }
    rewrite same_sign, evaluate_factor_left, (evaluate_swap (dc_boundary a) (dc_boundary b)).
    cbn [koszul_sign]. ring.
Qed.

Lemma tensor_augmentation_degree a :
  tensor_degree a <> O -> tensor_augmentation a = 0.
Proof.
  destruct a as [a b]. unfold tensor_degree, tensor_augmentation; cbn [fst snd].
  intro nonzero. destruct (dc_degree a) eqn:left.
  - assert (right : dc_degree b <> O) by lia.
    rewrite (dc_augmentation_degree b right); ring.
  - assert (positive : dc_degree a <> O) by lia.
    rewrite (dc_augmentation_degree a positive); ring.
Qed.

Lemma tensor_augmentation_boundary a : evaluate (tensor_boundary a) tensor_augmentation = 0.
Proof.
  destruct a as [a b]. rewrite evaluate_tensor_boundary.
  unfold tensor_augmentation; cbn [fst snd].
  rewrite evaluate_factor_right, evaluate_factor_left, !dc_augmentation_boundary. ring.
Qed.

Definition tensor_complex : directed_complex :=
  {| dc_basis := (dc_basis K * dc_basis L)%type;
     dc_degree := tensor_degree;
     dc_boundary := tensor_boundary;
     dc_augmentation := tensor_augmentation;
     dc_boundary_degree := tensor_boundary_degree;
     dc_boundary_square := tensor_boundary_square;
     dc_augmentation_degree := tensor_augmentation_degree;
     dc_augmentation_boundary := tensor_augmentation_boundary |}.

End Tensor.

Definition point_complex : directed_complex.
Proof.
  refine {| dc_basis := unit; dc_degree := fun _ => O;
            dc_boundary := fun _ => []; dc_augmentation := fun _ => 1 |}.
  - intros a b k [].
  - reflexivity.
  - intros a impossible. exfalso. apply impossible. reflexivity.
  - reflexivity.
Defined.

Fixpoint tensor_product (factors : list directed_complex) : directed_complex :=
  match factors with
  | [] => point_complex
  | K :: rest => tensor_complex K (tensor_product rest)
  end.
