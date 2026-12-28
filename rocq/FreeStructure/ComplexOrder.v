From Stdlib Require Import Arith.PeanoNat Lists.List ZArith.BinInt Lia.
From CaTTExp.FreeStructure Require Import DirectedComplex.
Import ListNotations.
Open Scope Z_scope.

(* A strict order on basis elements orients every signed differential term.
   For complexes with explicitly signed boundaries this suffices even
   though the boundary is represented by a list of terms. *)
Definition orients_boundary_terms (K : directed_complex)
    (R : dc_basis K -> dc_basis K -> Prop) : Prop :=
  forall a b k, In (b, k) (dc_boundary a) ->
    (k < 0 -> R b a) /\ (0 < k -> R a b).

Definition ordered_boundary_terms (K : directed_complex) : Prop :=
  exists R : dc_basis K -> dc_basis K -> Prop,
    (forall a, ~ R a a) /\ (forall a b c, R a b -> R b c -> R a c) /\
    orients_boundary_terms K R.

Definition basis_coefficient {B} (decide : forall x y : B, {x = y} + {x <> y})
    (b : B) (c : chain B) : Z :=
  evaluate c (fun x => if decide x b then 1 else 0).

Definition strongly_loop_free (K : directed_complex)
    (decide : forall x y : dc_basis K, {x = y} + {x <> y}) : Prop :=
  exists R : dc_basis K -> dc_basis K -> Prop,
    (forall a, ~ R a a) /\ (forall a b c, R a b -> R b c -> R a c) /\
    forall a b, (basis_coefficient decide b (dc_boundary a) < 0 -> R b a) /\
                (0 < basis_coefficient decide b (dc_boundary a) -> R a b).

Local Lemma coefficient_has_term {B} (decide : forall x y : B, {x = y} + {x <> y}) b c :
  (basis_coefficient decide b c < 0 -> exists k, In (b, k) c /\ k < 0) /\
  (0 < basis_coefficient decide b c -> exists k, In (b, k) c /\ 0 < k).
Proof.
  unfold basis_coefficient.
  induction c as [|[a k] c [IHneg IHpos]]; cbn [evaluate]; [split; lia|].
  destruct (decide a b) as [->|different].
  - split; intros sign.
    + destruct (k <? 0) eqn:test.
      * exists k. split; [now left|now apply Z.ltb_lt].
      * apply Z.ltb_ge in test.
        destruct (IHneg ltac:(lia)) as (l & inside & neg).
        exists l. split; [now right|exact neg].
    + destruct (0 <? k) eqn:test.
      * exists k. split; [now left|now apply Z.ltb_lt].
      * apply Z.ltb_ge in test.
        destruct (IHpos ltac:(lia)) as (l & inside & pos).
        exists l. split; [now right|exact pos].
  - split; intros sign.
    + destruct (IHneg ltac:(lia)) as (l & inside & neg).
      exists l. split; [now right|exact neg].
    + destruct (IHpos ltac:(lia)) as (l & inside & pos).
      exists l. split; [now right|exact pos].
Qed.

Theorem ordered_terms_strongly_loop_free K decide :
  ordered_boundary_terms K -> strongly_loop_free K decide.
Proof.
  intros (R & irrefl & trans & signed).
  exists R. split; [exact irrefl|]. split; [exact trans|]. intros a b. split.
  - intros negative.
    destruct (proj1 (coefficient_has_term decide b (dc_boundary a)) negative) as (k & inside & sign).
    exact (proj1 (signed a b k inside) sign).
  - intros positive.
    destruct (proj2 (coefficient_has_term decide b (dc_boundary a)) positive) as (k & inside & sign).
    exact (proj2 (signed a b k inside) sign).
Qed.

Local Lemma in_scaled_term {B} (x : chain B) b k j :
  In (b, k) (scale j x) -> exists l, In (b, l) x /\ k = j * l.
Proof.
  unfold scale. intros H. apply in_map_iff in H as ((a, l) & same & H).
  injection same as -> <-. now exists l.
Qed.

Local Lemma in_extended_term {B C} (F : B -> chain C) x c k :
  In (c, k) (extend F x) ->
  exists b i j, In (b, i) x /\ In (c, j) (F b) /\ k = i * j.
Proof.
  unfold extend. intros H. apply in_flat_map in H as ((b, i) & occurs & image).
  apply in_scaled_term in image as (j & inside & ->).
  now exists b, i, j.
Qed.

Local Lemma in_tensor_term {B C} (x : chain B) (y : chain C) b c k :
  In ((b, c), k) (tensor_chain x y) ->
  exists i j, In (b, i) x /\ In (c, j) y /\ k = i * j.
Proof.
  unfold tensor_chain. intros H.
  apply in_extended_term in H as (b' & i & j & left & inside & ->).
  apply in_extended_term in inside as (c' & j' & k' & right & inside & ->).
  destruct inside as [same|[]]. injection same as first second scalar. subst b' c' k'.
  exists i, j'. repeat split; try assumption. lia.
Qed.

Local Lemma koszul_unit n : koszul_sign n = 1 \/ koszul_sign n = -1.
Proof. induction n as [|n [pos|neg]]; cbn [koszul_sign]; auto; [right|left]; lia. Qed.

Section TensorOrder.
Context (K L : directed_complex) (R : dc_basis K -> dc_basis K -> Prop)
  (S : dc_basis L -> dc_basis L -> Prop).

Local Definition tensor_basis_order (x y : dc_basis (tensor_complex K L)) : Prop :=
  R (fst x) (fst y) \/
    (fst x = fst y /\
      if koszul_sign (dc_degree (fst x)) =? 1
      then S (snd x) (snd y) else S (snd y) (snd x)).

Local Lemma tensor_basis_order_irrefl :
  (forall a, ~ R a a) -> (forall b, ~ S b b) -> forall x, ~ tensor_basis_order x x.
Proof.
  intros irrefl_K irrefl_L [a b] [before|[_ before]]; cbn [fst snd] in *.
  - exact (irrefl_K a before).
  - destruct (koszul_sign (dc_degree a) =? 1); exact (irrefl_L b before).
Qed.

Local Lemma tensor_basis_order_trans :
  (forall a b c, R a b -> R b c -> R a c) ->
  (forall a b c, S a b -> S b c -> S a c) ->
  forall x y z, tensor_basis_order x y -> tensor_basis_order y z -> tensor_basis_order x z.
Proof.
  intros trans_K trans_L [a b] [a' b'] [a'' b''].
  unfold tensor_basis_order. cbn [fst snd].
  intros [before|[-> before]] [later|[-> later]].
  - left. eapply trans_K; eassumption.
  - now left.
  - now left.
  - right. split; [reflexivity|].
    destruct (koszul_sign (dc_degree a'') =? 1); eapply trans_L; eassumption.
Qed.

Local Lemma tensor_orients_boundary_terms :
  orients_boundary_terms K R -> orients_boundary_terms L S ->
  orients_boundary_terms (tensor_complex K L) tensor_basis_order.
Proof.
  intros left right [a b] [a' b'] k.
  cbn [dc_boundary tensor_complex]. unfold tensor_boundary.
  intros [inside|inside]%in_app_or.
  - apply in_tensor_term in inside as (i & j & inside & at_b & ->).
    destruct at_b as [same|[]]. injection same as <- <-.
    destruct (left _ _ _ inside) as [negative positive].
    split; intros sign; left; cbn [fst snd]; [apply negative|apply positive]; lia.
  - apply in_scaled_term in inside as (l & inside & ->).
    apply in_tensor_term in inside as (i & j & at_a & inside & ->).
    destruct at_a as [same|[]]. injection same as <- <-.
    destruct (right _ _ _ inside) as [negative positive].
    unfold tensor_basis_order. cbn [fst snd].
    destruct (koszul_unit (dc_degree a)) as [koszul|koszul].
    + rewrite koszul. split; intros sign; right; split; try reflexivity;
        [apply negative|apply positive]; lia.
    + rewrite koszul. split; intros sign; right; split; try reflexivity;
        [apply positive|apply negative]; lia.
Qed.

End TensorOrder.

Theorem tensor_boundary_terms_ordered K L :
  ordered_boundary_terms K -> ordered_boundary_terms L ->
  ordered_boundary_terms (tensor_complex K L).
Proof.
  intros (R & irrefl_R & trans_R & oriented_R) (S & irrefl_S & trans_S & oriented_S).
  exists (tensor_basis_order K L R S). split.
  - now apply tensor_basis_order_irrefl.
  - split; [now apply tensor_basis_order_trans|now apply tensor_orients_boundary_terms].
Qed.

Theorem tensor_product_boundary_terms_ordered factors :
  Forall ordered_boundary_terms factors -> ordered_boundary_terms (tensor_product factors).
Proof.
  induction 1 as [|K factors head _ tail]; cbn [tensor_product].
  - exists (fun _ _ => False). split; [now intros a|].
    split; [now intros a b c|]. intros a b k [].
  - now apply tensor_boundary_terms_ordered.
Qed.
