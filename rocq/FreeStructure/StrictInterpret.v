From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Lia.
From CaTTExp.FreeStructure Require Import TypingWith Weakening DerivedWithBase GraySupport StrictCell StrictComplex.
Import ListNotations.

Section Interpretation.
Context {K : Type}.

Fixpoint tower_of (t : Tm K) (A : Ty K) : tower :=
  match A with
  | star => base []
  | arr star _ _ => base (top_support t)
  | arr (arr _ _ _ as B) s u => cell_step (tower_of s B) (tower_of u B) (top_support t)
  end.

Definition cell_term (G : Ctx K) (t : Tm K) (A : Ty K) : Prop :=
  match A with
  | star => exists i, t = var i /\ lookup G i = Some star
  | arr B _ _ =>
      exists x y, endpoints A = Some (var x, var y) /\
        lookup G x = Some star /\ lookup G y = Some star /\
        is_cell (tensor_complex G x y) (dim K B) (tower_of t A)
  end.

Lemma top_tower_of t A s u : top (tower_of t (arr A s u)) = top_support t.
Proof. now destruct A. Qed.

Lemma tower_eq_refl T : tower_eq T T.
Proof. induction T; simpl; intuition reflexivity. Qed.

Lemma tower_eq_top T U : tower_eq T U -> bag_eq (top T) (top U).
Proof. destruct T, U; simpl; tauto. Qed.

Lemma same_type_parallel t u A s v :
  parallel (tower_of t (arr A s v)) (tower_of u (arr A s v)).
Proof. destruct A; simpl; [exact I|split; apply tower_eq_refl]. Qed.

Definition coherence_tower (D : Ctx K) A t u :=
  cell_step (tower_of t A) (tower_of u A)
    (if gray_coherence D A t u then [] else top_chain (homs D)).

Theorem coherent_identity_cell D x y B s v t u :
  gray_coherence D (arr B s v) t u = true ->
  is_cell (tensor_complex D x y) (dim K B) (tower_of t (arr B s v)) ->
  is_cell (tensor_complex D x y) (dim K B) (tower_of u (arr B s v)) ->
  tower_eq (tower_of t (arr B s v)) (tower_of u (arr B s v)) ->
  is_cell (tensor_complex D x y) (dim K (arr B s v)) (coherence_tower D (arr B s v) t u).
Proof.
  unfold coherence_tower. intros is_identity source target same.
  rewrite is_identity. cbn [dim is_cell].
  split; [exact source|]. split; [exact target|].
  split; [apply same_type_parallel|].
  split; [|constructor].
  exact (tower_eq_top _ _ same).
Qed.

Definition variable_boundary (G : Ctx K) A : Prop :=
  match A with
  | star => True
  | arr B t u => exists i j, t = var i /\ u = var j /\
      lookup G i = Some B /\ lookup G j = Some B
  end.

Definition pasting_invariant (G : Ctx K) :=
  forall i A, lookup G i = Some A -> variable_boundary G A.

Lemma variable_boundary_extend G C A :
  variable_boundary G A -> variable_boundary (extend G C) A.
Proof.
  destruct A as [|A t u]; [tauto|].
  intros (i & j & -> & -> & src & tgt). exists i, j.
  repeat split; now apply lookup_extend.
Qed.

Lemma invariant_extend (G : Ctx K) A :
  pasting_invariant G -> variable_boundary (extend G A) A ->
  pasting_invariant (extend G A).
Proof.
  intros valid added i B lookup_B. cbn [lookup] in lookup_B.
  destruct (Nat.eqb i (len G)).
  - now injection lookup_B as <-.
  - apply variable_boundary_extend. exact (valid i B lookup_B).
Qed.

Lemma pasting_dangling_invariant G i A :
  dangling G i A -> pasting_invariant G /\ lookup G i = Some A.
Proof.
  intros d. induction d as [|G i A d [valid found]|G i A x y d [valid found]].
  - split; [|reflexivity].
    apply invariant_extend; [discriminate|exact I].
  - split.
    + apply invariant_extend.
      * apply invariant_extend; [exact valid|].
        exact (variable_boundary_extend G A A (valid i A found)).
      * exists i, (len G). repeat split.
        -- apply lookup_extend, lookup_extend. exact found.
        -- apply lookup_extend. apply last_lookup.
    + exact (last_lookup (extend G A) (arr A (var i) (var (len G)))).
  - split; [exact valid|].
    destruct (valid i _ found) as (a & b & source & target & _ & lookup_b).
    now injection target as ->.
Qed.

Theorem pasting_context_invariant G : pasting G -> pasting_invariant G.
Proof. intros [D i d]. exact (proj1 (pasting_dangling_invariant D i star d)). Qed.

Lemma variable_top i A s u :
  top (tower_of (var i) (arr A s u)) = [[i]].
Proof. now rewrite top_tower_of. Qed.

Lemma variable_tensor_basis G i A s t x y :
  lookup G i = Some (arr A s t) -> endpoints (arr A s t) = Some (var x, var y) ->
  tensor_basis G x y (dim K A) [i].
Proof.
  intros found ends. unfold tensor_basis. cbn [composable degree].
  split.
  - exists y. unfold variable_endpoints. now rewrite found, ends.
  - unfold hom_degree. rewrite found. cbn [dim]. lia.
Qed.

Theorem variable_cell G A :
  pasting_invariant G -> forall i, lookup G i = Some A -> cell_term G (var i) A.
Proof.
  intros valid. induction A as [|A IH t u]; intros i found.
  - exists i. now split.
  - destruct (valid i _ found) as (s & v & -> & -> & found_s & found_v).
    destruct A as [|A x y].
    + exists s, v. split; [reflexivity|].
      split; [exact found_s|]. split; [exact found_v|].
      change (is_cell (tensor_complex G s v) 0 (base [[i]])).
      exists [i]. split; [reflexivity|].
      exact (variable_tensor_basis G i star (var s) (var v) s v found eq_refl).
    + destruct (IH s found_s) as (a & b & ends & found_a & found_b & cell_s).
      destruct (IH v found_v) as (a' & b' & ends' & _ & _ & cell_v).
      rewrite ends in ends'. injection ends' as <- <-.
      exists a, b. split; [exact ends|].
      split; [exact found_a|]. split; [exact found_b|].
      cbn [tower_of dim is_cell].
      split; [exact cell_s|]. split; [exact cell_v|].
      split; [apply same_type_parallel|].
      split.
      * unfold chain_equation, boundary_bag. try rewrite !variable_top.
        cbn [top top_support flat_map tensor_complex boundary_piece tensor_boundary coordinate_face].
        unfold coordinate_face. rewrite found. destruct A; simpl; apply perm_swap.
      * constructor; [exact (variable_tensor_basis G i (arr A x y) (var s) (var v) a b found ends)
                     |constructor].
Qed.

End Interpretation.
