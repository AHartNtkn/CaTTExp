(* A basis without loops: a chain with no boundary is empty, so the empty chain and the total
   chain are the only cells of their type (notes/three-simplifications.md §1.1).

   The generators of a pasting context, and of the tensor of its homs, have an order in which the
   sources of a generator come before it and its targets after it (StrictOrder.v). Take the last
   generator m of a chain c. A target of m comes after m, so it is a source only of generators
   after m, and c has none. So it does not cancel in ∂c. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Lia.
From CaTTExp Require Import Syntax Pasting GrayBasis StrictCell StrictComplex StrictInterpret StrictOrder StrictFaces.
Import ListNotations.

Section NoCycle.
Context {T : Type} (G : Ctx T) (x y : nat).
Hypothesis diagram : pasting G.
Local Notation C := (tensor_complex G x y).

Lemma last_generator r (c : bag) : c <> [] -> exists m, In m c /\ forall z, In z c -> ~ tensor_lt G r true m z.
Proof.
  induction c as [|w c IH]; [easy|]. intros _. destruct c as [|v c].
  - exists w. split; [now left|]. intros z [<-|[]]. apply tensor_lt_irrefl.
  - destruct IH as (m & here & last_); [easy|]. destruct (tensor_lt_dec G r true m w) as [lt|ge].
    + exists w. split; [now left|]. intros z [<-|in_]; [apply tensor_lt_irrefl|]. intros lt'. exact (last_ z in_ (tensor_lt_trans G r true _ _ _ lt lt')).
    + exists m. split; [now right|]. intros z [<-|in_]; auto.
Qed.

(* A chain with no boundary is empty *)
Theorem no_cycle n c : Forall (basis C (S n)) c -> bag_eq (boundary_bag C true c) (boundary_bag C false c) -> c = [].
Proof.
  intros graded closed. destruct c as [|v c0] eqn:shape; [reflexivity|]. rewrite <- shape in *. exfalso.
  destruct (pasting_order G diagram) as [r oriented].
  destruct (last_generator r c ltac:(now rewrite shape)) as (m & here & last_).
  pose proof (proj1 (Forall_forall _ _) graded m here) as [path deg].
  destruct (tensor_face_exists G (pasting_context_invariant G diagram) true m x y path ltac:(lia)) as [a face].
  assert (target : In a (boundary_bag C true c)) by (apply in_flat_map; eauto).
  apply (Permutation_in _ closed) in target. apply in_flat_map in target as (z & in_z & source).
  apply (last_ z in_z). apply (tensor_face_order G r oriented) in face, source. cbn [negb] in *.
  apply (tensor_reverse G r) in face. exact (tensor_lt_trans G r true _ _ _ face source).
Qed.

(* So a cell s → u is alone if it is part of every other one, or every other one is part of it *)
Lemma cancel_chain c d s u : chain_equation C c s u -> chain_equation C (c ++ d) s u -> bag_eq (boundary_bag C true d) (boundary_bag C false d).
Proof.
  intros one two. apply bag_counts. intros a. apply (proj1 (bag_counts _ _)) with (a := a) in one, two.
  unfold boundary_bag in *. rewrite !flat_map_app, !count_occ_app in *. rewrite ?count_occ_app in *. lia.
Qed.
Theorem alone_over n c d s u : Forall (basis C (S n)) (c ++ d) -> chain_equation C c s u -> chain_equation C (c ++ d) s u -> d = [].
Proof. intros graded one two. apply Forall_app in graded as [_ graded]. exact (no_cycle n d graded (cancel_chain c d s u one two)). Qed.

(* Equal ends: only the empty chain *)
Theorem alone_empty n d s u : bag_eq s u -> Forall (basis C (S n)) d -> chain_equation C d s u -> d = [].
Proof. intros same graded two. apply (alone_over n [] d s u); auto. Qed.
End NoCycle.
