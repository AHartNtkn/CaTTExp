(* Coherence checking reduces to soundness of the unique-cell search on pastings. *)
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import CoherenceChecks ContractionChecks CoherenceEvaluation.

Theorem coherent_b_sound_with_one fuel
    (one_sound : forall D xs A z, NoDup xs -> pasting D xs -> one fuel D xs A = Some z -> the_cell D xs A z)
    Θ A : coherent_b fuel Θ A = true -> coherent Θ A.
Proof.
  unfold coherent_b, coherent. rewrite !andb_true_iff.
  intros [[[nonstar context] type] search].
  split; [intros ->; discriminate |].
  split.
  - apply Forall_forall. rewrite forallb_forall in context.
    intros B inside. now apply free_ty_reflect, context.
  - split; [now apply free_ty_reflect |].
    destruct (contract Θ) as [st|] eqn:contracted; [|discriminate].
    cbn zeta in search. apply andb_true_iff in search as [tree search].
    apply pasting_b_sound in tree.
    destruct (one fuel (now Θ st) (rest st) (sub_ty (kappa st) A)) as [z|] eqn:cell;
      [|discriminate].
    exists st. split.
    + split; [now apply contract_sound | exact tree].
    + exists z. apply one_sound; [now apply (contract_rest_nodup Θ) | exact tree | exact cell].
Qed.

Theorem coherent_b_sound fuel
    (find_map_sound : forall D xs Xs Z z,
      NoDup xs -> pasting D xs -> find_map D xs Xs Z = Some z ->
      exactly_one (is_map D xs Xs Z) z)
    (find_cell_sound : forall D xs g Xs Z n a b z,
      NoDup xs -> pasting D xs -> find_cell D xs g Xs Z (S n) a b = Some z ->
      exactly_one (is_cell D xs g Xs Z (S n) a b) z)
    Θ A : coherent_b fuel Θ A = true -> coherent Θ A.
Proof.
  apply coherent_b_sound_with_one, (one_sound find_map_sound find_cell_sound).
Qed.
