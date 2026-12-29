(* Images of generators when each vertex is instantiated by a single variable. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CoherenceDomain NullaryWhiskCoherence.
Import ListNotations.

Fixpoint rename_generator (rho : nat -> nat) (G : gcell) : gcell :=
  match G with
  | GE X => GE (rho X)
  | GN c Gs => GN (rho c) (map (rename_generator rho) Gs)
  end.

Lemma image_of_variable_arguments D names (rho : nat -> nat) v :
  (forall X, In X names -> D X = star -> v X = [GE (rho X)]) ->
  (forall c Xs Z, In c names -> base_of (view (D c)) = Some (map var Xs, var Z) ->
    v c = [GN (rho c) (map GE (map rho Xs))]) ->
  forall G ins Z, piece D names G ins Z -> image v G = [rename_generator rho G].
Proof.
  intros objects maps.
  assert (both :
    (forall G ins Z, piece D names G ins Z -> image v G = [rename_generator rho G]) /\
    (forall Gs ins roots, pieces D names Gs ins roots ->
      NullaryWhiskCoherence.image_args v Gs = [map (rename_generator rho) Gs] /\ length Gs = length roots)).
  { apply CoherenceDomain.piece_pieces_ind.
    - intros X inside object. exact (objects X inside object).
    - intros c Xs Z Gs ins label point base _ built [args len].
      cbn [image rename_generator]. fold (NullaryWhiskCoherence.image_args v Gs).
      rewrite args, (maps c Xs Z label base). cbn [flat_map map app graft].
      fold NullaryWhiskCoherence.graft_children.
      pose proof (NullaryWhiskCoherence.graft_edges (map (rename_generator rho) Gs) (map rho Xs) []
        ltac:(now rewrite !length_map)) as slots.
      now rewrite !app_nil_r in slots; rewrite slots.
    - split; reflexivity.
    - intros G Gs ins more X Xs built head forest [tail width].
      change (flat_map (fun K => map (cons K) (NullaryWhiskCoherence.image_args v Gs))
        (image v G) = [map (rename_generator rho) (G :: Gs)] /\ length (G :: Gs) = length (X :: Xs)).
      rewrite head, tail. cbn [flat_map map app length]. now rewrite width. }
  exact (Logic.proj1 both).
Qed.
