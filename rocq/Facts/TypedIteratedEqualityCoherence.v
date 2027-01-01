(* A typed operation-free comparison of equality witnesses is coherent
   whenever its context has a complete pasting contraction. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractedSCEquivariance RenamingSyntax TypedEqualityTowers.

Theorem typed_iterated_equality_coherent Sigma Gamma g h A l r x y st :
  definitions_ok Sigma ->
  ct Gamma st ->
  Forall operation_free_ty Gamma ->
  derivable Sigma (j_ty Gamma (cell Eq g (cell Eq h A l r) x y)) ->
  operation_free_ty (cell Eq g (cell Eq h A l r) x y) ->
  coherent Gamma (cell Eq g (cell Eq h A l r) x y).
Proof.
  intros checked contracted free_ctx typed free_type.
  split; [discriminate|]. split; [exact free_ctx|]. split; [exact free_type|].
  exists st. split; [exact contracted|].
  destruct (formed_contracted_SC_coordinates Sigma Gamma st _ checked contracted typed free_ctx free_type)
    as (Delta & B & rho & undo & pasted & B_type & B_free & recovered & inverse & _ & _ & _ & sc).
  apply sc.
  assert (back : ren_ty undo (sub_ty (kappa st) (cell Eq g (cell Eq h A l r) x y)) = B).
  { rewrite recovered, (ren_ty_ren rho undo (fun i => i)), ren_ty_id; [reflexivity|exact inverse]. }
  change (cell Eq g (cell Eq h (ren_ty undo (sub_ty (kappa st) A))
    (ren undo (sub (kappa st) l)) (ren undo (sub (kappa st) r)))
    (ren undo (sub (kappa st) x)) (ren undo (sub (kappa st) y)) = B) in back.
  rewrite <- back in B_type, B_free |- *.
  destruct (well_formed_iterated_equality_SC Sigma Delta g h
      (ren_ty undo (sub_ty (kappa st) A))
      (ren undo (sub (kappa st) l)) (ren undo (sub (kappa st) r))
      (ren undo (sub (kappa st) x)) (ren undo (sub (kappa st) y))
      checked pasted B_type B_free) as (_ & _ & _ & _ & result).
  exact result.
Qed.
