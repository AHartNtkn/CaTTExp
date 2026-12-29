(* A compact contraction target is a pasting context on de Bruijn indices. *)
From CaTTExp.Kernel Require Import CompactContext PastingDeclarations Rules Scope.
From CaTTExp.Facts Require Import ContractionChecks ContractionCompactContext
  ContractionPastingOrder ContractionRank ContractionSurvivorSupport
  ContractionTypedAgreement PastingRenaming RenamingSyntax TypingScope.
Import ListNotations.

Local Definition compact_index names x :=
  match surviving_name_index x names with
  | Some i => i
  | None => length names
  end.

Local Lemma compact_index_enumerates names : NoDup names -> map (compact_index names) names = seq 0 (length names).
Proof.
  induction names as [|x names IH]; [reflexivity|].
  intros distinct. apply NoDup_cons_iff in distinct as [fresh distinct].
  change (compact_index (x :: names) x :: map (compact_index (x :: names)) names =
    0 :: seq 1 (length names)).
  assert (at_head : compact_index (x :: names) x = 0).
  { unfold compact_index. cbn [surviving_name_index]. now rewrite Nat.eqb_refl. }
  rewrite at_head, <- (seq_shift (length names) 0), <- (IH distinct), map_map. f_equal.
  apply map_ext_in. intros y inside. unfold compact_index. cbn [surviving_name_index].
  assert (different : (y =? x) = false) by (apply Nat.eqb_neq; intros ->; contradiction).
  destruct (surviving_name_index_exists names y inside) as [i found].
  now rewrite different, found.
Qed.

Local Lemma compact_type_rename names A : sub_ty (compact_name names) A = ren_ty (compact_index names) A.
Proof.
  rewrite ren_ty_as_sub. apply sub_ty_ext. intros x.
  unfold compact_name, compact_index. now destruct (surviving_name_index x names).
Qed.

Theorem formed_contraction_compact_pasting Σ D st names :
  definitions_ok Σ -> derivable Σ (j_ctx D) -> ct D st ->
  Permutation (rest st) names -> compact_dependency_order (current_dependencies D st) names ->
  pasting (tyat (compact_context D st names)) (seq 0 (length (compact_context D st names))).
Proof.
  intros checked formed [(run & finished) pasted] reorder order.
  pose proof (checked_context_scope Σ checked D formed) as ctx.
  destruct (ranked_prefixes_from_endpoint_closure Σ D st formed ctx
    (formed_contraction_endpoint_closure Σ D checked formed) run) as [scoped _].
  pose proof (Permutation_NoDup reorder (contracts_rest_nodup D st (conj run finished))) as distinct.
  rewrite compact_context_length, <- (compact_index_enumerates names distinct).
  eapply (pasting_rename_on (now D st)).
  - destruct pasted as (T & typed & used). exists T. split; [exact typed|].
    exact (Permutation_trans used reorder).
  - intros x inside. destruct (surviving_name_index_exists names x inside) as [i found].
    unfold compact_index at 1. rewrite found, (compact_type_lookup D st names x i ctx scoped distinct order found).
    apply compact_type_rename.
Qed.

Corollary contraction_pasting_target Σ D st T :
  definitions_ok Σ -> derivable Σ (j_ctx D) -> contracts D st ->
  planar (now D st) T -> Permutation (tree_vars T) (rest st) ->
  let target := compact_context D st (rev (tree_declarations T)) in
  pasting (tyat target) (seq 0 (length target)).
Proof.
  intros checked formed contracted typed used target. unfold target.
  destruct (contraction_pasting_compact_order D st T typed used) as [names order].
  apply (formed_contraction_compact_pasting Σ D st); try assumption.
  split; [exact contracted|]. now exists T.
Qed.
