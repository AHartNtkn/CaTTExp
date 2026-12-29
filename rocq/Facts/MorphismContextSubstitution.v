(* The morphism context is computed with each earlier component protected. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import LiftSignatureSubstitution SignatureSourceSubstitution
  SignaturePlacedContextSubstitution SignatureContextSubstitution PlacesAmbientPlacement
  PlacesAmbientFrame PlacesAmbientSyntax ConeSubstitution RuleWidths SourceSubstitution
  StructureSourceSubstitution ScopeTraversal Substitution.
Import ListNotations.

Local Lemma scoped_context_substitution n m f T :
  (forall i, i < n -> scoped_tm m (f i)) ->
  scoped_ctx n T -> scoped_ctx m (sub_ctx f T).
Proof.
  intros action. induction T as [|A T IH]; [exact (fun p => p)|].
  intros [head tail]. change
    (scoped_ty (length (sub_ctx f T) + m) (sub_ty (up_sub (length T) f) A) /\
      scoped_ctx m (sub_ctx f T)).
  rewrite sub_ctx_length. split; [|now apply IH].
  apply (substitute_ty_scope _ (length T + n)); [|exact head].
  intros i within.
  destruct (Nat.lt_ge_cases i (length T)) as [inside|outside].
  - rewrite up_sub_keeps by exact inside. cbn [scoped_tm]. lia.
  - replace i with (length T + (i - length T)) by lia.
    rewrite up_sub_shift. apply wk_tm_scope_iff, action. lia.
Qed.

Lemma morphism_signature_weakening (slices : aligned_slice_ambient_transport) n k d es m :
  all_entries m [] [] None es -> scoped_sg n (Sg d es) -> scoped_ctx n (sg_ctx es) ->
  let P := wk_sg k (Sg d es) in
  all_entries m [] [] None (entries P) /\
  scoped_sg (k + n) P /\ scoped_ctx (k + n) (sg_ctx (entries P)).
Proof.
  intros placed signature context P.
  destruct (placement_ambient_transport slices) as (_ & _ & _ & entries_place & _).
  set (f := fun i => var (k + i)).
  assert (shift : P = sub_sg f (Sg d es)) by apply ConeSubstitution.wk_sg_as_sub.
  split.
  - pose proof (entries_place _ _ _ _ _ placed f) as image.
    change (all_entries m [] [] None (substitute_entries (up_sub 0 f) es)) in image.
    rewrite (PlacesAmbientPlacement.substitute_entries_zero_lift f es) in image.
    rewrite shift, substitute_entries_direction. exact image.
  - split.
    + subst P. unfold wk_sg.
      destruct (ScopeTraversal.renaming_scope false) as (_ & _ & _ & scope_act & _).
      apply (scope_act _ n); [|exact signature].
      intros i bound. change (k + i < k + n). lia.
    + pose proof (placed_signature_context_action f d m [] [] None es placed [] es eq_refl) as display.
      rewrite shift, display. apply (scoped_context_substitution n); [|exact context].
      intros i bound. change (k + i < k + n). lia.
Qed.

Lemma mor_ctx_checked_substitution (slices : aligned_slice_ambient_transport)
    n f m d es σ τ ones :
  all_entries m [] [] None es -> scoped_sg n (Sg d es) -> scoped_ctx n (sg_ctx es) ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length ones = total mor_size es ->
  sub_ctx f (mor_ctx (Sg d es) σ τ ones) =
  mor_ctx (sub_sg f (Sg d es)) (sub_args f σ) (sub_args f τ) (sub_args f ones).
Proof.
  intros placed signature context widthσ widthτ widthones.
  unfold mor_ctx. rewrite substituted_signature_mor_size.
  rewrite SignatureContextSubstitution.sub_ctx_numbered_parts.
  apply map_ext_in. intros i member. apply in_rev in member. apply in_seq in member.
  set (P := wk_sg i (Sg d es)).
  set (F := up_sub i f).
  assert (direction : dir_of P = d) by reflexivity.
  assert (same : Sg d (entries P) = P) by reflexivity.
  assert (size : total entry_size (entries P) = total entry_size es).
  { unfold P. rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction.
    apply substitute_entries_size. }
  assert (mor : total mor_size (entries P) = total mor_size es).
  { exact (RuleWidths.wk_signature_mor_length i (Sg d es)). }
  destruct (morphism_signature_weakening slices n i d es m placed signature context)
    as (weak_placed & weak_signature & weak_context).
  cbv zeta in weak_placed, weak_signature, weak_context. fold P in weak_placed, weak_signature, weak_context.
  pose proof (placed_signature_cut_atoms_substitution F d m [] [] None (entries P) weak_placed) as atoms.
  assert (action := mor_ty_checked_substitution (i + n) F m d (entries P) i
    (map (wk i) σ) (map (wk i) τ) (vs 0 i) (map (wk i) ones) weak_placed).
  rewrite same in action.
  cbv beta. fold P F. change (dir_of (Sg d es)) with d.
  rewrite action; try assumption.
  - unfold F. rewrite !subst_wk_args, subst_vs_local by lia.
    rewrite <- (substitute_entries_direction (up_sub i f) P).
    unfold P. rewrite subst_weakened_signature.
    reflexivity.
  - rewrite mor. exact (Logic.proj2 member).
  - now rewrite length_map, size.
  - now rewrite length_map, size.
  - unfold vs. now rewrite length_map, length_seq.
  - now rewrite length_map, mor.
Qed.
