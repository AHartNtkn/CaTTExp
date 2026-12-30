(* Recover the covariant legs used by the checked over-cell transport. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import LastCommaCovariance MorphismAtomScope OverCellTransportBase PartSourceArity
  PlacesAmbientSyntax RelativePlacementTransport SourceSubstitution StructuredRowTargets StructuredSecondTargets.
Import ListNotations.

Local Lemma field_el_domain_after_prefix es pad A R F :
  all_entries AnySignature [] [] None (field A R :: es) -> detached_prefix pad ->
  let W := wk_ty (total entry_size pad) A in
  el_of (pad ++ es) (target_of W) = Some F ->
  exists S, inputs (view W) = [S] /\ cov (pad ++ es) [] None S.
Proof.
  intros entries_ok detached W found.
  assert (field_ok : entry_ok AnySignature [] [] None es (field A R)) by now inversion entries_ok.
  assert (maps : of_maps A) by now inversion field_ok.
  assert (endpoints : between AnySignature [] [] None es (fst (base_type A)) (snd (base_type A))) by now inversion field_ok.
  assert (sources : Forall (cov es [] None) (fst (base_type A))).
  { inversion endpoints; try discriminate. now rewrite app_nil_r in *. }
  assert (family_guard : el_of es (target_of A) <> None -> length (fst (base_type A)) = 1).
  {
    intro present. inversion field_ok; subst.
    match goal with guard : el_of es (target_of A) <> None -> _ |- _ =>
      exact (Logic.proj2 (guard present))
    end.
  }
  set (n := total entry_size pad) in *.
  pose proof (map_type_base A maps) as base.
  destruct (base_type A) as [Xs Z].
  assert (viewW : base_of (view W) = Some (map (wk n) Xs, wk n Z)).
  { unfold W, wk_ty, wk. now rewrite renamed_hom_base, base. }
  assert (outputW : output (view W) = wk n Z).
  { unfold output. now rewrite viewW. }
  assert (old_output : output (view A) = Z).
  { unfold output. now rewrite base. }
  unfold target_of in found, family_guard. rewrite outputW in found. rewrite old_output in family_guard.
  destruct Z as [i| | | | | | | | |]; try solve [
    change (el_of (pad ++ es) 0 = Some F) in found;
    rewrite el_of_zero in found; discriminate
  ].
  change (el_of (pad ++ es) (total entry_size pad + i) = Some F) in found.
  rewrite el_of_at_detached_suffix in found by exact detached.
  assert (present : el_of es i <> None).
  { intro absent. now rewrite absent in found. }
  specialize (family_guard present).
  destruct Xs as [|S Xs]; cbn [fst length] in family_guard; [discriminate|].
  assert (empty : Xs = []) by (destruct Xs; [reflexivity|discriminate]).
  subst Xs.
  exists (wk n S). split.
  - unfold inputs. now rewrite viewW.
  - apply covariance_after_detached_prefix; [exact detached|].
    exact (Forall_inv sources).
Qed.

Local Lemma declared_el_domain es A R o F :
  all_entries AnySignature [] [] None es -> declared es = (A,R,o) ->
  el_of es (target_of A) = Some F ->
  exists S, inputs (view A) = [S] /\ cov es [] None S.
Proof.
  intros entries_ok declaration found.
  destruct es as [|e es]; [injection declaration as <- <- <-; now rewrite el_of_zero in found|].
  destruct e as [|B|v s|C records|t|w r|t u bs r|k F0 G r bs|w r|t r|F0 G r bs];
    cbn [declared] in declaration; try (injection declaration as <- <- <-; now rewrite el_of_zero in found).
  - injection declaration as <- <- <-.
    exact (field_el_domain_after_prefix es [field C records] C records F entries_ok I found).
  - destruct es as [|older es]; [injection declaration as <- <- <-; now rewrite el_of_zero in found|].
    destruct older as [|B'|v' s'|D records'|t'|w' r'|a b faces rs|k F0 G0 r0 faces|w' r'|t' r'|F0 G0 r0 faces]; cbn [declared] in declaration;
      try (injection declaration as <- <- <-; now rewrite el_of_zero in found).
    injection declaration as <- <- <-.
    assert (tail : all_entries AnySignature [] [] None (field D records' :: es)) by now inversion entries_ok.
    exact (field_el_domain_after_prefix es [over t; field D records'] D records' F tail I found).
Qed.

Local Lemma transport_low_source_covariance es F H :
  0 < dim H ->
  cov es [] None (nth 0 (inputs H) (var 0)) ->
  cov es [] None (output H) ->
  cov es [] None (fam_total F) ->
  cov es [] None (transport_low_source F H).
Proof.
  intros positive source target total.
  unfold dim in positive. unfold transport_low_source.
  destruct (faces H) as [|[[k u] v] rest]; [cbn [length] in positive; lia|].
  set (E := fam_total F). set (S := nth 0 (inputs H) (var 0)). set (X := output H).
  apply covariance_of_pull.
  - exact (covariance_after_detached_prefix [carrier] es E I total).
  - exact (covariance_after_detached_prefix [canonical_first E; carrier] es S I source).
  - exact (covariance_after_detached_prefix [canonical_second S; canonical_first E; carrier] es X I target).
Qed.

Theorem placed_cell_transport_covariance es A R o k g B t u F :
  all_entries AnySignature [] [] None es ->
  declared es = (A, R, o) -> A = cell k g B t u ->
  el_of es (target_of A) = Some F ->
  cov es [] None (transport_low_source F (view A)) /\
  cov es [] None (fam_total F) /\ cov es [] None (output (view A)).
Proof.
  intros entries_ok declaration shape found.
  destruct (declared_el_domain es A R o F entries_ok declaration found) as (S & inputs & source).
  assert (total : cov es [] None (fam_total F)).
  { destruct (el_lookup_total_is_place _ _ _ found) as (j & -> & point). now apply cov_carrier. }
  assert (target : cov es [] None (output (view A))).
  {
    unfold target_of in found. destruct (output (view A)); try (now rewrite el_of_zero in found).
    apply cov_carrier. exact (StructuredSecondTargets.el_lookup_carrier_is_place _ _ _ found).
  }
  split; [|now split].
  apply transport_low_source_covariance; [|now rewrite inputs|exact target|exact total].
  rewrite shape. unfold dim. cbn [view faces]. rewrite length_app. cbn [length]. lia.
Qed.
