(* Scope of component constructors built from recorded sources. *)
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import MorphismAtomScope MorphismSourceWeakening NamedScope
  ScopeTraversal StructureSourceScope WhiskScope.

Lemma scoped_generic_sources_from_records n self d es a σ ones :
  (forall n E Y q, scoped_tm n E -> scoped_tm n Y -> scoped_tm n q ->
    scoped_tm n (fst (self E Y q))) ->
  scoped_sg n (Sg d es) ->
  length σ = total entry_size es -> scoped_args n σ -> scoped_args n ones ->
  Forall (scoped_recorded_source n es) (sources a) ->
  scoped_generic_sources n self d es a σ ones.
Proof.
  intros self_scope signature σ_width σ_scope ones_scope sources_scope.
  unfold scoped_generic_sources. cbn zeta.
  set (k := total entry_size es) in *.
  set (m := total mor_size es) in *.
  set (K := k+m) in *.
  set (es' := entries (wk_sg K (Sg d es))).
  assert (sig_scope : scoped_sg (K+n) (Sg d es')).
  { change (scoped_tm (K+n) (wk K (gen (Sg d es) 0))). now apply wk_tm_scope_iff. }
  assert (k' : total entry_size es' = k) by apply weakened_signature_size.
  assert (m' : total mor_size es' = m) by apply weakened_signature_mor_size.
  apply atom_source_maps_scope; [exact self_scope|exact sig_scope| | | | | | | |].
  - now rewrite length_map, k'.
  - now apply scoped_args_wk.
  - now rewrite vs_length, k'.
  - apply scoped_variable_list. unfold K. lia.
  - now rewrite vs_length, m'.
  - apply scoped_variable_list. unfold K. lia.
  - now apply scoped_args_wk.
  - now apply scoped_recorded_atom_sources_weakening.
Qed.

Lemma one_at_scope_from_records n self d es a σ ones x Xs Z :
  (forall n E Y q, scoped_tm n E -> scoped_tm n Y -> scoped_tm n q ->
    scoped_tm n (fst (self E Y q))) ->
  scoped_sg n (Sg d es) ->
  base_of (view (atom_ty a)) = Some (Xs, Z) ->
  length (sources a) <= length Xs ->
  scoped_ty (total entry_size es+n) (atom_ty a) ->
  length σ = total entry_size es -> scoped_args n σ ->
  length ones = total mor_size es -> scoped_args n ones ->
  scoped_tm n x ->
  Forall (scoped_recorded_source n es) (sources a) ->
  scoped_tm n (one_at self d es a σ ones x).
Proof.
  intros self_scope signature base width annotation σ_width σ_scope ones_width ones_scope
    x_scope sources_scope.
  apply one_at_scope; [exact signature|exact σ_scope| |].
  - eapply gen_C_scope; [exact base|exact width|exact annotation|].
    now apply scoped_generic_sources_from_records.
  - eapply point_of_scope; [exact base|exact width| |exact σ_scope|exact x_scope|].
    + now rewrite σ_width.
    + now apply atom_source_maps_scope.
Qed.

Lemma comp_at_scope_from_records n self d es a σ τ h ones x y Xs Z :
  (forall n E Y q, scoped_tm n E -> scoped_tm n Y -> scoped_tm n q ->
    scoped_tm n (fst (self E Y q))) ->
  scoped_sg n (Sg d es) ->
  base_of (view (atom_ty a)) = Some (Xs, Z) ->
  length (sources a) <= length Xs ->
  scoped_ty (total entry_size es+n) (atom_ty a) ->
  length σ = total entry_size es -> scoped_args n σ ->
  length τ = total entry_size es -> scoped_args n τ ->
  length h = total mor_size es -> scoped_args n h ->
  length ones = total mor_size es -> scoped_args n ones ->
  scoped_tm n x -> scoped_tm n y ->
  Forall (scoped_recorded_source n es) (sources a) ->
  scoped_ty n (comp_at self d es a σ τ h ones x y).
Proof.
  intros self_scope signature base width annotation σ_width σ_scope τ_width τ_scope
    h_width h_scope ones_width ones_scope x_scope y_scope sources_scope.
  assert (scoped_hom n (hom_of (along self d es a σ τ h ones y)) /\
    scoped_tm n (term (along self d es a σ τ h ones y))) as [along_hom along_term].
  {
    eapply along_scope; [exact base|exact width| |exact τ_scope|exact y_scope|].
    - now rewrite τ_width.
    - now apply atom_source_maps_scope.
  }
  refine (comp_at_scope n self d es a σ τ h ones x y
    signature σ_scope τ_scope h_scope _ _ along_hom along_term).
  - eapply gen_C_scope; [exact base|exact width|exact annotation|].
    now apply scoped_generic_sources_from_records.
  - eapply point_of_scope; [exact base|exact width| |exact σ_scope|exact x_scope|].
    + now rewrite σ_width.
    + now apply atom_source_maps_scope.
Qed.
