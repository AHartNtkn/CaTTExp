(* Scope of the structural terms in component types of morphisms. *)
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import MorphismWhiskScope NamedScope ScopeTraversal
  StructureSourceScope Substitution WhiskScope.

Lemma substituted_hom_base A f :
  base_of (view (sub_ty f A)) =
  option_map (fun '(Xs, Z) => (map (sub f) Xs, sub f Z)) (base_of (view A)).
Proof.
  induction A as [|Xs Z|k g A IH x y]; [reflexivity|reflexivity|exact IH].
Qed.

Lemma renamed_hom_base A f :
  base_of (view (ren_ty f A)) =
  option_map (fun '(Xs, Z) => (map (ren f) Xs, ren f Z)) (base_of (view A)).
Proof.
  induction A as [|Xs Z|k g A IH x y]; [reflexivity|reflexivity|exact IH].
Qed.

Lemma along_scope n self d es a σ τ h ones x Xs Z :
  base_of (view (atom_ty a)) = Some (Xs, Z) ->
  length (sources a) <= length Xs ->
  scoped_ty (length τ+n) (atom_ty a) -> scoped_args n τ ->
  scoped_tm n x ->
  scoped_plug_arguments n (map (source_map self d es σ τ h ones) (sources a)) ->
  let output := along self d es a σ τ h ones x in
  scoped_hom n (hom_of output) /\ scoped_tm n (term output).
Proof.
  intros base width annotation args term_scope plugs_scope.
  assert (sub_type : scoped_ty n (sub_ty (at_ τ) (atom_ty a))).
  { exact (Logic.proj2 (partial_substitution_ty_scope n τ (atom_ty a) args) annotation). }
  assert (sub_base : base_of (view (sub_ty (at_ τ) (atom_ty a))) =
    Some (map (sub (at_ τ)) Xs, sub (at_ τ) Z)).
  { now rewrite substituted_hom_base, base. }
  unfold along, whisk.
  eapply whisk_no_post_scope; [exact sub_base| |now apply view_scope|exact term_scope|exact plugs_scope].
  now rewrite !length_map.
Qed.

Lemma atom_source_maps_scope n self d es σ τ h ones sources :
  (forall n E Y q, scoped_tm n E -> scoped_tm n Y -> scoped_tm n q ->
    scoped_tm n (fst (self E Y q))) ->
  scoped_sg n (Sg d es) ->
  length σ = total entry_size es -> scoped_args n σ ->
  length τ = total entry_size es -> scoped_args n τ ->
  length h = total mor_size es -> scoped_args n h -> scoped_args n ones ->
  Forall (scoped_recorded_source n es) sources ->
  scoped_plug_arguments n (map (source_map self d es σ τ h ones) sources).
Proof.
  intros self_scope signature σ_width σ_scope τ_width τ_scope h_width h_scope ones_scope scopes.
  induction scopes as [|src sources head rest IH]; [exact (conj I I)|].
  destruct IH as [tail_inputs tail_maps].
  cbn [map].
  destruct (source_map self d es σ τ h ones src) as [[inputs f]|] eqn:computed.
  - destruct (recorded_source_map_scope self self_scope n d es σ τ h ones src (inputs, f)
      signature σ_width σ_scope τ_width τ_scope h_width h_scope ones_scope head computed)
      as [source_inputs source_map_scope].
    split; [|exact (conj source_map_scope tail_maps)].
    unfold scoped_args in *. cbn [plug_ob_args flat_map].
    now apply scoped_all_app.
  - exact (conj tail_inputs tail_maps).
Qed.

Local Lemma whisk_no_post_hom_irrelevant fuel H ps x y :
  hom_of (whisk_ fuel ps None (Cel H x)) = hom_of (whisk_ fuel ps None (Cel H y)).
Proof.
  destruct fuel; cbn [whisk_ hom_of]; destruct (trivial ps None) eqn:plain; try reflexivity.
  destruct (plug_obs (S (length (inputs H))) ps) as [[D1 qs] o1].
  destruct (plug_maps o1 0 qs) as [[D3 ks] o3]. reflexivity.
Qed.

Lemma point_of_scope n self d es a σ ones x Xs Z :
  base_of (view (atom_ty a)) = Some (Xs, Z) ->
  length (sources a) <= length Xs ->
  scoped_ty (length σ+n) (atom_ty a) -> scoped_args n σ ->
  scoped_tm n x ->
  scoped_plug_arguments n (map (source_map self d es σ σ ones ones) (sources a)) ->
  scoped_tm n (point_of self d es a σ ones x).
Proof.
  intros base width annotation σ_scope x_scope plugs.
  exact (Logic.proj2 (along_scope n self d es a σ σ ones ones x Xs Z
    base width annotation σ_scope x_scope plugs)).
Qed.

(* Scope of the actual source maps used under the generic telescope of (mor). *)
Definition scoped_generic_sources n self d es a σ ones :=
  let k := total entry_size es in
  let m := total mor_size es in
  let K := k + m in
  let es' := entries (wk_sg K (Sg d es)) in
  scoped_plug_arguments (K+n)
    (map (source_map self d es' (map (wk K) σ) (vs m k) (vs 0 m)
      (map (wk K) ones)) (sources (wk_atom k K a))).

Lemma gen_C_scope n self d es a σ ones Xs Z :
  base_of (view (atom_ty a)) = Some (Xs, Z) ->
  length (sources a) <= length Xs ->
  scoped_ty (total entry_size es+n) (atom_ty a) ->
  scoped_generic_sources n self d es a σ ones ->
  scoped_ty (total entry_size es + total mor_size es + n) (gen_C self d es a σ ones).
Proof.
  intros base width annotation plugs.
  set (k := total entry_size es) in *.
  set (m := total mor_size es) in *.
  set (K := k+m) in *.
  set (es' := entries (wk_sg K (Sg d es))).
  set (a' := wk_atom k K a).
  set (σ' := map (wk K) σ).
  set (τ := vs m k).
  set (h := vs 0 m).
  set (ones' := map (wk K) ones).
  assert (τ_scope : scoped_args (K+n) τ).
  { unfold τ. apply scoped_variable_list. unfold K. lia. }
  assert (τ_width : length τ = k) by (unfold τ; apply vs_length).
  assert (a'_scope : scoped_ty (length τ+(K+n)) (atom_ty a')).
  {
    change (scoped_ty (length τ+(K+n)) (ren_ty (wk_in k K) (atom_ty a))).
    rewrite τ_width.
    apply (rename_ty_scope _ (k+n) _ (wk_in k K)); [|exact annotation].
    intros i bound. unfold wk_in, up_ren.
    destruct (i <? k) eqn:inside.
    - apply Nat.ltb_lt in inside. lia.
    - apply Nat.ltb_ge in inside. lia.
  }
  assert (a'_base : base_of (view (atom_ty a')) =
      Some (map (ren (wk_in k K)) Xs, ren (wk_in k K) Z)).
  {
    change (base_of (view (ren_ty (wk_in k K) (atom_ty a))) =
      Some (map (ren (wk_in k K)) Xs, ren (wk_in k K) Z)).
    now rewrite renamed_hom_base, base.
  }
  assert (a'_width : length (sources a') <= length (map (ren (wk_in k K)) Xs)).
  { unfold a', wk_atom. cbn [sources]. now rewrite !length_map. }
  assert (top_scope : scoped_tm (K+n) top) by (split; exact I).
  pose proof (along_scope (K+n) self d es' a' σ' τ h ones' top _ _ a'_base a'_width
    a'_scope τ_scope top_scope plugs) as [along_top _].
  apply ty_of_scope.
  change (scoped_hom (K+n) (hom_of (along self d es' a' σ' τ h ones' (var 0)))).
  unfold along, whisk in *.
  now rewrite (whisk_no_post_hom_irrelevant _ _ _ (var 0) top).
Qed.

Lemma one_at_scope n self d es a σ ones x :
  scoped_sg n (Sg d es) -> scoped_args n σ ->
  scoped_ty (total entry_size es + total mor_size es + n) (gen_C self d es a σ ones) ->
  scoped_tm n (point_of self d es a σ ones x) ->
  scoped_tm n (one_at self d es a σ ones x).
Proof.
  intros signature args motive point. exact (conj (conj signature args) (conj motive point)).
Qed.

Lemma comp_at_scope n self d es a σ τ h ones x y :
  scoped_sg n (Sg d es) -> scoped_args n σ -> scoped_args n τ -> scoped_args n h ->
  scoped_ty (total entry_size es + total mor_size es + n) (gen_C self d es a σ ones) ->
  scoped_tm n (point_of self d es a σ ones x) ->
  scoped_hom n (hom_of (along self d es a σ τ h ones y)) ->
  scoped_tm n (term (along self d es a σ τ h ones y)) ->
  scoped_ty n (comp_at self d es a σ τ h ones x y).
Proof.
  intros signature σ_scope τ_scope h_scope motive point hom term_scope.
  apply eqT_scope; [now apply ty_of_scope| |exact term_scope].
  split; [now split|].
  split; [exact motive|]. split; [exact point|].
  apply scoped_all_app. now split.
Qed.
