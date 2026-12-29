(* Instantiation and formation of ordinary multimap-based field components. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution LiftAtomSubstitution MorphismSourceWeakening MorphismTelescopeFormation
  OrdinaryMorphismFormation PlacesAmbientSyntax RenamingSyntax RuleWidths SimultaneousWhiskArguments
  SimultaneousWhiskDiskTyping SimultaneousWhiskTyping SourceSubstitution StructureSourceScope StructureSourceSubstitution Substitution SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Lemma instantiate_weakened_atom n k args a :
  length args = k -> substitute_atom (at_ args) n (wk_atom n k a) = a.
Proof.
  intro width. destruct a as [A ss].
  assert (lookup : forall i, up_sub n (at_ args) (wk_in n k i) = var i).
  { intro i. destruct (Nat.lt_ge_cases i n) as [inside|outside].
    - unfold wk_in. rewrite up_ren_below, up_sub_keeps by exact inside. reflexivity.
    - replace i with (n + (i - n)) at 1 by lia.
      unfold wk_in. rewrite shift_lookup, SourceSubstitution.up_sub_shift.
      rewrite (morphism_arguments_lookup_ambient args k (i - n) width).
      change (var (n + (i - n)) = var i). f_equal. lia. }
  unfold substitute_atom, wk_atom. cbn [atom_ty sources]. f_equal.
  - rewrite ren_ty_as_sub, (sub_ty_comp A _ _ var) by exact lookup.
    now apply sub_ty_identity.
  - rewrite map_map. transitivity (map (fun s => s) ss); [|apply map_id].
    apply map_ext. intros [t r|w r]; cbn [substitute_source]; f_equal.
    + rewrite ren_tm_as_sub, (sub_tm_comp t _ _ var) by exact lookup.
      now apply sub_tm_identity.
    + rewrite ren_value_as_sub, (StructureSourceSubstitution.sub_value_comp w _ _ var) by exact lookup.
      destruct traverse_identity as (_ & _ & _ & _ & _ & value_id & _).
      now apply value_id.
Qed.

Local Lemma instantiate_frame_variables h τ :
  let f := at_ (h ++ τ) in
  sub_args f (vs 0 (length h)) = h /\
  sub_args f (vs (length h) (length τ)) = τ.
Proof.
  intros f.
  pose proof (instantiate_telescope_variables (length h + length τ) (h ++ τ) (length_app h τ)) as instance.
  unfold vs at 1 in instance. rewrite seq_app, map_app, Nat.add_0_l in instance. fold vs in instance.
  unfold sub_args in *. rewrite map_app in instance.
  change (map (sub f) (vs 0 (length h)) ++ map (sub f) (vs (length h) (length τ)) = h ++ τ) in instance.
  assert (width : length (map (sub f) (vs 0 (length h))) = length h)
    by now rewrite length_map, telescope_variables_length.
  apply app_eq_app in instance as (middle & [[head tail]|[head tail]]).
  all: assert (empty : middle = []) by
    (apply length_zero_iff_nil; apply (f_equal (@length tm)) in head;
     rewrite length_app, width in head; lia).
  all: subst middle; cbn [app] in *; rewrite app_nil_r in head.
  - now split.
  - split; [symmetry; exact head|exact tail].
Qed.

Lemma ordinary_field_motive_instance n d es a σ τ h ones t :
  base_of (view (atom_ty a)) <> None ->
  Forall (scoped_recorded_source n es) (sources a) ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length h = total mor_size es ->
  (gen_C self_pull d es a σ ones)[^ h ++ τ] =
  ty_of (hom_of (along self_pull d es a σ τ h ones t)).
Proof.
  intros base scoped widthσ widthτ widthh.
  set (P := Sg d es). set (n0 := total entry_size es). set (m := total mor_size es).
  set (k := n0 + m). set (W := wk_sg k P). set (f := at_ (h ++ τ)).
  assert (width : length (h ++ τ) = k) by (rewrite length_app, widthτ, widthh; unfold k, n0, m; lia).
  assert (sig_w : total entry_size (entries W) = n0) by apply weakened_signature_size.
  assert (mor_w : total mor_size (entries W) = m) by apply weakened_signature_mor_size.
  assert (A_w : base_of (view (atom_ty (wk_atom n0 k a))) <> None).
  { cbn [wk_atom atom_ty]. rewrite ren_ty_as_sub. now apply LiftAtomSubstitution.instantiated_atom_has_base. }
  assert (scoped_w : Forall (scoped_recorded_source (k + n) (entries W)) (sources (wk_atom n0 k a))).
  { now apply scoped_recorded_atom_sources_weakening. }
  assert (source_w : length (map (wk k) σ) = total entry_size (entries W)) by now rewrite length_map, sig_w.
  assert (target_w : length (vs m n0) = total entry_size (entries W)) by now rewrite telescope_variables_length, sig_w.
  assert (components_w : length (vs 0 m) = total mor_size (entries W)) by now rewrite telescope_variables_length, mor_w.
  pose proof (along_checked_substitution (k+n) f d (entries W) (wk_atom n0 k a)
    (map (wk k) σ) (vs m n0) (vs 0 m) (map (wk k) ones) (var 0)
    A_w scoped_w source_w target_w components_w) as instance.
  assert (signature : sub_sg f W = P).
  { pose proof (instantiate_weakened_telescope_term k (h ++ τ) (gen P 0) width) as same.
    change (gen (sub_sg f W) 0 = gen P 0) in same.
    exact (f_equal (fun t => match t with gen Q _ => Q | _ => P end) same). }
  destruct (instantiate_frame_variables h τ) as [components target]. fold f in components, target.
  rewrite widthh in components. rewrite widthh, widthτ in target. fold n0 m in components, target.
  assert (atom_eq : substitute_atom f n0 (wk_atom n0 k a) = a)
    by exact (instantiate_weakened_atom n0 k (h ++ τ) a width).
  assert (cancel : forall s, sub_args f (map (wk k) s) = s)
    by (intro s; exact (instantiate_weakened_telescope_arguments k (h ++ τ) s width)).
  rewrite sig_w, atom_eq, !cancel, components, target in instance.
  change (Sg d (entries W)) with W in instance. rewrite signature in instance.
  pose proof (f_equal (fun c => ty_of (hom_of c)) instance) as hom.
  cbn beta in hom. unfold sub_cel in hom. cbn [hom_of] in hom.
  rewrite ConeSubstitution.ty_of_substitution in hom.
  rewrite (LiftAtomSubstitution.along_hom_independent _ _ _ _ _ _ _ (sub f (var 0)) t) in hom.
  exact hom.
Qed.

(* Type the actual component and its identity at the last gap for a multimap,
   or at the displayed gap for a cell. *)
Theorem ordinary_multimap_field_component_formation Σ Γ d es a σ τ h x y :
  definitions_ok Σ -> of_maps (atom_ty a) ->
  Forall (scoped_recorded_source (length Γ) es) (sources a) ->
  telescope_contracts Σ Γ (eMor (Sg d es) σ)
    (morphism_frame (Sg d es) σ) (morphism_point (Sg d es) σ) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ (h ++ τ) (morphism_frame (Sg d es) σ)) ->
  let ones := one_mor d es σ in let C := gen_C self_pull d es a σ ones in
  let Aσ := sub_ty (at_ σ) (atom_ty a) in let Aτ := sub_ty (at_ τ) (atom_ty a) in
  derivable Σ (j_ty (morphism_frame (Sg d es) σ ++ Γ) C) ->
  displayed_natural (Sg d es) C no_families ->
  derivable Σ (j_ty Γ Aσ) -> derivable Σ (j_tm Γ x Aσ) ->
  derivable Σ (j_ty Γ Aτ) -> derivable Σ (j_tm Γ y Aτ) ->
  typed_input_plugs Σ Γ (inputs (view Aσ)) (map (source_map self_pull d es σ σ ones ones) (sources a)) ->
  typed_input_plugs Σ Γ (inputs (view Aτ)) (map (source_map self_pull d es σ τ h ones) (sources a)) ->
  derivable Σ (j_ty Γ (comp_at self_pull d es a σ τ h ones x y)) /\
  derivable Σ (j_tm Γ (one_at self_pull d es a σ ones x)
    (comp_at self_pull d es a σ σ ones ones x x)).
Proof.
  intros checked based scoped contract source target args ones C Aσ Aτ motive natural formedσ typedσ formedτ typedτ one_plugs plugs.
  assert (widthσ : length σ = total entry_size es) by now rewrite <- sg_ctx_length; apply (arguments_length Σ Γ).
  assert (widthτ : length τ = total entry_size es) by now rewrite <- sg_ctx_length; apply (arguments_length Σ Γ).
  assert (widthh : length h = total mor_size es).
  { pose proof (arguments_length _ _ _ _ args) as width.
    rewrite length_app, widthτ, morphism_frame_width in width.
    change (length h + total entry_size es = total entry_size es + total mor_size es) in width. lia. }
  assert (widthones : length ones = total mor_size es) by apply one_mor_length.
  assert (base : base_of (view (atom_ty a)) <> None).
  { destruct (SimultaneousWhiskDirectedTyping.map_view_base _ based) as (Xs & Z & ->). discriminate. }
  assert (baseσ : of_maps Aσ) by now apply of_maps_substitution.
  assert (baseτ : of_maps Aτ) by now apply of_maps_substitution.
  destruct (ordinary_along_formation Σ Γ self_pull d es a σ σ ones ones x checked baseσ formedσ typedσ one_plugs) as [_ left].
  destruct (ordinary_along_formation Σ Γ self_pull d es a σ τ h ones y checked baseτ formedτ typedτ plugs) as [_ right].
  pose proof (ordinary_field_motive_instance _ d es a σ σ ones ones x base scoped widthσ widthσ widthones) as point_eq.
  pose proof (ordinary_field_motive_instance _ d es a σ τ h ones y base scoped widthσ widthτ widthh) as actual_eq.
  fold C in point_eq, actual_eq.
  assert (point : derivable Σ (j_tm Γ (point_of self_pull d es a σ ones x) (C[^ morphism_point (Sg d es) σ]))).
  { change (derivable Σ (j_tm Γ (term (along self_pull d es a σ σ ones ones x)) (C[^ ones ++ σ]))).
    now rewrite point_eq. }
  destruct (ordinary_field_component_and_identity Σ Γ d es a σ τ h ones x y
    checked contract motive natural point args actual_eq right) as [formed beta].
  split; [exact formed|].
  change (derivable Σ (j_tm Γ (one_at self_pull d es a σ ones x)
    (eqT (C[^ ones ++ σ]) (carried self_pull d es a σ σ ones ones x)
      (term (along self_pull d es a σ σ ones ones x))))) in beta.
  now rewrite point_eq in beta.
Qed.

Lemma ordinary_field_generic_target es a :
  let n := total entry_size es in let m := total mor_size es in
  sub_ty (at_ (vs m n)) (atom_ty (wk_atom n (n + m) a)) = wk_ty m (atom_ty a).
Proof.
  intros n m. cbn [wk_atom atom_ty]. rewrite ren_ty_as_sub, (sub_ty_comp _ _ _ (fun i => var (m + i)));
    [unfold wk_ty; now rewrite ren_ty_as_sub|].
  intro i. change (at_ (vs m n) (wk_in n (n + m) i) = var (m + i)).
  unfold wk_in. destruct (Nat.lt_ge_cases i n) as [inside|outside].
  - rewrite up_ren_below by exact inside. now apply telescope_variable_lookup.
  - replace i with (n + (i - n)) at 1 by lia.
    rewrite shift_lookup. unfold at_. rewrite nth_overflow by (rewrite telescope_variables_length; lia).
    rewrite telescope_variables_length.
    f_equal. lia.
Qed.

Lemma ordinary_field_motive_formed Σ Γ d es a σ ones :
  definitions_ok Σ -> of_maps (atom_ty a) ->
  let n := total entry_size es in let m := total mor_size es in let k := n + m in
  let Δ := morphism_frame (Sg d es) σ ++ Γ in
  let W := entries (wk_sg k (Sg d es)) in let a' := wk_atom n k a in
  let A := sub_ty (at_ (vs m n)) (atom_ty a') in
  derivable Σ (j_ctx Δ) ->
  derivable Σ (j_ty (sg_ctx es ++ Γ) (atom_ty a)) ->
  typed_input_plugs Σ Δ (inputs (view A))
    (map (source_map self_pull d W (map (wk k) σ) (vs m n) (vs 0 m) (map (wk k) ones)) (sources a')) ->
  derivable Σ (j_ty Δ (gen_C self_pull d es a σ ones)).
Proof.
  intros checked based n m k Δ W a' A frame declared plugs.
  assert (formed : derivable Σ (j_ty Δ A)).
  { pose proof (ordinary_field_generic_target es a) as target.
    change (A = wk_ty m (atom_ty a)) in target. rewrite target.
    unfold Δ, morphism_frame in frame |- *.
    rewrite <- app_assoc in frame |- *.
    lazymatch goal with
    | |- derivable _ (j_ty (?F ++ _) _) =>
        pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Σ (sg_ctx es ++ Γ) F _ checked frame declared) as image;
        rewrite mor_ctx_length in image; unfold sg_mor in image;
        rewrite weakened_signature_mor_size in image; exact image
    end. }
  assert (base : of_maps A).
  { unfold A, a'. cbn [wk_atom atom_ty]. rewrite ren_ty_as_sub, !of_maps_substitution. exact based. }
  exact (ordinary_along_type_formation Σ Δ self_pull d W a' (map (wk k) σ) (vs m n) (vs 0 m)
    (map (wk k) ones) (var 0) checked base formed plugs).
Qed.

Lemma ordinary_field_motive_base d es a σ ones :
  of_maps (atom_ty a) ->
  let n := total entry_size es in let m := total mor_size es in let k := n + m in
  let W := entries (wk_sg k (Sg d es)) in let a' := wk_atom n k a in
  let A := wk_ty m (atom_ty a) in let C := gen_C self_pull d es a σ ones in
  of_maps C /\ base_type C =
    (flat_ins (fst (base_type A))
      (map (source_map self_pull d W (map (wk k) σ) (vs m n) (vs 0 m) (map (wk k) ones)) (sources a')),
      snd (base_type A)).
Proof.
  intros base n m k W a' A C.
  assert (of_maps A) as based.
  { unfold A, wk_ty. now rewrite ren_ty_as_sub, of_maps_substitution. }
  assert (actual : sub_ty (at_ (vs m n)) (atom_ty a') = A) by apply ordinary_field_generic_target.
  pose proof (ordinary_along_base self_pull d W a' (map (wk k) σ) (vs m n) (vs 0 m) (map (wk k) ones) (var 0)) as boundary.
  cbn zeta in boundary. rewrite actual in boundary. exact (boundary based).
Qed.

Lemma ordinary_field_motive_natural d es a σ ones :
  of_maps (atom_ty a) ->
  let b := Atom (maps (fst (base_type (atom_ty a))) (snd (base_type (atom_ty a)))) (sources a) in
  displayed_natural (Sg d es) (gen_C self_pull d es b σ ones) no_families ->
  displayed_natural (Sg d es) (gen_C self_pull d es a σ ones) no_families.
Proof.
  intros based b natural.
  pose proof (ordinary_field_motive_base d es a σ ones based) as full.
  pose proof (ordinary_field_motive_base d es b σ ones I) as map_only.
  cbn zeta in full, map_only.
  destruct full as [result_based boundary_full]. destruct map_only as [_ boundary_map].
  assert (boundary : base_type (gen_C self_pull d es a σ ones) = base_type (gen_C self_pull d es b σ ones)).
  { rewrite boundary_full, boundary_map. unfold wk_ty. rewrite !ren_ty_as_sub.
    rewrite !base_type_substitution by (assumption || exact I). reflexivity. }
  inversion natural; subst. apply displayed_maps; [exact result_based| |]; now rewrite boundary.
Qed.

Theorem ordinary_field_entry_component_formation Σ Γ d es A records σ τ h x y :
  definitions_ok Σ -> of_maps A ->
  let e := field A records in let a := Atom A (part_sources es e 0) in
  let P := Sg d es in let ones := one_mor d es σ in
  let Δ := morphism_frame P σ ++ Γ in
  let n := sg_size P in let m := sg_mor P in let k := n + m in
  let W := entries (wk_sg k P) in let a' := wk_atom n k a in
  let B := wk_ty m A in
  let Aσ := sub_ty (at_ σ) A in let Aτ := sub_ty (at_ τ) A in
  Forall (scoped_recorded_source (length Γ) es) (sources a) ->
  telescope_contracts Σ Γ (eMor P σ) (morphism_frame P σ) (morphism_point P σ) ->
  derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ)) -> derivable Σ (j_ctx Δ) ->
  derivable Σ (j_args Γ (x :: σ) (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ (y :: τ) (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ (h ++ τ) (morphism_frame P σ)) ->
  displayed_natural P
    (gen_C self_pull d es (Atom (maps (fst (base_type A)) (snd (base_type A))) (sources a)) σ ones) no_families ->
  typed_input_plugs Σ Δ (inputs (view B))
    (map (source_map self_pull d W (map (wk k) σ) (vs m n) (vs 0 m) (map (wk k) ones)) (sources a')) ->
  typed_input_plugs Σ Γ (inputs (view Aσ)) (map (source_map self_pull d es σ σ ones ones) (sources a)) ->
  typed_input_plugs Σ Γ (inputs (view Aτ)) (map (source_map self_pull d es σ τ h ones) (sources a)) ->
  derivable Σ (j_ty Γ (comp_ty d es e 0 (x :: σ) (y :: τ) h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es e 0 (x :: σ) ones)
    (comp_ty d es e 0 (x :: σ) (x :: σ) ones ones)).
Proof.
  intros checked based e a P ones Δ n m k W a' B Aσ Aτ scoped contract declared frame left right args natural generic left_plugs right_plugs.
  change (derivable Σ (j_ctx (A :: (sg_ctx es ++ Γ)))) in declared.
  change (derivable Σ (j_args Γ (x :: σ) (A :: sg_ctx es))) in left.
  change (derivable Σ (j_args Γ (y :: τ) (A :: sg_ctx es))) in right.
  apply arguments_ext_iff in left as [source left]. apply arguments_ext_iff in right as [target right].
  pose proof (TypedRenaming.context_head _ _ _ declared) as field_formed.
  pose proof (substitute_relative_type Σ Γ (sg_ctx es) σ A checked source field_formed) as source_formed.
  pose proof (substitute_relative_type Σ Γ (sg_ctx es) τ A checked target field_formed) as target_formed.
  assert (motive : derivable Σ (j_ty Δ (gen_C self_pull d es a σ ones))).
  { apply (ordinary_field_motive_formed Σ Γ d es a σ ones checked based frame field_formed).
    cbn zeta. rewrite (ordinary_field_generic_target es a). exact generic. }
  assert (guard : displayed_natural P (gen_C self_pull d es a σ ones) no_families).
  { exact (ordinary_field_motive_natural d es a σ ones based natural). }
  exact (ordinary_multimap_field_component_formation Σ Γ d es a σ τ h x y
    checked based scoped contract source target args motive guard
    source_formed left target_formed right left_plugs right_plugs).
Qed.
