(* Ambient substitution of a component atom and its recorded source maps. *)
From CaTTExp.Kernel Require Import Structures.
From CaTTExp.Facts Require Import ConeSubstitution NamedTermSubstitution
  RecordedStructureSubstitution SourceSubstitution StructureSourceScope
  StructureSourceSubstitution MorphismSourceWeakening RecordedMorphismSources WhiskSubstitution Substitution RenamingSyntax.
From Stdlib Require Import Lia.

Definition substitute_source f s : source := match s with
  | of_ty t r => of_ty (sub f t) r
  | of_value w r => of_value (sub_value f w) r
  end.

Definition substitute_atom f k a := Atom (sub_ty (up_sub k f) (atom_ty a))
  (map (substitute_source (up_sub k f)) (sources a)).

Lemma placed_source_map_substitution f d es σ τ h ones s :
  length σ = total entry_size es -> length τ = total entry_size es ->
  length h = total mor_size es -> recorded_source_placement es s ->
  source_map self_pull d (entries (sub_sg f (Sg d es)))
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones)
    (substitute_source (up_sub (total entry_size es) f) s) =
  option_map (sub_source_result f) (source_map self_pull d es σ τ h ones s).
Proof.
  intros σ_width τ_width h_width checked.
  destruct s as [t [r|]|w [r|]]; try reflexivity.
  - now apply recorded_object_source_map_substitution.
  - destruct checked as [recorded evidence]. destruct w as [S_ u N F|N F|Z P].
    + apply recorded_value_source_map_substitution; [now intros Z P | exact evidence | exact recorded | exact σ_width | exact h_width].
    + apply recorded_value_source_map_substitution; [now intros Z P | exact evidence | exact recorded | exact σ_width | exact h_width].
    + now apply recorded_structure_source_map_substitution.
Qed.

Local Lemma instantiated_atom_has_base f A :
  base_of (view A) <> None -> base_of (view (sub_ty f A)) <> None.
Proof.
  intros base. rewrite view_substitution. unfold sub_hom. cbn [base_of].
  destruct (base_of (view A)); [now destruct p|contradiction].
Qed.

Theorem along_placed_substitution f d es a σ τ h ones t :
  base_of (view (atom_ty a)) <> None ->
  Forall (recorded_source_placement es) (sources a) ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length h = total mor_size es ->
  sub_cel f (along self_pull d es a σ τ h ones t) =
  along self_pull d (entries (sub_sg f (Sg d es))) (substitute_atom f (total entry_size es) a)
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones) (sub f t).
Proof.
  intros base checked σ_width τ_width h_width.
  unfold along. rewrite whisk_no_post_substitution by now apply instantiated_atom_has_base.
  rewrite <- view_substitution, subst_instantiated_type, τ_width.
  cbn [substitute_atom atom_ty sources]. unfold sub_plugs, sub_source_result.
  rewrite !map_map. f_equal.
  apply map_ext_in. intros s inside. symmetry.
  apply (placed_source_map_substitution f d es σ τ h ones s σ_width τ_width h_width).
  rewrite Forall_forall in checked. exact (checked s inside).
Qed.

Local Lemma wk_in_substitute_tm f k n t :
  sub (up_sub (k + n) f) (ren (wk_in k n) t) =
  ren (wk_in k n) (sub (up_sub k f) t).
Proof.
  pose proof (subst_wk_in f k n (maps [] t)) as same. now injection same.
Qed.

Local Lemma wk_in_substitute_value f k n w :
  sub_value (up_sub k (up_sub n f)) (tr_value (nat -> nat) (fun q i => var (q i)) up_ren (wk_in k n) w) =
  tr_value (nat -> nat) (fun q i => var (q i)) up_ren (wk_in k n) (sub_value (up_sub k f) w).
Proof.
  rewrite !ren_value_as_sub.
  transitivity (sub_value (fun i => up_sub (k + n) f (wk_in k n i)) w).
  - apply StructureSourceSubstitution.sub_value_comp. intros i. cbn [sub tr_tm]. apply up_sub_nested.
  - symmetry. apply StructureSourceSubstitution.sub_value_comp. intros i.
    rewrite <- ren_tm_as_sub. symmetry. exact (wk_in_substitute_tm f k n (var i)).
Qed.

Local Lemma wk_in_substitute_atom f k n a :
  substitute_atom (up_sub n f) k (wk_atom k n a) = wk_atom k n (substitute_atom f k a).
Proof.
  destruct a as [A src]. unfold substitute_atom, wk_atom. cbn [atom_ty sources].
  f_equal.
  - rewrite (sub_ty_agree_globally _ _ _ (up_sub_nested f k n)). apply subst_wk_in.
  - rewrite !map_map. apply map_ext. intros [t r|w r]; cbn [substitute_source]; f_equal.
    + rewrite (SourceSubstitution.sub_agree _ _ _ (up_sub_nested f k n)). apply wk_in_substitute_tm.
    + apply wk_in_substitute_value.
Qed.

Local Lemma whisk_no_post_hom_independent ps H t u :
  hom_of (whisk ps None (Cel H t)) = hom_of (whisk ps None (Cel H u)).
Proof.
  unfold whisk. cbn [hom_of Nat.add whisk_].
  destruct (trivial ps None); [reflexivity|].
  destruct (faces H);
    destruct (plug_obs (S (length (inputs H))) ps) as [[D qs] o];
    destruct (plug_maps o 0 qs) as [[D' rs] o']; reflexivity.
Qed.

Local Lemma along_hom_independent d es a σ τ h ones t u :
  hom_of (along self_pull d es a σ τ h ones t) = hom_of (along self_pull d es a σ τ h ones u).
Proof. unfold along. apply whisk_no_post_hom_independent. Qed.

Theorem gen_C_placed_substitution f d es a σ ones :
  base_of (view (atom_ty a)) <> None ->
  Forall (recorded_source_placement es) (sources a) ->
  length σ = total entry_size es ->
  sub_ty (up_sub (total entry_size es + total mor_size es) f) (gen_C self_pull d es a σ ones) =
  gen_C self_pull d (entries (sub_sg f (Sg d es))) (substitute_atom f (total entry_size es) a)
    (sub_args f σ) (sub_args f ones).
Proof.
  intros base checked σ_width.
  set (k := total entry_size es) in *.
  set (m := total mor_size es) in *.
  set (K := k + m).
  set (P := Sg d es).
  set (Pw := wk_sg K P).
  assert (kw : total entry_size (entries Pw) = k) by apply weakened_signature_size.
  assert (mw : total mor_size (entries Pw) = m) by apply weakened_signature_mor_size.
  assert (generic_base : base_of (view (atom_ty (wk_atom k K a))) <> None).
  { cbn [wk_atom atom_ty]. rewrite ren_ty_as_sub. now apply instantiated_atom_has_base. }
  assert (generic_sources : Forall (recorded_source_placement (entries Pw)) (sources (wk_atom k K a))).
  { now apply placed_atom_sources_weakening. }
  assert (generic_source_width : length (map (wk K) σ) = total entry_size (entries Pw)).
  { now rewrite length_map, kw. }
  assert (generic_target_width : length (vs m k) = total entry_size (entries Pw)).
  { unfold vs. now rewrite length_map, length_seq, kw. }
  assert (generic_morphism_width : length (vs 0 m) = total mor_size (entries Pw)).
  { unfold vs. now rewrite length_map, length_seq, mw. }
  pose proof (along_placed_substitution (up_sub K f) d (entries Pw)
    (wk_atom k K a) (map (wk K) σ) (vs m k) (vs 0 m) (map (wk K) ones) (var 0)
    generic_base generic_sources generic_source_width generic_target_width generic_morphism_width) as same.
  rewrite kw in same. change (Sg d (entries Pw)) with Pw in same.
  unfold Pw in same. rewrite subst_weakened_signature in same.
  rewrite !subst_wk_args, !subst_vs_local, wk_in_substitute_atom in same by (unfold K; lia).
  pose proof (f_equal (fun c => ty_of (hom_of c)) same) as typed.
  cbn beta in typed. unfold sub_cel in typed. cbn [hom_of] in typed.
  rewrite ty_of_substitution in typed.
  rewrite (along_hom_independent _ _ _ _ _ _ _ (sub (up_sub K f) (var 0)) (var 0)) in typed.
  unfold gen_C at 1 2.
  fold P.
  assert (k' : total entry_size (entries (sub_sg f P)) = k) by apply substituted_signature_entry_size.
  assert (m' : total mor_size (entries (sub_sg f P)) = m) by apply substituted_signature_mor_size.
  rewrite k', m'.
  exact typed.
Qed.

Lemma point_of_placed_substitution f d es a σ ones x :
  base_of (view (atom_ty a)) <> None ->
  Forall (recorded_source_placement es) (sources a) ->
  length σ = total entry_size es -> length ones = total mor_size es ->
  sub f (point_of self_pull d es a σ ones x) =
  point_of self_pull d (entries (sub_sg f (Sg d es))) (substitute_atom f (total entry_size es) a)
    (sub_args f σ) (sub_args f ones) (sub f x).
Proof.
  intros base checked σ_width ones_width. unfold point_of.
  exact (f_equal term (along_placed_substitution f d es a σ σ ones ones x
    base checked σ_width σ_width ones_width)).
Qed.

Theorem one_at_placed_substitution f d es a σ ones x :
  base_of (view (atom_ty a)) <> None ->
  Forall (recorded_source_placement es) (sources a) ->
  length σ = total entry_size es -> length ones = total mor_size es ->
  sub f (one_at self_pull d es a σ ones x) =
  one_at self_pull d (entries (sub_sg f (Sg d es))) (substitute_atom f (total entry_size es) a)
    (sub_args f σ) (sub_args f ones) (sub f x).
Proof.
  intros base checked σ_width ones_width. unfold one_at.
  rewrite subst_mor_conb.
  change (sg_size (Sg d es)) with (total entry_size es).
  change (sg_mor (Sg d es)) with (total mor_size es).
  rewrite (gen_C_placed_substitution f d es a σ ones base checked σ_width).
  rewrite (point_of_placed_substitution f d es a σ ones x base checked σ_width ones_width).
  reflexivity.
Qed.

Local Lemma carried_placed_substitution f d es a σ τ h ones x :
  base_of (view (atom_ty a)) <> None ->
  Forall (recorded_source_placement es) (sources a) ->
  length σ = total entry_size es -> length ones = total mor_size es ->
  sub f (carried self_pull d es a σ τ h ones x) =
  carried self_pull d (entries (sub_sg f (Sg d es))) (substitute_atom f (total entry_size es) a)
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones) (sub f x).
Proof.
  intros base checked σ_width ones_width. unfold carried.
  rewrite subst_mor_con, subst_args_app.
  change (sg_size (Sg d es)) with (total entry_size es).
  change (sg_mor (Sg d es)) with (total mor_size es).
  rewrite (gen_C_placed_substitution f d es a σ ones base checked σ_width).
  rewrite (point_of_placed_substitution f d es a σ ones x base checked σ_width ones_width).
  reflexivity.
Qed.

Theorem comp_at_placed_substitution f d es a σ τ h ones x y :
  base_of (view (atom_ty a)) <> None ->
  Forall (recorded_source_placement es) (sources a) ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length h = total mor_size es -> length ones = total mor_size es ->
  sub_ty f (comp_at self_pull d es a σ τ h ones x y) =
  comp_at self_pull d (entries (sub_sg f (Sg d es))) (substitute_atom f (total entry_size es) a)
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones) (sub f x) (sub f y).
Proof.
  intros base checked σ_width τ_width h_width ones_width. unfold comp_at.
  rewrite subst_eqT, (carried_placed_substitution f d es a σ τ h ones x base checked σ_width ones_width).
  pose proof (along_placed_substitution f d es a σ τ h ones y base checked σ_width τ_width h_width) as along'.
  pose proof (f_equal (fun c => ty_of (hom_of c)) along') as typed.
  pose proof (f_equal term along') as term'.
  cbn beta in typed. unfold sub_cel in typed, term'. cbn [hom_of] in typed.
  rewrite ty_of_substitution in typed.
  cbn [term] in term'. now rewrite typed, term'.
Qed.

Theorem along_checked_substitution n f d es a σ τ h ones t :
  base_of (view (atom_ty a)) <> None ->
  Forall (scoped_recorded_source n es) (sources a) ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length h = total mor_size es ->
  sub_cel f (along self_pull d es a σ τ h ones t) =
  along self_pull d (entries (sub_sg f (Sg d es))) (substitute_atom f (total entry_size es) a)
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones) (sub f t).
Proof.
  intros. eapply along_placed_substitution; try eassumption.
  eapply Forall_impl; [|eassumption].
  intros s scoped. exact (scoped_source_placement n es s scoped).
Qed.
