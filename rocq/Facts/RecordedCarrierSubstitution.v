(* Substitution of carrier-field actions at arbitrary directed face depth. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AbsolutePositiveDiagonalComparison ConeSubstitution SourceSubstitution
  StructureSourceSubstitution Substitution SubstitutionContractions.
Import ListNotations.

Lemma recorded_along_substitution self f d later A Z σ τ h ones x :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length σ = S (total entry_size later) ->
  length τ = S (total entry_size later) ->
  length h = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let A' := sub_ty (up_sub (S (total entry_size later)) f) A in
  along self d (entries (sub_sg f (Sg d es))) (atom_of A' [Some 1])
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones) (sub f x) =
  sub_cel f (along self d es (atom_of A [Some 1]) σ τ h ones x).
Proof.
  intros base σlen τlen hlen es A'.
  destruct (ConeSubstitution.substituted_carrier_cone f d later) as (suffix & sizes & mor_sizes).
  assert (split_n : base_of (view A') = Some ([var (total entry_size later)], sub (up_sub (S (total entry_size later)) f) Z)).
  { unfold A'. rewrite view_substitution. unfold sub_hom. cbn [base_of].
    rewrite base. cbn [option_map sub_args map sub tr_tm].
    change (Some ([up_sub (S (total entry_size later)) f (total entry_size later)],
      sub (up_sub (S (total entry_size later)) f) Z) =
      Some ([var (total entry_size later)], sub (up_sub (S (total entry_size later)) f) Z)).
    unfold up_sub. rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r _)).
    reflexivity. }
  unfold es in suffix |- *. rewrite suffix.
  rewrite (along_from_carrier self d later A Z) by assumption.
  rewrite (along_from_carrier _ _ _ _ (sub (up_sub (S (total entry_size later)) f) Z));
    try solve [rewrite ?sizes, ?mor_sizes, ?split_n; reflexivity];
    try solve [unfold sub_args; rewrite length_map, ?sizes, ?mor_sizes; assumption].
  unfold sub_args at 1 2.
  rewrite (map_last_nonempty (sub f) σ (var 0) (var 0)) by (intros ->; discriminate σlen).
  rewrite (map_last_nonempty (sub f) h (var 0) (var 0)) by (intros ->; discriminate hlen).
  assert (inst : sub_ty f (A[^ τ]) = A'[^ sub_args f τ]).
  { unfold A'. pose proof (subst_instantiated_type f τ A) as same. now rewrite τlen in same. }
  rewrite <- inst, view_substitution.
  assert (view_sub : forall g, base_of (view (sub_ty g A)) = Some (sub_args g [var (total entry_size later)], sub g Z)).
  { intros. rewrite view_substitution. unfold sub_hom. cbn [base_of]. now rewrite base. }
  symmetry. apply AbsolutePositiveDiagonalComparison.absolute_native_pre_substitution.
  cbn [hom_of]. rewrite view_sub. discriminate.
Qed.

Lemma recorded_gen_C_substitution self f d later A Z σ ones :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length σ = S (total entry_size later) ->
  let es := later ++ [carrier] in
  let n := total entry_size es in
  let m := total mor_size es in
  let K := n + m in
  sub_ty (up_sub K f) (gen_C self d es (atom_of A [Some 1]) σ ones) =
  gen_C self d (entries (sub_sg f (Sg d es))) (atom_of (sub_ty (up_sub n f) A) [Some 1])
    (sub_args f σ) (sub_args f ones).
Proof.
  intros base σlen es n m K.
  assert (width_n : n = S (total entry_size later)).
  { unfold n, es. rewrite carrier_signature_width. cbn [entry_size]. lia. }
  assert (width_m : m = S (total mor_size later)).
  { unfold m, es. rewrite carrier_signature_width. cbn [mor_size]. lia. }
  assert (inside_n : total entry_size later < n) by lia.
  assert (inside_K : 0 < K) by (unfold K; lia).
  set (P := Sg d es).
  pose proof (substituted_signature_entry_size f P) as n'.
  pose proof (substituted_signature_mor_size f P) as m'.
  change (total entry_size (entries (sub_sg f P)) = n) in n'.
  change (total mor_size (entries (sub_sg f P)) = m) in m'.
  set (A' := sub_ty (up_sub n f) A).
  set (weakened := ren_ty (wk_in n K) A).
  assert (weakened_base : base_of (view weakened) =
    Some ([var (total entry_size later)], ren (wk_in n K) Z)).
  { unfold weakened. rewrite ren_ty_as_sub, view_substitution.
    unfold sub_hom. cbn [base_of]. rewrite base.
    unfold sub_args. cbn [option_map map sub tr_tm]. fold ren.
    unfold wk_in at 1. unfold up_ren at 1.
    now rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt _ _) inside_n), (ConeSubstitution.ren_as_sub (wk_in n K) Z). }
  destruct (ConeSubstitution.substituted_carrier_cone (fun i => var (K + i)) d later)
    as (weakened_carrier & weakened_n & weakened_m).
  rewrite <- ConeSubstitution.wk_sg_as_sub in weakened_carrier, weakened_n, weakened_m.
  set (later_w := firstn (length later) (entries (wk_sg K P))).
  change (entries (wk_sg K P) = later_w ++ [carrier]) in weakened_carrier.
  change (total entry_size later_w = total entry_size later) in weakened_n.
  change (total mor_size later_w = total mor_size later) in weakened_m.
  set (subP := sub_sg f P).
  destruct (ConeSubstitution.substituted_carrier_cone f d later) as (carrier' & width' & mor_width').
  set (later' := firstn (length later) (entries subP)).
  change (entries subP = later' ++ [carrier]) in carrier'.
  change (total entry_size later' = total entry_size later) in width'.
  assert (base' : base_of (view A') = Some ([var (total entry_size later')], sub (up_sub n f) Z)).
  { unfold A'. rewrite view_substitution. unfold sub_hom. cbn [base_of].
    rewrite base, width'. cbn [option_map sub_args map sub tr_tm].
    change (Some ([up_sub n f (total entry_size later)], sub (up_sub n f) Z) =
      Some ([var (total entry_size later)], sub (up_sub n f) Z)).
    unfold up_sub. now rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt _ _) inside_n). }
  change (total entry_size (entries subP) = n) in n'.
  change (total mor_size (entries subP) = m) in m'.
  unfold gen_C. fold es P subP n m K. rewrite n', m'.
  change (n + m) with K. change (Sg d (entries subP)) with subP.
  rewrite (ConeSubstitution.renamed_carrier_atom n K later A Z) by assumption.
  rewrite (ConeSubstitution.renamed_carrier_atom n K later' A' (sub (up_sub n f) Z)) by
    (try assumption; now rewrite width').
  fold weakened.
  assert (σwlen : length (map (wk K) σ) = S (total entry_size later_w)).
  { now rewrite length_map, σlen, weakened_n. }
  assert (τwlen : length (vs m n) = S (total entry_size later_w)).
  { unfold vs. now rewrite length_map, length_seq, width_n, weakened_n. }
  assert (hwlen : length (vs 0 m) = S (total mor_size later_w)).
  { unfold vs. now rewrite length_map, length_seq, width_m, weakened_m. }
  assert (weakened_base' : base_of (view weakened) =
    Some ([var (total entry_size later_w)], ren (wk_in n K) Z)) by now rewrite weakened_n.
  pose proof (recorded_along_substitution self (up_sub K f) d later_w weakened
    (ren (wk_in n K) Z) (map (wk K) σ) (vs m n) (vs 0 m) (map (wk K) ones) (var 0)
    weakened_base' σwlen τwlen hwlen) as along_sub.
  cbn zeta in along_sub.
  rewrite <- weakened_carrier in along_sub.
  assert (weakened_rebuilt : Sg d (entries (wk_sg K P)) = wk_sg K P) by reflexivity.
  rewrite weakened_rebuilt, subst_weakened_signature in along_sub.
  rewrite !subst_wk_args in along_sub.
  rewrite !subst_vs_local in along_sub by (unfold K; lia).
  assert (v0 : sub (up_sub K f) (var 0) = var 0).
  { change (up_sub K f 0 = var 0). unfold up_sub.
    now rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt _ _) inside_K). }
  rewrite v0 in along_sub.
  assert (binder : sub_ty (up_sub (S (total entry_size later_w)) (up_sub K f)) weakened =
    ren_ty (wk_in n K) A').
  { unfold weakened, A'. rewrite weakened_n, <- width_n, <- subst_wk_in.
    apply sub_ty_agree_globally. apply up_sub_nested. }
  rewrite binder in along_sub.
  pose proof (f_equal (fun c => ty_of (hom_of c)) along_sub) as aligned.
  cbn beta in aligned. unfold sub_cel in aligned. cbn [hom_of] in aligned.
  rewrite ty_of_substitution in aligned.
  symmetry. exact aligned.
Qed.

Lemma recorded_point_of_substitution self f d later A Z σ ones x :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length σ = S (total entry_size later) ->
  length ones = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let n := total entry_size es in
  sub f (point_of self d es (atom_of A [Some 1]) σ ones x) =
  point_of self d (entries (sub_sg f (Sg d es))) (atom_of (sub_ty (up_sub n f) A) [Some 1])
    (sub_args f σ) (sub_args f ones) (sub f x).
Proof.
  intros base σlen oneslen es n.
  pose proof (recorded_along_substitution self f d later A Z σ σ ones ones x
    base σlen σlen oneslen) as along_sub.
  unfold point_of. symmetry. unfold n, es.
  rewrite carrier_signature_width. cbn [entry_size]. rewrite Nat.add_1_r.
  exact (f_equal term along_sub).
Qed.

Theorem recorded_carried_substitution f d later A Z source target h ones x :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length source = S (total entry_size later) ->
  length ones = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let n := total entry_size es in
  sub f (carried self_pull d es (atom_of A [Some 1]) source target h ones x) =
  carried self_pull d (entries (sub_sg f (Sg d es))) (atom_of (sub_ty (up_sub n f) A) [Some 1])
    (sub_args f source) (sub_args f target) (sub_args f h) (sub_args f ones) (sub f x).
Proof.
  intros base swidth iwidth es n. unfold carried.
  rewrite SubstitutionContractions.substitute_con_syntax.
  cbn [sub_motive motive_tel sub_tel tel_size].
  fold es. change (sg_size (Sg d es)) with n.
  change (sg_mor (Sg d es)) with (total mor_size es).
  pose proof (recorded_gen_C_substitution self_pull f d later A Z source ones base swidth) as gen_sub.
  cbv zeta in gen_sub. fold es n in gen_sub. rewrite gen_sub.
  pose proof (recorded_point_of_substitution self_pull f d later A Z source ones x base swidth iwidth) as point_sub.
  cbv zeta in point_sub. fold es n in point_sub. rewrite point_sub.
  rewrite StructureSourceSubstitution.subst_args_app.
  reflexivity.
Qed.

Theorem recorded_one_at_substitution f d later A Z source ones x :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length source = S (total entry_size later) ->
  length ones = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let n := total entry_size es in
  sub f (one_at self_pull d es (atom_of A [Some 1]) source ones x) =
  one_at self_pull d (entries (sub_sg f (Sg d es))) (atom_of (sub_ty (up_sub n f) A) [Some 1])
    (sub_args f source) (sub_args f ones) (sub f x).
Proof.
  intros base swidth iwidth es n. unfold one_at.
  rewrite SubstitutionContractions.substitute_conb_syntax.
  cbn [sub_motive motive_tel sub_tel tel_size].
  fold es. change (sg_size (Sg d es)) with n.
  change (sg_mor (Sg d es)) with (total mor_size es).
  pose proof (recorded_gen_C_substitution self_pull f d later A Z source ones base swidth) as gen_sub.
  cbv zeta in gen_sub. fold es n in gen_sub. rewrite gen_sub.
  pose proof (recorded_point_of_substitution self_pull f d later A Z source ones x base swidth iwidth) as point_sub.
  cbv zeta in point_sub. fold es n in point_sub. rewrite point_sub.
  reflexivity.
Qed.
