(* The contracted source declarations are a sparse copy of the directed disk. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ContractionChecks ContractionIdentity ContractionRank DirectedMoverContraction DirectedMoverSyntax
  FiniteSubstitution PastingRenaming ReflexivityTemplate RenamingSyntax ScopeTraversal SimultaneousWhiskDisk
  SimultaneousWhiskDiskEndpointValue Substitution.
Import ListNotations.

Local Definition mover_disk_hom g depth :=
  Hom (Some ([var 0],var 1)) g (repeat (To,var 0,var 0) depth).
Local Definition mover_disk g depth := whisk_disk_context [] (mover_disk_hom g depth).
Local Definition mover_disk_top g depth := whisk_disk_type [] (mover_disk_hom g depth).

Fixpoint mover_frame_name depth i :=
  match depth with
  | 0 => i
  | S depth =>
    match i with
    | 0 => 4
    | 1 => 5
    | S (S j) => 6+mover_frame_name depth j
    end
  end.

Definition mover_disk_name depth i :=
  match i with
  | 0 => 0
  | S i => S (mover_frame_name depth i)
  end.

Local Lemma mover_disk_name_step depth i :
  mover_disk_name (S depth) (2+i) = 6+mover_disk_name depth i.
Proof. now destruct i. Qed.

Local Lemma mover_raw_snoc g depth :
  mover_disk_top g (S depth) =
    cell To g (wk_ty 2 (mover_disk_top g depth)) (var 1) (var 0) /\
  mover_disk g (S depth) =
    mover_disk_top g (S depth) :: wk_ty 1 (mover_disk_top g depth) :: mover_disk g depth.
Proof.
  assert (repeat_step : repeat (To,var 0,var 0) (S depth) =
    repeat (To,var 0,var 0) depth ++ [(To,var 0,var 0)]).
  { change (repeat (To,var 0,var 0) (S depth) = repeat (To,var 0,var 0) depth ++ repeat (To,var 0,var 0) 1). symmetry. rewrite <- repeat_app. rewrite Nat.add_1_r. reflexivity. }
  assert (top_step : mover_disk_top g (S depth) =
    cell To g (wk_ty 2 (mover_disk_top g depth)) (var 1) (var 0)).
  { unfold mover_disk_top,mover_disk_hom at 1. rewrite repeat_step.
    apply whisk_disk_type_snoc. }
  split; [exact top_step|].
  rewrite top_step.
  unfold mover_disk,mover_disk_hom at 1. rewrite repeat_step.
  exact (whisk_disk_context_snoc [var 0] (var 1) g (repeat (To,var 0,var 0) depth) [] To (var 0) (var 0)).
Qed.

Local Lemma mover_rename_shift f h a b A :
  (forall i, f (a+i) = b+h i) ->
  ren_ty f (wk_ty a A) = wk_ty b (ren_ty h A).
Proof.
  intro same. unfold wk_ty.
  rewrite (ren_ty_ren (Nat.add a) f (fun i => f (a+i)) (fun _ => eq_refl)).
  rewrite (ren_ty_ren h (Nat.add b) (fun i => b+h i) (fun _ => eq_refl)).
  apply ren_ty_ext. exact same.
Qed.

Local Lemma mover_disk_source_rename g depth :
  mover_source (directed_mover g depth) =
    ren_ty (mover_frame_name depth) (mover_disk_top g depth).
Proof.
  induction depth as [|depth IH]; [reflexivity|].
  rewrite (Logic.proj1 (mover_raw_snoc g depth)).
  change (cell To g (wk_ty 6 (mover_source (directed_mover g depth))) (var 5) (var 4) =
    cell To g (ren_ty (mover_frame_name (S depth)) (wk_ty 2 (mover_disk_top g depth))) (var 5) (var 4)).
  rewrite (mover_rename_shift (mover_frame_name (S depth)) (mover_frame_name depth) 2 6 _ (fun _ => eq_refl)). now rewrite IH.
Qed.

Local Definition mover_source_with_frame g depth :=
  mover_source (directed_mover g depth) :: mover_context (directed_mover g depth).

Local Lemma mover_sparse_lookup g depth i :
  tyat (mover_source_with_frame g depth) (mover_disk_name depth i) =
    ren_ty (mover_disk_name depth) (tyat (mover_disk g depth) i).
Proof.
  revert i. induction depth as [|depth IH]; intro i.
  - change (tyat (mover_disk g 0) (mover_disk_name 0 i) =
      ren_ty (mover_disk_name 0) (tyat (mover_disk g 0) i)).
    assert (rho : forall j, mover_disk_name 0 j = j) by now destruct j.
    rewrite rho, (RenamingSyntax.ren_ty_ext _ _ rho). now rewrite ren_ty_id.
  - set (F := directed_mover g depth).
    set (A := mover_source F).
    set (G := directed_mover g (S depth)).
    set (K := mover_source_with_frame g (S depth)).
    pose proof (mover_disk_source_rename g depth) as source.
    fold F A in source.
    assert (source_next := mover_disk_source_rename g (S depth)).
    fold G in source_next.
    assert (look := Logic.proj2 (mover_raw_snoc g depth)).
    destruct i as [|[|i]].
    + rewrite look.
      change (wk_ty 1 (mover_source G) =
        ren_ty (mover_disk_name (S depth)) (wk_ty 1 (mover_disk_top g (S depth)))).
      rewrite source_next. symmetry.
      exact (mover_rename_shift (mover_disk_name (S depth)) (mover_frame_name (S depth)) 1 1 _ (fun _ => eq_refl)).
    + rewrite look.
      change (wk_ty 6 (wk_ty 1 A) =
        ren_ty (mover_disk_name (S depth)) (wk_ty 2 (wk_ty 1 (mover_disk_top g depth)))).
      rewrite !wk_ty_plus, source.
      symmetry. exact (mover_rename_shift (mover_disk_name (S depth)) (mover_frame_name depth) 3 7 _ (fun _ => eq_refl)).
    + change (tyat K (mover_disk_name (S depth) (2+i)) =
        ren_ty (mover_disk_name (S depth)) (tyat (mover_disk g (S depth)) (2+i))).
      rewrite mover_disk_name_step, look.
      set (P := firstn 6 K).
      assert (equals : K = P ++ mover_source_with_frame g depth) by reflexivity.
      rewrite equals.
      change (tyat (P ++ mover_source_with_frame g depth) (length P + mover_disk_name depth i) =
        ren_ty (mover_disk_name (S depth))
          (tyat ([mover_disk_top g (S depth); wk_ty 1 (mover_disk_top g depth)] ++ mover_disk g depth)
            (length [mover_disk_top g (S depth); wk_ty 1 (mover_disk_top g depth)]+i))).
      rewrite !reflexivity_prefix_lookup, IH.
      symmetry. exact (mover_rename_shift _ _ 2 6 _ (mover_disk_name_step depth)).
Qed.

Local Lemma mover_source_names_shift depth off n :
  map (Nat.add n) (directed_mover_source_names depth off) =
    directed_mover_source_names depth (n+off).
Proof.
  induction depth as [|depth IH] in off |- *.
  - cbn [directed_mover_source_names map]. f_equal. f_equal. lia.
  - cbn [directed_mover_source_names map]. rewrite IH.
    replace (n+(off+4)) with (n+off+4) by lia.
    replace (n+(off+5)) with (n+off+5) by lia.
    now replace (n+(off+6)) with (n+off+6) by lia.
Qed.

Local Lemma mover_disk_names_map g depth :
  map (mover_disk_name depth) (seq 0 (length (mover_disk g depth))) =
    0 :: directed_mover_source_names depth 1.
Proof.
  induction depth as [|depth IH]; [reflexivity|].
  rewrite (Logic.proj2 (mover_raw_snoc g depth)).
  cbn [length seq map directed_mover_source_names].
  change (0 :: 5 :: map (mover_disk_name (S depth)) (seq 2 (length (mover_disk g depth))) =
    0 :: 5 :: 6 :: directed_mover_source_names depth 7).
  f_equal. f_equal.
  rewrite <- seq_shift, <- seq_shift, !map_map.
  change (map (fun i => mover_disk_name (S depth) (2+i)) (seq 0 (length (mover_disk g depth))) =
    6 :: directed_mover_source_names depth 7).
  transitivity (map (fun i => 6+mover_disk_name depth i) (seq 0 (length (mover_disk g depth)))).
  - apply map_ext. apply mover_disk_name_step.
  - rewrite <- map_map, IH. cbn [map]. now rewrite mover_source_names_shift.
Qed.

Local Lemma mover_source_names_range depth off i :
  In i (directed_mover_source_names depth off) -> off <= i.
Proof.
  induction depth as [|depth IH] in off,i |- *; cbn [directed_mover_source_names In].
  - intros [<-|[<-|bad]]; lia.
  - intros [<-|[<-|older]]; [lia|lia|]. pose proof (IH _ _ older). lia.
Qed.

Local Lemma mover_source_names_distinct depth off :
  NoDup (directed_mover_source_names depth off).
Proof.
  induction depth as [|depth IH] in off |- *; cbn [directed_mover_source_names].
  - constructor; [cbn [In]; lia|]. constructor; [cbn [In]; tauto|constructor].
  - constructor.
    + cbn [In]. intros [same|older]; [lia|].
      pose proof (mover_source_names_range depth _ _ older). lia.
    + constructor; [|apply IH]. intro older.
      pose proof (mover_source_names_range depth _ _ older). lia.
Qed.

Local Lemma mover_disk_pasting g depth :
  g <= 1 -> pasting (tyat (mover_disk g depth)) (seq 0 (length (mover_disk g depth))).
Proof.
  intro gap. unfold mover_disk,mover_disk_hom.
  assert (all_to : Forall (fun f : kind * tm * tm => fst (fst f) = To)
    (repeat (To,var 0,var 0) depth)).
  { induction depth; cbn [repeat]; now constructor. }
  pose proof (directed_whisk_disk_contraction [var 0] (var 1) g
    (repeat (To,var 0,var 0) depth) [] ltac:(cbn; lia) gap all_to) as [_ pasted].
  cbv zeta in pasted.
  set (K := whisk_disk_context [] (mover_disk_hom g depth)).
  fold K in pasted |- *.
  pose proof (pasting_rename_on _ (tyat K) _ (fun i => i) pasted) as plain.
  rewrite map_id in plain. apply plain.
  intros i member. rewrite ren_ty_id. symmetry. apply ContractionIdentity.initial_lookup.
Qed.

Local Lemma mover_disk_scoped g depth :
  scoped_ctx 0 (mover_disk g depth) /\
  scoped_ty (length (mover_disk g depth)-1) (mover_disk_top g depth).
Proof.
  induction depth as [|depth [scope top]].
  - cbn [mover_disk mover_disk_hom whisk_disk_context whisk_disk_argument_context
      whisk_disk_type whisk_disk_levels whisk_disk_hom]. vm_compute. repeat split; lia.
  - destruct (mover_raw_snoc g depth) as [top_step context_step].
    assert (positive : 0 < length (mover_disk g depth)).
    { destruct depth; [change (0<3); lia|]. rewrite (Logic.proj2 (mover_raw_snoc g depth)). cbn [length]. lia. }
    assert (lifted : scoped_ty (length (mover_disk g depth))
      (wk_ty 1 (mover_disk_top g depth))).
    { replace (length (mover_disk g depth)) with (1+(length (mover_disk g depth)-1)) at 1 by lia.
      now apply wk_ty_scope_iff. }
    assert (next_top : scoped_ty (S (length (mover_disk g depth))) (mover_disk_top g (S depth))).
    { rewrite top_step. cbn [scoped_ty scoped_tm].
      split; [|split; lia].
      replace (S (length (mover_disk g depth))) with (2+(length (mover_disk g depth)-1)) at 1 by lia.
      now apply wk_ty_scope_iff. }
    rewrite context_step. split.
    + change (scoped_ty (S (length (mover_disk g depth))+0) (mover_disk_top g (S depth)) /\
        scoped_ty (length (mover_disk g depth)+0) (wk_ty 1 (mover_disk_top g depth)) /\
        scoped_ctx 0 (mover_disk g depth)).
      now rewrite !Nat.add_0_r.
    + cbn [length]. replace (S (S (length (mover_disk g depth)))-1)
        with (S (length (mover_disk g depth))) by lia. exact next_top.
Qed.

Theorem directed_mover_source_contracts g depth :
  g <= 1 ->
  let K := mover_source_with_frame g depth in
  exists finish,
    ct K finish /\
    Permutation (rest finish) (map (mover_disk_name depth) (seq 0 (length (mover_disk g depth)))) /\
    (forall i, In i (rest finish) -> kappa finish i = var i) /\
    (forall i, i < length (mover_disk g depth) ->
      now K finish (mover_disk_name depth i) = ren_ty (mover_disk_name depth) (tyat (mover_disk g depth) i)) /\
    (forall j, depth = S j ->
      kappa finish 3 = sub (kappa finish) (directed_move_in_frame (directed_mover g j) (var 5) 7) /\
      kappa finish 4 = sub (kappa finish) (directed_move_in_frame (directed_mover g j) (var 6) 7)).
Proof.
  intros gap K.
  set (F := directed_mover g depth).
  set (initial := State var (seq 0 (length K))).
  assert (before : forall i, In i (rest initial) -> i < length [mover_source F] -> ~ is_eq (tyat K i)).
  { intros i inside height. replace i with 0 by (cbn [length] in height; lia).
    change (~ is_eq (wk_ty 1 (mover_source F))).
    rewrite DirectedMoverContraction.mover_kind_after_weakening. apply DirectedMoverContraction.mover_frame_source_not_equality. }
  assert (after : forall i, length [mover_source F] <= i ->
    In i (rest initial) <-> i < length [mover_source F]+length (mover_context F)).
  { intros i height. unfold initial. cbn [rest]. rewrite in_seq. unfold K,mover_source_with_frame. fold F. cbn [length]. lia. }
  destruct (directed_mover_contract_frame [mover_source F] g depth var
    (seq 0 (length K)) (fun _ _ => eq_refl) before after)
    as (finish & run & members & identity & free & aliases).
  cbv zeta in run,members,identity,free. fold F K initial in run.
  assert (perm : Permutation (rest finish) (map (mover_disk_name depth) (seq 0 (length (mover_disk g depth))))).
  { rewrite mover_disk_names_map. apply NoDup_Permutation.
    - exact (Logic.proj1 (steps_rest K _ _ run (seq_NoDup (length K) 0))).
    - constructor; [intro impossible|apply mover_source_names_distinct].
      pose proof (mover_source_names_range depth 1 0 impossible). lia.
    - intro i. rewrite members. cbn [length In].
      split.
      + intros [[_ zero]|tail]; [left; lia|now right].
      + intros [<-|tail]; [left|now right].
        split; [|lia]. apply in_seq. unfold K,mover_source_with_frame. cbn [length]. lia. }
  assert (look : forall i, i < length (mover_disk g depth) ->
      now K finish (mover_disk_name depth i) = ren_ty (mover_disk_name depth) (tyat (mover_disk g depth) i)).
  { intros i bound. unfold now. unfold K. rewrite mover_sparse_lookup, ren_ty_as_sub.
    rewrite (sub_ty_comp _ _ _ (fun j => kappa finish (mover_disk_name depth j))) by reflexivity.
    apply sub_ty_agree with (n:=length (mover_disk g depth)).
    - exact (tyat_scoped _ _ (Logic.proj1 (mover_disk_scoped g depth))).
    - intros j within. apply identity.
      eapply Permutation_in; [exact (Permutation_sym perm)|].
      apply in_map. apply in_seq. lia. }
  exists finish. split.
  - split.
    + split; [exact run|]. intros i inside.
      unfold now. rewrite DirectedMoverContraction.mover_kind_after_substitution. exact (free i inside).
    + pose proof (pasting_rename_on (tyat (mover_disk g depth)) (now K finish)
        (seq 0 (length (mover_disk g depth))) (mover_disk_name depth) (mover_disk_pasting g depth gap)
        (fun i member => look i ltac:(apply in_seq in member; lia))) as [T [pasted names]].
      exists T. split; [exact pasted|].
      etransitivity; [exact names|now symmetry].
  - exact (conj perm (conj identity (conj look aliases))).
Qed.
