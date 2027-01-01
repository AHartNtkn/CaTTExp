(* The directed parallel telescope behind the raw absolute truncation datum. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments Notions Scope.
From CaTTExp.Facts Require Import ConeSubstitution Equality PartSourceArity PlacesAmbientSyntax RenamingSyntax SourceSubstitution SymbolScope.
Import ListNotations.

(* The new pair is written over the exact prefix produced by [sig]. *)
Definition absolute_parallel_entry g k :=
  lower_entry (2 + 2*k) (op_ (level_ty g k (var 1) (var 0) (pair_at 0))).

Local Definition parallel_next g k (prefix : list entry) :=
  let first := record prefix (absolute_parallel_entry g k) in
  let second := record (first :: prefix)
    (lower_entry (3 + 2*k) (op_ (level_ty g k (var 1) (var 0) (pair_at 0)))) in
  second :: first :: prefix.

Fixpoint absolute_parallel_template_entries g m :=
  match m with
  | 0 => [carrier]
  | S k => parallel_next g k (absolute_parallel_template_entries g k)
  end.

Lemma absolute_parallel_template_width g m :
  total entry_size (absolute_parallel_template_entries g m) = 1 + 2*m.
Proof.
  induction m; [reflexivity|].
  cbn [absolute_parallel_template_entries parallel_next absolute_parallel_entry
    record lower_entry tr_entry entry_size total op_].
  lia.
Qed.

Local Lemma absolute_parallel_fold g m :
  fold_left (fun es e => record es (lower_entry (1 + total entry_size es) e) :: es)
    (pairs g m) [carrier] = absolute_parallel_template_entries g m.
Proof.
  unfold pairs.
  induction m as [|k IH]; [reflexivity|].
  rewrite seq_S, flat_map_app, fold_left_app, IH.
  pose proof (absolute_parallel_template_width g k) as width.
  cbn [flat_map repeat app fold_left].
  unfold parallel_next, absolute_parallel_entry.
  rewrite width.
  cbn [record lower_entry tr_entry entry_size total op_].
  now rewrite ?width.
Qed.

Lemma absolute_parallel_template_shape g m C :
  parallel_sg g m C =
  sub_sg (at_ [C]) (Sg Last (absolute_parallel_template_entries g m)).
Proof.
  unfold parallel_sg, sig, sig_with.
  cbn [rev app fold_left]. now rewrite absolute_parallel_fold.
Qed.

Definition absolute_parallel_apex g m C := gen (parallel_sg g m C) 0.
Definition absolute_parallel_left g m C k := gen (parallel_sg g m C) (2*k+1).
Definition absolute_parallel_right g m C k := gen (parallel_sg g m C) (2*k+2).
Definition absolute_parallel_cmp g m C k :=
  eqT (level_ty g k (absolute_parallel_apex g m C) C
    (fun i => (absolute_parallel_left g m C i,absolute_parallel_right g m C i)))
    (absolute_parallel_left g m C k) (absolute_parallel_right g m C k).

Local Lemma unlowered_level_type_scope g k width :
  2 + 2*k <= width ->
  scoped_ty width (level_ty g k (var 1) (var 0) (pair_at 0)).
Proof.
  induction k as [|k IH]; intro sufficient.
  - cbn [level_ty scoped_ty scoped_tm scoped_all]. repeat split; lia.
  - cbn [level_ty scoped_ty pair_at fst snd scoped_tm]. repeat split; try lia.
    apply IH. lia.
Qed.

Lemma absolute_parallel_template_scoped g m :
  scoped_sg 1 (Sg Last (absolute_parallel_template_entries g m)).
Proof.
  change (scoped_bindings (total entry_size) scoped_entry 1
    (absolute_parallel_template_entries g m)).
  induction m as [|k IH]; [now split|].
  pose proof (absolute_parallel_template_width g k) as width.
  cbn [absolute_parallel_template_entries parallel_next].
  split.
  - cbn [total].
    replace (entry_size (record (absolute_parallel_template_entries g k) (absolute_parallel_entry g k))) with 1
      by reflexivity.
    rewrite width.
    replace (1 + (1 + 2*k) + 1) with (3 + 2*k) by lia.
    apply SymbolScope.lowered_entry_scope. apply unlowered_level_type_scope. lia.
  - split; [|exact IH].
    rewrite width. replace (1 + 2*k + 1) with (2 + 2*k) by lia.
    unfold absolute_parallel_entry.
    apply SymbolScope.lowered_entry_scope. now apply unlowered_level_type_scope.
Qed.

Lemma absolute_parallel_substitution rho g m C :
  sub_sg rho (parallel_sg g m C) = parallel_sg g m (sub rho C).
Proof.
  rewrite !absolute_parallel_template_shape.
  assert (image :
    sub rho (sub (at_ [C]) (gen (Sg Last (absolute_parallel_template_entries g m)) 0)) =
    sub (at_ [sub rho C]) (gen (Sg Last (absolute_parallel_template_entries g m)) 0)).
  { exact (subst_scoped_macro rho (gen (Sg Last (absolute_parallel_template_entries g m)) 0)
      [C] (absolute_parallel_template_scoped g m)). }
  exact (f_equal (fun t => match t with gen P _ => P | _ => top_sg end) image).
Qed.

Local Lemma level_type_substitution rho g k W C endpoints :
  sub_ty rho (level_ty g k W C endpoints) =
  level_ty g k (sub rho W) (sub rho C)
    (fun i => (sub rho (fst (endpoints i)), sub rho (snd (endpoints i)))).
Proof.
  induction k; cbn [level_ty]; [reflexivity|].
  change (sub_ty rho (cell To g (level_ty g k W C endpoints)
    (fst (endpoints k)) (snd (endpoints k)))) with
    (cell To g (sub_ty rho (level_ty g k W C endpoints))
      (sub rho (fst (endpoints k))) (sub rho (snd (endpoints k)))).
  now rewrite IHk.
Qed.

Lemma absolute_parallel_cmp_substitution rho g m C k :
  sub_ty rho (absolute_parallel_cmp g m C k) =
  absolute_parallel_cmp g m (sub rho C) k.
Proof.
  unfold absolute_parallel_cmp.
  rewrite subst_eqT, level_type_substitution.
  unfold absolute_parallel_apex,absolute_parallel_left,absolute_parallel_right.
  cbn [fst snd].
  repeat change (sub rho (gen ?P ?i)) with (gen (sub_sg rho P) i).
  rewrite !absolute_parallel_substitution.
  reflexivity.
Qed.

Local Lemma shortest_parallel_apex later :
  Forall (fun e => match e with field _ _ => True | _ => False end) later ->
  shortest (later ++ [carrier]) (var (total entry_size later)) = Some 1.
Proof.
  intro fields. induction fields as [|e later field_only fields IH]; [reflexivity|].
  destruct e; try contradiction.
  cbn [app total entry_size]. unfold shortest at 1.
  change ((if over_last 1 (var (S (total entry_size later))) then
    shortest (later ++ [carrier]) (unwk 1 (var (S (total entry_size later))))
    else Some (S (length (later ++ [carrier])))) = Some 1).
  unfold over_last,unwk. cbn [ren tr_tm wk].
  replace (S (total entry_size later) - 1) with (total entry_size later) by lia.
  rewrite (Logic.proj2 (eqtm_eq _ _) eq_refl). exact IH.
Qed.

Local Definition lowered_parallel_level g k width :=
  ren_ty (fun n => width - 1 - n) (level_ty g k (var 1) (var 0) (pair_at 0)).

Local Lemma lowered_parallel_level_base g k width :
  of_maps (lowered_parallel_level g k width) /\
  base_type (lowered_parallel_level g k width) = ([var (width-1-1)],var (width-1-0)).
Proof.
  unfold lowered_parallel_level.
  induction k; [now split|].
  cbn [level_ty ren_ty tr_ty of_maps base_type].
  exact IHk.
Qed.

Local Lemma record_parallel_field later A W :
  Forall (fun e => match e with field _ _ => True | _ => False end) later ->
  of_maps A ->
  base_type A = ([var (total entry_size later)],W) ->
  record (later ++ [carrier]) (field A []) = field A [Some 1].
Proof.
  intros fields maps shape.
  unfold record, inputs.
  rewrite map_type_base, shape by exact maps. cbn [fst map].
  now rewrite shortest_parallel_apex.
Qed.

Local Lemma parallel_template_plain g m :
  exists later,
    absolute_parallel_template_entries g m = later ++ [carrier] /\
    Forall (fun e => match e with field _ _ => True | _ => False end) later.
Proof.
  induction m as [|k [later [shape fields]]].
  - exists []. now split.
  - cbn [absolute_parallel_template_entries parallel_next].
    rewrite shape.
    set (first := record (later ++ [carrier]) (absolute_parallel_entry g k)).
    set (second := record (first :: later ++ [carrier])
      (lower_entry (3 + 2*k) (op_ (level_ty g k (var 1) (var 0) (pair_at 0))))).
    exists (second :: first :: later). split; [reflexivity|].
    do 2 (constructor; [exact I|]). exact fields.
Qed.

Local Lemma parallel_next_explicit g k :
  let earlier := absolute_parallel_template_entries g k in
  absolute_parallel_template_entries g (S k) =
    field (lowered_parallel_level g k (3 + 2*k)) [Some 1] ::
    field (lowered_parallel_level g k (2 + 2*k)) [Some 1] :: earlier.
Proof.
  intro earlier.
  destruct (parallel_template_plain g k) as [later [shape fields]].
  fold earlier in shape.
  pose proof (absolute_parallel_template_width g k) as width. fold earlier in width.
  assert (later_width : total entry_size later = 2*k).
  { rewrite shape, total_entry_size_app in width. cbn [total entry_size] in width. lia. }
  set (first := lowered_parallel_level g k (2 + 2*k)).
  set (second := lowered_parallel_level g k (3 + 2*k)).
  change (record (record earlier (field first []) :: earlier) (field second []) ::
    record earlier (field first []) :: earlier = field second [Some 1] :: field first [Some 1] :: earlier).
  pose proof (lowered_parallel_level_base g k (2+2*k)) as [first_maps first_shape].
  fold first in first_maps,first_shape.
  assert (first_records : record earlier (field first []) = field first [Some 1]).
  { rewrite shape. apply (record_parallel_field _ _ (var (1+2*k))); try assumption.
    rewrite first_shape,later_width.
    replace (2+2*k-1-1) with (2*k) by lia.
    now replace (2+2*k-1-0) with (1+2*k) by lia. }
  rewrite first_records.
  pose proof (lowered_parallel_level_base g k (3+2*k)) as [second_maps second_shape].
  fold second in second_maps,second_shape.
  rewrite shape.
  change (field first [Some 1] :: later ++ [carrier]) with ((field first [Some 1] :: later) ++ [carrier]).
  rewrite (record_parallel_field _ _ (var (2+2*k))).
  - reflexivity.
  - now constructor.
  - exact second_maps.
  - rewrite second_shape. cbn [total entry_size]. rewrite later_width.
    replace (3+2*k-1-1) with (1+2*k) by lia.
    now replace (3+2*k-1-0) with (2+2*k) by lia.
Qed.

Definition absolute_parallel_first_ty g k C :=
  sub_ty (up_sub (1+2*k) (at_ [C])) (lowered_parallel_level g k (2+2*k)).

Definition absolute_parallel_second_ty g k C :=
  sub_ty (up_sub (2+2*k) (at_ [C])) (lowered_parallel_level g k (3+2*k)).

Lemma absolute_parallel_entries_step g k C :
  entries (parallel_sg g (S k) C) =
  field (absolute_parallel_second_ty g k C) [Some 1] ::
  field (absolute_parallel_first_ty g k C) [Some 1] ::
  entries (parallel_sg g k C).
Proof.
  rewrite !absolute_parallel_template_shape, parallel_next_explicit.
  cbv zeta. unfold absolute_parallel_first_ty, absolute_parallel_second_ty.
  cbn [sub_sg tr_sg tr_entry entries total entry_size].
  now rewrite absolute_parallel_template_width.
Qed.

Local Lemma absolute_parallel_slot_base g k prefix C :
  0 < prefix ->
  let A := sub_ty (up_sub prefix (at_ [C])) (lowered_parallel_level g k (S prefix)) in
  of_maps A /\ base_type A = ([var (prefix-1)], wk prefix C).
Proof.
  intros positive A.
  destruct (lowered_parallel_level_base g k (S prefix)) as [maps base].
  unfold A. split; [now apply of_maps_substitution|].
  rewrite base_type_substitution, base by exact maps.
  replace (S prefix - 1 - 1) with (prefix-1) by lia.
  replace (S prefix - 1 - 0) with (prefix + 0) by lia.
  cbn [sub_args map fst snd].
  change (sub (up_sub prefix (at_ [C])) (var (prefix + 0))) with
    (up_sub prefix (at_ [C]) (prefix+0)).
  rewrite up_sub_shift.
  change (sub (up_sub prefix (at_ [C])) (var (prefix-1))) with
    (up_sub prefix (at_ [C]) (prefix-1)).
  assert (inside : (prefix-1 <? prefix) = true) by (apply Nat.ltb_lt; lia).
  unfold up_sub at 1. now rewrite inside.
Qed.

Lemma absolute_parallel_first_base g k C :
  of_maps (absolute_parallel_first_ty g k C) /\
  base_type (absolute_parallel_first_ty g k C) = ([var (2*k)], wk (1+2*k) C).
Proof.
  pose proof (absolute_parallel_slot_base g k (1+2*k) C ltac:(lia)) as base.
  cbv zeta in base. replace (1+2*k-1) with (2*k) in base by lia. exact base.
Qed.

Lemma absolute_parallel_second_base g k C :
  of_maps (absolute_parallel_second_ty g k C) /\
  base_type (absolute_parallel_second_ty g k C) = ([var (1+2*k)], wk (2+2*k) C).
Proof.
  pose proof (absolute_parallel_slot_base g k (2+2*k) C ltac:(lia)) as base.
  cbv zeta in base. replace (2+2*k-1) with (1+2*k) in base by lia. exact base.
Qed.

Lemma absolute_parallel_level_ext g k W C left right :
  (forall i, i < k -> left i = right i) ->
  level_ty g k W C left = level_ty g k W C right.
Proof.
  induction k as [|k IH]; intro same; [reflexivity|].
  cbn [level_ty]. rewrite (same k) by lia.
  now rewrite IH by (intros i inside; apply same; lia).
Qed.

Definition absolute_parallel_variables m k : tm * tm :=
  (var (2*m-1-2*k),var (2*m-2-2*k)).

Local Lemma absolute_parallel_slot_level g k C offset :
  let n := 1+2*k+offset in
  sub_ty (up_sub n (at_ [C])) (lowered_parallel_level g k (S n)) =
  level_ty g k (var (2*k+offset)) (wk n C)
    (fun i => (var (2*k+offset-1-2*i), var (2*k+offset-2-2*i))).
Proof.
  intros n. unfold lowered_parallel_level.
  rewrite ren_ty_as_sub, !level_type_substitution.
  cbn [sub fst snd tr_tm].
  replace (S n - 1 - 0) with (n+0) by lia.
  rewrite up_sub_shift.
  replace (S n - 1 - 1) with (2*k+offset) by (unfold n; lia).
  assert (earlier : (2*k+offset <? n) = true) by (apply Nat.ltb_lt; unfold n; lia).
  unfold up_sub at 1. rewrite earlier.
  apply absolute_parallel_level_ext. intros i bounded.
  unfold pair_at. cbn [fst snd sub tr_tm].
  assert (left : (S n-1-(2*i+2) <? n) = true) by (apply Nat.ltb_lt; lia).
  assert (right : (S n-1-(2*i+3) <? n) = true) by (apply Nat.ltb_lt; lia).
  unfold up_sub. rewrite left,right.
  replace (S n-1-(2*i+2)) with (2*k+offset-1-2*i) by (unfold n; lia).
  now replace (S n-1-(2*i+3)) with (2*k+offset-2-2*i) by (unfold n; lia).
Qed.

Lemma absolute_parallel_first_level g k C :
  absolute_parallel_first_ty g k C =
  level_ty g k (var (2*k)) (wk (1+2*k) C) (absolute_parallel_variables k).
Proof.
  pose proof (absolute_parallel_slot_level g k C 0) as level.
  cbv zeta in level. now rewrite !Nat.add_0_r in level.
Qed.

Lemma absolute_parallel_second_level g k C :
  absolute_parallel_second_ty g k C = wk_ty 1 (absolute_parallel_first_ty g k C).
Proof.
  rewrite absolute_parallel_first_level.
  unfold wk_ty. rewrite ren_ty_as_sub, level_type_substitution.
  pose proof (absolute_parallel_slot_level g k C 1) as level.
  cbv zeta in level.
  replace (1+2*k+1) with (2+2*k) in level by lia.
  change (absolute_parallel_second_ty g k C =
    level_ty g k (var (2*k+1)) (wk (2+2*k) C)
      (fun i => (var (2*k+1-1-2*i),var (2*k+1-2-2*i)))) in level.
  rewrite level, <- (wk_as_sub 1 (wk (1+2*k) C)), wk_add.
  replace (1+(1+2*k)) with (2+2*k) by lia.
  cbn [sub tr_tm].
  replace (2*k+1) with (1+2*k) by lia.
  apply absolute_parallel_level_ext. intros i bounded.
  unfold absolute_parallel_variables. cbn [fst snd sub tr_tm].
  replace (1+2*k-1-2*i) with (1+(2*k-1-2*i)) by lia.
  now replace (1+2*k-2-2*i) with (1+(2*k-2-2*i)) by lia.
Qed.

Local Definition absolute_cell_template g k :=
  Sg Last (field (lowered_parallel_level g k (2+2*k)) [Some 1] ::
    absolute_parallel_template_entries g k).

Local Lemma absolute_cell_template_shape g k C :
  cell_sg g k C = sub_sg (at_ [C]) (absolute_cell_template g k).
Proof.
  unfold cell_sg,sig,sig_with.
  cbn [rev app fold_left]. rewrite fold_left_app, !absolute_parallel_fold.
  pose proof (parallel_next_explicit g k) as same.
  cbv zeta in same. cbn [absolute_parallel_template_entries parallel_next] in same.
  assert (first : record (absolute_parallel_template_entries g k) (absolute_parallel_entry g k) =
    field (lowered_parallel_level g k (2+2*k)) [Some 1]) by exact (f_equal (fun es => nth 1 es carrier) same).
  cbn [fold_left]. rewrite absolute_parallel_template_width.
  change (record (absolute_parallel_template_entries g k)
    (lower_entry (1+(1+2*k)) (op_ (level_ty g k (var 1) (var 0) (pair_at 0))))) with
    (record (absolute_parallel_template_entries g k) (absolute_parallel_entry g k)).
  now rewrite first.
Qed.

Lemma absolute_cell_entries g k C :
  entries (cell_sg g k C) =
  field (absolute_parallel_first_ty g k C) [Some 1] :: entries (parallel_sg g k C).
Proof.
  rewrite absolute_cell_template_shape, absolute_parallel_template_shape.
  unfold absolute_cell_template,absolute_parallel_first_ty.
  cbn [sub_sg tr_sg tr_entry entries]. now rewrite absolute_parallel_template_width.
Qed.

Local Lemma absolute_cell_template_scoped g k : scoped_sg 1 (absolute_cell_template g k).
Proof.
  pose proof (absolute_parallel_template_scoped g (S k)) as scoped.
  change (scoped_bindings (total entry_size) scoped_entry 1
    (absolute_parallel_template_entries g (S k))) in scoped.
  rewrite parallel_next_explicit in scoped. exact (Logic.proj2 scoped).
Qed.

Lemma absolute_cell_substitution rho g k C :
  sub_sg rho (cell_sg g k C) = cell_sg g k (sub rho C).
Proof.
  rewrite !absolute_cell_template_shape.
  pose proof (subst_scoped_macro rho (gen (absolute_cell_template g k) 0)
    [C] (absolute_cell_template_scoped g k)) as image.
  exact (f_equal (fun t => match t with gen P _ => P | _ => top_sg end) image).
Qed.
