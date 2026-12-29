(* Recover raw entry scope from the types of their parts and the extra premises. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import RuleWidths ScopePremises ScopeTraversal SourceSubstitution StructureSourceSubstitution StructureSourceWeakening Substitution.

Local Lemma part_types_scope n f k :
  scoped_ctx n (map f (rev (seq 0 k))) ->
  forall j, j < k -> scoped_ty (j + n) (f j).
Proof.
  induction k as [|k IH]; intros scope j bound; [lia|].
  rewrite seq_S, rev_app_distr in scope.
  change (scoped_ty (length (map f (rev (seq 0 k))) + n) (f k) /\
          scoped_ctx n (map f (rev (seq 0 k)))) in scope.
  rewrite length_map, length_rev, length_seq in scope.
  destruct (Nat.eq_dec j k) as [->|ne]; [exact (Logic.proj1 scope)|].
  apply IH; [exact (Logic.proj2 scope)|lia].
Qed.

Local Lemma family_scope Γ N v s G :
  length G = fib_size ->
  Forall full_premise_scope (families_ok Γ [Fibration N v s G]) ->
  scoped_tm (length Γ) N /\ scoped_fam (length Γ) (Fam v s G).
Proof.
  intros len scopes.
  unfold families_ok in scopes. cbn [flat_map data variance its_side base] in scopes.
  rewrite app_nil_r, Forall_forall in scopes.
  assert (part_scope : forall i, i < fib_size ->
    full_premise_scope (j_tm Γ (part_of G i) (fib_ty_at v s N G i))).
  { intros i bound. apply scopes, in_map_iff. exists i. split; [reflexivity|apply in_seq; lia]. }
  split.
  - specialize (part_scope 1 ltac:(unfold fib_size; lia)).
    exact (Logic.proj2 (Logic.proj2 part_scope)).
  - change (scoped_all (scoped_tm (length Γ)) G).
    apply scoped_all_iff_Forall, Forall_forall. intros t member.
    apply (In_nth G t (var 0)) in member as (i & bound & <-).
    assert (width : fib_size = 8) by reflexivity.
    pose proof (Logic.proj1 (part_scope (7 - i) ltac:(lia))) as part.
    unfold part_of in part. now replace (7 - (7 - i)) with i in part by lia.
Qed.

Local Lemma el_family_shape es i F :
  el_of es i = Some F ->
  exists v s G, F = Fam v s G /\ length G = fib_size.
Proof.
  unfold el_of.
  destruct (locate es i) as [[[[later at_e] earlier] j]|]; try discriminate.
  destruct later as [|e later]; try discriminate.
  destruct e; try discriminate.
  - destruct later as [|e later]; try discriminate.
    destruct e; try discriminate.
    destruct at_e; try discriminate.
    intros found. inversion found; subst.
    do 3 eexists. split; [reflexivity|unfold vs; now rewrite length_map, length_seq].
  - destruct at_e; try discriminate.
    intros found. inversion found; subst.
    do 3 eexists. split; [reflexivity|unfold vs; now rewrite length_map, length_seq].
Qed.

Lemma ordinary_family_shape vis N F :
  family_ok vis [] None N F ->
  exists v s G, F = Fam v s G /\ length G = fib_size.
Proof.
  intros ok; inversion ok; subst.
  - eauto.
  - eapply el_family_shape; eassumption.
  - contradiction.
Qed.

(* These shape facts retain the information in placement needed to read a
   value's raw fields from its total object and fibration premises. *)
Fixpoint value_shape (w : value) : Prop :=
  match w with
  | pulled _ _ N F | itself N F => family_shape N F
  | structure Z P => over_core Z (entries P)
  end
with family_shape (N : tm) (F : family) : Prop :=
  match F with
  | Fam _ _ G => length G = fib_size
  | Val w => value_shape w /\ N = val_source w
  end.

Lemma value_shape_source_substitution f w :
  value_shape w -> val_source (sub_value f w) = sub f (val_source w).
Proof.
  destruct w; try reflexivity. apply structure_source_substitution.
Qed.

Lemma value_shape_weakening k w : value_shape w -> value_shape (wkv k w).
Proof.
  revert w. fix IH 1. intros [S t N F|N F|Z P].
  - destruct F as [v s G|w].
    + change (length G = fib_size -> length (map (wk k) G) = fib_size).
      now rewrite length_map.
    + intros [shape ->]. change (value_shape (wkv k w) /\
        wk k (val_source w) = val_source (wkv k w)).
      split; [now apply IH|].
      unfold wkv, wk_value. rewrite ren_value_as_sub, wk_as_sub.
      symmetry. now apply value_shape_source_substitution.
  - destruct F as [v s G|w].
    + change (length G = fib_size -> length (map (wk k) G) = fib_size).
      now rewrite length_map.
    + intros [shape ->]. change (value_shape (wkv k w) /\
        wk k (val_source w) = val_source (wkv k w)).
      split; [now apply IH|].
      unfold wkv, wk_value. rewrite ren_value_as_sub, wk_as_sub.
      symmetry. now apply value_shape_source_substitution.
  - apply over_core_renaming.
Qed.

Lemma star_term_value_shape vis hid bz w :
  star_term vis hid bz w -> value_shape w.
Proof.
  revert vis hid bz w.
  fix Values 5 with (Families vis hid bz N F (valid : family_ok vis hid bz N F) {struct valid} :
    family_shape N F).
  - intros vis hid bz w valid. destruct valid as
      [vis hid bz S t N F family | vis hid bz N F family |
       vis hid bz Z P m same source placement core_base slice].
    + exact (Families _ _ _ _ _ family).
    + exact (Families _ _ _ _ _ family).
    + exact core_base.
  - intros vis hid bz N F valid. destruct valid as
      [vis hid bz N v s G base components width | vis hid bz i F found | vis hid bz w some term].
    + exact width.
    + destruct (el_family_shape _ _ _ found) as (v & s & G & -> & width). exact width.
    + change (value_shape (wkv (total entry_size vis) w) /\
        wk (total entry_size vis) (val_source w) = val_source (wkv (total entry_size vis) w)).
      specialize (Values _ _ _ _ term) as shape.
      split; [now apply value_shape_weakening|].
      unfold wkv, wk_value. rewrite ren_value_as_sub, wk_as_sub.
      symmetry. now apply value_shape_source_substitution.
Qed.

Lemma wk_value_zero w : wkv 0 w = w.
Proof.
  set (vr := fun (f : nat -> nat) i => var (f i)).
  set (vs := fun (f : nat -> tm) i => f i).
  set (compat := fun (f : nat -> nat) (g h : nat -> tm) =>
    (forall i, f i = i) /\ (forall i, g i = var i) /\ (forall i, h i = var i)).
  assert (point : forall f g h, compat f g h -> forall i,
    tr_tm (nat -> tm) vs up_sub g (vr f i) = vs h i).
  { intros f g h [F [G H]] i. cbn [vr vs tr_tm]. now rewrite F, G, H. }
  assert (binder : forall n f g h, compat f g h ->
    compat (up_ren n f) (up_sub n g) (up_sub n h)).
  {
    intros n f g h [F [G H]]. repeat split; try now apply up_sub_identity.
    intros i. unfold up_ren. destruct (i <? n) eqn:below; [reflexivity|].
    apply Nat.ltb_ge in below. rewrite F. lia.
  }
  destruct (traverse_comp vr vs vs up_ren up_sub up_sub compat point binder)
    as (_ & _ & _ & _ & _ & fusion & _).
  pose proof (fusion w (Nat.add 0) var var ltac:(repeat split; reflexivity)) as eq.
  destruct traverse_identity as (_ & _ & _ & _ & _ & identity & _).
  change (tr_value (nat -> tm) vs up_sub var (wkv 0 w) =
    tr_value (nat -> tm) vs up_sub var w) in eq.
  pose proof (identity (wkv 0 w) var (fun _ => eq_refl)) as left.
  pose proof (identity w var (fun _ => eq_refl)) as right.
  change (sub_value var (wkv 0 w) = sub_value var w) in eq.
  now rewrite left, right in eq.
Qed.

Local Lemma normal_type_scope n g A :
  scoped_ty n (ty_of (set_gap g (view A))) -> scoped_ty n A.
Proof.
  induction A as [|Xs Z|k h A IH t u]; try exact (fun scope => scope).
  unfold ty_of, set_gap in *. cbn [view faces base_of gap_of] in *.
  rewrite fold_left_app. cbn [fold_left scoped_ty].
  intros [lower [left right]]. exact (conj (IH lower) (conj left right)).
Qed.

Local Lemma equality_scope n A t u :
  scoped_ty n (eqT A t u) -> scoped_ty n A /\ scoped_tm n t /\ scoped_tm n u.
Proof.
  intros [base ends]. split; [|exact ends].
  apply (normal_type_scope n (gap_of (last_gap (view A)))).
  unfold last_gap in *. now destruct (faces (view A)).
Qed.

Local Lemma over_equality_scope n T S_ t u a b :
  scoped_ty (1 + n) (eq_snd_over (Pair T S_ t a) (Pair T S_ u b)) ->
  scoped_ty (1 + n) S_ /\ scoped_tm n a /\ scoped_tm n b.
Proof.
  intros [_ [moved_scope right]].
  change (scoped_tm (1+n)
    (moved (wk_ty 1 T) (ren_ty (wk_in 1 1) S_) (wk 1 t) (wk 1 a) (wk 1 u) (var 0))) in moved_scope.
  destruct moved_scope as (_ & moved_ty & left & _).
  change (scoped_ty (3+n) (under1 (ren_ty (wk_in 1 1) S_))) in moved_ty.
  split.
  - unfold under1 in moved_ty. rewrite ren_ty_as_sub in moved_ty.
    apply (substitute_ty_scope_reflect _ (2+n) (3+n) (fun i => var (match i with 0 => 1 | S k => k + 2 end))
      ltac:(intros [|i] H; cbn [scoped_tm] in H; lia)) in moved_ty.
    rewrite ren_ty_as_sub in moved_ty.
    apply (substitute_ty_scope_reflect _ (1+n) (2+n) (fun i => var (wk_in 1 1 i))); [|exact moved_ty].
    intros [|i] H; [lia|].
    change (scoped_tm (2+n) (var (up_ren 1 (Nat.add 1) (1+i)))) in H.
    rewrite shift_lookup in H. cbn [scoped_tm] in H. lia.
  - exact (conj (Logic.proj1 (wk_tm_scope_iff a n 1) left)
                (Logic.proj1 (wk_tm_scope_iff b n 1) right)).
Qed.

Local Lemma star_boundary_scope n bs T S_ :
  Nat.even (length bs) = true ->
  scoped_ty n (fst (star_boundary_types T S_ bs)) ->
  scoped_ty (1+n) (snd (star_boundary_types T S_ bs)) ->
  scoped_ty n T /\ scoped_ty (1+n) S_ /\ scoped_faces scoped_tm n bs.
Proof.
  revert bs T S_.
  fix IH 1.
  intros [|a [|b bs]] T S_ even first second.
  - exact (conj first (conj second I)).
  - discriminate.
  - cbn [star_boundary_types] in first, second.
    specialize (IH bs _ _ even first second) as [base [over faces]].
    apply equality_scope in base as [scope_T [scope_a scope_b]].
    apply over_equality_scope in over as [scope_S [scope_c scope_d]].
    destruct a, b. cbn in scope_a, scope_b, scope_c, scope_d.
    repeat split; assumption.
Qed.

Local Lemma star_first_boundary_scope n bs T :
  scoped_ty n (fold_left (fun A ab => eqT A (fst ab) (snd ab)) bs T) ->
  scoped_ty n T /\ scoped_faces scoped_tm n bs.
Proof.
  revert T. induction bs as [|[a b] bs IH]; intros T scope.
  - exact (conj scope I).
  - apply IH in scope as [base faces].
    now apply equality_scope in base as [scope_T [scope_a scope_b]].
Qed.

Local Lemma entry_scope_suffix n es tail :
  scoped_bindings (total entry_size) scoped_entry n (es ++ tail) ->
  scoped_bindings (total entry_size) scoped_entry n tail.
Proof. induction es; [trivial|intros [_ scope]; now apply IHes]. Qed.

Local Lemma entry_scope_skip n k es :
  scoped_bindings (total entry_size) scoped_entry n es ->
  scoped_bindings (total entry_size) scoped_entry n (skipn k es).
Proof.
  intros scope. apply (entry_scope_suffix n (firstn k es)).
  now rewrite firstn_skipn.
Qed.

Local Lemma core_parameter_scope n Z : scoped_tm n (core Z) -> scoped_tm n Z.
Proof.
  intros scope.
  change (scoped_bindings (total entry_size) scoped_entry n (entries (core_sg Z))) in scope.
  pose proof (entry_scope_skip n 4 _ scope) as suffix.
  change (scoped_ty (1+n) (maps [var 0] (wk 1 Z)) /\ True /\ True) in suffix.
  exact (Logic.proj1 (wk_tm_scope_iff Z n 1) (Logic.proj2 (Logic.proj1 suffix))).
Qed.

Local Lemma structure_parameter_scope n Z P :
  over_core Z (entries P) -> scoped_sg n P -> scoped_tm n Z.
Proof.
  destruct P as [d es]. cbn [entries].
  unfold over_core.
  destruct (rev es) as [|e [|f rest]] eqn:ends; intros shape_f scope; try contradiction.
  all: destruct e; try contradiction.
  assert (shape : es = rev rest ++ [f; carrier]).
  { rewrite <- (rev_involutive es), ends. cbn [rev]. now rewrite <- app_assoc. }
  change (scoped_bindings (total entry_size) scoped_entry n es) in scope.
  rewrite shape in scope. apply entry_scope_suffix in scope.
  destruct scope as [head _].
  destruct f; try contradiction; subst.
  - apply core_parameter_scope. exact (Logic.proj1 (wk_tm_scope_iff (core Z) n 1) head).
  - apply core_parameter_scope.
    exact (Logic.proj1 (wk_tm_scope_iff (core Z) n 1) (Logic.proj2 head)).
Qed.

Local Lemma pull_parameters_scope n E So N p t :
  scoped_tm n (pull E So N p t) ->
  scoped_tm n E /\ scoped_tm n So /\ scoped_tm n N /\ scoped_tm n t.
Proof.
  intros [square [projection [to_total _]]].
  change (scoped_ty (1 + n) (maps [var 0] (wk 1 E))) in to_total.
  change (scoped_ty (2 + n) (maps [var 1] (wk 2 So))) in projection.
  change (scoped_ty (3+n) (eqT (maps [var 2] (wk 3 N))
    (thenm (var 2) (wk 3 E) (wk 3 N) (var 1) (wk 3 p))
    (thenm (var 2) (wk 3 So) (wk 3 N) (var 0) (wk 3 t)))) in square.
  pose proof (Logic.proj2 (Logic.proj2 square)) as right.
  destruct right as (_ & _ & args).
  change (scoped_args (3+n) [wk 3 t; var 0; var 2; wk 3 N; wk 3 So]) in args.
  split; [exact (Logic.proj1 (wk_tm_scope_iff E n 1) (Logic.proj2 to_total))|].
  split; [exact (Logic.proj1 (wk_tm_scope_iff So n 2) (Logic.proj2 projection))|].
  split.
  - exact (Logic.proj1 (wk_tm_scope_iff N n 3)
      (Logic.proj2 (Logic.proj1 square))).
  - exact (Logic.proj1 (wk_tm_scope_iff t n 3) (Logic.proj1 args)).
Qed.

Local Lemma value_shape_scope Γ w :
  value_shape w ->
  scoped_tm (length Γ) (val_total w) ->
  Forall full_premise_scope (families_ok Γ (value_families w)) ->
  scoped_value (length Γ) w /\ scoped_tm (length Γ) (val_source w).
Proof.
  revert w. fix IH 1. intros [S t N F|N F|Z P] shape scope premises.
  - change (scoped_tm (length Γ) (pull (fam_total F) S N (fam_map F) t)) in scope.
    destruct (pull_parameters_scope _ _ _ _ _ _ scope) as (E_scope & S_scope & N_scope & t_scope).
    split; [|exact S_scope].
    split; [exact S_scope|]. split; [exact t_scope|]. split; [exact N_scope|].
    destruct F as [v s G|w].
    + exact (Logic.proj2 (family_scope Γ N v s G shape premises)).
    + exact (Logic.proj1 (IH w (Logic.proj1 shape) E_scope premises)).
  - destruct F as [v s G|w].
    + destruct (family_scope Γ N v s G shape premises) as [N_scope F_scope].
      exact (conj (conj N_scope F_scope) N_scope).
    + destruct shape as [shape ->].
      destruct (IH w shape scope premises) as [w_scope source_scope].
      exact (conj (conj source_scope w_scope) source_scope).
  - change (scoped_sg (length Γ) P) in scope.
    split; [exact (conj (structure_parameter_scope _ _ _ shape scope) scope)|].
    now apply structure_projection_scope.
Qed.

Local Lemma ordinary_value_scope Γ vis w {bz} :
  star_term vis [] bz w ->
  scoped_tm (length Γ) (val_total w) ->
  Forall full_premise_scope (families_ok Γ (value_families w)) ->
  scoped_value (length Γ) w.
Proof.
  intros placed total premises.
  exact (Logic.proj1 (value_shape_scope Γ w (star_term_value_shape _ _ _ _ placed) total premises)).
Qed.

Local Lemma displayed_value_scope Γ vis S F :
  motive_value_ok vis S F ->
  scoped_tm (length Γ) (motive_total S F) ->
  Forall full_premise_scope (families_ok Γ (value_families (motive_value_term F))) ->
  scoped_motive_value (length Γ) F.
Proof.
  destruct F as [w|w t]; intros [term source] total parts.
  - exact (ordinary_value_scope Γ vis w term total parts).
  - split.
    + apply (ordinary_value_scope Γ vis w term); [|exact parts].
      destruct total as [_ [_ [projection _]]].
      change (scoped_ty (1 + length Γ) (maps [var 0] (wk 1 (val_total w)))) in projection.
      exact (Logic.proj1 (wk_tm_scope_iff (val_total w) (length Γ) 1) (Logic.proj2 projection)).
    + exact (Logic.proj2 (Logic.proj2 (Logic.proj2 (pull_parameters_scope _ _ _ _ _ _ total)))).
Qed.

Lemma displayed_natural_scope Γ P C D :
  displayed_natural P C D ->
  Forall full_premise_scope (natural_data_ok Γ D) ->
  natural_data_scope (length Γ) D.
Proof.
  intros valid. destruct valid as
    [vis maps sources target | sources d F G vis g h S fixed left right signs sign_left sign_right ends].
  - exact (fun _ => I).
  - unfold natural_data_ok. cbn [natural_families]. intros scopes.
    apply Forall_app in scopes as [families totals].
    unfold families_ok in families. rewrite flat_map_app in families.
    apply Forall_app in families as [left_parts right_parts].
    apply Forall_app in totals as [source_scopes totals].
    split.
    + apply scoped_all_iff_Forall. rewrite Forall_map in source_scopes.
      eapply Forall_impl; [|exact source_scopes].
      intros t scope. exact (Logic.proj1 scope).
    + split.
      * exact (displayed_value_scope Γ vis S F left (Logic.proj1 (Forall_inv totals)) left_parts).
      * exact (displayed_value_scope Γ vis S G right
          (Logic.proj1 (Forall_inv (Forall_inv_tail totals))) right_parts).
Qed.

Local Lemma first_maps_scope n F G :
  scoped_ty n (let '(a, b) := star_ends F G in maps [val_total a] (val_total b)) ->
  scoped_tm n (val_total F) /\ scoped_tm n (val_total G).
Proof.
  unfold star_ends. destruct (star_sign F G); cbn [scoped_ty scoped_all]; tauto.
Qed.

Local Lemma full_star_scope n F G bs :
  Nat.even (length bs) = true ->
  scoped_ty n (fst (star_types F G bs)) ->
  scoped_ty (1+n) (snd (star_types F G bs)) ->
  scoped_tm n (val_total F) /\ scoped_tm n (val_total G) /\ scoped_faces scoped_tm n bs.
Proof.
  unfold star_types. destruct (star_ends F G) as [a b] eqn:ends.
  intros even total over.
  apply (star_boundary_scope n bs) with (S_ := _) in total; [|exact even|exact over].
  destruct total as [maps_scope [_ faces]].
  assert (scoped_ty n (let '(a, b) := star_ends F G in maps [val_total a] (val_total b)))
    by now rewrite ends.
  apply first_maps_scope in H. tauto.
Qed.

Local Lemma first_star_scope n F G bs :
  scoped_ty n (star_first_type F G bs) ->
  scoped_tm n (val_total F) /\ scoped_tm n (val_total G) /\ scoped_faces scoped_tm n bs.
Proof.
  unfold star_first_type. destruct (star_ends F G) as [a b] eqn:ends.
  intros scoped. apply star_first_boundary_scope in scoped as [maps_scope faces].
  assert (scoped_ty n (let '(a, b) := star_ends F G in maps [val_total a] (val_total b)))
    by now rewrite ends.
  apply first_maps_scope in H. tauto.
Qed.

Local Lemma locate_extend es i later extra :
  locate_ (later ++ extra) es i =
  option_map (fun '(prior, e, rest, j) => (prior ++ extra, e, rest, j)) (locate_ later es i).
Proof.
  revert i later.
  induction es as [|e es IH]; intros i later; [reflexivity|].
  cbn [locate_].
  now destruct (i <? entry_size e); [reflexivity|apply (IH _ (e :: later))].
Qed.

Local Lemma projection_zero es : proj_of es 0 = None.
Proof.
  destruct es as [|e es]; [reflexivity|].
  destruct e; try reflexivity. now destruct k, bs.
Qed.

Local Lemma target_shift A i :
  target_of A = S i -> target_of (wk_ty 1 A) = S (S i).
Proof.
  induction A as [|Xs Z|k g A IH t u].
  - discriminate.
  - destruct Z; try discriminate. intros H. change (n = S i) in H. now subst n.
  - exact IH.
Qed.

Lemma projection_shift A r es :
  proj_of es (target_of A) <> None ->
  proj_of (field A r :: es) (target_of (wk_ty 1 A)) <> None.
Proof.
  intros exists_projection.
  destruct (target_of A) as [|i] eqn:target.
  { now rewrite projection_zero in exists_projection. }
  rewrite (target_shift A i target).
  unfold proj_of, locate in *.
  change (match locate_ [field A r] es (S i) with
    | Some (proj B :: _, carrier, _, _) => Some (var (S (S i) - 1), wk (S (S i)) B)
    | _ => None end <> None).
  change [field A r] with ([] ++ [field A r]).
  rewrite locate_extend.
  destruct (locate_ [] es (S i)) as [[[[prior placed] earlier] j]|]; try contradiction.
  destruct prior as [|e later]; try contradiction.
  destruct e, placed; try contradiction; discriminate.
Qed.

Local Lemma inverse_data_scope Γ es w c i r :
  length i = 0 \/ length i = 2 ->
  Forall full_premise_scope (inverse_ok Γ es (over_cell w c i r)) ->
  scoped_all (scoped_tm (length Γ)) i.
Proof.
  destruct i as [|b [|a [|extra rest]]]; try (cbn [length]; lia).
  - intros. exact I.
  - cbn [inverse_ok]. destruct (value_map es w c) as [[P Q] h].
    intros _ premises. rewrite !Forall_cons_iff in premises.
    destruct premises as [[scope_a _] [[scope_b _] _]].
    exact (conj scope_b (conj scope_a I)).
Qed.

Local Lemma entry_parts_scope m Γ es e {bz} :
  entry_ok m [] [] bz es e ->
  (forall j, j < entry_size e -> scoped_ty (j + length Γ) (part_ty es e j)) ->
  Forall full_premise_scope (families_ok Γ (entry_families e)) ->
  Forall full_premise_scope (inverse_ok Γ es e) ->
  scoped_entry (length Γ) e.
Proof.
  intros shape parts families inverse.
  assert (first : scoped_ty (length Γ) (part_ty es e 0)).
  { apply (parts 0). destruct e; try (destruct k, bs); cbn [entry_size]; unfold fib_size; lia. }
  destruct e as [|B|v s|A records|w|w r|w c i r|k F G r bs|w r|w r|F G r bs];
    cbn [scoped_entry] in *; try exact I.
  - exact (Logic.proj2 first).
  - exact first.
  - inversion shape; subst.
    cbn [part_ty declared] in first.
    pose proof (projection_shift A r es0 ltac:(assumption)) as projection.
    destruct (proj_of (field A r :: es0) (target_of (wk_ty 1 A))) as [[p C]|] eqn:found;
      try contradiction.
    exact (Logic.proj2 (Logic.proj2 first)).
  - inversion shape; subst.
    cbn [part_ty] in first.
    destruct (declared es) as [[A records] o].
    rewrite wk_value_zero in first.
    eapply ordinary_value_scope; [eassumption|exact (Logic.proj1 (Logic.proj1 first))|exact families].
  - inversion shape; subst.
    pose proof (parts 1 ltac:(cbn [entry_size]; lia)) as second.
    change (scoped_ty (length Γ) (eqT (pT (cell_transport es)) (fst_ (cell_transport es)) w)) in first.
    change (scoped_ty (1 + length Γ)
      (eq_snd_over (cell_transport es) (Pair (pT (cell_transport es)) (pS (cell_transport es)) w c))) in second.
    split; [exact (Logic.proj2 (Logic.proj2 first))|].
    split.
    + exact (Logic.proj1 (wk_tm_scope_iff c (length Γ) 1) (Logic.proj2 (Logic.proj2 second))).
    + apply (inverse_data_scope Γ es w c i r); [|exact inverse].
      destruct k, A; auto.
  - inversion shape; subst.
    assert (width : 1 < entry_size (star_cell k F G r bs))
      by (destruct k, bs; cbn [entry_size]; lia).
    pose proof (parts 1 width) as second.
    assert (even : Nat.even (length bs) = true).
    { destruct bs; [reflexivity|].
      apply Nat.even_spec.
      match goal with consistent : _ -> k = Eq /\ Nat.Even _ |- _ =>
        exact (Logic.proj2 (consistent ltac:(discriminate)))
      end. }
    cbn [part_ty] in first, second.
    destruct (star_types F G bs) as [T S_] eqn:types.
    destruct (star_ends F G) as [a b] eqn:ends.
    assert (total : scoped_ty (length Γ) (fst (star_types F G bs))) by now rewrite types.
    assert (over : scoped_ty (1+length Γ) (snd (star_types F G bs))) by now rewrite types.
    destruct (full_star_scope _ _ _ _ even total over) as [F_scope [G_scope faces]].
    unfold families_ok in families. cbn [entry_families] in families.
    rewrite flat_map_app in families.
    apply Forall_app in families as [F_family G_family].
    split; [eapply ordinary_value_scope; eassumption|].
    split; [eapply ordinary_value_scope; eassumption|exact faces].
  - inversion shape; subst.
    cbn [part_ty] in first.
    destruct (declared es) as [[A records] o].
    rewrite wk_value_zero in first.
    eapply ordinary_value_scope; [eassumption|exact (Logic.proj1 (Logic.proj1 first))|exact families].
  - exact (Logic.proj2 (Logic.proj2 first)).
  - inversion shape; subst.
    destruct (first_star_scope _ _ _ _ first) as [F_scope [G_scope faces]].
    unfold families_ok in families. cbn [entry_families] in families.
    rewrite flat_map_app in families.
    apply Forall_app in families as [F_family G_family].
    split; [eapply ordinary_value_scope; eassumption|].
    split; [eapply ordinary_value_scope; eassumption|exact faces].
Qed.

Local Lemma signature_entries_scoped m Γ es {bz} :
  all_entries m [] [] bz es ->
  scoped_ctx 0 (sg_ctx es ++ Γ) ->
  Forall full_premise_scope (entry_premises Γ es) ->
  scoped_bindings (total entry_size) scoped_entry (length Γ) es.
Proof.
  induction es as [|e es IH]; [intros; exact I|].
  intros entries_ok ctx extras.
  inversion entries_ok as [|? ? ? ? ? ? tail head]; subst.
  cbn [sg_ctx] in ctx.
  rewrite <- app_assoc, scoped_ctx_app in ctx.
  destruct ctx as [parts ctx].
  cbn [entry_premises] in extras.
  apply Forall_app in extras as [families extras].
  apply Forall_app in extras as [inverse extras].
  split.
  - rewrite <- sg_ctx_length, <- length_app.
    eapply entry_parts_scope; [exact head| |exact families|exact inverse].
    rewrite Nat.add_0_r in parts. now apply part_types_scope.
  - now apply IH.
Qed.

Lemma any_signature_scoped Γ P :
  any_signature P -> Forall full_premise_scope (sg_ok Γ P) ->
  scoped_sg (length Γ) P.
Proof.
  destruct P as [d es]. intros placed premises.
  destruct (any_signature_entries _ placed) as [bz ok].
  unfold sg_ok in premises. cbn [entries] in premises.
  rewrite Forall_cons_iff in premises.
  destruct premises as [[context _] parts].
  exact (signature_entries_scoped AnySignature Γ es ok context parts).
Qed.

Lemma first_or_last_scoped Γ P :
  first_or_last P -> Forall full_premise_scope (sg_ok Γ P) ->
  scoped_sg (length Γ) P.
Proof.
  destruct P as [d es]. intros placed premises.
  destruct (first_or_last_entries _ placed) as [bz entries_ok].
  unfold sg_ok in premises. cbn [entries] in premises.
  rewrite Forall_cons_iff in premises.
  destruct premises as [[context _] parts].
  eapply signature_entries_scoped; eassumption.
Qed.
