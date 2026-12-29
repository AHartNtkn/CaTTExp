(* Removing the newest equality at the root of a simultaneous whisk. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import CompositeScope ContractionIdentity NamedScope PastingRenaming ReflexivityDeclarations ReflexivityEquality ReflexivityTemplate
  SimultaneousWhiskCoherence SimultaneousWhiskDisk SimultaneousWhiskDiskContraction SimultaneousWhiskDiskDirectedCell SimultaneousWhiskDiskFree
  SimultaneousWhiskDiskResultShape SimultaneousWhiskDiskSyntax SimultaneousWhiskTemplate Substitution.
Import ListNotations.

Local Lemma whisk_disk_contraction_dimensions Xs Z g fs ps : length ps <= length Xs ->
  let H := Hom (Some (Xs,Z)) g fs in let D := tyat (whisk_disk_context ps H) in
  contraction_dimension (D 0) = S (dim H) /\
  forall c, contraction_dimension (D c) <= S (dim H).
Proof.
  intro width. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - cbn zeta. rewrite whisk_disk_context_base. split.
    + rewrite whisk_map_root_lookup by exact width. reflexivity.
    + intros c. unfold tyat.
      destruct (nth_error (whisk_map_context (length Xs) ps) c) as [A|] eqn:declared; [|cbn; lia].
      rewrite ReflexivityEquality.contraction_dimension_weaken.
      apply nth_error_In in declared.
      pose proof (SimultaneousWhiskCoherence.whisk_map_context_shapes (length Xs) ps) as shapes.
      apply Forall_forall with (x := A) in shapes; [|exact declared].
      destruct shapes as [->|(Ns & W & ->)]; cbn; lia.
  - cbn zeta in *. change (Hom (Some (Xs,Z)) g (fs ++ [(k,t,u)])) with (with_face (Hom (Some (Xs,Z)) g fs) k t u).
    rewrite whisk_disk_context_snoc, with_face_dimension.
    set (H := Hom (Some (Xs,Z)) g fs) in *.
    set (C := whisk_disk_context ps H) in *.
    set (A := whisk_disk_type ps H).
    destruct IH as [highest lower].
    destruct (reflexivity_ladder_lookup_snoc k g A (whisk_disk_argument_context ps H))
      as (shift & parallel & top).
    change (forall c, tyat (cell k g (wk_ty 2 A) (var 1) (var 0) :: wk_ty 1 A :: C) (S (S c)) =
      wk_ty 2 (tyat C c)) in shift.
    change (tyat (cell k g (wk_ty 2 A) (var 1) (var 0) :: wk_ty 1 A :: C) 1 =
      tyat (cell k g (wk_ty 2 A) (var 1) (var 0) :: wk_ty 1 A :: C) 2) in parallel.
    change (tyat (cell k g (wk_ty 2 A) (var 1) (var 0) :: wk_ty 1 A :: C) 0 =
      cell k g (tyat (cell k g (wk_ty 2 A) (var 1) (var 0) :: wk_ty 1 A :: C) 2) (var 2) (var 1)) in top.
    split.
    + rewrite top, shift. cbn [contraction_dimension]. now rewrite ReflexivityEquality.contraction_dimension_weaken, highest.
    + intros [|[|c]].
      * rewrite top, shift. cbn [contraction_dimension]. rewrite ReflexivityEquality.contraction_dimension_weaken, highest. lia.
      * rewrite parallel, shift, ReflexivityEquality.contraction_dimension_weaken, highest. lia.
      * rewrite shift, ReflexivityEquality.contraction_dimension_weaken. specialize (lower c). lia.
Qed.

Lemma whisk_disk_remove_top_equality Xs Z g fs ps x y P f :
  length ps <= length Xs ->
  let H := Hom (Some (Xs,Z)) g fs in
  let K := with_face H Eq x y in
  let o := length P in
  let C := whisk_disk_context ps K in let C0 := whisk_disk_context ps H in
  let initial := State f (seq o (length C)) in
  (forall i, o <= i -> f i = var i) ->
  exists next,
    step (P ++ C) initial next /\
    rest next = seq (o+2) (length C0) /\
    (forall i, o+2 <= i -> kappa next i = var i) /\
    kappa next (S o) = var (S (S o)).
Proof.
  intros width H K o C C0 initial fixed.
  set (A := whisk_disk_type ps H).
  set (B := wk_ty (S (S (S o))) A).
  assert (context_shape : C = cell Eq g (wk_ty 2 A) (var 1) (var 0) :: wk_ty 1 A :: C0)
    by exact (whisk_disk_context_snoc Xs Z g fs ps Eq x y).
  assert (top : now (P ++ C) initial o = cell Eq g B (var (S (S o))) (var (S o))).
  { pose proof (reflexivity_now_fixed P C f (seq o (length C)) 0 fixed) as match_top.
    fold o in match_top. rewrite Nat.add_0_r in match_top. unfold initial. rewrite match_top.
    rewrite context_shape.
    pose proof (ReflexivityEquality.reflexivity_tyat_top P (cell Eq g (wk_ty 2 A) (var 1) (var 0))
      (wk_ty 1 A :: C0)) as same.
    fold o in same. rewrite same.
    unfold B. change (cell Eq g (wk_ty (S o) (wk_ty 2 A)) (var (S o+1)) (var (S o+0)) =
      cell Eq g (wk_ty (S (S (S o))) A) (var (S (S o))) (var (S o))).
    rewrite RenamingSyntax.wk_ty_plus. f_equal; f_equal; lia. }
  set (replace := fun n => if n =? S o then var (S (S o)) else if n =? o then refl_at g B (var (S (S o))) else var n).
  exists (State (fun i => sub replace (f i)) (without o (S o) (seq o (length C)))).
  split.
  - apply (step_at _ initial o (S o) (var (S (S o))) g B (var (S (S o))) (var (S o))).
    + unfold initial. cbn [rest]. apply in_seq. rewrite context_shape. cbn [length]. lia.
    + unfold initial. cbn [rest]. apply in_seq. rewrite context_shape. cbn [length]. lia.
    + exact top.
    + now left.
    + exists (var (S o)).
      change (var (skip (S o) (S o)) = var (S (S o))).
      unfold skip. now rewrite Nat.ltb_irrefl.
    + intros c present _. change (In c (seq o (length C))) in present. apply in_seq in present.
      assert (offset_degree : forall j,
        contraction_dimension (now (P ++ C) initial (o+j)) = contraction_dimension (tyat C j)).
      { intro j. unfold initial. rewrite reflexivity_now_fixed by exact fixed.
        now rewrite reflexivity_prefix_lookup, ReflexivityEquality.contraction_dimension_weaken. }
      replace c with (o + (c-o)) by lia. rewrite offset_degree.
      specialize (offset_degree 0). rewrite Nat.add_0_r in offset_degree. rewrite offset_degree.
      destruct (whisk_disk_contraction_dimensions Xs Z g (fs ++ [(Eq,x,y)]) ps width) as [maximal bound].
      change (Hom (Some (Xs,Z)) g (fs ++ [(Eq,x,y)])) with K in maximal, bound.
      fold C in maximal, bound. now rewrite maximal.
    + intros j eq. inversion eq. lia.
  - cbn [rest kappa]. split.
    + rewrite context_shape. cbn [length].
      exact (ReflexivityEquality.without_first_two o (length C0)).
    + split.
      * intros i inside. rewrite fixed by lia.
        unfold replace. cbn [sub tr_tm].
        destruct (Nat.eqb_spec i (S o)); [lia|].
        destruct (Nat.eqb_spec i o); [lia|reflexivity].
      * rewrite fixed by lia. unfold replace. cbn [sub tr_tm]. now rewrite Nat.eqb_refl.
Qed.

Local Lemma whisk_shifted_directed_disk Xs Z g fs ps P f :
  length ps <= length Xs -> g <= length Xs ->
  Forall (fun face : kind * tm * tm => fst (fst face) = To) fs ->
  (forall i, length P <= i -> f i = var i) ->
  let C := whisk_disk_context ps (Hom (Some (Xs,Z)) g fs) in
  let N := seq (length P) (length C) in
  let S := State f N in
  (forall c, In c N -> ~ is_eq (now (P ++ C) S c)) /\ pasting (now (P ++ C) S) N.
Proof.
  intros width gap directed fixed C N st.
  assert (lookup : forall j, now (P ++ C) st (length P + j) = wk_ty (length P) (tyat C j)).
  { intros j. unfold st. rewrite reflexivity_now_fixed by exact fixed. apply reflexivity_prefix_lookup. }
  split.
  - intros c present. unfold N in present. apply in_seq in present.
    replace c with (length P + (c - length P)) by lia.
    rewrite lookup. unfold tyat.
    destruct (nth_error C (c - length P)) as [A|] eqn:declared.
    + rewrite RenamingSyntax.wk_ty_plus.
      assert (all : Forall Rules.directed C) by exact (SimultaneousWhiskDiskContraction.directed_whisk_disk_types Xs Z g fs ps directed).
      apply nth_error_In in declared. apply Forall_forall with (x := A) in all; [|exact declared].
      destruct A as [|Xs' Z'|[|] h A t u]; cbn [Rules.directed wk_ty ren_ty tr_ty is_eq] in *; intuition discriminate.
    + cbn [wk_ty ren_ty tr_ty is_eq]. tauto.
  - destruct (simultaneous_whisk_directed_pasting Xs Z g fs ps width gap directed) as (T & _ & typed & names).
    assert (pasted : pasting (tyat C) (seq 0 (length C))).
    { lazymatch type of typed with planar _ ?T => exists T end. exact (conj typed names). }
    assert (shifted : map (Nat.add (length P)) (seq 0 (length C)) = N).
    { unfold N. generalize (length C), (length P). intros n o.
      replace o with (o+0) at 2 by lia. generalize 0 as i.
      induction n as [|n IH]; intro i; cbn [seq map]; [reflexivity|].
      rewrite IH. replace (S (o+i)) with (o+S i) by lia. reflexivity. }
    rewrite <- shifted. apply (pasting_rename_on _ _ _ _ pasted).
    intros j _. apply lookup.
Qed.

Local Lemma disk_identification_survives D first final i j :
  steps D first final -> kappa first i = kappa first j -> kappa final i = kappa final j.
Proof.
  induction 1 as [st|st next last first more IH]; intro same; [exact same|].
  apply IH. inversion first; subst. cbn [kappa]. now rewrite same.
Qed.

Lemma whisk_disk_reduce_equalities Xs Z g fs eqs ps :
  length ps <= length Xs -> g <= length Xs ->
  Forall (fun face : kind * tm * tm => fst (fst face) = To) fs ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) eqs ->
  forall P f,
    (forall i, length P <= i -> f i = var i) ->
    let H := Hom (Some (Xs,Z)) g (fs ++ eqs) in
    let C := whisk_disk_context ps H in
    let C0 := whisk_disk_context ps (Hom (Some (Xs,Z)) g fs) in
    let base := length P in let o := length P + 2 * length eqs in
    exists finish,
      steps (P ++ C) (State f (seq base (length C))) finish /\
      rest finish = seq o (length C0) /\
      (forall i, o <= i -> kappa finish i = var i) /\
      (forall i, In i (rest finish) -> ~ is_eq (now (P ++ C) finish i)) /\
      pasting (now (P ++ C) finish) (rest finish) /\
      (eqs <> [] -> kappa finish (S base) = kappa finish (S (S base))).
Proof.
  intros width gap directed equalities. induction eqs as [|[[k x] y] eqs IH] using rev_ind.
  - intros P f fixed. cbn zeta. rewrite app_nil_r, Nat.add_0_r.
    set (C := whisk_disk_context ps (Hom (Some (Xs,Z)) g fs)).
    exists (State f (seq (length P) (length C))). split; [constructor|].
    split; [reflexivity|]. split; [exact fixed|].
    destruct (whisk_shifted_directed_disk Xs Z g fs ps P f width gap directed fixed) as [no_eq pasted].
    repeat split; [exact no_eq|exact pasted|tauto].
  - apply Forall_app in equalities as [inner singleton].
    pose proof (Forall_inv singleton) as kind. cbn in kind. subst k.
    intros P f fixed. cbn zeta.
    rewrite app_assoc. set (H := Hom (Some (Xs,Z)) g (fs ++ eqs)).
    set (K := with_face H Eq x y).
    change (Hom (Some (Xs,Z)) g ((fs ++ eqs) ++ [(Eq,x,y)])) with K.
    set (C := whisk_disk_context ps K).
    set (old := whisk_disk_context ps H).
    set (prefix := P ++ [whisk_disk_type ps K; wk_ty 1 (whisk_disk_type ps H)]).
    destruct (whisk_disk_remove_top_equality Xs Z g (fs ++ eqs) ps x y P f width fixed)
      as (next & step & rest_next & fixed_next & ends).
    assert (shape : P ++ C = prefix ++ old).
    { unfold prefix, C, K, H. rewrite whisk_disk_context_snoc, whisk_disk_type_snoc.
      now rewrite <- app_assoc. }
    assert (prefix_length : length prefix = length P + 2) by (unfold prefix; rewrite length_app; reflexivity).
    destruct (IH inner prefix (kappa next) ltac:(now rewrite prefix_length)) as
      (finish & run & survivors & kept & no_eq & pasted & _).
    change (steps (prefix ++ old)
      (State (kappa next) (seq (length prefix) (length old))) finish) in run.
    assert (initial : State (kappa next) (seq (length prefix) (length old)) = next).
    { rewrite prefix_length. change (rest next = seq (length P + 2) (length old)) in rest_next.
      rewrite <- rest_next. destruct next. reflexivity. }
    rewrite initial, <- shape in run.
    assert (ends_next : kappa next (S (length P)) = kappa next (S (S (length P)))).
    { rewrite ends. symmetry. apply fixed_next. lia. }
    pose proof (disk_identification_survives _ _ _ _ _ run ends_next) as ends_finish.
    exists finish. split; [exact (steps_one _ _ _ _ step run)|].
    assert (count : length prefix + 2 * length eqs = length P + 2 * length (eqs ++ [(Eq,x,y)])).
    { rewrite prefix_length, length_app. cbn [length]. lia. }
    fold H old in no_eq, pasted.
    rewrite shape, <- count.
    repeat split; try assumption. exact (fun _ => ends_finish).
Qed.

Local Lemma whisk_equality_argument_lookup n f i :
  i < S n -> nth i (map (sub f) (var 2 :: vs 3 n)) (var 0) = f (2+i).
Proof.
  destruct i as [|i]; intro inside; [reflexivity|].
  change (nth i (map (sub f) (map var (seq 3 n))) (var 0) = f (2+S i)).
  rewrite map_map. change (nth i (map f (seq 3 n)) (var 0) = f (2+S i)).
  rewrite ReflexivityEquality.reflexivity_argument_at by lia. f_equal; lia.
Qed.

Local Lemma whisk_disk_equality_cell Xs Z g fs eqs ps :
  length ps <= length Xs -> g <= length Xs ->
  Forall (fun face : kind * tm * tm => fst (fst face) = To) fs ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) eqs ->
  trivial ps None = false ->
  let H := Hom (Some (Xs,Z)) g (fs ++ eqs) in
  let C := whisk_disk_context ps H in
  let C0 := whisk_disk_context ps (Hom (Some (Xs,Z)) g fs) in
  exists finish z,
    ct C finish /\ rest finish = seq (2 * length eqs) (length C0) /\
    the_cell (now C finish) (rest finish) (sub_ty (kappa finish) (whisk_disk_result ps H)) z.
Proof.
  intros fit gap directed equalities active.
  induction eqs as [|[[k x] y] eqs IH] using rev_ind.
  - cbn zeta. rewrite app_nil_r. cbn [length Nat.mul].
    destruct (directed_whisk_disk_cell Xs Z g fs ps fit gap directed active) as (Gs & _ & _ & cell).
    exists (State var (seq 0 (length (whisk_disk_context ps (Hom (Some (Xs,Z)) g fs))))), [GN 0 Gs].
    split; [exact (directed_whisk_disk_contraction Xs Z g fs ps fit gap directed)|].
    split; [reflexivity|now apply SimultaneousWhiskDiskDirectedCell.whisk_disk_the_cell_at_initial_state].
  - pose proof equalities as all. apply Forall_app in equalities as [inner sole].
    pose proof (Forall_inv sole) as kind. cbn in kind. subst k.
    cbn zeta. rewrite app_assoc.
    set (H := Hom (Some (Xs,Z)) g (fs ++ eqs)).
    set (K := with_face H Eq x y).
    change (Hom (Some (Xs,Z)) g ((fs ++ eqs) ++ [(Eq,x,y)])) with K.
    set (C := whisk_disk_context ps H).
    set (D := whisk_disk_context ps K).
    set (C0 := whisk_disk_context ps (Hom (Some (Xs,Z)) g fs)).
    destruct (IH inner) as (before & z & contracted & old_names & old_cell).
    fold H C C0 in contracted, old_names, old_cell.
    destruct (whisk_disk_reduce_equalities Xs Z g fs (eqs ++ [(Eq,x,y)]) ps fit gap directed all
      [] var (fun _ _ => eq_refl)) as (finish & run & names & fixed & no_eq & pasted & ends).
    cbn [length app Nat.add] in run, names, fixed, no_eq, pasted, ends.
    rewrite app_assoc in run, no_eq, pasted.
    change (Hom (Some (Xs,Z)) g ((fs ++ eqs) ++ [(Eq,x,y)])) with K in run, no_eq, pasted.
    fold D C0 in run, names, no_eq, pasted.
    specialize (ends ltac:(intro impossible; apply (f_equal (@length (kind * tm * tm))) in impossible;
      rewrite length_app in impossible; cbn [length] in impossible; lia)).
    exists finish, []. split; [exact (conj (conj run no_eq) pasted)|].
    split; [exact names|].
    pose proof (whisk_disk_result_snoc Xs Z g (fs ++ eqs) ps Eq x y active) as result_step.
    cbn zeta in result_step. fold H K C in result_step. rewrite result_step.
    set (n := length (whisk_disk_levels ps H)).
    set (R := whisk_disk_result ps H).
    set (B := whisk_disk_result_domain ps H).
    set (f := kappa finish).
    set (lookup := now D finish).
    set (values := fun i => ReflexivityEquality.generator_at lookup (2+i)).
    change (the_cell lookup (rest finish) (cell Eq
      (whisk_result_gap (whisk_disk_generic_plugs ps H) (whisk_disk_hom ps H)) (sub_ty f B)
      (coh C R (f 2 :: map (sub f) (vs 3 n)))
      (coh C R (f 1 :: map (sub f) (vs 3 n)))) []).
    fold f in ends. rewrite ends.
    assert (val : value_of lookup (rest finish)
      (coh C R (map (sub f) (var 2 :: vs 3 n))) (flat_map (image values) z)).
    { eapply value_coh; [exact contracted|exact old_cell|].
      intros i member. rewrite old_names in member. apply in_seq in member.
      assert (old_size : length C = S n).
      { unfold C, n, whisk_disk_context, whisk_disk_argument_context. cbn [length]. now rewrite tel_ctx_length. }
      assert (old_prefix : length C = 2 * length eqs + length C0).
      { unfold C, C0, H. rewrite !whisk_disk_context_length, length_app. lia. }
      rewrite whisk_equality_argument_lookup by lia.
      rewrite length_app in fixed, names. cbn [length] in fixed, names.
      unfold f. rewrite fixed by lia.
      unfold values. apply ReflexivityEquality.reflexivity_pasting_generator; [exact pasted|].
      rewrite names. apply in_seq. lia. }
    eapply one_eq; [exact val|exact val|apply Permutation_refl].
Qed.

Theorem equality_whisk_disk_coherent Xs Z g fs eqs ps :
  length ps <= length Xs -> g <= length Xs ->
  Forall (fun face : kind * tm * tm => fst (fst face) = To) fs ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) eqs ->
  trivial ps None = false ->
  let H := Hom (Some (Xs,Z)) g (fs ++ eqs) in
  coherent (whisk_disk_context ps H) (whisk_disk_result ps H).
Proof.
  intros fit gap directed equalities active H.
  split.
  - unfold H. destruct (fs ++ eqs) as [|[[k x] y] faces] using rev_ind.
    + rewrite whisk_disk_result_base by exact fit. discriminate.
    + change (Hom (Some (Xs,Z)) g (faces ++ [(k,x,y)])) with (with_face (Hom (Some (Xs,Z)) g faces) k x y).
      rewrite whisk_disk_result_snoc by exact active. discriminate.
  - split; [apply whisk_disk_context_free|]. split; [now apply whisk_disk_result_free|].
    destruct (whisk_disk_equality_cell Xs Z g fs eqs ps fit gap directed equalities active)
      as (st & z & contracted & _ & cell).
    exists st. split; [exact contracted|]. now exists z.
Qed.
