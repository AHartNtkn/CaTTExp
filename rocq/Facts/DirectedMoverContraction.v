(* Contracting the endpoint aliases of a directed mover frame. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionNames ContractionTrace DirectedMoverSyntax
  ReflexivityDeclarations ReflexivityEquality ReflexivityTemplate RenamingSyntax Substitution.
Import ListNotations.

Fixpoint directed_mover_source_names depth offset :=
  match depth with
  | 0 => [offset;S offset]
  | S depth => (offset+4) :: (offset+5) :: directed_mover_source_names depth (offset+6)
  end.

Local Lemma directed_mover_frame_length g depth :
  length (mover_context (directed_mover g depth)) = 2+6*depth.
Proof.
  induction depth as [|depth IH]; [reflexivity|].
  change (6+length (mover_context (directed_mover g depth)) = 2+6*S depth).
  lia.
Qed.

Local Lemma directed_mover_frame_dimensions g depth :
  let F := directed_mover g depth in
  contraction_dimension (mover_source F) = S depth /\ contraction_dimension (mover_target F) = S depth.
Proof.
  induction depth as [|depth [source target]]; [now split|].
  cbv zeta. cbn [directed_mover directed_mover_extend mover_source mover_target contraction_dimension].
  now rewrite !ReflexivityEquality.contraction_dimension_weaken, source,target.
Qed.

Local Lemma directed_mover_declaration_dimension g depth i :
  contraction_dimension (tyat (mover_context (directed_mover g depth)) i) <= S depth.
Proof.
  revert i. induction depth as [|depth IH]; intro i.
  - destruct i as [|[|[|i]]]; cbn [directed_mover directed_mover_base mover_context tyat nth_error wk_ty ren_ty tr_ty contraction_dimension]; lia.
  - pose proof (directed_mover_frame_dimensions g depth) as [source target].
    change (mover_context (directed_mover g (S depth))) with
      (mover_context (directed_mover_extend g (directed_mover g depth))).
    unfold directed_mover_extend in *. cbn [mover_context] in *.
    destruct i as [|[|[|[|[|[|i]]]]]].
    all: unfold tyat; cbn [nth_error]; rewrite ?ReflexivityEquality.contraction_dimension_weaken.
    all: cbn [contraction_dimension]; rewrite ?ReflexivityEquality.contraction_dimension_weaken, ?source, ?target.
    all: try lia.
    specialize (IH i). unfold tyat in IH.
    destruct (nth_error (mover_context (directed_mover g depth)) i) as [A|];
      rewrite ?ReflexivityEquality.contraction_dimension_weaken in IH |- *; cbn [contraction_dimension] in *; lia.
Qed.

Local Lemma directed_mover_aliases_current P g depth f names :
  let off := length P in
  let G := directed_mover g (S depth) in
  let tail := mover_context G in
  let D := P ++ tail in
  let st := State f names in
  let F := directed_mover g depth in
  let B := wk_ty (off+6) (mover_target F) in
  (forall i, off <= i -> f i = var i) ->
  now D st off = cell Eq g B (directed_move_in_frame F (var (off+4)) (off+6)) (var (off+2)) /\
  now D st (off+1) = cell Eq g B (directed_move_in_frame F (var (off+5)) (off+6)) (var (off+3)).
Proof.
  intros off G tail D st F B fixed.
  assert (lookup : forall i, now D st (off+i) = wk_ty off (tyat tail i)).
  { intro i. unfold D,st. rewrite reflexivity_now_fixed by exact fixed.
    apply ReflexivityTemplate.reflexivity_prefix_lookup. }
  rewrite <- (Nat.add_0_r off) at 1. rewrite !lookup.
  unfold tail,G. cbn [directed_mover directed_mover_extend mover_context].
  unfold tyat. cbn [nth_error].
  unfold B.
  change (wk_ty off (wk_ty 1 (cell Eq g (wk_ty 5 (mover_target F))
    (directed_move_in_frame F (var 3) 5) (var 1))) =
    cell Eq g (wk_ty (off+6) (mover_target F)) (directed_move_in_frame F (var (off+4)) (off+6)) (var (off+2)) /\
    wk_ty off (wk_ty 2 (cell Eq g (wk_ty 4 (mover_target F))
    (directed_move_in_frame F (var 3) 4) (var 1))) =
    cell Eq g (wk_ty (off+6) (mover_target F)) (directed_move_in_frame F (var (off+5)) (off+6)) (var (off+3))).
  rewrite !wk_ty_plus.
  change (cell Eq g (wk_ty (off+1) (wk_ty 5 (mover_target F)))
    (wk (off+1) (directed_move_in_frame F (var 3) 5)) (var ((off+1)+1)) =
    cell Eq g (wk_ty (off+6) (mover_target F)) (directed_move_in_frame F (var (off+4)) (off+6)) (var (off+2)) /\
    cell Eq g (wk_ty (off+2) (wk_ty 4 (mover_target F)))
    (wk (off+2) (directed_move_in_frame F (var 3) 4)) (var ((off+2)+1)) =
    cell Eq g (wk_ty (off+6) (mover_target F)) (directed_move_in_frame F (var (off+5)) (off+6)) (var (off+3))).
  rewrite !wk_ty_plus.
  replace (off+1+5) with (off+6) by lia.
  replace (off+2+4) with (off+6) by lia.
  replace (off+1+1) with (off+2) by lia.
  replace (off+2+1) with (off+3) by lia.
  assert (slot_shift : forall n z k,
    wk n (directed_move_in_frame F (var z) k) =
    directed_move_in_frame F (var (n+z)) (n+k)).
  { intros n z k. unfold directed_move_in_frame. cbn [wk ren tr_tm map].
    f_equal. f_equal. unfold vs. rewrite map_map. clear z.
    induction (length (mover_context F)) as [|width IH] in k |- *; [reflexivity|].
    cbn [seq map]. f_equal.
    rewrite IH. replace (n+S k) with (S (n+k)) by lia. reflexivity. }
  rewrite !slot_shift.
  replace (off+1+3) with (off+4) by lia.
  replace (off+2+3) with (off+5) by lia.
  replace (off+1+5) with (off+6) by lia.
  replace (off+2+4) with (off+6) by lia.
  now split.
Qed.

Local Lemma mover_update_fixed c y g B u i :
  i <> c -> i <> y -> contraction_update c y g B u i = var i.
Proof.
  intros different_c different_y. unfold contraction_update.
  now rewrite (Logic.proj2 (Nat.eqb_neq _ _) different_y), (Logic.proj2 (Nat.eqb_neq _ _) different_c).
Qed.

Local Lemma mover_update_older_type c y g B u A k :
  c < k -> y < k -> sub_ty (contraction_update c y g B u) (wk_ty k A) = wk_ty k A.
Proof.
  intros earlier_c earlier_y.
  apply ReflexivityEquality.substitute_fixed_above. intros i inside.
  apply mover_update_fixed; lia.
Qed.

Local Lemma mover_update_older_slot c y g B u F z k :
  c < z -> y < z -> c < k -> y < k ->
  sub (contraction_update c y g B u) (directed_move_in_frame F (var z) k) =
  directed_move_in_frame F (var z) k.
Proof.
  intros zc zy kc ky. unfold directed_move_in_frame, sub.
  cbn [tr_tm map]. rewrite mover_update_fixed by lia.
  f_equal. unfold vs. rewrite map_map. f_equal. apply map_ext_in.
  intros i inside. apply in_seq in inside. apply mover_update_fixed; lia.
Qed.

Local Lemma mover_without_membership c y R i :
  In i (without c y R) <-> In i R /\ i <> c /\ i <> y.
Proof.
  unfold without. rewrite filter_In, Bool.negb_true_iff, Bool.orb_false_iff, !Nat.eqb_neq.
  tauto.
Qed.

Local Lemma mover_kind_after_substitution f A :
  is_eq (sub_ty f A) <-> is_eq A.
Proof. destruct A as [|Xs Z|[|] g A l r]; reflexivity. Qed.

Theorem directed_mover_drop_aliases P g depth f names :
  let off := length P in
  let F := directed_mover g depth in let G := directed_mover g (S depth) in
  let tail := mover_context G in
  let D := P ++ tail in
  let st := State f names in
  (forall i, off <= i -> f i = var i) ->
  (forall i, In i names -> i < off -> ~ is_eq (tyat D i)) ->
  (forall i, off <= i -> In i names <-> i < off+length tail) ->
  exists next,
    steps D st next /\
    (forall i, In i (rest next) <-> In i names /\ (i < off \/ off+4 <= i)) /\
    (forall i, off+4 <= i -> kappa next i = var i) /\
    (forall i, i < off -> f i = var i -> kappa next i = var i) /\
    kappa next (off+2) =
      directed_move_in_frame F (var (off+4)) (off+6) /\
    kappa next (off+3) =
      directed_move_in_frame F (var (off+5)) (off+6).
Proof.
  intros off F G tail D st fixed prefix suffix.
  pose proof (directed_mover_aliases_current P g depth f names fixed) as [q_now p_now].
  cbv zeta in q_now,p_now. fold off F G tail D st in q_now,p_now.
  set (B := wk_ty (off+6) (mover_target F)) in *.
  set (v := directed_move_in_frame F (var (off+4)) (off+6)) in *.
  set (u := directed_move_in_frame F (var (off+5)) (off+6)) in *.
  assert (present : forall j, j < 6 -> In (off+j) names).
  { intros j inside. apply suffix; [lia|].
    unfold tail,G. rewrite directed_mover_frame_length. lia. }
  assert (max_type : forall i, In i names -> is_eq (now D st i) ->
    contraction_dimension (now D st i) <= S (S depth)).
  { intros i present_i eq. destruct (Nat.lt_ge_cases i off) as [before|after].
    - exfalso. apply (prefix i present_i before).
      apply (mover_kind_after_substitution f). exact eq.
    - replace i with (off+(i-off)) by lia.
      unfold D,st. rewrite reflexivity_now_fixed by exact fixed.
      rewrite ReflexivityTemplate.reflexivity_prefix_lookup, ReflexivityEquality.contraction_dimension_weaken.
      exact (directed_mover_declaration_dimension g (S depth) (i-off)). }
  assert (cap : contraction_dimension B = S depth).
  { unfold B. rewrite ReflexivityEquality.contraction_dimension_weaken.
    apply (directed_mover_frame_dimensions g depth). }
  set (replace_q := contraction_update off (off+2) g B v).
  set (mid := State (fun i => sub replace_q (f i)) (without off (off+2) names)).
  assert (q_step : step D st mid).
  { unfold mid,replace_q,v.
    refine (directed_move_contract_alias D st F off (off+2) (off+4) (off+6) g B _ _ _ _ q_now _); try lia.
    - pose proof (present 0 ltac:(lia)) as at_q. now rewrite Nat.add_0_r in at_q.
    - exact (present 2 ltac:(lia)).
    - intros i found eq. rewrite q_now. cbn [contraction_dimension]. rewrite cap.
      now apply max_type. }
  assert (p_mid : now D mid (off+1) = cell Eq g B u (var (off+3))).
  { change (sub_ty (fun i => sub replace_q (f i)) (tyat D (off+1)) = cell Eq g B u (var (off+3))).
    rewrite <- (sub_ty_comp _ f replace_q (fun i => sub replace_q (f i))) by reflexivity.
    change (sub_ty replace_q (now D st (off+1)) = cell Eq g B u (var (off+3))).
    rewrite p_now.
    change (cell Eq g (sub_ty replace_q B) (sub replace_q u) (replace_q (off+3)) =
      cell Eq g B u (var (off+3))).
    unfold replace_q,u. unfold B at 2.
    rewrite mover_update_older_type, mover_update_older_slot, mover_update_fixed; try reflexivity; lia. }
  set (replace_p := contraction_update (off+1) (off+3) g B u).
  set (next := State (fun i => sub replace_p (kappa mid i)) (without (off+1) (off+3) (rest mid))).
  assert (p_step : step D mid next).
  { unfold next,replace_p,u.
    refine (directed_move_contract_alias D mid F (off+1) (off+3) (off+5) (off+6) g B _ _ _ _ p_mid _); try lia.
    - cbn [rest]. apply mover_without_membership. repeat split; try lia. exact (present 1 ltac:(lia)).
    - cbn [rest]. apply mover_without_membership. repeat split; try lia. exact (present 3 ltac:(lia)).
    - intros i found eq. rewrite p_mid. cbn [contraction_dimension]. rewrite cap.
      cbn [rest] in found. apply mover_without_membership in found as [before _].
      assert (old : is_eq (now D st i)).
      { apply (mover_kind_after_substitution f).
        apply (mover_kind_after_substitution (kappa mid)).
        exact eq. }
      pose proof (max_type i before old) as bound.
      unfold now in *. now rewrite contraction_dimension_substitution in bound |- *. }
  exists next. split; [exact (steps_one _ _ _ _ q_step (steps_one _ _ _ _ p_step (steps_none _ _)))|].
  split.
  - intro i. cbn [next rest mid]. rewrite !mover_without_membership. split.
    + intros [[inside [nc nq]] [np na]]. split; [exact inside|lia].
    + intros [inside bounds]. repeat split; try assumption; lia.
  - split.
    + intros i older. cbn [next kappa mid]. rewrite fixed by lia.
      change (sub replace_p (replace_q i) = var i).
      unfold replace_q. rewrite mover_update_fixed by lia.
      change (replace_p i = var i). unfold replace_p. apply mover_update_fixed; lia.
    + split.
      * intros i before keep. cbn [next kappa mid]. rewrite keep.
        change (sub replace_p (replace_q i) = var i).
        unfold replace_q. rewrite mover_update_fixed by lia.
        change (replace_p i = var i). unfold replace_p. apply mover_update_fixed; lia.
      * split.
        -- cbn [next mid kappa]. rewrite fixed by lia.
           change (sub replace_p (replace_q (off+2)) = v).
           assert (at_y : replace_q (off+2) = v) by (unfold replace_q,contraction_update; now rewrite Nat.eqb_refl).
           rewrite at_y. unfold v,replace_p. apply mover_update_older_slot; lia.
        -- cbn [next mid kappa]. rewrite fixed by lia.
           change (sub replace_p (replace_q (off+3)) = u).
           unfold replace_q. rewrite mover_update_fixed by lia.
           change (replace_p (off+3) = u). unfold replace_p,contraction_update. now rewrite Nat.eqb_refl.
Qed.

Local Lemma mover_frame_source_not_equality g depth :
  ~ is_eq (mover_source (directed_mover g depth)).
Proof. destruct depth; cbn [directed_mover directed_mover_base directed_mover_extend mover_source is_eq]; tauto. Qed.

Local Lemma mover_kind_after_weakening k A :
  is_eq (wk_ty k A) <-> is_eq A.
Proof. destruct A as [|Xs Z|[|] g A l r]; reflexivity. Qed.

Local Lemma mover_extend_prefix g F :
  mover_context (directed_mover_extend g F) =
    firstn 6 (mover_context (directed_mover_extend g F)) ++ mover_context F.
Proof. reflexivity. Qed.

Local Lemma mover_equation_survives D start finish t i :
  steps D start finish ->
  sub (kappa start) t = kappa start i ->
  sub (kappa finish) t = kappa finish i.
Proof.
  intro run. induction run as [st|st next finish single more IH]; [tauto|].
  intro same. apply IH. destruct single as [st c y u g B l r].
  change (sub (fun j => sub (contraction_update c y g B u) (kappa st j)) t =
    sub (contraction_update c y g B u) (kappa st i)).
  rewrite <- (sub_tm_comp t (kappa st) (contraction_update c y g B u) _) by reflexivity.
  now rewrite same.
Qed.

Theorem directed_mover_contract_frame P g depth f names :
  let off := length P in
  let tail := mover_context (directed_mover g depth) in
  let D := P ++ tail in
  let st := State f names in
  (forall i, off <= i \/ In i names -> f i = var i) ->
  (forall i, In i names -> i < off -> ~ is_eq (tyat D i)) ->
  (forall i, off <= i -> In i names <-> i < off+length tail) ->
  exists finish,
    steps D st finish /\
    (forall i, In i (rest finish) <->
      (In i names /\ i < off) \/ In i (directed_mover_source_names depth off)) /\
    (forall i, In i (rest finish) -> kappa finish i = var i) /\
    (forall i, In i (rest finish) -> ~ is_eq (tyat D i)) /\
    (forall j, depth = S j ->
      kappa finish (off+2) =
        sub (kappa finish) (directed_move_in_frame (directed_mover g j) (var (off+4)) (off+6)) /\
      kappa finish (off+3) =
        sub (kappa finish) (directed_move_in_frame (directed_mover g j) (var (off+5)) (off+6))).
Proof.
  revert P f names. induction depth as [|depth IH]; intros P f names off tail D st fixed prefix suffix.
  - exists st. split; [constructor|].
    assert (survives : forall i, In i names <-> (In i names /\ i < off) \/ i = off \/ i = S off).
    { intros i. destruct (Nat.lt_ge_cases i off) as [before|after].
      - split; [intro known; now left|intros [[known _]|[-> | ->]]; try lia; exact known].
      - rewrite suffix by exact after.
        change (i < off+2 <-> (i < off+2 /\ i < off) \/ i = off \/ i = S off).
        split; [intro bound; right; lia|].
        intros [[_ wrong]|[-> | ->]]; lia. }
    split.
    { intros i. unfold st. cbn [rest directed_mover_source_names In].
      rewrite (survives i) at 1. intuition congruence. }
    split.
    + intros i keep. apply fixed. now right.
    + split; [|discriminate]. intros i keep. apply survives in keep as [[keep before]|[-> | ->]].
      * now apply prefix.
      * unfold D,off. rewrite <- (Nat.add_0_r (length P)) at 1.
        rewrite ReflexivityTemplate.reflexivity_prefix_lookup.
        rewrite mover_kind_after_weakening. cbn [tail tyat nth_error directed_mover directed_mover_base mover_context]. tauto.
      * unfold D,off. replace (S (length P)) with (length P+1) by lia.
        rewrite ReflexivityTemplate.reflexivity_prefix_lookup.
        rewrite mover_kind_after_weakening. cbn [tail tyat nth_error directed_mover directed_mover_base mover_context]. tauto.
  - destruct (directed_mover_drop_aliases P g depth f names
      (fun i older => fixed i (or_introl older)) prefix suffix)
      as (next & run & left & older & preserved & right_alias & left_alias).
    cbv zeta in run,left,older,preserved. fold off tail D st in run,left,older,preserved.
    set (R := firstn 6 tail). set (P' := P ++ R).
    set (tail' := mover_context (directed_mover g depth)).
    assert (widthR : length R = 6) by reflexivity.
    assert (off' : length P' = off+6) by (unfold P',off; now rewrite length_app,widthR).
    assert (split_tail : tail = R ++ tail') by apply mover_extend_prefix.
    assert (same : P' ++ tail' = D) by (unfold P',D; now rewrite <- app_assoc, <- split_tail).
    assert (prefix' : forall i, In i (rest next) -> i < length P' -> ~ is_eq (tyat (P' ++ tail') i)).
    { rewrite off',same.
      intros i keep before. apply left in keep as [known [old|new]].
      - exact (prefix i known old).
      - assert (index : i = off+4 \/ i = off+5) by lia.
        destruct index as [-> | ->]; unfold D,off;
          rewrite ReflexivityTemplate.reflexivity_prefix_lookup;
          rewrite mover_kind_after_weakening.
        + change (not (is_eq (wk_ty 5 (wk_ty 1 (mover_source (directed_mover g depth)))))).
          rewrite !mover_kind_after_weakening. apply mover_frame_source_not_equality.
        + change (not (is_eq (wk_ty 6 (mover_source (directed_mover g depth))))).
          rewrite mover_kind_after_weakening. apply mover_frame_source_not_equality. }
    assert (suffix' : forall i, length P' <= i -> In i (rest next) <-> i < length P' + length tail').
    { change (forall i, length P' <= i -> In i (rest next) <-> i < length P' + length tail'). rewrite off'. intros i after.
      rewrite left,suffix by lia. rewrite split_tail,length_app,widthR. lia. }
    assert (fixed' : forall i, length P' <= i \/ In i (rest next) -> kappa next i = var i).
    { rewrite off'. intros i [after|keep].
      - apply older. lia.
      - apply left in keep as [known [before|after]].
        + apply preserved; [exact before|]. apply fixed. now right.
        + exact (older i after). }
    destruct (IH P' (kappa next) (rest next) fixed' prefix' suffix')
      as (finish & more & rest_finish & identity & no_eq & _).
    cbv zeta in more,rest_finish,identity,no_eq. fold tail' in more,no_eq.
    rewrite same in more,no_eq.
    replace (State (kappa next) (rest next)) with next in more by now destruct next.
    exists finish. split; [exact (append_steps _ _ _ _ run more)|].
    split; [|split; [exact identity|split; [exact no_eq|]]].
    2: { intros j same_depth. injection same_depth as <-.
      assert (composed : forall t, sub (kappa next) t = t -> forall i,
        kappa next i = t -> kappa finish i = sub (kappa finish) t).
      { intros t fixed_t i image. symmetry. apply (mover_equation_survives D next finish t i more).
        now rewrite fixed_t,image. }
      split.
      - apply composed; [|exact right_alias].
        unfold directed_move_in_frame,sub. cbn [tr_tm map]. rewrite older by lia.
        f_equal. f_equal. unfold vs. rewrite map_map. apply map_ext_in.
        intros i present. apply in_seq in present. apply older. lia.
      - apply composed; [|exact left_alias].
        unfold directed_move_in_frame,sub. cbn [tr_tm map]. rewrite older by lia.
        f_equal. f_equal. unfold vs. rewrite map_map. apply map_ext_in.
        intros i present. apply in_seq in present. apply older. lia. }
    intros i. rewrite rest_finish,off',left. cbn [directed_mover_source_names In].
    assert (inside : i = off+4 \/ i = off+5 -> In i names).
    { intros [-> | ->]; apply suffix; try lia; unfold tail; rewrite directed_mover_frame_length; lia. }
    split.
    + intros [[[known bounds] cut]|lower]; [|tauto].
      destruct bounds; [now left|right]. assert (i = off+4 \/ i = off+5) by lia. intuition congruence.
    + intros [[known before]|[at_first|[at_second|lower]]]; [left|left|left|now right].
      * split; [split; [exact known|now left]|lia].
      * split; [split; [apply inside; left; now symmetry|right; lia]|lia].
      * split; [split; [apply inside; right; now symmetry|right; lia]|lia].
Qed.
