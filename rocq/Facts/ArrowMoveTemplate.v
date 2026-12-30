(* The generic telescope and the substitution for the moved cylinder. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ArrowFuel ArrowRuleSubstitution ArrowTensorMapShape
  ArrowTensorScope ArrowTensorTemplate ArrowTensorTemplateTyping ConeSubstitution
  GenericTemplateInstantiation NamedScope NamedTermSubstitution ReflexivityTemplate
  RenamingSyntax SourceSubstitution Substitution WhiskScope.
Import ListNotations.

Definition arrow_move_template_ctx H := tel_ctx (arrow_move_telescope H).
Definition arrow_move_template_result H :=
  lower_ty (length (arrow_move_telescope H)) (arrow_move_type H).

Definition move_end_hom I H b := end_hom I b H.
Definition move_end_term I H b c := term (at_end I b (Cel H c)).

Lemma move_end_hom_substitution f I H b : base_of H <> None ->
  sub_hom f (move_end_hom I H b) = move_end_hom (sub_slot f I) (sub_hom f H) b.
Proof. apply end_hom_substitution. Qed.

Lemma move_end_term_substitution f I H b c : base_of H <> None ->
  sub f (move_end_term I H b c) = move_end_term (sub_slot f I) (sub_hom f H) b (sub f c).
Proof.
  intros based. exact (f_equal term (at_end_substitution f I b H c based)).
Qed.

Definition move_local_end_hom H b :=
  move_end_hom (arrow_tensor_template_local_slot H) (arrow_tensor_template_local_hom H) b.
Definition move_local_end H b := ty_of (move_local_end_hom H b).
Definition move_local_end_term H b :=
  move_end_term (arrow_tensor_template_local_slot H) (arrow_tensor_template_local_hom H) b (var 3).
Definition move_local_eq H b := cell Eq (gap_of H) (wk_ty 1 (move_local_end H b))
  (wk 1 (move_local_end_term H b)) (var 0).
Definition arrow_move_template_prefix H :=
  [cell Eq (gap_of H) (wk_ty 3 (move_local_end H true))
     (wk 3 (move_local_end_term H true)) (var 0); wk_ty 2 (move_local_end H true);
   move_local_eq H false; move_local_end H false].

Lemma move_generic_base (left : list tm) X right Z fs :
  let H := Hom (Some (left ++ X :: right, Z)) (length left) fs in
  base_of (generic 0 H) <> None.
Proof. discriminate. Qed.

Local Definition move_lower H n i := var (n + (4 + shape_size H) - 1 - i).

Local Lemma move_lower_level H n i : i < 4 + shape_size H ->
  move_lower H n i = var (n + (4 + shape_size H - 1 - i)).
Proof. unfold move_lower. intros. f_equal. lia. Qed.

Local Lemma move_lower_slot left X right Z fs n :
  let H := Hom (Some (left ++ X :: right, Z)) (length left) fs in
  sub_slot (move_lower H n) (arrow_move_slot H) =
  sub_slot (fun i => var (n+i)) (arrow_tensor_template_local_slot H).
Proof.
  intros H. unfold arrow_move_slot, arrow_tensor_template_local_slot, arrow_tensor_template_slot, sub_slot.
  cbn [I_ob I_0 I_1 I_i I_at tr_tm sub]. rewrite !move_lower_level
    by (unfold H, shape_size; cbn [gap_of base_of]; rewrite ?length_app; cbn [length]; lia).
  reflexivity.
Qed.

Local Lemma move_lower_hom H n :
  sub_hom (move_lower H n) (generic 0 H) =
  sub_hom (fun i => var (n+i)) (arrow_tensor_template_local_hom H).
Proof.
  assert (A :
    ty_of (sub_hom (move_lower H n) (generic 0 H)) =
    ty_of (sub_hom (fun i => var (n+i)) (arrow_tensor_template_local_hom H))).
  { unfold arrow_tensor_template_local_hom. rewrite !ty_of_substitution. rewrite <- (ren_ty_as_sub (Nat.add n)).
    change (sub_ty (move_lower H n) (ty_of (generic 0 H)) =
      wk_ty n (sub_ty (fun i => var (4 + shape_size H - 1 - i)) (ty_of (generic 0 H)))).
    rewrite <- ren_ty_as_sub.
    unfold move_lower. rewrite <- (ren_ty_as_sub (fun i => n + (4 + shape_size H) - 1 - i)).
    change (lower_ty (n + (4 + shape_size H)) (ty_of (generic 0 H)) =
      wk_ty n (lower_ty (4 + shape_size H) (ty_of (generic 0 H)))).
    rewrite Nat.add_comm. apply reflexivity_lower_ambient, ty_of_scope.
    apply (scoped_hom_weaken_depth (shape_size H)); [lia|apply generic_hom_scope]. }
  apply (f_equal (fun A => set_gap (gap_of H) (view A))) in A.
  change (set_gap (gap_of (sub_hom (move_lower H n) (generic 0 H)))
       (view (ty_of (sub_hom (move_lower H n) (generic 0 H)))) =
       set_gap (gap_of (sub_hom (fun i => var (n+i)) (arrow_tensor_template_local_hom H)))
       (view (ty_of (sub_hom (fun i => var (n+i)) (arrow_tensor_template_local_hom H))))) in A.
  now rewrite !template_view_hom in A.
Qed.

Lemma arrow_move_end_type_lowered left X right Z fs n b :
  let H := Hom (Some (left ++ X :: right, Z)) (length left) fs in
  lower_ty (n + (4 + shape_size H))
    (ty_of (move_end_hom (arrow_move_slot H) (generic 0 H) b)) =
  wk_ty n (move_local_end H b).
Proof.
  intros H. unfold lower_ty, wk_ty. rewrite !ren_ty_as_sub.
  fold (move_lower H n). unfold move_local_end, move_local_end_hom.
  rewrite <- !ty_of_substitution, !move_end_hom_substitution.
  - pose proof (move_lower_slot left X right Z fs n) as slot.
    cbn zeta in slot. fold H in slot. rewrite slot, move_lower_hom. reflexivity.
  - unfold arrow_tensor_template_local_hom, sub_hom, H. discriminate.
  - apply move_generic_base.
Qed.

Lemma arrow_move_end_term_lowered left X right Z fs n b :
  let H := Hom (Some (left ++ X :: right, Z)) (length left) fs in
  lower (n + (4 + shape_size H))
    (move_end_term (arrow_move_slot H) (generic 0 H) b (var (shape_size H))) =
  wk n (move_local_end_term H b).
Proof.
  intros H. unfold lower, wk. rewrite !ren_tm_as_sub. fold (move_lower H n).
  unfold move_local_end_term. rewrite !move_end_term_substitution.
  - pose proof (move_lower_slot left X right Z fs n) as slot.
    cbn zeta in slot. fold H in slot. rewrite slot, move_lower_hom.
    assert (equal : move_lower H n (shape_size H) = var (n+3)).
    { unfold move_lower. f_equal. lia. }
    cbn [sub tr_tm]. now rewrite equal.
  - unfold arrow_tensor_template_local_hom, sub_hom, H. discriminate.
  - apply move_generic_base.
Qed.

Local Lemma move_telescope_app H :
  arrow_move_telescope H =
  (generic_ctx 0 H ++
    [ty_of (generic 0 H); maps [] (var (gap_of H)); maps [] (var (gap_of H));
     cell To 0 (maps [] (var (gap_of H))) (var (S (shape_size H))) (var (S (S (shape_size H))))]) ++
    [ty_of (move_end_hom (arrow_move_slot H) (generic 0 H) false);
     cell Eq (gap_of H) (ty_of (move_end_hom (arrow_move_slot H) (generic 0 H) false))
       (move_end_term (arrow_move_slot H) (generic 0 H) false (var (shape_size H))) (var (4+shape_size H));
     ty_of (move_end_hom (arrow_move_slot H) (generic 0 H) true);
     cell Eq (gap_of H) (ty_of (move_end_hom (arrow_move_slot H) (generic 0 H) true))
       (move_end_term (arrow_move_slot H) (generic 0 H) true (var (shape_size H))) (var (6+shape_size H))].
Proof. unfold arrow_move_telescope. now rewrite <- app_assoc. Qed.

Local Lemma move_telescope_length H : length (arrow_move_telescope H) = 8 + shape_size H.
Proof.
  rewrite move_telescope_app, !length_app, generic_ctx_length. cbn [length]. lia.
Qed.

Local Lemma move_lower_cell n k g A t u :
  lower_ty n (cell k g A t u) = cell k g (lower_ty n A) (lower n t) (lower n u).
Proof. reflexivity. Qed.

Lemma arrow_move_template_context left X right Z fs :
  let H := Hom (Some (left ++ X :: right, Z)) (length left) fs in
  arrow_move_template_ctx H = arrow_move_template_prefix H ++ arrow_tensor_template_ctx H.
Proof.
  intros H. set (o := shape_size H).
  unfold arrow_move_template_ctx. rewrite move_telescope_app, tel_ctx_app, length_app, generic_ctx_length.
  cbn [length]. fold (arrow_tensor_template_ctx H).
  cbn [tel_ctx_from]. fold o.
  replace (o+4) with (4+o) by lia.
  rewrite !move_lower_cell.
  pose proof (arrow_move_end_type_lowered left X right Z fs) as types.
  pose proof (arrow_move_end_term_lowered left X right Z fs) as terms.
  cbn zeta in types, terms. fold H o in types, terms.
  pose proof (types 3 true) as type3.
  pose proof (types 2 true) as type2.
  pose proof (types 1 false) as type1.
  pose proof (types 0 false) as type0.
  pose proof (terms 3 true) as term3.
  pose proof (terms 1 false) as term1.
  cbn [Nat.add] in type3, type2, type1, type0, term3, term1 |- *.
  rewrite type3, type2, type1, type0, term3, term1.
  unfold arrow_move_template_prefix, move_local_eq.
  change (wk_ty 0 (move_local_end H false)) with (ren_ty (fun i => i) (move_local_end H false)).
  rewrite ren_ty_id.
  assert (p : lower (S (4+o)) (var (4+o)) = var 0) by (unfold lower; cbn [ren tr_tm]; f_equal; lia).
  assert (q : lower (S (S (S (4+o)))) (var (6+o)) = var 0) by (unfold lower; cbn [ren tr_tm]; f_equal; lia).
  cbn [Nat.add] in p, q. now rewrite p, q.
Qed.

Lemma move_result_local left X right Z fs :
  let H := Hom (Some (left ++ X :: right, Z)) (length left) fs in
  let J := arrow_tensor_template_local_slot H in
  let K := arrow_tensor_template_local_hom H in
  let f := fun i => var (4+i) in
  arrow_move_template_result H =
    ty_of (tens (sub_slot f J) (sub_hom f K) (var 3) (var 1)).
Proof.
  intros H J K f. unfold arrow_move_template_result. rewrite move_telescope_length.
  unfold arrow_move_type, lower_ty. rewrite ren_ty_as_sub.
  change (sub_ty (move_lower H 4)
    (ty_of (tens (arrow_move_slot H) (generic 0 H) (var (4+shape_size H)) (var (6+shape_size H)))) =
    ty_of (tens (sub_slot f J) (sub_hom f K) (var 3) (var 1))).
  rewrite <- ty_of_substitution, tens_substitution by apply move_generic_base.
  pose proof (move_lower_slot left X right Z fs 4) as slot.
  cbn zeta in slot. fold H in slot. rewrite slot, move_lower_hom.
  assert (p : move_lower H 4 (4+shape_size H) = var 3) by (unfold move_lower; f_equal; lia).
  assert (q : move_lower H 4 (6+shape_size H) = var 1) by (unfold move_lower; f_equal; lia).
  cbn [sub tr_tm]. now rewrite p, q.
Qed.

Lemma move_result_instantiated Σ Γ left right Z fs I c p k0 q k1 :
  let H := Hom (Some (left ++ I_ob I :: right, Z)) (length left) fs in
  let s := [k1; q; k0; p] ++ arrow_tensor_template_arguments I H c in
  I_at I = length left -> derivable Σ (j_ty Γ (ty_of H)) ->
  (arrow_move_template_result H)[^ s] = ty_of (tens I H p q).
Proof.
  intros H s placement formed.
  set (tail := [c; I_0 I; I_1 I; I_i I; p; k0; q; k1]).
  set (args := shape_args H ++ tail).
  set (f := template_level_instance args).
  assert (rev_args : rev args = s) by (unfold args, tail, s, arrow_tensor_template_arguments; now rewrite rev_app_distr).
  assert (width : length args = 8 + shape_size H).
  { unfold args, tail. rewrite length_app, template_shape_args_length. cbn [length]. lia. }
  assert (fresh : forall i t, nth_error tail i = Some t -> f (shape_size H+i) = t).
  { intros i t found. unfold f, args. rewrite <- template_shape_args_length. now apply template_level_extension. }
  assert (object : f (gap_of H) = I_ob I).
  { unfold f. apply template_level_argument. unfold args, H, shape_args. cbn [base_of gap_of].
    rewrite <- !app_assoc, nth_error_app2 by lia. now rewrite Nat.sub_diag. }
  assert (slot : sub_slot f (arrow_move_slot H) = I).
  { unfold arrow_move_slot, sub_slot. cbn [sub tr_tm I_ob I_0 I_1 I_i I_at].
    set (o := shape_size H) in *.
    assert (one : f (S o) = I_0 I) by (replace (S o) with (o+1) by lia; now apply fresh).
    assert (two : f (S (S o)) = I_1 I) by (replace (S (S o)) with (o+2) by lia; now apply fresh).
    assert (three : f (S (S (S o))) = I_i I) by (replace (S (S (S o))) with (o+3) by lia; now apply fresh).
    rewrite object, three, two, one.
    change (gap_of H) with (length left). now rewrite <- placement; destruct I. }
  assert (generic : sub_hom f (generic 0 H) = H)
    by exact (template_generic_instance Σ Γ H tail formed).
  assert (source : f (4+shape_size H) = p) by (rewrite Nat.add_comm; apply fresh; reflexivity).
  assert (target : f (6+shape_size H) = q) by (rewrite Nat.add_comm; apply fresh; reflexivity).
  rewrite <- rev_args. unfold arrow_move_template_result. rewrite move_telescope_length, <- width.
  rewrite template_lower_instance. fold f. unfold arrow_move_type.
  rewrite <- ty_of_substitution, tens_substitution by apply move_generic_base.
  change (sub f (var (4 + shape_size H))) with (f (4 + shape_size H)).
  change (sub f (var (6 + shape_size H))) with (f (6 + shape_size H)).
  now rewrite slot, generic, source, target.
Qed.

Lemma move_template_end_instance Σ Γ left right Z fs I c b :
  let H := Hom (Some (left ++ I_ob I :: right,Z)) (length left) fs in
  let s := arrow_tensor_template_arguments I H c in
  I_at I = length left -> derivable Σ (j_ty Γ (ty_of H)) ->
  (move_local_end H b)[^ s] = ty_of (move_end_hom I H b) /\
    (move_local_end_term H b)[! s] = move_end_term I H b c.
Proof.
  intros H s placed formed.
  set (tail := [c; I_0 I; I_1 I; I_i I]).
  set (args := shape_args H ++ tail).
  set (f := template_level_instance args).
  assert (rev_args : rev args = s)
    by (unfold args, tail, s, arrow_tensor_template_arguments; now rewrite rev_app_distr).
  assert (width : length args = 4 + shape_size H).
  { unfold args, tail. rewrite length_app, template_shape_args_length. cbn [length]. lia. }
  assert (fresh : forall i t, nth_error tail i = Some t -> f (shape_size H+i) = t).
  { intros i t found. unfold f, args. rewrite <- template_shape_args_length. now apply template_level_extension. }
  assert (object : f (gap_of H) = I_ob I).
  { unfold f. apply template_level_argument. unfold args, H, shape_args. cbn [base_of gap_of].
    rewrite <- !app_assoc, nth_error_app2 by lia. now rewrite Nat.sub_diag. }
  assert (slot : sub_slot f (arrow_move_slot H) = I).
  { unfold arrow_move_slot, sub_slot. cbn [sub tr_tm I_ob I_0 I_1 I_i I_at].
    set (o := shape_size H) in *.
    assert (one : f (S o) = I_0 I) by (replace (S o) with (o+1) by lia; now apply fresh).
    assert (two : f (S (S o)) = I_1 I) by (replace (S (S o)) with (o+2) by lia; now apply fresh).
    assert (three : f (S (S (S o))) = I_i I) by (replace (S (S (S o))) with (o+3) by lia; now apply fresh).
    rewrite object, three, two, one.
    change (gap_of H) with (length left). now rewrite <- placed; destruct I. }
  assert (outer : sub_hom f (generic 0 H) = H)
    by exact (template_generic_instance Σ Γ H tail formed).
  assert (term : f (shape_size H) = c) by (rewrite <- Nat.add_0_r at 1; now apply fresh).
  pose proof (arrow_move_end_type_lowered left (I_ob I) right Z fs 0 b) as base.
  pose proof (arrow_move_end_term_lowered left (I_ob I) right Z fs 0 b) as end_.
  cbn zeta in base, end_. fold H in base, end_.
  change (wk_ty 0 (move_local_end H b)) with (ren_ty (fun i => i) (move_local_end H b)) in base.
  rewrite ren_ty_id in base. rewrite wk_zero in end_.
  change (lower_ty (4 + shape_size H) (ty_of (move_end_hom (arrow_move_slot H) (generic 0 H) b)) = move_local_end H b) in base.
  change (lower (4 + shape_size H) (move_end_term (arrow_move_slot H) (generic 0 H) b (var (shape_size H))) = move_local_end_term H b) in end_.
  split.
  - rewrite <- base, <- rev_args, <- width, template_lower_instance. fold f.
    rewrite <- ty_of_substitution, move_end_hom_substitution by apply move_generic_base.
    now rewrite slot, outer.
  - rewrite <- end_, <- rev_args, <- width.
    assert (instance : forall t, (lower (length args) t)[! rev args] = sub f t).
    { intro t. unfold lower. rewrite ren_tm_as_sub. apply sub_tm_comp. reflexivity. }
    rewrite instance, move_end_term_substitution by apply move_generic_base.
    cbn [sub tr_tm]. now rewrite slot, outer, term.
Qed.
