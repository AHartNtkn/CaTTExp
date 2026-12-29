(* Substitution in the shapes, comparison cells and displayed premises of a fibration. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Limits Rules Scope.
From CaTTExp.Facts Require Import CompositionSubstitution ConeSubstitution
  NamedTermSubstitution PlacesAmbientSyntax PostcompositionSubstitution ScopeReflection SourceSubstitution
  StructureSourceSubstitution WhiskSubstitution.
Import ListNotations.

Local Lemma sig_substitution f d n es args :
  scoped_sg (length args)
    (Sg d (fold_left (fun es e => record es (lower_entry (n + total entry_size es) e) :: es) es [])) ->
  sub_sg f (sig d n es args) = sig d n es (sub_args f args).
Proof.
  unfold sig, sig_with. intros scoped.
  match goal with |- sub_sg _ (sub_sg _ ?P) = _ => set (template := P) in * end.
  assert (scope : scoped_tm (length (rev args)) (gen template 0)) by now rewrite length_rev.
  pose proof (subst_scoped_macro f (gen template 0) (rev args) scope) as same.
  assert (rev_args : sub_args f (rev args) = rev (sub_args f args)) by apply map_rev.
  rewrite rev_args in same.
  exact (f_equal (fun t => match t with gen P _ => P | _ => Sg Last [] end) same).
Qed.

Lemma comma_sig_substitution f v s E X p :
  sub_sg f (comma_sg v s E X p) = comma_sg v s (sub f E) (sub f X) (sub f p).
Proof.
  unfold comma_sg. change [sub f E; sub f X; sub f p] with (sub_args f [E; X; p]).
  apply sig_substitution. destruct v,s; apply check_sg_scope_sound; vm_compute; reflexivity.
Qed.

Lemma lsg_substitution f v s T E u :
  sub_sg f (Lsg v s T E u) = Lsg v s (sub f T) (sub f E) (sub f u).
Proof.
  unfold Lsg. change [sub f T; sub f E; sub f u] with (sub_args f [T; E; u]).
  apply sig_substitution. destruct v,s; apply check_sg_scope_sound; vm_compute; reflexivity.
Qed.

Lemma rsg_substitution f v s E X p T u u' a :
  sub_sg f (Rsg v s E X p T u u' a) =
    Rsg v s (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a).
Proof.
  unfold Rsg. cbn zeta.
  change [sub f E; sub f X; sub f p; sub f T; sub f u; sub f u'; sub f a]
    with (sub_args f [E; X; p; T; u; u'; a]).
  apply sig_substitution. destruct v,s; apply check_sg_scope_sound; vm_compute; reflexivity.
Qed.

(* The comparison cells of a fibration lift. *)

Lemma celv_substitution f v s W Z t u a :
  sub_cel f (celv v s W Z t u a) = celv v s (sub f W) (sub f Z) (sub f t) (sub f u) (sub f a).
Proof. now destruct v. Qed.

Lemma celv_dimension v s W Z t u a : dim (hom_of (celv v s W Z t u a)) = 1.
Proof. now destruct v. Qed.

Lemma pre_celv_substitution f v s W h T Z t u a :
  sub_cel f (pre W h (celv v s T Z t u a)) =
    pre (sub f W) (sub f h) (celv v s (sub f T) (sub f Z) (sub f t) (sub f u) (sub f a)).
Proof.
  destruct v; unfold pre, celv.
  all: rewrite whisk_no_post_substitution by discriminate; reflexivity.
Qed.

Lemma pre_celv_dimension v s W h T Z t u a :
  dim (hom_of (pre W h (celv v s T Z t u a))) = 1.
Proof. now destruct v. Qed.

Lemma postc_celv_substitution f v s W Z t u a X p :
  sub_cel f (postc (celv v s W Z t u a) X p) =
    postc (celv v s (sub f W) (sub f Z) (sub f t) (sub f u) (sub f a)) (sub f X) (sub f p).
Proof.
  rewrite <- celv_substitution.
  unfold celv. apply postc_substitution.
  destruct v; discriminate.
Qed.

Lemma postc_celv_dimension v s W Z t u a X p :
  dim (hom_of (postc (celv v s W Z t u a) X p)) = 1.
Proof. now destruct v. Qed.

Lemma seqc_one_substitution f a b :
  dim (hom_of a) = 1 -> dim (hom_of b) = 1 ->
  sub_cel f (seqc a b) = seqc (sub_cel f a) (sub_cel f b).
Proof.
  intros left right. unfold seqc.
  change (dim (hom_of (sub_cel f a))) with (dim (sub_hom f (hom_of a))).
  rewrite subst_hom_dim.
  apply cmp_substitution; lia.
Qed.

Lemma thenv_one_substitution f v a b :
  dim (hom_of a) = 1 -> dim (hom_of b) = 1 ->
  sub_cel f (thenv v a b) = thenv v (sub_cel f a) (sub_cel f b).
Proof. intros left right. destruct v; cbn [thenv]; now apply seqc_one_substitution. Qed.

Local Lemma distr_substitution f v s A B g0 g1 x g2 y X p :
  sub f (distr v s A B g0 g1 x g2 y X p) =
    distr v s (sub f A) (sub f B) (sub f g0) (sub f g1) (sub f x) (sub f g2) (sub f y) (sub f X) (sub f p).
Proof. unfold distr. rewrite subst_gencoh. reflexivity. Qed.

Local Lemma chi_substitution f v s E X p T u u' a :
  sub f (chi v s E X p T u u' a) =
    chi v s (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a).
Proof.
  unfold chi. cbn zeta.
  set (P := Lsg v s T E u').
  set (W := gen P 0). set (t := gen P 1). set (e := gen P 2).
  set (tu := thenm W T E t u). set (tu' := thenm W T E t u').
  set (w := celv v s W E tu' e (gen P 3)).
  set (ta := pre W t (celv v s T E u u' a)).
  match goal with
  | |- sub f (lft ?Q ?args ?i) = _ =>
      change (sub f (lft Q args i)) with (lft (sub_sg f Q) (sub_args f args) i)
  end.
  cbn [sub_args map].
  rewrite rsg_substitution, distr_substitution.
  assert (ta_sub : sub_cel f ta = pre (sub f W) (sub f t)
    (celv v s (sub f T) (sub f E) (sub f u) (sub f u') (sub f a))).
  { unfold ta. apply pre_celv_substitution. }
  assert (w_sub : sub_cel f w = celv v s (sub f W) (sub f E) (sub f tu') (sub f e) (sub f (gen P 3))).
  { unfold w. apply celv_substitution. }
  assert (ta_dim : dim (hom_of ta) = 1) by (unfold ta; apply pre_celv_dimension).
  assert (w_dim : dim (hom_of w) = 1) by (unfold w; apply celv_dimension).
  pose proof (f_equal term ta_sub) as ta_term.
  pose proof (f_equal term (thenv_one_substitution f v ta w ta_dim w_dim)) as then_term.
  change (sub f (term ta) = term (pre (sub f W) (sub f t)
    (celv v s (sub f T) (sub f E) (sub f u) (sub f u') (sub f a)))) in ta_term.
  change (sub f (term (thenv v ta w)) = term (thenv v (sub_cel f ta) (sub_cel f w))) in then_term.
  rewrite ta_term, then_term, ta_sub, w_sub.
  pose proof (f_equal term (postc_celv_substitution f v s W E tu' e (gen P 3) X p)) as post_term.
  change (sub f (term (postc w X p)) =
    term (postc (celv v s (sub f W) (sub f E) (sub f tu') (sub f e) (sub f (gen P 3))) (sub f X) (sub f p))) in post_term.
  rewrite post_term.
  unfold tu, tu', W, t, e. rewrite !StructureSourceSubstitution.subst_thenm.
  cbn [sub tr_tm]. fold sub_sg. unfold P. now rewrite !lsg_substitution.
Qed.

Lemma cart1_substitution f v s E X p T u u' a :
  sub_ty f (cart1 v s E X p T u u' a) =
    cart1 v s (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a).
Proof.
  unfold cart1, Inv1. rewrite subst_eqT. cbn [sub_ty tr_ty map sub tr_tm]. fold sub_sg.
  now rewrite lsg_substitution, rsg_substitution.
Qed.

Lemma cart2_substitution f v s E X p T u u' a j :
  sub_ty f (cart2 v s E X p T u u' a j) =
    cart2 v s (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a) (sub f j).
Proof.
  unfold cart2, Inv2, cong_T. rewrite subst_eqT, subst_arrow_of, chi_substitution.
  cbn [sub_ty tr_ty map sub tr_tm]. fold sub_sg.
  now rewrite !lsg_substitution, !rsg_substitution.
Qed.

(* The eight displayed typing premises of a fibration. *)

Local Lemma eqc_substitution f a b :
  sub_ty f (eqc a b) = eqc (sub_cel f a) (sub_cel f b).
Proof. unfold eqc, sub_cel. cbn [hom_of term]. apply subst_eq_. Qed.

Local Lemma lift_comparison_substitution f v s E X p T g h phi a o l c j :
  sub_ty f (lift_ty v s E X p T g h phi 3 a o l c j) =
  lift_ty v s (sub f E) (sub f X) (sub f p) (sub f T) (sub f g) (sub f h) (sub f phi)
    3 (sub f a) (sub f o) (sub f l) (sub f c) (sub f j).
Proof.
  unfold lift_ty. cbn beta iota zeta.
  set (ah := thenm T E X a p). set (gh := thenm T E X g p).
  set (ah' := thenm (sub f T) (sub f E) (sub f X) (sub f a) (sub f p)).
  set (o_ := Cel (view (cellT s T X ah h))
    (arrow_in (gap_at s) (last_gap (view (maps [T] X))) ah h o)).
  set (o' := Cel (view (cellT s (sub f T) (sub f X) ah' (sub f h)))
    (arrow_in (gap_at s) (last_gap (view (maps [sub f T] (sub f X)))) ah' (sub f h) (sub f o))).
  assert (endpoint : sub_cel f o_ = o').
  { unfold o_, o', ah, ah'. now destruct s. }
  assert (endpoint_dim : dim (hom_of o_) = 1) by reflexivity.
  destruct v.
  - rewrite eqc_substitution, seqc_one_substitution
      by (exact endpoint_dim || apply postc_celv_dimension).
    rewrite postc_celv_substitution, endpoint, celv_substitution.
    unfold gh. now rewrite StructureSourceSubstitution.subst_thenm.
  - rewrite eqc_substitution, seqc_one_substitution
      by (exact endpoint_dim || apply celv_dimension).
    rewrite postc_celv_substitution, endpoint, celv_substitution.
    unfold gh. now rewrite StructureSourceSubstitution.subst_thenm.
Qed.

Lemma lift_ty_substitution f v s E X p T g h phi i a o l c j :
  sub_ty f (lift_ty v s E X p T g h phi i a o l c j) =
  lift_ty v s (sub f E) (sub f X) (sub f p) (sub f T) (sub f g) (sub f h) (sub f phi)
    i (sub f a) (sub f o) (sub f l) (sub f c) (sub f j).
Proof.
  destruct i as [|[|[|[|[|i]]]]].
  - reflexivity.
  - cbn [lift_ty]. now rewrite subst_eqT, StructureSourceSubstitution.subst_thenm.
  - destruct v; reflexivity.
  - apply lift_comparison_substitution.
  - apply cart1_substitution.
  - apply cart2_substitution.
Qed.

Lemma fib_ty_substitution f v s X E p i a o l c j :
  sub_ty f (fib_ty v s X E p i a o l c j) =
  fib_ty v s (sub f X) (sub f E) (sub f p) i (sub f a) (sub f o) (sub f l) (sub f c) (sub f j).
Proof.
  destruct i as [|[|i]]; [reflexivity|reflexivity|].
  cbn [fib_ty]. rewrite lift_ty_substitution.
  unfold comma. cbn [sub tr_tm]. fold sub_sg.
  now rewrite !comma_sig_substitution.
Qed.

Lemma fib_ty_at_substitution f v s X G i :
  length G = fib_size ->
  sub_ty f (fib_ty_at v s X G i) = fib_ty_at v s (sub f X) (sub_args f G) i.
Proof.
  intros width. unfold fib_ty_at.
  rewrite fib_ty_substitution, !SourceSubstitution.subst_part_of by (unfold fib_size in width; lia).
  reflexivity.
Qed.

Theorem families_ok_substitution Ω Δ f fs :
  Forall (fun F => length (data F) = fib_size) fs ->
  map (substitute_local_judgment Δ f) (families_ok Ω fs) =
  map Some (families_ok Δ (map (substitute_fibration f) fs)).
Proof.
  intros widths. induction widths as [|F fs width tail IH]; [reflexivity|].
  change (map (substitute_local_judgment Δ f) (families_ok Ω [F] ++ families_ok Ω fs) =
    map Some (families_ok Δ [substitute_fibration f F] ++ families_ok Δ (map (substitute_fibration f) fs))).
  rewrite !map_app, IH. f_equal.
  unfold families_ok. cbn [flat_map]. rewrite !app_nil_r, !map_map.
  apply map_ext. intros i.
  cbn [substitute_local_judgment substitute_fibration base variance its_side data].
  rewrite fib_ty_at_substitution by exact width.
  rewrite SourceSubstitution.subst_part_of by (unfold fib_size in width; lia). reflexivity.
Qed.
