(* Substitution through the source map of a structure-valued source. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Core Places Scope.
From CaTTExp.Facts Require Import SourceSubstitution Substitution FiniteSubstitution.
Import ListNotations.
Import SourceSubstitution.

Local Lemma sub_value_comp w f g v :
  (forall i, sub g (f i) = v i) -> sub_value g (sub_value f w) = sub_value v w.
Proof.
  pose proof (traverse_comp (fun f i => f i) (fun f i => f i) (fun f i => f i)
    up_sub up_sub up_sub (fun f g v => forall i, sub g (f i) = v i)
    (fun _ _ _ agree => agree) up_sub_comp) as (_ & _ & _ & _ & _ & values & _).
  exact (values w f g v).
Qed.

Lemma subst_weakened_signature f k P :
  sub_sg (up_sub k f) (wk_sg k P) = wk_sg k (sub_sg f P).
Proof.
  pose proof (SourceSubstitution.sub_wk_ambient k f (gen P 0)) as same. now injection same.
Qed.

Local Lemma ren_as_sub f t : ren f t = sub (fun i => var (f i)) t.
Proof. pose proof (ren_ty_as_sub f (maps [] t)) as same. now injection same. Qed.

Lemma subst_wk_in f k n C :
  sub_ty (up_sub (k + n) f) (ren_ty (wk_in k n) C) =
  ren_ty (wk_in k n) (sub_ty (up_sub k f) C).
Proof.
  rewrite !ren_ty_as_sub.
  transitivity (sub_ty (fun i => sub (up_sub (k + n) f) (var (wk_in k n i))) C).
  - apply sub_ty_comp. reflexivity.
  - symmetry. apply sub_ty_comp. intros i. rewrite <- ren_as_sub.
    change (ren (wk_in k n) (up_sub k f i) = up_sub (k + n) f (wk_in k n i)).
    unfold up_sub at 1. unfold wk_in at 2. unfold up_ren at 1.
    destruct (i <? k) eqn:before.
    + cbn [ren tr_tm]. unfold wk_in, up_ren, up_sub. rewrite before.
      apply Nat.ltb_lt in before.
      rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt i (k + n)) ltac:(lia)). reflexivity.
    + assert (position : k + (n + (i - k)) = k + n + (i - k)) by lia.
      rewrite position, SourceSubstitution.up_sub_shift.
      unfold wk. transitivity (ren (fun j => k + n + j) (f (i - k))).
      * apply ren_ren. intro j. unfold wk_in. rewrite shift_lookup. lia.
      * reflexivity.
Qed.

Local Lemma substituted_signature_last_two f d es e :
  exists rest,
    rev (entries (sub_sg f (Sg d (es ++ [e; carrier])))) =
    carrier :: sub_entry (up_sub 1 f) e :: rest.
Proof.
  induction es as [|x es [rest IH]].
  - exists []. reflexivity.
  - set (x' := sub_entry (up_sub (total entry_size (es ++ [e; carrier])) f) x).
    exists (rest ++ [x']).
    change (rev (entries (sub_sg f (Sg d ((x :: es) ++ [e; carrier])))) =
      carrier :: sub_entry (up_sub 1 f) e :: rest ++ [x']).
    change (rev (entries (sub_sg f (Sg d (es ++ [e; carrier])))) ++ [x'] =
      carrier :: sub_entry (up_sub 1 f) e :: rest ++ [x']).
    now rewrite IH.
Qed.

Lemma structure_source_substitution f Z P :
  over_core Z (entries P) ->
  val_source (sub_value f (structure Z P)) = sub f (val_source (structure Z P)).
Proof.
  destruct P as [d es]. cbn [entries]. unfold over_core.
  destruct (rev es) as [|e [|g tail]] eqn:ends; try contradiction; try (destruct e; contradiction).
  destruct e; try contradiction.
  intro core_P.
  assert (shape : es = rev tail ++ [g; carrier]).
  { rewrite <- (rev_involutive es), ends. cbn [rev]. now rewrite <- app_assoc. }
  destruct (substituted_signature_last_two f d (rev tail) g) as [tail' ends'].
  rewrite <- shape in ends'.
  change (val_source (structure (sub f Z) (sub_sg f (Sg d es))) =
    sub f (val_source (structure Z (Sg d es)))).
  cbn [val_source]; rewrite ends'; cbn [entries]; rewrite ends.
  destruct g as [|B| |A r| | | | | | |]; try contradiction; rewrite core_P;
    cbn [sub_entry tr_entry tr_ty nth_error]; fold sub;
    rewrite SourceSubstitution.sub_wk_ambient, !SourceSubstitution.unwk_wk; reflexivity.
Qed.

Local Lemma structure_source_substitution_after f g Z P :
  over_core Z (entries P) ->
  val_source (sub_value f (sub_value g (structure Z P))) =
  sub f (val_source (sub_value g (structure Z P))).
Proof.
  intros compatible.
  rewrite (sub_value_comp _ g f (compose_sub g f)) by reflexivity.
  rewrite !structure_source_substitution by exact compatible.
  symmetry. apply sub_tm_comp. reflexivity.
Qed.

Local Lemma structure_signature_instantiation f σ P :
  sub_sg f (sub_sg (at_ σ) P) =
  sub_sg (at_ (sub_args f σ)) (sub_sg (up_sub (length σ) f) P).
Proof.
  pose proof (SourceSubstitution.subst_instantiated_source f σ (gen P 0)) as same. now injection same.
Qed.

Local Lemma structure_shifted_signature f n m P :
  sub_sg (up_sub (n + m) f) (sub_sg (fun x => if x <? n then var (m + x) else var (x + m)) P) =
  sub_sg (fun x => if x <? n then var (m + x) else var (x + m)) (sub_sg (up_sub n f) P).
Proof.
  pose proof (SourceSubstitution.subst_source_body f n m (gen P 0)) as same. now injection same.
Qed.

Local Lemma subst_shifted_structure f n m Z P :
  sub_value (up_sub (n + m) f) (sub_value (fun x => if x <? n then var (m + x) else var (x + m)) (structure Z P)) =
  sub_value (fun x => if x <? n then var (m + x) else var (x + m)) (sub_value (up_sub n f) (structure Z P)).
Proof.
  change (structure (sub (up_sub (n + m) f) (sub (fun x => if x <? n then var (m + x) else var (x + m)) Z))
      (sub_sg (up_sub (n + m) f) (sub_sg (fun x => if x <? n then var (m + x) else var (x + m)) P)) =
    structure (sub (fun x => if x <? n then var (m + x) else var (x + m)) (sub (up_sub n f) Z))
      (sub_sg (fun x => if x <? n then var (m + x) else var (x + m)) (sub_sg (up_sub n f) P))).
  now rewrite SourceSubstitution.subst_source_body, structure_shifted_signature.
Qed.

Local Lemma subst_instantiated_structure f σ Z P :
  sub_value f (sub_value (at_ σ) (structure Z P)) =
  sub_value (at_ (sub_args f σ)) (sub_value (up_sub (length σ) f) (structure Z P)).
Proof.
  change (structure (sub f (Z[! σ])) (sub_sg f (sub_sg (at_ σ) P)) =
    structure ((sub (up_sub (length σ) f) Z)[! sub_args f σ])
      (sub_sg (at_ (sub_args f σ)) (sub_sg (up_sub (length σ) f) P))).
  now rewrite SourceSubstitution.subst_instantiated_source, structure_signature_instantiation.
Qed.

Local Lemma subst_thenm f X Y Z p q :
  sub f (thenm X Y Z p q) = thenm (sub f X) (sub f Y) (sub f Z) (sub f p) (sub f q).
Proof. reflexivity. Qed.

Local Lemma subst_cong_star f X Y q :
  sub f (cong_T star X Y q) = cong_T star (sub f X) (sub f Y) (sub f q).
Proof. reflexivity. Qed.

Lemma subst_args_app f xs ys : sub_args f (xs ++ ys) = sub_args f xs ++ sub_args f ys.
Proof. unfold sub_args. apply map_app. Qed.

Local Lemma subst_vs k f : sub_args (up_sub k f) (vs 0 k) = vs 0 k.
Proof.
  unfold vs, sub_args. rewrite map_map. apply map_ext_in. intros i inside.
  apply in_seq in inside as [_ inside]. change (i < k) in inside.
  change (up_sub k f i = var i). unfold up_sub. now rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt _ _) inside).
Qed.

Lemma subst_wk_args n f s :
  sub_args (up_sub n f) (map (wk n) s) = map (wk n) (sub_args f s).
Proof.
  unfold sub_args. rewrite !map_map. apply map_ext. intros t.
  apply SourceSubstitution.sub_wk_ambient.
Qed.

Local Lemma lower_weakened_signature a P :
  tr_sg (nat -> nat) (fun f n => var (f n)) up_ren (fun n => n - a) (wk_sg a P) = P.
Proof. pose proof (SourceSubstitution.unwk_wk a (gen P 0)) as same. now injection same. Qed.

Lemma lower_weakened_structure a Z P :
  tr_value (nat -> nat) (fun f n => var (f n)) up_ren (fun n => n - a)
    (structure (wk a Z) (wk_sg a P)) = structure Z P.
Proof.
  change (structure (unwk a (wk a Z))
    (tr_sg (nat -> nat) (fun f n => var (f n)) up_ren (fun n => n - a) (wk_sg a P)) = structure Z P).
  now rewrite SourceSubstitution.unwk_wk, lower_weakened_signature.
Qed.

Local Lemma subst_wkv_structure a n f Z P :
  sub_value (up_sub (a + n) f) (wkv a (structure Z P)) =
  wkv a (sub_value (up_sub n f) (structure Z P)).
Proof.
  pose proof (SourceSubstitution.sub_wk_across a n f (gen P 0)) as signature.
  pose proof (SourceSubstitution.sub_wk_across a n f Z) as base.
  change (structure (sub (up_sub (a + n) f) (wk a Z)) (sub_sg (up_sub (a + n) f) (wk_sg a P)) =
    structure (wk a (sub (up_sub n f) Z)) (wk_sg a (sub_sg (up_sub n f) P))).
  rewrite base. f_equal. now injection signature.
Qed.

Lemma up_sub_nested f k n i :
  up_sub k (up_sub n f) i = up_sub (k + n) f i.
Proof.
  unfold up_sub at 1 3.
  destruct (i <? k) eqn:below.
  - apply Nat.ltb_lt in below. now rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt i (k + n)) ltac:(lia)).
  - apply Nat.ltb_ge in below. unfold up_sub.
    destruct (i - k <? n) eqn:between.
    + apply Nat.ltb_lt in between. rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt i (k + n)) ltac:(lia)).
      change (var (k + (i - k)) = var i). f_equal. lia.
    + apply Nat.ltb_ge in between.
      rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_ge i (k + n)) ltac:(lia)).
      rewrite SourceSubstitution.wk_add. replace (i - k - n) with (i - (k + n)) by lia. reflexivity.
Qed.

Lemma sub_ty_agree_globally f g C :
  (forall i, f i = g i) -> sub_ty f C = sub_ty g C.
Proof.
  intros agree. rewrite <- (sub_ty_identity C var (fun _ => eq_refl)) at 1.
  now apply sub_ty_comp.
Qed.

Lemma subst_mor_con f P σ C p e :
  sub f (con (eMor P σ) C p e) =
  con (eMor (sub_sg f P) (sub_args f σ)) (sub_ty (up_sub (sg_size P + sg_mor P) f) C) (sub f p) (sub_args f e).
Proof. reflexivity. Qed.

Lemma subst_mor_conb f P σ C p :
  sub f (conb (eMor P σ) C p) =
  conb (eMor (sub_sg f P) (sub_args f σ)) (sub_ty (up_sub (sg_size P + sg_mor P) f) C) (sub f p).
Proof. reflexivity. Qed.

Local Lemma subst_family_con f P σ sources d F G C p e :
  let lifted := up_sub (sg_size P + sg_mor P) f in
  sub f (con (family_motive P σ sources d F G) C p e) =
  con (family_motive (sub_sg f P) (sub_args f σ) (sub_args lifted sources) d
    (sub_motive_value lifted F) (sub_motive_value lifted G))
    (sub_ty lifted C) (sub f p) (sub_args f e).
Proof. reflexivity. Qed.

Local Lemma subst_motive_direct f w :
  sub_motive_value f (motive_direct w) = motive_direct (sub_value f w).
Proof. reflexivity. Qed.

Local Lemma subst_motive_after f w t :
  sub_motive_value f (motive_after w t) = motive_after (sub_value f w) (sub f t).
Proof. reflexivity. Qed.

Local Lemma subst_wk_value_ambient f k w :
  sub_value (up_sub k f) (wk_value k w) = wk_value k (sub_value f w).
Proof.
  unfold wk_value. rewrite !ren_value_as_sub.
  transitivity (sub_value (fun i => wk k (f i)) w).
  - apply sub_value_comp, SourceSubstitution.up_sub_shift.
  - symmetry. apply sub_value_comp. intro i. symmetry. apply SourceSubstitution.wk_as_sub.
Qed.

Local Lemma subst_pt_con f b g A u C p e :
  sub f (con (ePt b g A u) C p e) =
  con (ePt b g (sub_ty f A) (sub f u)) (sub_ty (up_sub 2 f) C) (sub f p) (sub_args f e).
Proof. reflexivity. Qed.

Local Lemma subst_star_eq f X Y :
  sub_ty f (eqT star X Y) = eqT star (sub f X) (sub f Y).
Proof. reflexivity. Qed.

Local Lemma subst_id_ob f Y : sub f (id_ob Y) = id_ob (sub f Y).
Proof. reflexivity. Qed.

Local Lemma wk_in_zero k C : ren_ty (wk_in k 0) C = C.
Proof.
  rewrite ren_ty_as_sub. apply sub_ty_identity. intro i. unfold wk_in, up_ren.
  destruct (i <? k) eqn:test; [reflexivity|]. apply Nat.ltb_ge in test. f_equal. lia.
Qed.

Local Lemma wk_sg_zero P : wk_sg 0 P = P.
Proof. pose proof (SourceSubstitution.wk_zero (gen P 0)) as same. now injection same. Qed.

Local Lemma shifted_morphism_source_substitution f Q σ C Y n args :
  let K := sg_size Q + sg_mor Q in
  sub (up_sub n f)
    (con (eMor (wk_sg n Q) (map (wk n) σ))
      (ren_ty (wk_in K n) C) (id_ob (wk n Y)) args) =
  con (eMor (wk_sg n (sub_sg f Q)) (map (wk n) (sub_args f σ)))
    (ren_ty (wk_in K n) (sub_ty (up_sub K f) C)) (id_ob (wk n (sub f Y)))
    (sub_args (up_sub n f) args).
Proof.
  intro K. rewrite subst_mor_con, subst_weakened_signature, subst_wk_args, subst_id_ob,
    SourceSubstitution.sub_wk_ambient.
  pose proof (tel_size_tr (fun f i => var (f i)) up_ren (Nat.add n) (eMor Q σ)) as width.
  change (sg_size (wk_sg n Q) + sg_mor (wk_sg n Q) = K) in width.
  rewrite width.
  replace (sub_ty (up_sub K (up_sub n f)) (ren_ty (wk_in K n) C))
    with (sub_ty (up_sub (K + n) f) (ren_ty (wk_in K n) C)).
  - now rewrite subst_wk_in.
  - symmetry. apply sub_ty_agree_globally. apply up_sub_nested.
Qed.

Local Lemma initial_morphism_source_substitution f Q σ C Y args :
  let K := sg_size Q + sg_mor Q in
  sub f (con (eMor (wk_sg 0 Q) (map (wk 0) σ)) (ren_ty (wk_in K 0) C) (id_ob (wk 0 Y)) args) =
  con (eMor (wk_sg 0 (sub_sg f Q)) (map (wk 0) (sub_args f σ)))
    (ren_ty (wk_in K 0) (sub_ty (up_sub K f) C)) (id_ob (wk 0 (sub f Y))) (sub_args f args).
Proof.
  intro K. rewrite !wk_sg_zero, !wk_in_zero, !SourceSubstitution.wk_zero.
  assert (each : forall s, map (wk 0) s = s).
  { induction s as [|x xs IH]; [reflexivity|]. cbn [map]. now rewrite SourceSubstitution.wk_zero, IH. }
  rewrite !each, subst_mor_con, subst_id_ob. reflexivity.
Qed.

Definition first_self_component_substitutes (self : tm -> tm -> tm -> tm * tm) f W Y q : Prop :=
  sub f (fst (self W Y q)) = fst (self (sub f W) (sub f Y) (sub f q)).

Theorem structure_source_map_substitution_with_self self f d es σ τ h ones m Z P :
  over_core Z (entries P) ->
  length σ = total entry_size es ->
  length τ = total entry_size es ->
  let a := total entry_size (firstn (length es - m) es) in
  let wσ := sub_value (at_ (skipn a σ)) (structure Z P) in
  first_self_component_substitutes self f (val_total wσ) (val_source wσ) (val_map wσ) ->
  let w := wkv a (structure Z P) in
  source_map self d (entries (sub_sg f (Sg d es)))
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones)
    (of_value (sub_value (up_sub (total entry_size es) f) w) (Some m)) =
  option_map (sub_source_result f) (source_map self d es σ τ h ones (of_value w (Some m))).
Proof.
  intros core_P types types_target a wσ self_sub w.
  unfold first_self_component_substitutes, wσ in self_sub.
  set (k := length es - m).
  set (b := total mor_size (firstn k es)).
  set (es0 := skipn k es).
  pose proof (SourceSubstitution.total_split entry_size k es) as count.
  change (a + total entry_size es0 = total entry_size es) in count.
  unfold w. rewrite <- count, subst_wkv_structure.
  set (Z' := sub (up_sub (total entry_size es0) f) Z).
  set (P' := sub_sg (up_sub (total entry_size es0) f) P).
  change (source_map self d (entries (sub_sg f (Sg d es))) (sub_args f σ) (sub_args f τ)
    (sub_args f h) (sub_args f ones) (of_value (structure (wk a Z') (wk_sg a P')) (Some m)) =
    option_map (sub_source_result f) (source_map self d es σ τ h ones
      (of_value (structure (wk a Z) (wk_sg a P)) (Some m)))).
  unfold source_map. cbn beta iota zeta.
  rewrite SourceSubstitution.substituted_signature_length.
  fold k.
  rewrite SourceSubstitution.skipn_substituted_signature.
  rewrite (SourceSubstitution.firstn_substituted_signature_measure _ _ _ _ entry_size) by
    (intros; apply entry_size_tr).
  rewrite (SourceSubstitution.firstn_substituted_signature_measure _ _ _ _ mor_size) by
    (intros; apply mor_size_tr).
  fold a b es0.
  change (total entry_size (firstn k es)) with a.
  rewrite (lower_weakened_structure a Z P), (lower_weakened_structure a Z' P').
  rewrite !SourceSubstitution.skipn_sub_args.
  change (skipn k es) with es0.
  set (Q := Sg d es0).
  change (Sg d (entries (sub_sg f Q))) with (sub_sg f Q).
  pose proof (SourceSubstitution.substituted_signature_entry_size f Q) as sub_n.
  pose proof (SourceSubstitution.substituted_signature_mor_size f Q) as sub_l.
  unfold sg_size in sub_n. unfold sg_mor in sub_l.
  rewrite sub_n, sub_l.
  set (σ0 := skipn a σ).
  set (τ0 := skipn a τ).
  set (h0 := skipn b h).
  set (ones0 := skipn b ones).
  set (n := total entry_size es0).
  set (l := total mor_size es0).
  set (K := n + l).
  assert (sizeσ : length σ0 = n).
  { unfold σ0, n. rewrite length_skipn, types, <- count. lia. }
  assert (sizeτ : length τ0 = n).
  { unfold τ0, n. rewrite length_skipn, types_target, <- count. lia. }
  set (v := structure Z P).
  set (v' := structure Z' P').
  assert (inst : forall args, length args = n ->
    sub_value (at_ (sub_args f args)) v' = sub_value f (sub_value (at_ args) v)).
  { intros args size. symmetry. unfold v, v', Z', P', n in *.
    pose proof (subst_instantiated_structure f args Z P) as same. now rewrite size in same. }
  set (g := fun x => if x <? n then var (l + x) else var (x + l)).
  assert (gen_v : sub_value g v' = sub_value (up_sub K f) (sub_value g v)).
  { symmetry. unfold g, v, v', Z', P', K, n, l.
    exact (subst_shifted_structure f _ _ Z P). }
  cbn [option_map sub_source_result].
  change (total entry_size (entries Q)) with n.
  change (total mor_size (entries Q)) with l.
  change (n + l) with K.
  change (fun x => if x <? n then var (l + x) else var (x + l)) with g.
  rewrite (inst σ0 sizeσ), (inst τ0 sizeτ), gen_v.
  assert (projection_source : forall g0 f0,
    val_source (sub_value f0 (sub_value g0 v)) = sub f0 (val_source (sub_value g0 v))).
  { intros. apply structure_source_substitution_after, core_P. }
  assert (projection_total : forall g0 f0,
    val_total (sub_value f0 (sub_value g0 v)) = sub f0 (val_total (sub_value g0 v))) by reflexivity.
  assert (projection_map : forall g0 f0,
    val_map (sub_value f0 (sub_value g0 v)) = sub f0 (val_map (sub_value g0 v))) by reflexivity.
  rewrite !projection_source, !projection_total, !projection_map.
  set (W := val_total (sub_value (at_ σ0) v)).
  set (Y := val_source (sub_value (at_ σ0) v)).
  set (p := val_map (sub_value (at_ σ0) v)).
  set (Wτ := val_total (sub_value (at_ τ0) v)).
  set (Yτ := val_source (sub_value (at_ τ0) v)).
  set (pτ := val_map (sub_value (at_ τ0) v)).
  set (Wg := val_total (sub_value g v)).
  set (Yg := val_source (sub_value g v)).
  set (pg := val_map (sub_value g v)).
  assert (weaken_source : forall g0,
    val_source (wk_value K (sub_value g0 v)) = wk K (val_source (sub_value g0 v))).
  { intro g0. unfold wk_value. rewrite ren_value_as_sub, projection_source, <- SourceSubstitution.wk_as_sub.
    reflexivity. }
  assert (weaken_source_after : forall g0 f0,
    val_source (wk_value K (sub_value f0 (sub_value g0 v))) =
    wk K (val_source (sub_value f0 (sub_value g0 v)))).
  { intros. rewrite (sub_value_comp _ g0 f0 (compose_sub g0 f0)) by reflexivity. apply weaken_source. }
  assert (weaken_total : forall g0,
    val_total (wk_value K (sub_value g0 v)) = wk K (val_total (sub_value g0 v))) by reflexivity.
  assert (weaken_total_after : forall g0 f0,
    val_total (wk_value K (sub_value f0 (sub_value g0 v))) =
    wk K (val_total (sub_value f0 (sub_value g0 v)))) by reflexivity.
  rewrite !weaken_source_after, !weaken_source, !projection_source, !weaken_total_after,
    !weaken_total, !projection_total.
  fold W Y.
  set (CS := maps [wk K Y] Yg).
  assert (CS_sub : sub_ty (up_sub K f) CS = maps [wk K (sub f Y)] (sub (up_sub K f) Yg)).
  { unfold CS. change (maps [sub (up_sub K f) (wk K Y)] (sub (up_sub K f) Yg) = maps [wk K (sub f Y)] (sub (up_sub K f) Yg)).
    now rewrite SourceSubstitution.sub_wk_ambient. }
  rewrite <- CS_sub.
  rewrite subst_thenm, subst_cong_star, !SourceSubstitution.subst_pull_part.
  rewrite !initial_morphism_source_substitution, !subst_args_app.
  rewrite subst_family_con, subst_pt_con.
  rewrite subst_motive_direct, subst_motive_after.
  cbn [sub_args map]. fold sub sub_value.
  rewrite subst_mor_conb, initial_morphism_source_substitution.
  change (sg_size Q + sg_mor Q) with K.
  rewrite !subst_star_eq.
  unfold pull. rewrite !SourceSubstitution.subst_pull_part.
  rewrite !shifted_morphism_source_substitution, subst_wk_value_ambient.
  change (sub f (fst (self W Y p)) = fst (self (sub f W) (sub f Y) (sub f p))) in self_sub.
  rewrite !SourceSubstitution.sub_wk_ambient, !subst_vs, !subst_id_ob, self_sub.
  rewrite !subst_args_app. cbn [sub_args map].
  reflexivity.
Qed.
