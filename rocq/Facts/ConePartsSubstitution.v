(* Substitution of the separate fields of a cone_part. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Cones.
From CaTTExp.Facts Require Import ConeSubstitution SourceSubstitution StructureSourceSubstitution Substitution.
Import ListNotations.

Local Lemma skipn_after_app {A} (xs : list A) y ys : skipn (S (length xs)) (xs ++ y :: ys) = ys.
Proof. induction xs; cbn; auto. Qed.

Local Lemma nth_app_at {A} (xs : list A) y ys d : nth (length xs) (xs ++ y :: ys) d = y.
Proof. induction xs; cbn; auto. Qed.

Local Lemma last_app_nonempty {A} (xs ys : list A) d :
  ys <> [] -> last (xs ++ ys) d = last ys d.
Proof.
  intros more. induction xs as [|x xs IH]; [reflexivity|].
  assert (nonempty : xs ++ ys <> []).
  { intro empty. apply app_eq_nil in empty as [_ bad]. contradiction. }
  cbn [app].
  destruct (xs ++ ys) as [|y rest]; [contradiction|]. exact IH.
Qed.

Lemma part_at_from_suffix d later arguments e tail x σ :
  length arguments = length later ->
  part_at (Sg d (later ++ e :: tail)) (arguments ++ x :: σ) (length tail) =
  part_at (Sg d (e :: tail)) (x :: σ) (length tail).
Proof.
  intros same. unfold part_at. cbn [entries length].
  rewrite length_app. cbn [length].
  replace (length later + S (length tail) - length tail) with (S (length later)) by lia.
  replace (S (length tail) - length tail) with 1 by lia.
  cbn [Nat.sub]. rewrite !Nat.sub_0_r.
  rewrite nth_app_at, <- same.
  rewrite (nth_app_at arguments x σ (var 0)).
  rewrite same.
  rewrite (skipn_after_app later e tail), <- same.
  rewrite (skipn_after_app arguments x σ).
  rewrite last_app_nonempty by discriminate.
  reflexivity.
Qed.

Record cone_part_substituted (f : nat -> tm) (D D' : cone_part) : Prop := {
  carried_substitution : forall args, sub f (carried_ D args) = carried_ D' (sub_args f args);
  drop_substitution : forall args, sub f (drop_ D args) = drop_ D' (sub_args f args);
  drop_value_substitution : sub f (drop_val D) = drop_val D';
  drop_one_substitution : sub f (drop_one D) = drop_one D';
  carried_one_substitution : sub f (carried_one D) = carried_one D';
  cone_part_type_substitution : sub_hom f (type_ D) = type_ D'
}.

Local Lemma last_sub_args f xs :
  xs <> [] -> last (sub_args f xs) (var 0) = sub f (last xs (var 0)).
Proof.
  unfold sub_args. apply ConeSubstitution.map_last_nonempty.
Qed.

Local Lemma subst_carried_under_morphism f P σ C p :
  let K := sg_size P + sg_mor P in
  sub (up_sub K f)
    (con (eMor (wk_sg K P) (map (wk K) σ)) (ren_ty (wk_in K K) C) (wk K p) (vs 0 K)) =
  con (eMor (wk_sg K (sub_sg f P)) (map (wk K) (sub_args f σ)))
    (ren_ty (wk_in K K) (sub_ty (up_sub K f) C)) (wk K (sub f p)) (vs 0 K).
Proof.
  intro K. rewrite StructureSourceSubstitution.subst_mor_con, subst_weakened_signature,
    subst_wk_args, sub_wk_ambient.
  pose proof (tel_size_tr (fun f i => var (f i)) up_ren (Nat.add K) (eMor P σ)) as width.
  change (sg_size (wk_sg K P) + sg_mor (wk_sg K P) = K) in width.
  rewrite width, ConeSubstitution.subst_vs_local by lia.
  replace (sub_ty (up_sub K (up_sub K f)) (ren_ty (wk_in K K) C))
    with (sub_ty (up_sub (K + K) f) (ren_ty (wk_in K K) C)).
  - now rewrite subst_wk_in.
  - symmetry. apply sub_ty_agree_globally. apply up_sub_nested.
Qed.

Lemma part_at_head_substitution f d later A Z x σ :
  carrier_cone (later ++ [carrier]) ->
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length (faces (view A)) <= 1 ->
  gap_of (view A) <= 1 ->
  length σ = S (total entry_size later) ->
  let es := later ++ [carrier] in
  let P := Sg d (field A [Some 1] :: es) in
  cone_part_substituted f (part_at P (x :: σ) (length es))
    (part_at (sub_sg f P) (sub_args f (x :: σ)) (length es)).
Proof.
  intros cone source dim_A gap_A σlen es P.
  assert (σnonempty : σ <> []) by (intros ->; discriminate σlen).
  set (es' := entries (sub_sg f (Sg d es))).
  assert (len' : length es' = length es) by (unfold es'; apply substituted_signature_length).
  assert (σsize : length σ = total entry_size es).
  { unfold es. rewrite ConeSubstitution.carrier_signature_width. cbn [entry_size]. lia. }
  assert (oneslen : length (cone_ones es σ) = S (total mor_size later)).
  { rewrite cone_ones_length by assumption. unfold es.
    rewrite ConeSubstitution.carrier_signature_width. cbn [mor_size]. lia. }
  assert (size' : total entry_size es' = total entry_size es).
  { unfold es'. exact (substituted_signature_entry_size f (Sg d es)). }
  assert (mor_size' : total mor_size es' = total mor_size es).
  { unfold es'. exact (substituted_signature_mor_size f (Sg d es)). }
  set (A' := sub_ty (up_sub (total entry_size es) f) A).
  change (cone_part_substituted f (part_at (Sg d (field A [Some 1] :: es)) (x :: σ) (length es))
    (part_at (Sg d (field A' [Some 1] :: es')) (sub f x :: sub_args f σ) (length es))).
  unfold part_at. cbn [entries length]. rewrite len'.
  replace (S (length es) - length es) with 1 by lia.
  cbn [Nat.sub nth skipn].
  change (last (x :: σ) (var 0)) with (last ([x] ++ σ) (var 0)).
  change (last (sub f x :: sub_args f σ) (var 0)) with (last ([sub f x] ++ sub_args f σ) (var 0)).
  rewrite !last_app_nonempty by (try assumption; unfold sub_args; now destruct σ).
  rewrite last_sub_args by exact σnonempty.
  rewrite size', mor_size'.
  assert (inst : A'[^ sub_args f σ] = sub_ty f (A[^ σ])).
  { unfold A'. symmetry. pose proof (subst_instantiated_type f σ A) as same. now rewrite σsize in same. }
  set (H := last_gap (view (A[^ σ]))).
  assert (H' : last_gap (view (A'[^ sub_args f σ])) = sub_hom f H).
  { unfold H. rewrite inst, ConeSubstitution.view_substitution. apply ConeSubstitution.last_gap_substitution. }
  assert (Y' : output (view (A'[^ sub_args f σ])) = sub f (output (view (A[^ σ])))).
  { rewrite inst, ConeSubstitution.view_substitution.
    assert (base : base_of (view (A[^ σ])) = Some (sub_args (at_ σ) [var (total entry_size later)], Z[! σ])).
    { unfold sub_ty. fold (sub_ty (at_ σ)).
      rewrite ConeSubstitution.view_substitution. unfold sub_hom. cbn [base_of]. now rewrite source. }
    unfold output, sub_hom. cbn [base_of]. rewrite base. reflexivity. }
  rewrite H', Y'.
  pose proof (gen_C_from_carrier_substitution no_self f Last later A Z σ (cone_ones es σ)
    source dim_A gap_A σlen) as type_sub.
  pose proof (point_of_from_carrier_substitution no_self f Last later A Z σ (cone_ones es σ) x
    source dim_A gap_A σlen oneslen) as point_sub.
  pose proof (cone_ones_substitution f d es σ cone σsize) as ones_sub.
  cbn zeta in type_sub, point_sub.
  fold es in type_sub, point_sub. fold A' in type_sub, point_sub.
  change (sub_args f (cone_ones es σ) = cone_ones es' (sub_args f σ)) in ones_sub.
  rewrite <- ones_sub.
  change (entries (sub_sg f (Sg Last es))) with es' in type_sub, point_sub.
  rewrite <- type_sub, <- point_sub.
  change (Sg Last es') with (sub_sg f (Sg Last es)).
  set (Q := Sg Last es).
  set (K := total entry_size es + total mor_size es).
  set (pt := point_of no_self Last es (atom_of A [Some 1]) σ (cone_ones es σ) x).
  set (C := gen_C no_self Last es (atom_of A [Some 1]) σ (cone_ones es σ)).
  set (Y := output (view (A[^ σ]))).
  set (W := last σ (var 0)).
  set (q := con (eMor Q σ) C pt).
  set (q' := con (eMor (sub_sg f Q) (sub_args f σ)) (sub_ty (up_sub K f) C) (sub f pt)).
  assert (carried_q : forall args, sub f (q args) = q' (sub_args f args)).
  { intro args. exact (StructureSourceSubstitution.subst_mor_con f Q σ C pt args). }
  assert (unit_q : sub f (conb (eMor Q σ) C pt) =
    conb (eMor (sub_sg f Q) (sub_args f σ)) (sub_ty (up_sub K f) C) (sub f pt))
    by exact (StructureSourceSubstitution.subst_mor_conb f Q σ C pt).
  set (body := eqT (maps [wk K W] (wk K Y))
    (con (eMor (wk_sg K Q) (map (wk K) σ)) (ren_ty (wk_in K K) C) (wk K pt) (vs 0 K)) (wk K x)).
  assert (body_sub :
    sub_ty (up_sub K f) body =
    eqT (maps [wk K (sub f W)] (wk K (sub f Y)))
      (con (eMor (wk_sg K (sub_sg f Q)) (map (wk K) (sub_args f σ)))
        (ren_ty (wk_in K K) (sub_ty (up_sub K f) C)) (wk K (sub f pt)) (vs 0 K))
      (wk K (sub f x))).
  { unfold body. rewrite subst_eqT.
    assert (map_sub : sub_ty (up_sub K f) (maps [wk K W] (wk K Y)) =
      maps [sub (up_sub K f) (wk K W)] (sub (up_sub K f) (wk K Y))) by reflexivity.
    rewrite map_sub, !sub_wk_ambient.
    apply f_equal2; [|reflexivity].
    exact (subst_carried_under_morphism f Q σ C pt). }
  set (dp := glue H [q (cone_ones es σ ++ σ); pt; x]
    [(0, 1, conb (eMor Q σ) C pt); (1, 2, unit_l W Y x)] 0 2).
  set (dp' := glue (sub_hom f H) [q' (sub_args f (cone_ones es σ) ++ sub_args f σ); sub f pt; sub f x]
    [(0, 1, conb (eMor (sub_sg f Q) (sub_args f σ)) (sub_ty (up_sub K f) C) (sub f pt));
     (1, 2, unit_l (sub f W) (sub f Y) (sub f x))] 0 2).
  assert (dp_sub : sub f dp = dp').
  { unfold dp, dp'. rewrite subst_glue. cbn [sub_args map].
    rewrite carried_q, unit_q, StructureSourceSubstitution.subst_args_app. reflexivity. }
  constructor; cbn [carried_ drop_ drop_val drop_one carried_one type_].
  - exact carried_q.
  - intros args. rewrite StructureSourceSubstitution.subst_mor_con.
    change (sg_size Q + sg_mor Q) with K. now rewrite body_sub, dp_sub.
  - exact dp_sub.
  - rewrite StructureSourceSubstitution.subst_mor_conb.
    change (sg_size Q + sg_mor Q) with K. now rewrite body_sub, dp_sub.
  - exact unit_q.
  - reflexivity.
Qed.

Local Lemma skipn_at_app {A} (xs ys : list A) : skipn (length xs) (xs ++ ys) = ys.
Proof. now rewrite skipn_app, skipn_all, Nat.sub_diag. Qed.

Lemma part_at_selected_substitution f d newer arguments later A Z x σ :
  length arguments = length newer ->
  carrier_cone (later ++ [carrier]) ->
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length (faces (view A)) <= 1 ->
  gap_of (view A) <= 1 ->
  length σ = S (total entry_size later) ->
  let es := later ++ [carrier] in
  let P := Sg d (newer ++ field A [Some 1] :: es) in
  cone_part_substituted f (part_at P (arguments ++ x :: σ) (length es))
    (part_at (sub_sg f P) (sub_args f (arguments ++ x :: σ)) (length es)).
Proof.
  intros argslen cone source dim_A gap_A σlen es P.
  assert (shape : exists newer',
    length newer' = length newer /\
    sub_sg f P = Sg d (newer' ++ field (sub_ty (up_sub (total entry_size es) f) A) [Some 1] ::
      entries (sub_sg f (Sg d es)))).
  { set (newer' := firstn (length newer) (entries (sub_sg f P))). exists newer'.
    split.
    - unfold newer', P. rewrite length_firstn, substituted_signature_length, length_app. lia.
    - assert (split : entries (sub_sg f P) =
        newer' ++ field (sub_ty (up_sub (total entry_size es) f) A) [Some 1] :: entries (sub_sg f (Sg d es))).
      { unfold newer'. rewrite <- (firstn_skipn (length newer) (entries (sub_sg f P))) at 1.
        f_equal. unfold P. rewrite skipn_substituted_signature, skipn_at_app. reflexivity. }
      now rewrite <- split. }
  destruct shape as (newer' & newerlen & split).
  unfold P at 1. rewrite part_at_from_suffix by exact argslen.
  rewrite split, StructureSourceSubstitution.subst_args_app.
  change (sub_args f (x :: σ)) with (sub f x :: sub_args f σ).
  replace (length es) with (length (entries (sub_sg f (Sg d es)))) at 2
    by apply substituted_signature_length.
  rewrite part_at_from_suffix by (unfold sub_args; now rewrite length_map, argslen, newerlen).
  rewrite substituted_signature_length.
  exact (part_at_head_substitution f d later A Z x σ cone source dim_A gap_A σlen).
Qed.

Lemma part_at_selected_has_map d newer arguments later A Z x σ :
  length arguments = length newer ->
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  let es := later ++ [carrier] in
  let P := Sg d (newer ++ field A [Some 1] :: es) in
  base_of (type_ (part_at P (arguments ++ x :: σ) (length es))) <> None.
Proof.
  intros argslen source es P.
  unfold P. rewrite part_at_from_suffix by exact argslen.
  unfold part_at. cbn [entries length].
  replace (S (length es) - length es) with 1 by lia.
  cbn [Nat.sub nth skipn type_].
  unfold last_gap.
  destruct (faces (view (A[^ σ]))); cbn [set_gap base_of];
    change (base_of (view (sub_ty (at_ σ) A)) <> None);
    rewrite ConeSubstitution.view_substitution; unfold sub_hom; cbn [base_of]; rewrite source; discriminate.
Qed.

Lemma cone_beta_selected_substitution f d newer arguments later A Z x σ :
  length arguments = length newer ->
  carrier_cone (later ++ [carrier]) ->
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length (faces (view A)) <= 1 ->
  gap_of (view A) <= 1 ->
  length σ = S (total entry_size later) ->
  let es := later ++ [carrier] in
  let P := Sg d (newer ++ field A [Some 1] :: es) in
  let s := arguments ++ x :: σ in
  sub f (cone_beta P s (length es)) =
  cone_beta (sub_sg f P) (sub_args f s) (length es).
Proof.
  intros argslen cone source dim_A gap_A σlen es P s.
  pose proof (part_at_selected_substitution f d newer arguments later A Z x σ
    argslen cone source dim_A gap_A σlen) as parts.
  cbn zeta in parts. fold es P s in parts.
  destruct parts as [carried drop dp d1 c1 shape].
  pose proof (part_at_selected_has_map d newer arguments later A Z x σ argslen source) as mapped.
  cbn zeta in mapped. fold es P s in mapped.
  set (D := part_at P s (length es)) in *.
  set (D' := part_at (sub_sg f P) (sub_args f s) (length es)) in *.
  unfold cone_beta. fold D D'.
  assert (output_sub : output (type_ D') = sub f (output (type_ D))).
  { rewrite <- shape. unfold output, sub_hom. cbn [base_of].
    destruct (base_of (type_ D)) as [[Xs Y]|]; [reflexivity|contradiction]. }
  assert (len : length (entries P) - length es - 1 = length newer).
  { unfold P. cbn [entries]. rewrite length_app. cbn [length]. lia. }
  assert (len' : length (entries (sub_sg f P)) - length es - 1 = length newer).
  { unfold P at 1. now rewrite substituted_signature_length. }
  rewrite len, len'.
  unfold s in *. rewrite <- argslen.
  rewrite nth_app_at.
  rewrite (StructureSourceSubstitution.subst_args_app f arguments (x :: σ)).
  change (sub_args f (x :: σ)) with (sub f x :: sub_args f σ).
  rewrite <- (length_map (sub f) arguments).
  rewrite nth_app_at.
  fold s.
  replace (sub_args f arguments ++ sub f x :: sub_args f σ) with (sub_args f s)
    by (unfold s; now rewrite StructureSourceSubstitution.subst_args_app).
  assert (snonempty : s <> []) by (unfold s; intros empty; apply app_eq_nil in empty as [_ bad]; discriminate).
  rewrite (last_sub_args f s snonempty).
  fold D D'. rewrite output_sub.
  set (ns := rev (seq 0 (length es))).
  assert (args_sub : sub_args f (map (lft P s) ns ++ map (gen P) ns) =
    map (lft (sub_sg f P) (sub_args f s)) ns ++ map (gen (sub_sg f P)) ns).
  { unfold sub_args. rewrite map_app, !map_map. reflexivity. }
  rewrite subst_glue. cbn [sub_args map].
  rewrite carried, drop, args_sub, shape. reflexivity.
Qed.
