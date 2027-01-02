(* Identify the inverse type on a restricted evaluation with its boundary observation. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsolutePositiveDelta AbsolutePositiveDiagonalComparison
  ContractionReflexivityTyping DirectedCellModel DirectedLevelPost PlanarPostcompositionTyping ReflexivityEquality RestrictedGroupoidTransport
  ResultTypeFormation SimultaneousWhiskDiskResultShape SimultaneousWhiskDiskSyntax VerticalGroupoidDatum.
Import ListNotations.

Local Lemma inverse1_from_last_face g H l r z :
  inverse1 g (Cel (with_face H To l r) z) = eq_ (set_gap g H) l r.
Proof.
  unfold inverse1. cbn [hom_of]. unfold dim,upto,src,tgt.
  cbn [faces gap_of base_of with_face]. rewrite length_app.
  replace (length (faces H) + length [(To,l,r)] - 1) with (length (faces H)) by (cbn; lia).
  rewrite firstn_app,firstn_all,Nat.sub_diag,app_nil_r.
  rewrite app_nth2,Nat.sub_diag by lia. reflexivity.
Qed.

Local Lemma directed_level_view_pre g k W X ends U q t :
  pre U q (Cel (view (level_ty g k W X ends)) t) =
  pre U q (Cel (directed_level_hom g k W X ends) t).
Proof.
  destruct k as [|k]; [reflexivity|].
  rewrite AbsolutePositiveDelta.directed_level_hom,positive_view_ty_of; [reflexivity|].
  unfold dim. cbn [faces]. rewrite length_map,length_seq. lia.
Qed.

Lemma restricted_groupoid_inverse_boundary g k X W q :
  g <= 1 ->
  let U := cell_object g (S k) X in let pair := ends g (S k) X in
  let H := view (level_ty g k U X pair) in
  let left := pre W q (Cel H (fst (pair k))) in
  let right := pre W q (Cel H (snd (pair k))) in
  fst (restricted_groupoid_datum g k X W q) =
  cell Eq g (ty_of (hom_of left)) (term left) (term right).
Proof.
  intros gap U pair H left right.
  unfold left,right,H. rewrite !directed_level_view_pre.
  set (D := directed_level_hom g k U X pair).
  set (ps := [Some ([W],q)]).
  assert (outer : hom_of (ev g (S k) X) = with_face D To (fst (pair k)) (snd (pair k))).
  { rewrite VerticalGroupoidDatum.vertical_ev_shape,DirectedLevelPost.directed_level_hom_snoc.
    reflexivity. }
  assert (whole : hom_of (restricted_evaluation g k X W q) =
    whisk_result_hom ps (with_face D To (fst (pair k)) (snd (pair k)))).
  { unfold restricted_evaluation,pre. fold ps.
    destruct (ev g (S k) X) as [h t]. cbn [hom_of] in outer. rewrite outer.
    unfold D,directed_level_hom,with_face. cbn [base_of gap_of faces]. now rewrite whisk_disk_exact. }
  assert (gap_eq : whisk_result_gap ps D = g).
  { destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
  unfold restricted_groupoid_datum. cbn [fst].
  destruct (restricted_evaluation g k X W q) as [h t].
  cbn [hom_of] in whole.
  rewrite whole,whisk_result_hom_snoc,gap_eq,inverse1_from_last_face.
  unfold eq_. change (set_gap g (set_gap g (whisk_result_hom ps D))) with (set_gap g (whisk_result_hom ps D)).
  change (gap_of (set_gap g (whisk_result_hom ps D))) with g.
  assert (same : ty_of (set_gap g (whisk_result_hom ps D)) = ty_of (whisk_result_hom ps D)).
  { rewrite <- gap_eq. exact (SimultaneousWhiskDiskSyntax.whisk_result_set_gap ps D). }
  rewrite same.
  assert (lower_eq : hom_of (pre W q (Cel D (fst (pair k)))) = whisk_result_hom ps D).
  { unfold pre. fold ps. unfold D,directed_level_hom. rewrite whisk_disk_exact by reflexivity.
    reflexivity. }
  rewrite lower_eq.
  reflexivity.
Qed.
