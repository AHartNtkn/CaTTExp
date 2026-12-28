From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp.FreeStructure Require Import GraySupport GraySupportFacts StrictCell StrictCut StrictTensorRows StrictRowAttachment.
Import ListNotations.

Local Lemma filter_none {A} (test : A -> bool) xs :
  (forall x, In x xs -> test x = false) -> filter test xs = [].
Proof.
  intros h. induction xs as [|x xs IH]; [reflexivity|].
  cbn [filter]. rewrite (h x (or_introl eq_refl)). apply IH. firstorder.
Qed.

Local Lemma filter_all {A} (test : A -> bool) xs :
  (forall x, In x xs -> test x = true) -> filter test xs = xs.
Proof.
  intros h. induction xs as [|x xs IH]; [reflexivity|].
  cbn [filter]. rewrite (h x (or_introl eq_refl)). f_equal. apply IH. firstorder.
Qed.

Local Lemma filter_twice {A} (f g : A -> bool) xs :
  filter f (filter g xs) = filter (fun a => g a && f a) xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [filter]. destruct (g x); cbn [filter andb]; [destruct (f x)|]; now rewrite IH.
Qed.

Definition selected_cells cs sign k :=
  filter (fun c => Nat.eqb (hom_dim c) k && negb (existsb (hits_face k sign c) cs)) cs.
Definition selected_levels cs sign k := map level (selected_cells cs sign k).

Lemma piece_selected h :
  (forall c, In c (hom_cells h) -> hom_dim c <= hom_height h) ->
  forall k sign, piece h k sign = selected_levels (hom_cells h) sign k.
Proof.
  intros bounded k sign. unfold piece, selected_levels, selected_cells.
  destruct (Nat.eqb k (hom_height h)) eqn:top.
  - apply Nat.eqb_eq in top. subst k. f_equal.
    apply filter_ext_in. intros c found.
    assert (no_hit : existsb (hits_face (hom_height h) sign c) (hom_cells h) = false).
    { apply not_true_iff_false. intros any.
      apply existsb_exists in any as (w & in_h & hit).
      unfold hits_face in hit. apply andb_true_iff in hit as [grade _].
      apply Nat.eqb_eq in grade. pose proof (bounded w in_h). lia. }
    now rewrite no_hit, andb_true_r.
  - destruct (Nat.ltb k (hom_height h)) eqn:lower; [reflexivity|].
    apply Nat.eqb_neq in top. apply Nat.ltb_ge in lower.
    assert (empty : filter
      (fun c => Nat.eqb (hom_dim c) k && negb (existsb (hits_face k sign c) (hom_cells h)))
      (hom_cells h) = []).
    { apply filter_none. intros c member. apply andb_false_iff. left.
      apply Nat.eqb_neq. pose proof (bounded c member). lia. }
    now rewrite empty.
Qed.

Lemma filter_levels_nodup test cs :
  NoDup (map level cs) -> NoDup (map level (filter test cs)).
Proof.
  induction cs as [|x xs IH]; intros unique; [constructor|]. cbn [map filter] in *.
  inversion unique as [|? ? absent rest]; subst.
  destruct (test x); [|now apply IH].
  cbn [map]. constructor; [|now apply IH].
  intros used. apply in_map_iff in used as (v & same & member).
  apply absent, in_map_iff. exists v. split; [exact same|].
  now apply filter_In in member as [member _].
Qed.

Lemma filter_levels_remove a cs :
  NoDup (map level cs) ->
  map (fun c => [level c]) (filter (fun c => negb (Nat.eqb (level c) a)) cs) =
  remove_first [a] (map (fun c => [level c]) cs).
Proof.
  induction cs as [|c cs IH]; intros unique; [reflexivity|].
  cbn [map filter remove_first] in *.
  inversion unique as [|? ? absent rest]. subst.
  destruct (Nat.eqb (level c) a) eqn:eqi.
  - apply Nat.eqb_eq in eqi. destruct (tuple_eq_dec [level c] [a]) as [_|not_same]; [|congruence].
    f_equal. apply filter_all. intros b found. apply negb_true_iff, Nat.eqb_neq.
    intros same. apply absent. rewrite eqi, <- same. now apply in_map.
  - apply Nat.eqb_neq in eqi. destruct (tuple_eq_dec [level c] [a]) as [same|_]; [congruence|].
    cbn [negb map]. now rewrite IH.
Qed.

Section Update.
Context (old right f : cell) (cs : list cell).
Local Abbreviation h := (hom_dim old).
Local Abbreviation c := (level old).
Local Abbreviation r := (level right).
Hypothesis in_old : In old cs.
Hypothesis unique : NoDup (map level cs).
Hypothesis match_rank : hom_dim right = h.
Hypothesis match_faces : cell_src right = cell_src old /\ cell_tgt right = cell_tgt old.
Hypothesis rank_f : hom_dim f = S h.
Hypothesis src_f : cell_src f = c.
Hypothesis tgt_f : cell_tgt f = r.
Hypothesis fresh : c <> r.
Hypothesis not_hit_right : forall k sign, existsb (hits_face k sign right) cs = false.
Hypothesis not_hit_f : forall k sign, existsb (hits_face k sign f) cs = false.
Hypothesis fresh_right : forall x, In x cs -> level x <> r.
Let next := cs ++ [right; f].

Lemma hits_right_copies k sign x : hits_face k sign x right = hits_face k sign x old.
Proof.
  unfold hits_face. destruct match_faces as [src tgt]. now rewrite match_rank, src, tgt.
Qed.

Lemma hits_added k sign x :
  existsb (hits_face k sign x) next =
  (existsb (hits_face k sign x) cs || hits_face k sign x f).
Proof.
  unfold next. rewrite existsb_app. cbn [existsb]. rewrite orb_false_r, hits_right_copies.
  destruct (existsb (hits_face k sign x) cs) eqn:seen; [reflexivity|].
  pose proof (existsb_exists (hits_face k sign x) cs) as spec.
  destruct (hits_face k sign x old) eqn:hit; [|reflexivity].
  exfalso. assert (bad : existsb (hits_face k sign x) cs = true) by (apply spec; now exists old).
  congruence.
Qed.

Lemma hits_new_rank k sign x :
  hits_face k sign x f = (Nat.eqb h k && Nat.eqb (if sign then c else r) (level x)).
Proof. unfold hits_face. now rewrite rank_f, src_f, tgt_f. Qed.

Lemma selected_prefix sign k :
  filter (fun x => Nat.eqb (hom_dim x) k && negb (existsb (hits_face k sign x) next)) cs =
  if sign && Nat.eqb k h then
    filter (fun x => negb (Nat.eqb (level x) c)) (selected_cells cs sign k)
  else selected_cells cs sign k.
Proof.
  destruct sign.
  - cbn [andb]. destruct (Nat.eqb k h) eqn:rank.
    + unfold selected_cells. rewrite filter_twice.
      apply filter_ext_in. intros x _. rewrite hits_added, hits_new_rank, (Nat.eqb_sym h k), rank.
      cbn [andb]. rewrite (Nat.eqb_sym c (level x)).
      destruct (Nat.eqb (hom_dim x) k), (existsb (hits_face k true x) cs),
        (Nat.eqb (level x) c); reflexivity.
    + unfold selected_cells. apply filter_ext_in. intros x _.
      rewrite hits_added, hits_new_rank, (Nat.eqb_sym h k), rank. cbn. now rewrite orb_false_r.
  - unfold selected_cells. apply filter_ext_in. intros x member.
    rewrite hits_added, hits_new_rank.
    assert (neq : Nat.eqb r (level x) = false) by (apply Nat.eqb_neq; now symmetry; apply fresh_right).
    now rewrite neq, andb_false_r, orb_false_r.
Qed.

Lemma selected_right sign k :
  (Nat.eqb (hom_dim right) k && negb (existsb (hits_face k sign right) next)) =
  (sign && Nat.eqb k h).
Proof.
  rewrite match_rank, hits_added, not_hit_right, hits_new_rank.
  cbn [orb]. destruct sign.
  - apply Nat.eqb_neq in fresh. now rewrite fresh, andb_false_r, andb_true_r, Nat.eqb_sym.
  - rewrite Nat.eqb_refl, andb_true_r. destruct (Nat.eqb h k); reflexivity.
Qed.

Lemma selected_new sign k :
  (Nat.eqb (hom_dim f) k && negb (existsb (hits_face k sign f) next)) = Nat.eqb k (S h).
Proof.
  rewrite rank_f, hits_added, not_hit_f, hits_new_rank. cbn [orb].
  destruct (Nat.eqb (S h) k) eqn:rank.
  - apply Nat.eqb_eq in rank as <-.
    assert (off : Nat.eqb h (S h) = false) by (apply Nat.eqb_neq; lia).
    now rewrite off, Nat.eqb_refl.
  - now rewrite (Nat.eqb_sym k (S h)), rank.
Qed.

Lemma selected_levels_update sign k :
  map (fun i => [i]) (selected_levels next sign k) =
  attach_rows (fun sign k => map (fun i => [i]) (selected_levels cs sign k))
    h [c] [r] [level f] sign k.
Proof.
  unfold selected_levels. unfold selected_cells at 1. unfold next at 2.
  rewrite filter_app. cbn [filter]. fold next.
  rewrite selected_prefix, selected_right, selected_new.
  unfold attach_rows. rewrite !map_app.
  destruct (Nat.eqb k (S h)) eqn:new_axis.
  - assert (earlier : Nat.eqb k h = false) by (apply Nat.eqb_eq in new_axis; apply Nat.eqb_neq; lia).
    rewrite earlier, andb_false_r. reflexivity.
  - destruct (sign && Nat.eqb k h) eqn:axis.
    + rewrite !map_map. cbn [map].
      rewrite (filter_levels_remove c (selected_cells cs sign k)); [reflexivity|].
      unfold selected_cells. now apply filter_levels_nodup.
    + now rewrite !app_nil_r.
Qed.

End Update.

Definition hom_from_cells cs :=
  {| hom_height := fold_right (fun c n => Nat.max (hom_dim c) n) 0 cs; hom_cells := cs |}.

Lemma hom_from_cells_bound cs c : In c cs -> hom_dim c <= hom_height (hom_from_cells cs).
Proof.
  induction cs as [|w cs IH]; [contradiction|].
  cbn [hom_from_cells hom_height fold_right In]. intros [->|found].
  - apply Nat.le_max_l.
  - eapply Nat.le_trans; [exact (IH found)|apply Nat.le_max_r].
Qed.

Lemma hom_rows_selected cs sign k :
  hom_rows (hom_from_cells cs) sign k = map (fun i => [i]) (selected_levels cs sign k).
Proof. unfold hom_rows. rewrite piece_selected; [reflexivity|exact (hom_from_cells_bound cs)]. Qed.

Section AlgebraicUpdate.
Context {K : Type} (G : Syntax.Ctx K).

Theorem hom_rows_attachment cs old right f :
  In old cs ->
  NoDup (map level cs) ->
  hom_dim right = hom_dim old ->
  (cell_src right = cell_src old /\ cell_tgt right = cell_tgt old) ->
  hom_dim f = S (hom_dim old) ->
  cell_src f = level old ->
  cell_tgt f = level right ->
  level old <> level right ->
  (forall k sign, existsb (hits_face k sign right) cs = false) ->
  (forall k sign, existsb (hits_face k sign f) cs = false) ->
  (forall x, In x cs -> level x <> level right) ->
  cellular_rows G (hom_rows (hom_from_cells cs)) ->
  In [level old] (hom_rows (hom_from_cells cs) true (hom_dim old)) ->
  StrictComplex.degree G [level old] = hom_dim old ->
  StrictComplex.degree G [level right] = hom_dim old ->
  StrictComplex.degree G [level f] = S (hom_dim old) ->
  (forall sign, StrictComplex.tensor_boundary G sign [level old] =
    StrictComplex.tensor_boundary G sign [level right]) ->
  StrictComplex.tensor_boundary G false [level f] = [[level old]] ->
  StrictComplex.tensor_boundary G true [level f] = [[level right]] ->
  cellular_rows G (hom_rows (hom_from_cells (cs ++ [right; f]))).
Proof.
  intros in_old nodup same_rank same_faces rank_f src_f tgt_f fresh no_r no_f new_r
    rows selected old_rank right_rank new_rank same_boundary source target.
  assert (rows_eq : forall sign k, hom_rows (hom_from_cells (cs ++ [right; f])) sign k =
      attach_rows (hom_rows (hom_from_cells cs)) (hom_dim old)
        [level old] [level right] [level f] sign k).
  { intros sign k. unfold attach_rows. rewrite !hom_rows_selected.
    fold (attach_rows (fun sign k => map (fun i => [i]) (selected_levels cs sign k)) (hom_dim old)
      [level old] [level right] [level f] sign k).
    now apply selected_levels_update. }
  pose proof (attach_cellular_rows G _ _ _ _ _ rows selected old_rank right_rank new_rank same_boundary
    source target) as [grades [zero step]].
  split.
  - intros sign k. rewrite rows_eq. apply grades.
  - split.
    + intros sign. rewrite rows_eq. apply zero.
    + intros sign k. unfold row_difference in *. rewrite !rows_eq. apply step.
Qed.

End AlgebraicUpdate.
