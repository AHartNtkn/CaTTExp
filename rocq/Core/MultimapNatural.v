(* Unfolding definitions carries the rows of the multimap heads (Multimap.v) to
   the rows of the unfolded index, in every table that has them. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Side Core.Maps Core.Definitions Core.Multimap.
Import ListNotations.

Section Rows.
Context {K : Type} (T : table K) (mmh : mm_name -> K) (has : forall m ix, term_rows K T (mmh m) ix = mm_rows mmh m ix).
Variable defs : @definitions K.
Hypothesis apart : separate T defs.
Local Abbreviation m := (unfold T defs).
Lemma row_at n : { r | mm_rows (K := K) mmh n d_nil = Some r }. Proof. destruct n; eexists; reflexivity. Qed.
(* These heads have rows, so no definition has their names *)
Lemma mm_free n : defs (mmh n) = None.
Proof. destruct (row_at n) as [r e]. apply (proj1 apart (mmh n) d_nil r). now rewrite has. Qed.

(* A head with a row at d_nil is mapped to itself *)
Lemma map_head k r s : term_rows K T k d_nil = Some r -> sub_len s = len (arity r) ->
  map_tm m (former k d_nil s) = former k d_nil (map_sub m s).
Proof.
  intros found length. change (map_tm m (former k d_nil s)) with (put_tm (tm_image m k d_nil d_nil) (map_sub m s)).
  cbn [tm_image unfold]. rewrite (proj1 apart k d_nil r found). unfold itself. rewrite found. cbn [option_map put_tm].
  rewrite map_sub_len, length, Nat.eqb_refl. cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm].
  rewrite <- length, <- (map_sub_len m s). now rewrite compose_ids.
Qed.
Lemma sub_rev_len vs : sub_len (@sub_rev K vs) = length vs.
Proof. induction vs; cbn; auto. Qed.
Lemma map_sub_rev vs : map_sub m (@sub_rev K vs) = @sub_rev K vs.
Proof. induction vs as [|v vs IH]; cbn; [reflexivity|]. now rewrite IH. Qed.
Lemma objlist_fixed vs : map_tm m (objlist mmh vs) = objlist mmh vs.
Proof.
  destruct vs as [|v [|w vs]]; [|reflexivity|].
  { unfold objlist. now rewrite (map_head (mmh mm_nil) _ _ (has _ _)). }
  unfold objlist.
  rewrite (map_head (mmh (mm_list (length (v :: w :: vs) - 2))) _ _ (has _ _)).
  - unfold sub_of. now rewrite map_sub_rev.
  - unfold sub_of. rewrite sub_rev_len, length_rev. cbn [arity len]. rewrite stars_len. cbn [length]. lia.
Qed.
Lemma hom_fixed vs z : map_ty m (mm_hom mmh vs z) = mm_hom mmh vs z.
Proof. unfold mm_hom. change (arr star (map_tm m (objlist mmh vs)) (var z) = arr star (objlist mmh vs) (var z)). now rewrite objlist_fixed. Qed.
Lemma stars_fixed n : map_ctx m (@stars K n) = @stars K n.
Proof. induction n as [|n IH]; cbn; [reflexivity|]. now rewrite IH. Qed.
Theorem mm_natural n ix r : mm_rows mmh n ix = Some r -> mm_rows mmh n (map_data m ix) = Some (map_row m r).
Proof.
  intros found. destruct n as [n| |a b c]; cbn [mm_rows] in found |- *; destruct ix; try discriminate; injection found as <-; unfold map_row; cbn [premises arity result map map_data].
  - cbn [map_ctx map_ty]. now rewrite stars_fixed.
  - reflexivity.
  - unfold psub_arity, psub_result. cbn [map_ctx]. unfold psub_f_ty, psub_g_ty. now rewrite stars_fixed, !hom_fixed.
Qed.
(* Used where the coherence rule lets these heads into its patterns *)
Lemma mm_image n ix r s : term_rows K (with_definitions T defs) (mmh n) ix = Some r -> sub_len s = len (arity r) ->
  map_tm m (former (mmh n) ix s) = former (mmh n) ix (map_sub m s).
Proof.
  cbn [term_rows with_definitions]. rewrite mm_free. intros e. pose proof e as found. rewrite has in found. destruct n; destruct ix; try discriminate found; exact (map_head _ _ _ e).
Qed.
(* Unfolding keeps the inputs of an object (Definitions.v, width_natural) *)
Lemma mm_width_natural (view : K -> option mm_name) (view_sound : forall k p, view k = Some p -> k = mmh p) G t :
  ok_tm K (with_definitions T defs) G t star -> Nat.max 1 (mm_width view t) <= Nat.max 1 (mm_width view (map_tm m t)).
Proof.
  intros d. destruct t as [i|D A s|k ix s]; [apply le_n|apply Nat.le_max_l|].
  destruct ix; try apply Nat.le_max_l. cbn [mm_width]. destruct (view k) as [p|] eqn:v; [|apply Nat.le_max_l].
  pose proof v as e. apply view_sound in e as ->. inversion d as [| |? ? ? r ? found _ args]; subst.
  rewrite (mm_image p d_nil r s found (proj2 (sub_scope K _ _ _ _ args))). cbn [mm_width]. rewrite v. apply le_n.
Qed.
End Rows.
