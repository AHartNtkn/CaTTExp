From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith GrayMarks DesArity DesHeads Kernel.Rules Kernel.Brep Kernel.Full Kernel.Sub.
Import ListNotations.

(* One lifting rule for the universal properties of BREP, FULL and SUB
   (notes/one-lifting-rule.md; the schema LIFT of spec 07 §7.1).

   Each of these formers makes an object U with a map r : U → X, and says that
   composing with r is an equivalence onto the maps W → X of some kind. A
   [row] is that data, and nothing about lifting. The four records below are
   the lift and its comparison, at maps and at cells of every level k ≥ 1.
   The theorems say that the records that Brep.v (at Φ = X_i), Full.v and
   Sub.v write out are these four at three rows. The first twelve start from an
   index of the right shape that passes the former's test. The twelve named
   _only are the converse: if one of these names has a rule at an index, then
   the index has that shape, the test passes and the rule is the generic record.
   So no other case is hidden in the formers.

   The generic comparison records take the lift N as an argument, and do not say
   that it is the lift. Each former's theorem supplies its own lift there.

   Not covered: BREP at a general Φ (Kernel/BrepPhi.v), whose bodies are
   tuples, and (SUB-lift) at a cell that is not inv, which Sub.v omits. *)

(* From a rule at an index, the shape of the index and the tests that passed *)
Ltac shape H :=
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => is_var x; destruct x; try discriminate H
  end.
Ltac tests H :=
  repeat match type of H with
  | (if ?b then _ else _) = Some _ => let e := fresh "e" in destruct b eqn:e; [|discriminate H]
  end;
  repeat match goal with
  | e : _ && _ = true |- _ => apply andb_true_iff in e as [? ?]
  end.

Ltac same_rule H :=
  match goal with |- _ = ?g => apply (f_equal (fun o => match o with Some x => x | None => g end) (x := Some _) (y := Some g)) end;
  rewrite <- H.

Section Lift.
Context {K : Type}.

Record row := {
  over : Ctx K; over_marks : marks;     (* P: where W, the maps into U and the lift live *)
  above : Ctx K; above_marks : marks;   (* P, or P ▸ Δ: where r, the body and the comparison live *)
  apex : Tm K;                          (* U over P *)
  target : Tm K; restrict : Tm K;       (* X, and r : U → X *)
  first : nat;                          (* the position of W among the terms of the index *)
  admits : Tm K -> Tm K -> list (premise K);   (* what a body h : W → X must satisfy besides its type *)
  inv_only : bool                       (* lifts of cells are stated for inv cells only *)
}.

Definition lift_map (r : row) (W h : Tm K) : rule K :=
  plain_rule (len (over r)) (over r) (over_marks r) (arr star W (apex r))
    ([has_ctx (over r) (over_marks r); has_tm (over r) (over_marks r) (apex r) star [];
      has_item (over r) (over_marks r) (first r) star [] false;
      has_item (above r) (above_marks r) (S (first r)) (arr star W (target r)) [] false] ++ admits r W h)
    no_verdict false.

(* N is supplied by the former: its lift, applied to the identity of P *)
Definition compare_map (r : row) (N W h : Tm K) : rule K :=
  plain_rule (len (over r)) (above r) (above_marks r)
    (arr (arr star W (target r)) (comp W (apex r) N (target r) (restrict r)) h)
    [has_ctx (over r) (over_marks r); has_tm (over r) (over_marks r) N (arr star W (apex r)) []]
    inv_verdict false.

Definition level (bnds : Sub K) := Nat.div2 (sub_len K bnds).
Definition level_ok (bnds : Sub K) :=
  Nat.eqb (sub_len K bnds) (level bnds + level bnds) && Nat.ltb 0 (level bnds).
(* The type r∘s ⇒ r∘t of the cell to be lifted, for s, t the top of bnds *)
Definition restricted (r : row) (W : Tm K) (bnds : Sub K) : Ty K :=
  let k := level bnds in
  let s := sub_lookup K bnds (k + k - 2) in
  let t := sub_lookup K bnds (k + k - 1) in
  arr (whisk_ty k W (apex r) bnds s (target r) (restrict r))
      (whisk k W (apex r) bnds s (target r) (restrict r))
      (whisk k W (apex r) bnds t (target r) (restrict r)).

Definition lift_cell (r : row) (W : Tm K) (bnds : Sub K) : rule K :=
  plain_rule (len (over r)) (over r) (over_marks r) (cell_ty W (apex r) bnds (level bnds))
    ([has_ctx (over r) (over_marks r); has_tm (over r) (over_marks r) (apex r) star [];
      has_item (over r) (over_marks r) (first r) star [] false] ++
     cell_premises (over r) (over_marks r) W (apex r) bnds (level bnds) ++
     [has_item (above r) (above_marks r) (S (first r)) (restricted r W bnds)
        (if inv_only r then [inv] else []) (negb (inv_only r))])
    (if inv_only r then inv_verdict else no_verdict) (negb (inv_only r)).

Definition compare_cell (r : row) (N W : Tm K) (bnds : Sub K) (al : Tm K) : rule K :=
  plain_rule (len (over r)) (above r) (above_marks r)
    (arr (restricted r W bnds) (whisk (S (level bnds)) W (apex r) bnds N (target r) (restrict r)) al)
    [has_ctx (over r) (over_marks r);
     has_tm (over r) (over_marks r) N (cell_ty W (apex r) bnds (level bnds)) []]
    inv_verdict false.

(* The three rows *)

Section Brep_row.
Context (eqk : K -> K -> bool) (brep : brep_name -> K).
Definition brep_row P ns q i (v : Sub K) E ms : row := {|
  over := P; over_marks := ns;
  above := instantiate P q v E; above_marks := ns ++ shift_marks (len P) q ms;
  apex := forall_at brep E ms q i v;
  target := var (len P + (i - q)); restrict := leg_at brep E ms q i (model P q v E);
  first := 0; admits := fun _ _ => []; inv_only := false |}.
Definition brep_ix (P : Ctx K) ns E ms v rest : Data K := d_ctx P ns (d_ctx E ms (d_sub v rest)).
Definition brep_ok q i (v : Sub K) (E : Ctx K) ms := declaration eqk q i E ms && Nat.eqb (sub_len K v) q.
Definition brep_self k (P : Ctx K) q i ix : Tm K := former (brep (mk_brep k (len P) q i)) ix (id_sub_n K (len P)).

Theorem brep_lift_map P ns q i v E ms W c : brep_ok q i v E ms = true ->
  brep_rule brep eqk (mk_brep b_lam (len P) q i) (brep_ix P ns E ms v (d_tm W (d_tm c d_nil))) =
  Some (lift_map (brep_row P ns q i v E ms) W c).
Proof.
  unfold brep_ok. intros ok. apply andb_true_iff in ok as [d l].
  cbn [brep_rule brep_ix b_kind b_q b_i b_p]. now rewrite d, l, Nat.eqb_refl.
Qed.

Theorem brep_compare_map P ns q i v E ms W c : brep_ok q i v E ms = true ->
  let ix := brep_ix P ns E ms v (d_tm W (d_tm c d_nil)) in
  brep_rule brep eqk (mk_brep b_beta (len P) q i) ix =
  Some (compare_map (brep_row P ns q i v E ms) (brep_self b_lam P q i ix) W c).
Proof.
  unfold brep_ok. intros ok. apply andb_true_iff in ok as [d l].
  cbn [brep_rule brep_ix b_kind b_q b_i b_p]. now rewrite d, l, Nat.eqb_refl.
Qed.

Theorem brep_lift_cell P ns q i v E ms W bnds al : brep_ok q i v E ms = true -> level_ok bnds = true ->
  brep_rule brep eqk (mk_brep b_lam_hi (len P) q i) (brep_ix P ns E ms v (d_tm W (d_sub bnds (d_tm al d_nil)))) =
  Some (lift_cell (brep_row P ns q i v E ms) W bnds).
Proof.
  unfold brep_ok, level_ok, level. intros ok lv. apply andb_true_iff in ok as [d l].
  apply andb_true_iff in lv as [e z].
  cbn [brep_rule brep_ix b_kind b_q b_i b_p]. now rewrite d, l, Nat.eqb_refl, e, z.
Qed.

Theorem brep_compare_cell P ns q i v E ms W bnds al : brep_ok q i v E ms = true -> level_ok bnds = true ->
  let ix := brep_ix P ns E ms v (d_tm W (d_sub bnds (d_tm al d_nil))) in
  brep_rule brep eqk (mk_brep b_beta_hi (len P) q i) ix =
  Some (compare_cell (brep_row P ns q i v E ms) (brep_self b_lam_hi P q i ix) W bnds al).
Proof.
  unfold brep_ok, level_ok, level. intros ok lv. apply andb_true_iff in ok as [d l].
  apply andb_true_iff in lv as [e z].
  cbn [brep_rule brep_ix b_kind b_q b_i b_p]. now rewrite d, l, Nat.eqb_refl, e, z.
Qed.
Theorem brep_lift_map_only p q i ix r : brep_rule brep eqk (mk_brep b_lam p q i) ix = Some r ->
  exists P ns E ms v W c, p = len P /\ ix = brep_ix P ns E ms v (d_tm W (d_tm c d_nil)) /\ brep_ok q i v E ms = true /\
    r = lift_map (brep_row P ns q i v E ms) W c.
Proof.
  intros H. pose proof H as H0. cbn [brep_rule b_kind b_q b_i b_p] in H. shape H. tests H. clear H.
  repeat match goal with e : Nat.eqb p _ = true |- _ => apply Nat.eqb_eq in e; subst p end.
  do 7 eexists. split; [reflexivity|]. split; [reflexivity|].
  match goal with |- ?a = true /\ _ => assert (O : a = true) end.
  { unfold brep_ok. now rewrite ?andb_true_iff. }
  split; [exact O|].
  same_rule H0. apply brep_lift_map; assumption.
Qed.

Theorem brep_compare_map_only p q i ix r : brep_rule brep eqk (mk_brep b_beta p q i) ix = Some r ->
  exists P ns E ms v W c, p = len P /\ ix = brep_ix P ns E ms v (d_tm W (d_tm c d_nil)) /\ brep_ok q i v E ms = true /\
    r = compare_map (brep_row P ns q i v E ms) (brep_self b_lam P q i ix) W c.
Proof.
  intros H. pose proof H as H0. cbn [brep_rule b_kind b_q b_i b_p] in H. shape H. tests H. clear H.
  repeat match goal with e : Nat.eqb p _ = true |- _ => apply Nat.eqb_eq in e; subst p end.
  do 7 eexists. split; [reflexivity|]. split; [reflexivity|].
  match goal with |- ?a = true /\ _ => assert (O : a = true) end.
  { unfold brep_ok. now rewrite ?andb_true_iff. }
  split; [exact O|].
  same_rule H0. apply brep_compare_map; assumption.
Qed.

Theorem brep_lift_cell_only p q i ix r : brep_rule brep eqk (mk_brep b_lam_hi p q i) ix = Some r ->
  exists P ns E ms v W bnds al, p = len P /\ ix = brep_ix P ns E ms v (d_tm W (d_sub bnds (d_tm al d_nil))) /\ brep_ok q i v E ms = true /\ level_ok bnds = true /\
    r = lift_cell (brep_row P ns q i v E ms) W bnds.
Proof.
  intros H. pose proof H as H0. cbn [brep_rule b_kind b_q b_i b_p] in H. shape H. tests H. clear H.
  repeat match goal with e : Nat.eqb p _ = true |- _ => apply Nat.eqb_eq in e; subst p end.
  do 8 eexists. split; [reflexivity|]. split; [reflexivity|].
  match goal with |- ?a = true /\ _ => assert (O : a = true) end.
  { unfold brep_ok. now rewrite ?andb_true_iff. }
  split; [exact O|].
  match goal with |- ?a = true /\ _ => assert (L : a = true) end.
  { unfold level_ok, level. now rewrite ?andb_true_iff. }
  split; [exact L|].
  same_rule H0. apply brep_lift_cell; assumption.
Qed.

Theorem brep_compare_cell_only p q i ix r : brep_rule brep eqk (mk_brep b_beta_hi p q i) ix = Some r ->
  exists P ns E ms v W bnds al, p = len P /\ ix = brep_ix P ns E ms v (d_tm W (d_sub bnds (d_tm al d_nil))) /\ brep_ok q i v E ms = true /\ level_ok bnds = true /\
    r = compare_cell (brep_row P ns q i v E ms) (brep_self b_lam_hi P q i ix) W bnds al.
Proof.
  intros H. pose proof H as H0. cbn [brep_rule b_kind b_q b_i b_p] in H. shape H. tests H. clear H.
  repeat match goal with e : Nat.eqb p _ = true |- _ => apply Nat.eqb_eq in e; subst p end.
  do 8 eexists. split; [reflexivity|]. split; [reflexivity|].
  match goal with |- ?a = true /\ _ => assert (O : a = true) end.
  { unfold brep_ok. now rewrite ?andb_true_iff. }
  split; [exact O|].
  match goal with |- ?a = true /\ _ => assert (L : a = true) end.
  { unfold level_ok, level. now rewrite ?andb_true_iff. }
  split; [exact L|].
  same_rule H0. apply brep_compare_cell; assumption.
Qed.
End Brep_row.

Section Full_row.
Context (full : full_name -> K) (is_top : Tm K -> bool).
Definition full_row ms P ns Q qs (v : Sub K) T L A c : row := {|
  over := P; over_marks := ns; above := P; above_marks := ns;
  apex := full_at full ms (full_ix Q qs T L A c) v;
  target := subst_tm K L v; restrict := iota_at full ms (full_ix Q qs T L A c) v;
  first := 3;
  admits := fun W h =>
    let s := sub_extend v (point_of (len P) T W (subst_tm K L v) h) in
    [has_tm (extend P (arr star T W)) ns (subst_tm K c s) (subst_ty A s) ms];
  inv_only := false |}.
Definition full_ok (T : Tm K) (Q : Ctx K) (v : Sub K) := is_top T && Nat.eqb (sub_len K v) (len Q).

Theorem full_lift_map ms P ns Q qs v T L A c W h : full_ok T Q v = true ->
  full_rule full is_top (mk_full f_intro ms) (over_ix P ns Q qs v T L A c (d_tm W (d_tm h d_nil))) =
  Some (lift_map (full_row ms P ns Q qs v T L A c) W h).
Proof. unfold full_ok. intros ok. cbn [full_rule over_ix f_kind f_marks]. now rewrite ok. Qed.

Theorem full_compare_map ms P ns Q qs v T L A c W h : full_ok T Q v = true ->
  let ix := over_ix P ns Q qs v T L A c (d_tm W (d_tm h d_nil)) in
  full_rule full is_top (mk_full f_eps ms) ix =
  Some (compare_map (full_row ms P ns Q qs v T L A c) (at_head full f_intro ms ix (len P)) W h).
Proof. unfold full_ok. intros ok. cbn [full_rule over_ix f_kind f_marks]. now rewrite ok. Qed.

Theorem full_lift_cell ms P ns Q qs v T L A c W bnds al : full_ok T Q v = true -> level_ok bnds = true ->
  full_rule full is_top (mk_full f_lift ms) (over_ix P ns Q qs v T L A c (d_tm W (d_sub bnds (d_tm al d_nil)))) =
  Some (lift_cell (full_row ms P ns Q qs v T L A c) W bnds).
Proof. unfold full_ok, level_ok, level. intros ok lv. cbn [full_rule over_ix f_kind f_marks]. now rewrite ok, lv. Qed.

Theorem full_compare_cell ms P ns Q qs v T L A c W bnds al : full_ok T Q v = true -> level_ok bnds = true ->
  let ix := over_ix P ns Q qs v T L A c (d_tm W (d_sub bnds (d_tm al d_nil))) in
  full_rule full is_top (mk_full f_lift_cmp ms) ix =
  Some (compare_cell (full_row ms P ns Q qs v T L A c) (at_head full f_lift ms ix (len P)) W bnds al).
Proof. unfold full_ok, level_ok, level. intros ok lv. cbn [full_rule over_ix f_kind f_marks]. now rewrite ok, lv. Qed.
Theorem full_lift_map_only ms ix r : full_rule full is_top (mk_full f_intro ms) ix = Some r ->
  exists P ns Q qs v T L A c W h, ix = over_ix P ns Q qs v T L A c (d_tm W (d_tm h d_nil)) /\ full_ok T Q v = true /\
    r = lift_map (full_row ms P ns Q qs v T L A c) W h.
Proof.
  intros H. pose proof H as H0. unfold full_rule in H. cbn beta iota zeta delta [f_kind f_marks] in H. shape H; tests H; try discriminate H; shape H; tests H. clear H.
  do 11 eexists. split; [reflexivity|].
  match goal with |- ?a = true /\ _ => assert (O : a = true) end.
  { unfold full_ok. now rewrite ?andb_true_iff. }
  split; [exact O|].
  same_rule H0. apply full_lift_map; assumption.
Qed.

Theorem full_compare_map_only ms ix r : full_rule full is_top (mk_full f_eps ms) ix = Some r ->
  exists P ns Q qs v T L A c W h, ix = over_ix P ns Q qs v T L A c (d_tm W (d_tm h d_nil)) /\ full_ok T Q v = true /\
    r = compare_map (full_row ms P ns Q qs v T L A c) (at_head full f_intro ms ix (len P)) W h.
Proof.
  intros H. pose proof H as H0. unfold full_rule in H. cbn beta iota zeta delta [f_kind f_marks] in H. shape H; tests H; try discriminate H; shape H; tests H. clear H.
  do 11 eexists. split; [reflexivity|].
  match goal with |- ?a = true /\ _ => assert (O : a = true) end.
  { unfold full_ok. now rewrite ?andb_true_iff. }
  split; [exact O|].
  same_rule H0. apply full_compare_map; assumption.
Qed.

Theorem full_lift_cell_only ms ix r : full_rule full is_top (mk_full f_lift ms) ix = Some r ->
  exists P ns Q qs v T L A c W bnds al, ix = over_ix P ns Q qs v T L A c (d_tm W (d_sub bnds (d_tm al d_nil))) /\ full_ok T Q v = true /\ level_ok bnds = true /\
    r = lift_cell (full_row ms P ns Q qs v T L A c) W bnds.
Proof.
  intros H. pose proof H as H0. unfold full_rule in H. cbn beta iota zeta delta [f_kind f_marks] in H. shape H; tests H; try discriminate H; shape H; tests H. clear H.
  do 12 eexists. split; [reflexivity|].
  match goal with |- ?a = true /\ _ => assert (O : a = true) end.
  { unfold full_ok. now rewrite ?andb_true_iff. }
  split; [exact O|].
  match goal with |- ?a = true /\ _ => assert (L : a = true) end.
  { unfold level_ok, level. now rewrite ?andb_true_iff. }
  split; [exact L|].
  same_rule H0. apply full_lift_cell; assumption.
Qed.

Theorem full_compare_cell_only ms ix r : full_rule full is_top (mk_full f_lift_cmp ms) ix = Some r ->
  exists P ns Q qs v T L A c W bnds al, ix = over_ix P ns Q qs v T L A c (d_tm W (d_sub bnds (d_tm al d_nil))) /\ full_ok T Q v = true /\ level_ok bnds = true /\
    r = compare_cell (full_row ms P ns Q qs v T L A c) (at_head full f_lift ms ix (len P)) W bnds al.
Proof.
  intros H. pose proof H as H0. unfold full_rule in H. cbn beta iota zeta delta [f_kind f_marks] in H. shape H; tests H; try discriminate H; shape H; tests H. clear H.
  do 12 eexists. split; [reflexivity|].
  match goal with |- ?a = true /\ _ => assert (O : a = true) end.
  { unfold full_ok. now rewrite ?andb_true_iff. }
  split; [exact O|].
  match goal with |- ?a = true /\ _ => assert (L : a = true) end.
  { unfold level_ok, level. now rewrite ?andb_true_iff. }
  split; [exact L|].
  same_rule H0. apply full_compare_cell; assumption.
Qed.
End Full_row.

Section Sub_row.
Context (sub : sub_name -> K) (is_top : Tm K -> bool).
Definition sub_row ls tl P ns Q qs (v : Sub K) T L : row := {|
  over := P; over_marks := ns; above := P; above_marks := ns;
  apex := sub_head sub s_form ls tl (sub_ix Q qs T L) v;
  target := subst_tm K L v; restrict := sub_head sub s_iota ls tl (sub_ix Q qs T L) v;
  first := 2;
  admits := fun W h => level_premises P ns T W (subst_tm K L v) h 1 ls ++
                       tail_premises P ns W (subst_tm K L v) h (S (length ls)) tl;
  inv_only := true |}.
Definition sub_ok ls tl (T : Tm K) (Q : Ctx K) (v : Sub K) :=
  profile_ok (mk_sub s_form ls tl) && (is_top T && Nat.eqb (sub_len K v) (len Q)).

Lemma profile_kind k ls tl : profile_ok (mk_sub k ls tl) = profile_ok (mk_sub s_form ls tl).
Proof. reflexivity. Qed.

Theorem sub_lift_map ls tl P ns Q qs v T L W h : sub_ok ls tl T Q v = true ->
  sub_rule sub is_top (mk_sub s_intro ls tl) (sub_over P ns Q qs v T L (d_tm W (d_tm h d_nil))) =
  Some (lift_map (sub_row ls tl P ns Q qs v T L) W h).
Proof.
  unfold sub_ok. intros ok. apply andb_true_iff in ok as [pr ok]. unfold sub_rule.
  rewrite profile_kind, pr. cbn [negb sub_over s_kind s_levels s_tail]. now rewrite ok.
Qed.

Theorem sub_compare_map ls tl P ns Q qs v T L W h : sub_ok ls tl T Q v = true ->
  let ix := sub_over P ns Q qs v T L (d_tm W (d_tm h d_nil)) in
  sub_rule sub is_top (mk_sub s_eps ls tl) ix =
  Some (compare_map (sub_row ls tl P ns Q qs v T L) (sub_head sub s_intro ls tl ix (id_sub_n K (len P))) W h).
Proof.
  unfold sub_ok. intros ok. apply andb_true_iff in ok as [pr ok]. unfold sub_rule.
  rewrite profile_kind, pr. cbn [negb sub_over s_kind s_levels s_tail]. now rewrite ok.
Qed.

Theorem sub_lift_cell ls tl P ns Q qs v T L W bnds e : sub_ok ls tl T Q v = true -> level_ok bnds = true ->
  sub_rule sub is_top (mk_sub s_cons ls tl) (sub_over P ns Q qs v T L (d_tm W (d_sub bnds (d_tm e d_nil)))) =
  Some (lift_cell (sub_row ls tl P ns Q qs v T L) W bnds).
Proof.
  unfold sub_ok, level_ok, level. intros ok lv. apply andb_true_iff in ok as [pr ok]. unfold sub_rule.
  rewrite profile_kind, pr. cbn [negb sub_over s_kind s_levels s_tail]. now rewrite ok, lv.
Qed.

Theorem sub_compare_cell ls tl P ns Q qs v T L W bnds e : sub_ok ls tl T Q v = true -> level_ok bnds = true ->
  let ix := sub_over P ns Q qs v T L (d_tm W (d_sub bnds (d_tm e d_nil))) in
  sub_rule sub is_top (mk_sub s_cons_cmp ls tl) ix =
  Some (compare_cell (sub_row ls tl P ns Q qs v T L) (sub_head sub s_cons ls tl ix (id_sub_n K (len P))) W bnds e).
Proof.
  unfold sub_ok, level_ok, level. intros ok lv. apply andb_true_iff in ok as [pr ok]. unfold sub_rule.
  rewrite profile_kind, pr. cbn [negb sub_over s_kind s_levels s_tail]. now rewrite ok, lv.
Qed.
Theorem sub_lift_map_only ls tl ix r : sub_rule sub is_top (mk_sub s_intro ls tl) ix = Some r ->
  exists P ns Q qs v T L W h, ix = sub_over P ns Q qs v T L (d_tm W (d_tm h d_nil)) /\ sub_ok ls tl T Q v = true /\
    r = lift_map (sub_row ls tl P ns Q qs v T L) W h.
Proof.
  intros H. pose proof H as H0. unfold sub_rule in H. rewrite profile_kind in H.
  destruct (profile_ok (mk_sub s_form ls tl)) eqn:pr; [|discriminate H]. cbn beta iota zeta delta [negb s_kind s_levels s_tail] in H. shape H; tests H; try discriminate H; shape H; tests H. clear H.
  do 9 eexists. split; [reflexivity|].
  match goal with |- ?a = true /\ _ => assert (O : a = true) end.
  { unfold sub_ok. now rewrite ?andb_true_iff. }
  split; [exact O|].
  same_rule H0. apply sub_lift_map; assumption.
Qed.

Theorem sub_compare_map_only ls tl ix r : sub_rule sub is_top (mk_sub s_eps ls tl) ix = Some r ->
  exists P ns Q qs v T L W h, ix = sub_over P ns Q qs v T L (d_tm W (d_tm h d_nil)) /\ sub_ok ls tl T Q v = true /\
    r = compare_map (sub_row ls tl P ns Q qs v T L) (sub_head sub s_intro ls tl ix (id_sub_n K (len P))) W h.
Proof.
  intros H. pose proof H as H0. unfold sub_rule in H. rewrite profile_kind in H.
  destruct (profile_ok (mk_sub s_form ls tl)) eqn:pr; [|discriminate H]. cbn beta iota zeta delta [negb s_kind s_levels s_tail] in H. shape H; tests H; try discriminate H; shape H; tests H. clear H.
  do 9 eexists. split; [reflexivity|].
  match goal with |- ?a = true /\ _ => assert (O : a = true) end.
  { unfold sub_ok. now rewrite ?andb_true_iff. }
  split; [exact O|].
  same_rule H0. apply sub_compare_map; assumption.
Qed.

Theorem sub_lift_cell_only ls tl ix r : sub_rule sub is_top (mk_sub s_cons ls tl) ix = Some r ->
  exists P ns Q qs v T L W bnds e, ix = sub_over P ns Q qs v T L (d_tm W (d_sub bnds (d_tm e d_nil))) /\ sub_ok ls tl T Q v = true /\ level_ok bnds = true /\
    r = lift_cell (sub_row ls tl P ns Q qs v T L) W bnds.
Proof.
  intros H. pose proof H as H0. unfold sub_rule in H. rewrite profile_kind in H.
  destruct (profile_ok (mk_sub s_form ls tl)) eqn:pr; [|discriminate H]. cbn beta iota zeta delta [negb s_kind s_levels s_tail] in H. shape H; tests H; try discriminate H; shape H; tests H. clear H.
  do 10 eexists. split; [reflexivity|].
  match goal with |- ?a = true /\ _ => assert (O : a = true) end.
  { unfold sub_ok. now rewrite ?andb_true_iff. }
  split; [exact O|].
  match goal with |- ?a = true /\ _ => assert (L : a = true) end.
  { unfold level_ok, level. now rewrite ?andb_true_iff. }
  split; [exact L|].
  same_rule H0. apply sub_lift_cell; assumption.
Qed.

Theorem sub_compare_cell_only ls tl ix r : sub_rule sub is_top (mk_sub s_cons_cmp ls tl) ix = Some r ->
  exists P ns Q qs v T L W bnds e, ix = sub_over P ns Q qs v T L (d_tm W (d_sub bnds (d_tm e d_nil))) /\ sub_ok ls tl T Q v = true /\ level_ok bnds = true /\
    r = compare_cell (sub_row ls tl P ns Q qs v T L) (sub_head sub s_cons ls tl ix (id_sub_n K (len P))) W bnds e.
Proof.
  intros H. pose proof H as H0. unfold sub_rule in H. rewrite profile_kind in H.
  destruct (profile_ok (mk_sub s_form ls tl)) eqn:pr; [|discriminate H]. cbn beta iota zeta delta [negb s_kind s_levels s_tail] in H. shape H; tests H; try discriminate H; shape H; tests H. clear H.
  do 10 eexists. split; [reflexivity|].
  match goal with |- ?a = true /\ _ => assert (O : a = true) end.
  { unfold sub_ok. now rewrite ?andb_true_iff. }
  split; [exact O|].
  match goal with |- ?a = true /\ _ => assert (L : a = true) end.
  { unfold level_ok, level. now rewrite ?andb_true_iff. }
  split; [exact L|].
  same_rule H0. apply sub_compare_cell; assumption.
Qed.
End Sub_row.

End Lift.
