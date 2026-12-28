(* The ends of an equation of ladders do not depend on the arrows, and agree for two parallel arrows. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep.
From CaTTExp Require Import Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.Desc Core.DescExamples Core.CocartesianForm.
From CaTTExp Require Import Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.GroupoidFibrations Core.Equations Core.InductionEvery Core.PointMorphisms Core.OverIdentity.
From CaTTExp Require Import Core.BaseChange.ProblemCells Core.BaseChange.SolveCoherences.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell).
Local Notation path := (path n_cell).
Local Notation turn := (Equations.turn n_cell).
Local Notation pre_ := (pre_ n_cell).
Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell).
Local Notation one_l := (one_l n_cell).
Local Notation one_r := (one_r n_cell).
Local Notation ar := (arrow_of n_cell).
From CaTTExp Require Import Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.CoverPoints.
From CaTTExp Require Import Core.PullUnit Core.PointIsLift.
Local Notation pstT := PullUnit.pstT.
Local Notation postN := PointValues.postN.
Local Notation preN := PointValues.preN.
Local Notation preT := PointValues.preT.
Local Notation prepo := PointValues.prepo.
Local Notation pr2 := PointValues.pr2.
Local Notation po2 := PointValues.po2.
Local Notation prpr := PointValues.prpr.
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.Ladders Core.BaseChange.LadderSteps.
(* The first two parts of an equation of ladders see only the ends. free B t: t does not see the entries in B *)
Lemma agree_on (s s' : Sub name) :
  (forall t : Tm name, (forall x, In x (tm_vars t) -> sub_lookup s x = sub_lookup s' x) -> subst_tm t s = subst_tm t s') /\
  (forall r : Sub name, (forall x, In x (sub_vars r) -> sub_lookup s x = sub_lookup s' x) -> compose r s = compose r s').
Proof.
  pose proof (syntax_ind name (fun _ => True) (fun t => (forall x, In x (tm_vars t) -> sub_lookup s x = sub_lookup s' x) -> subst_tm t s = subst_tm t s')
    (fun r => (forall x, In x (sub_vars r) -> sub_lookup s x = sub_lookup s' x) -> compose r s = compose r s')) as all.
  destruct all as [_ all]; try exact all; auto; intros; cbn [subst_tm compose tm_vars sub_vars] in *.
  - apply H. now left.
  - f_equal. auto.
  - f_equal. auto.
  - f_equal; [apply H|apply H0]; intros x h; apply H1, in_or_app; auto.
Qed.
Definition free (B : list nat) (t : Tm name) := forall s s' : Sub name, (forall x, mem_ x B = false -> sub_lookup s x = sub_lookup s' x) -> subst_tm t s = subst_tm t s'.
Lemma free_vm B t : forallb (fun x => negb (mem_ x B)) (tm_vars t) = true -> free B t.
Proof. intros h s s' e. apply (proj1 (agree_on s s')). intros x hx. apply e. rewrite forallb_forall in h. specialize (h x hx). now destruct (mem_ x B). Qed.
Lemma list_sub_at l : forall r i, i < sub_len r + length l -> sub_lookup (fold_left sub_extend l r) i = if Nat.ltb i (sub_len r) then sub_lookup r i else nth (i - sub_len r) l (v 0).
Proof.
  induction l as [|t l IH]; intros r i h; cbn [fold_left length nth] in *.
  - destruct (Nat.ltb_spec i (sub_len r)); [reflexivity|lia].
  - rewrite IH by (cbn [sub_len]; lia). cbn [sub_len sub_lookup]. destruct (Nat.ltb_spec i (S (sub_len r))), (Nat.ltb_spec i (sub_len r)); try lia.
    + destruct (Nat.eqb_spec i (sub_len r)); [lia|reflexivity].
    + destruct (Nat.eqb_spec i (sub_len r)); [subst; now rewrite Nat.sub_diag|lia].
    + replace (i - sub_len r) with (S (i - S (sub_len r))) by lia. reflexivity.
Qed.
Definition poss (l : list nat) n := filter (fun k => mem_ k l) (seq 0 n).
Lemma mem_in k l : In k l -> mem_ k l = true. Proof. intros h. apply existsb_exists. exists k. split; [exact h|apply Nat.eqb_refl]. Qed.
Lemma scoped m : (forall t : Tm name, (forall x, In x (tm_vars t) -> x < m) -> tm_in m t = true) /\ (forall r : Sub name, (forall x, In x (sub_vars r) -> x < m) -> sub_in m r = true).
Proof.
  pose proof (syntax_ind name (fun _ => True) (fun t => (forall x, In x (tm_vars t) -> x < m) -> tm_in m t = true) (fun r => (forall x, In x (sub_vars r) -> x < m) -> sub_in m r = true)) as all.
  destruct all as [_ all]; try exact all; auto; intros; cbn [tm_in sub_in tm_vars sub_vars] in *; auto.
  - apply Nat.ltb_lt, H. now left.
  - apply andb_true_intro. split; [apply H|apply H0]; intros x h; apply H1, in_or_app; auto.
Qed.
Lemma list_sub_len (l : list (Tm name)) : sub_len (list_sub l) = length l.
Proof. assert (g : forall l (r : Sub name), sub_len (fold_left sub_extend l r) = sub_len r + length l) by (clear l; intros l; induction l as [|? l IH]; intros r; cbn [fold_left length]; [lia|rewrite IH; cbn [sub_len]; lia]); apply g. Qed.
Lemma sub_agree x (a : list (Tm name)) (s s' : Sub name) : forallb (fun k => Nat.ltb k (length a)) (tm_vars x) = true ->
  Forall (fun k => subst_tm (nth k a (v 0)) s = subst_tm (nth k a (v 0)) s') (poss (tm_vars x) (length a)) -> subst_tm (sub_ x a) s = subst_tm (sub_ x a) s'.
Proof.
  intros hb hf. pose proof (list_sub_len a) as ln. rewrite forallb_forall in hb. assert (lt : forall k, In k (tm_vars x) -> k < length a) by (intros k h; apply Nat.ltb_lt, hb, h).
  unfold sub_. rewrite !(proj1 (proj2 Syntax.assoc)) by (apply (proj1 (scoped _)); intros k h; rewrite ln; auto). apply (proj1 (agree_on _ _)). intros k hk. specialize (lt k hk).
  rewrite !lookup_compose by lia. unfold list_sub. rewrite list_sub_at by (cbn [sub_len]; lia). cbn [sub_len Nat.ltb Nat.leb]. rewrite Nat.sub_0_r.
  rewrite Forall_forall in hf. apply hf. unfold poss. apply filter_In. split; [apply in_seq; lia|apply mem_in, hk].
Qed.
Lemma part_free B es ss L R : let a := largs es ss in let x := fst3 (gtr es ss L R) in
  forallb (fun k => Nat.ltb k (length a)) (tm_vars x) = true -> Forall (fun k => free B (nth k a (v 0))) (poss (tm_vars x) (length a)) -> free B (fst3 (stp es ss L R)).
Proof.
  intros a x hb hf s s' e. unfold stp, x, a, fst3 in *. destruct (gtr es ss L R) as [[p q] r]. cbn [fst snd] in *. apply sub_agree; [exact hb|]. eapply Forall_impl; [|exact hf]. intros k hk. exact (hk s s' e).
Qed.
Lemma part_free2 B es ss L R : let a := largs es ss in let x := snd3 (gtr es ss L R) in
  forallb (fun k => Nat.ltb k (length a)) (tm_vars x) = true -> Forall (fun k => free B (nth k a (v 0))) (poss (tm_vars x) (length a)) -> free B (snd3 (stp es ss L R)).
Proof.
  intros a x hb hf s s' e. unfold stp, x, a, snd3 in *. destruct (gtr es ss L R) as [[p q] r]. cbn [fst snd] in *. apply sub_agree; [exact hb|]. eapply Forall_impl; [|exact hf]. intros k hk. exact (hk s s' e).
Qed.
(* equal first parts of two calculations *)
Lemma sub_same x (a a' : list (Tm name)) : forallb (fun k => Nat.ltb k (length a) && Nat.ltb k (length a')) (tm_vars x) = true ->
  Forall (fun k => nth k a (v 0) = nth k a' (v 0)) (poss (tm_vars x) (length a)) -> sub_ x a = sub_ x a'.
Proof.
  intros hb hf. unfold sub_. apply (proj1 (agree_on _ _)). intros k hk. rewrite forallb_forall in hb. pose proof (hb k hk) as lt. apply andb_prop in lt as [l1 l2]. apply Nat.ltb_lt in l1, l2.
  unfold list_sub. rewrite !list_sub_at by (cbn [sub_len]; lia). cbn [sub_len Nat.ltb Nat.leb]. rewrite Nat.sub_0_r. rewrite Forall_forall in hf. apply hf. unfold poss. apply filter_In. split; [apply in_seq; lia|apply mem_in, hk].
Qed.
Lemma part_same es ss L R es' ss' L' R' : let a := largs es ss in let a' := largs es' ss' in let x := fst3 (gtr es ss L R) in
  fst3 (gtr es' ss' L' R') = x -> forallb (fun k => Nat.ltb k (length a) && Nat.ltb k (length a')) (tm_vars x) = true -> Forall (fun k => nth k a (v 0) = nth k a' (v 0)) (poss (tm_vars x) (length a)) ->
  fst3 (stp es ss L R) = fst3 (stp es' ss' L' R').
Proof.
  intros a a' x e hb hf. unfold stp, x, a, a', fst3 in *. destruct (gtr es ss L R) as [[p q] r], (gtr es' ss' L' R') as [[p' q'] r']. cbn [fst snd] in *. subst p'. now apply sub_same.
Qed.
Lemma part_same2 es ss L R es' ss' L' R' : let a := largs es ss in let a' := largs es' ss' in let x := snd3 (gtr es ss L R) in
  snd3 (gtr es' ss' L' R') = x -> forallb (fun k => Nat.ltb k (length a) && Nat.ltb k (length a')) (tm_vars x) = true -> Forall (fun k => nth k a (v 0) = nth k a' (v 0)) (poss (tm_vars x) (length a)) ->
  snd3 (stp es ss L R) = snd3 (stp es' ss' L' R').
Proof.
  intros a a' x e hb hf. unfold stp, x, a, a', snd3 in *. destruct (gtr es ss L R) as [[p q] r], (gtr es' ss' L' R') as [[p' q'] r']. cbn [fst snd] in *. subst q'. now apply sub_same.
Qed.
