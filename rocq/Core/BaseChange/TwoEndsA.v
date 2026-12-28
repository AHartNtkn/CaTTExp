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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.ArrowInto Core.BaseChange.CylinderLadder Core.BaseChange.Ladders Core.BaseChange.LadderSteps.
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.EndsOnly.
Definition BF := [13; 21; 24; 27; 28; 31; 34].
Ltac frees := match goal with |- Forall _ ?l => let l' := eval vm_compute in l in change l with l' end; repeat (apply Forall_cons; [first [assumption|match goal with h : free _ ?a |- free _ ?b => change (free BF a); exact h end|apply free_vm; vmc]|]); apply Forall_nil.
Lemma x1'_fa q0_ q1_ : free BF (fst3 q0_) -> free BF (fst3 q1_) -> free BF (fst3 (x1' q0_ q1_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold x1'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma x1_fa : free BF (fst3 x1). Proof. apply x1'_fa; [apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma x1'_fb q0_ q1_ : free BF (snd3 q0_) -> free BF (snd3 q1_) -> free BF (snd3 (x1' q0_ q1_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold x1'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma x1_fb : free BF (snd3 x1). Proof. apply x1'_fb; [apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma x2'_fa q0_ q1_ q2_ q3_ q4_ : free BF (fst3 q0_) -> free BF (fst3 q1_) -> free BF (fst3 q2_) -> free BF (fst3 q3_) -> free BF (fst3 q4_) -> free BF (fst3 (x2' q0_ q1_ q2_ q3_ q4_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3 h4. unfold x2'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma x2_fa : free BF (fst3 x2). Proof. apply x2'_fa; [apply free_vm; vmc|apply free_vm; vmc|apply free_vm; vmc|apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma x2'_fb q0_ q1_ q2_ q3_ q4_ : free BF (snd3 q0_) -> free BF (snd3 q1_) -> free BF (snd3 q2_) -> free BF (snd3 q3_) -> free BF (snd3 q4_) -> free BF (snd3 (x2' q0_ q1_ q2_ q3_ q4_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3 h4. unfold x2'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma x2_fb : free BF (snd3 x2). Proof. apply x2'_fb; [apply free_vm; vmc|apply free_vm; vmc|apply free_vm; vmc|apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma x3'_fa q0_ q1_ q2_ : free BF (fst3 q0_) -> free BF (fst3 q1_) -> free BF (fst3 q2_) -> free BF (fst3 (x3' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold x3'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma x3_fa : free BF (fst3 x3). Proof. apply x3'_fa; [exact x1_fa|exact x2_fa|apply free_vm; vmc]. Qed.
Lemma x3'_fb q0_ q1_ q2_ : free BF (snd3 q0_) -> free BF (snd3 q1_) -> free BF (snd3 q2_) -> free BF (snd3 (x3' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold x3'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma x3_fb : free BF (snd3 x3). Proof. apply x3'_fb; [exact x1_fb|exact x2_fb|apply free_vm; vmc]. Qed.
Lemma lookup_out (l : list (Tm name)) : forall (r r' : Sub name) i, sub_len r = sub_len r' -> sub_len r + length l <= i -> sub_lookup r i = sub_lookup r' i -> forall l', length l' = length l -> sub_lookup (fold_left sub_extend l r) i = sub_lookup (fold_left sub_extend l' r') i.
Proof.
  induction l as [|t l IH]; intros r r' i e h k [|t' l'] el; try discriminate; cbn [fold_left length] in *; [exact k|]. apply IH; cbn [sub_len sub_lookup]; try lia.
  destruct (Nat.eqb_spec i (sub_len r)), (Nat.eqb_spec i (sub_len r')); try lia. exact k.
Qed.
Lemma free_at B t (a a' : list (Tm name)) : free B t -> length a' = length a -> Forall (fun k => nth k a (v 0) = nth k a' (v 0)) (filter (fun k => negb (mem_ k B)) (seq 0 (length a))) -> sub_ t a = sub_ t a'.
Proof.
  intros h e hf. unfold sub_. apply h. intros x hx. destruct (Nat.ltb_spec x (length a)) as [lt|ge].
  - unfold list_sub. rewrite !list_sub_at by (cbn [sub_len]; lia). cbn [sub_len Nat.ltb Nat.leb]. rewrite Nat.sub_0_r. rewrite Forall_forall in hf. apply hf. apply filter_In. split; [apply in_seq; lia|now rewrite hx].
  - unfold list_sub. apply lookup_out; [reflexivity|cbn [sub_len]; lia|reflexivity|exact e].
Qed.
Lemma q3t_1 f (q : trip) : fst3 (q3t f q) = f (fst3 q). Proof. now destruct q as [[? ?] ?]. Qed.
Lemma q3t_2 f (q : trip) : snd3 (q3t f q) = f (snd3 q). Proof. now destruct q as [[? ?] ?]. Qed.
