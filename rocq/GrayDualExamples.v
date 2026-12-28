From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp Require Import Syntax Pasting TypingWith CheckWith PasteTree Duality PasteDual GraySupport GrayDual Pure CattSide.
Import ListNotations.
Notation K := Empty_set. Notation v := (@var K). Notation st := (@star K).
Definition dk (k:K) := k.
Notation dty := (dual_ty dk pcd pct pcq). Notation dtm := (dual_tm dk pcd pct pcq). Notation dctx := (dual_ctx dk pcd pct pcq).
(* 2: concrete Gray terms *)
Definition o x y := arr st (v x) (v y).
Definition subs (l:list (Tm K)) := fold_left (@sub_extend K) l sub_empty.
Definition T c r := @ctx_of K (br c r).
Definition e1 := br leaf leaf.
Definition C2 : Ctx K := @ctx_of K (br leaf e1).            (* x y f z g *)
Definition cmp x y f z g := coh C2 (o 0 3) (subs [x;y;f;z;g]).
Definition V : Ctx K := @ctx_of K (br (br leaf e1) leaf).   (* x y f g a h b *)
Definition vc x y f g a h b := coh V (arr (o 0 1) (v 2) (v 5)) (subs [x;y;f;g;a;h;b]).
Definition WR : Ctx K := @ctx_of K (br e1 e1).              (* x y f g a z h *)
Definition wr x y f g a z h := coh WR (arr (o 0 5) (cmp (v 0) (v 1) (v 2) (v 5) (v 6)) (cmp (v 0) (v 1) (v 3) (v 5) (v 6))) (subs [x;y;f;g;a;z;h]).
Definition WL : Ctx K := @ctx_of K (br leaf (br e1 leaf)).  (* x y f z g h b *)
Definition wl x y f z g h b := coh WL (arr (o 0 3) (cmp (v 0) (v 1) (v 2) (v 3) (v 4)) (cmp (v 0) (v 1) (v 2) (v 3) (v 5))) (subs [x;y;f;z;g;h;b]).
Definition X : Ctx K := @ctx_of K (br e1 (br e1 leaf)).      (* x y f g a z h k b *)
Definition c i j := cmp (v 0) (v 1) (v i) (v 5) (v j).
Definition xA := arr (o 0 5) (c 2 6) (c 3 7).
Definition t1 := vc (v 0) (v 5) (c 2 6) (c 3 6) (wr (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (c 3 7) (wl (v 0) (v 1) (v 3) (v 5) (v 6) (v 7) (v 8)).
Definition t2 := vc (v 0) (v 5) (c 2 6) (c 2 7) (wl (v 0) (v 1) (v 2) (v 5) (v 6) (v 7) (v 8)) (c 3 7) (wr (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7)).
Definition ids := map v (seq 0 9).
Definition swp s t := coh X (arr xA s t) (subs ids).
Definition assoc3 := @ctx_of K (br (br leaf (br leaf e1)) leaf). (* x y f g a h b k c *)
Definition vv i j a k b := vc (v 0) (v 1) (v i) (v j) a (v k) b.
Definition as3 := coh assoc3 (arr (arr (o 0 1) (v 2) (v 7)) (vv 2 5 (vv 2 3 (v 4) 5 (v 6)) 7 (v 8)) (vv 2 3 (v 4) 7 (vv 3 5 (v 6) 7 (v 8)))) (subs ids).
Definition isok G t := (match infer_pure G t with Some A => true | None => false end, match infer_pure (dctx G) (dtm t) with Some A => true | None => false end).
Eval vm_compute in (isok X t1, isok X t2, isok X (swp t1 t2), isok X (swp t2 t1), isok assoc3 as3).
Goal infer_pure (dctx assoc3) (dtm as3) = option_map dty (infer_pure assoc3 as3). vm_compute. reflexivity. Qed.
Goal (exists s, s = swp t1 t2 /\ infer_pure X s <> None /\ infer_pure (dctx X) (dtm s) = option_map dty (infer_pure X s)) \/ (exists s, s = swp t2 t1 /\ infer_pure X s <> None /\ infer_pure (dctx X) (dtm s) = option_map dty (infer_pure X s)).
Proof. first [left; eexists; split; [reflexivity|]; split; [vm_compute; discriminate|vm_compute; reflexivity] | right; eexists; split; [reflexivity|]; split; [vm_compute; discriminate|vm_compute; reflexivity]]. Qed.
(* 3: side_dual as stated, for raw ill-typed terms, at the Gray side condition *)
Definition E9 : Ctx K := @ctx_of K (br (br (br leaf leaf) e1) leaf). (* x y f g a a' F h b *)
Eval vm_compute in (map (pcq E9) (seq 0 9)).
Definition D2 : Ctx K := @ctx_of K (br e1 leaf).
(* the value of F at a, with the last two arguments missing: they are read by the dual *)
Definition bad := coh E9 (arr (arr (o 0 1) (v 2) (v 3)) (v 4) (v 5)) (subs [v 0; v 0; v 0; v 0; v 0; v 0; v 4]).
Eval vm_compute in (gray_side D2 (arr (o 0 1) (v 2) (v 3)) bad (v 4),
  match pct D2 (dty (arr (arr (o 0 1) (v 2) (v 3)) bad (v 4))) with arr A' t' u' => gray_side (pcd D2) A' t' u' | _ => true end).
Definition side_dual_raw (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool) := forall D A t u A' t' u', pasting D -> side D A t u = true -> pct D (dty (arr A t u)) = arr A' t' u' -> side (pcd D) A' t' u' = true.
Goal side_dual_raw gray_side -> False.
Proof. intros h. pose proof (h D2 (arr (o 0 1) (v 2) (v 3)) bad (v 4) _ _ _ (ctx_of_pasting _) ltac:(vm_compute; reflexivity) eq_refl) as e. vm_compute in e. discriminate e. Qed.

(* 4: the new theorem *)
Print Assumptions supports_dual. Print Assumptions gray_side_dual. Print Assumptions gray_dual_wf_tm. Print Assumptions gray_dual_wf_ty. Print Assumptions pure_gray_dual.

Lemma via G t A : infer_pure G t = Some A -> infer_pure (dctx G) (dtm t) = Some (dty A).
Proof. intros e. apply infer_pure_correct, pure_gray_dual, infer_pure_correct, e. Qed.
Definition ty G t := match infer_pure G t with Some A => A | None => st end.
Definition uses G t (h : infer_pure G t = Some (ty G t)) := via G t _ h.
Definition u1 := uses X t1 ltac:(vm_compute; reflexivity).
Definition u2 := uses X t2 ltac:(vm_compute; reflexivity).
Definition u3 := uses assoc3 as3 ltac:(vm_compute; reflexivity).
(* exactly one direction of the interchanger is typed; via applies to it *)
Goal (infer_pure X (swp t1 t2) = None /\ infer_pure X (swp t2 t1) <> None) \/ (infer_pure X (swp t2 t1) = None /\ infer_pure X (swp t1 t2) <> None).
Proof. first [left; split; vm_compute; [reflexivity|discriminate] | right; split; vm_compute; [reflexivity|discriminate]]. Qed.
Definition u4 : { s & {A & infer_pure X s = Some A & infer_pure (dctx X) (dtm s) = Some (dty A)} & (s = swp t1 t2) + (s = swp t2 t1) }%type.
Proof. first [ exists (swp t1 t2); [exists (ty X (swp t1 t2)); [vm_compute; reflexivity|apply via; vm_compute; reflexivity]|auto]
 | exists (swp t2 t1); [exists (ty X (swp t2 t1)); [vm_compute; reflexivity|apply via; vm_compute; reflexivity]|auto]]. Qed.
(* D moves something: the context and the cells really change *)
Goal dctx X <> X. vm_compute. discriminate. Qed.
Goal dty (arr (o 0 1) (v 2) (v 3)) = arr (o 0 1) (v 3) (v 2). reflexivity. Qed.
(* 5: the bad example is excluded by the wf premise, and only by it *)
Goal wf_ty pure gray_side D2 (arr (o 0 1) (v 2) (v 3)) -> forall A, wf_tm pure gray_side D2 bad A -> False.
Proof. intros _ A d. apply infer_pure_correct in d. vm_compute in d. discriminate d. Qed.
(* the premise at the real test: gray_side_dual instantiated *)
Definition pure_side_dual := gray_side_dual pure gray_side (fun k => match k with end) dk.

(* 6: a signature with constants meets all hypotheses *)
Definition two : Signature := {| constants := bool; eqb_const := Bool.eqb;
  eqb_const_sound := fun a b => proj1 (Bool.eqb_true_iff a b);
  const_ty := fun b => if b then star else arr star (cst true) (cst true); valid := fun _ => unit; valid_dec := fun _ => Some tt |}.
Theorem two_dual G t A : wf_tm two gray_side G t A -> wf_tm two gray_side (dual_ctx (fun k=>k) pcd pct pcq G) (dual_tm (fun k=>k) pcd pct pcq t) (dual_ty (fun k=>k) pcd pct pcq A).
Proof.
  apply (gray_dual_wf_tm two).
  - intros []; simpl; auto.
  - intros [] _; simpl; [apply wf_star, wf_empty|].
    apply wf_arr; apply (wf_cst two gray_side empty true); [apply wf_empty|exact tt|apply wf_empty|exact tt].
  - intros []; simpl; auto.
  - intros []; reflexivity.
  - auto.
Qed.
Print Assumptions two_dual.
