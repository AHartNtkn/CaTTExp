(* A kit with a named ⊤, BREP, FULL and SUB, using the joined hook of
   Kernel/ObjectHook.v (written for the honesty review of PR 2129). Its
   theorems give stability and naturality only: the instance in Names.v must
   choose as_full, as_sub and is_top correctly; is_top accepts only the real ⊤. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith Subst GrayMarks GrayMarksSubst DesHeads DesInterfaces
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Definitions Kernel.Brep Kernel.BrepNatural
  Kernel.Fuel Kernel.Full Kernel.FullMark Kernel.FullNatural Kernel.Sub Kernel.SubMark Kernel.SubNatural
  Kernel.ObjectGrades Kernel.ObjectHook.
Import ListNotations.
Inductive name := n_top | n_brep (b : brep_name) | n_full (n : full_name) | n_sub (n : sub_name).
Definition name_eqb a b := match a, b with
  | n_top, n_top => true | n_brep p, n_brep q => brep_eqb p q
  | n_full p, n_full q => full_eqb p q | n_sub p, n_sub q => sub_eqb p q | _, _ => false end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; f_equal; auto using brep_eqb_sound, full_eqb_sound, sub_eqb_sound. Qed.
Lemma name_eqb_refl a : name_eqb a a = true.
Proof. destruct a; cbn; auto using brep_eqb_refl, full_eqb_refl, sub_eqb_refl. Qed.
Definition names : Signature := {| constants := name; eqb_const := name_eqb; eqb_const_sound := name_eqb_sound;
  const_ty := fun _ => star; valid := fun _ => Empty_set; valid_dec := fun _ => None |}.
Definition top_obj : Tm name := former n_top d_nil sub_empty.
Definition is_top (t : Tm name) := match t with former n_top d_nil sub_empty => true | _ => false end.
Definition rules (k : name) (ix : Data name) : option (rule name) := match k, ix with
  | n_top, d_nil => Some (plain_rule 0 empty [] star [] no_verdict false)
  | n_brep b, ix => brep_rule n_brep name_eqb b ix
  | n_full n, ix => full_rule n_full is_top n ix
  | n_sub n, ix => sub_rule n_sub is_top n ix | _, _ => None end.
Definition known k ix := match rules k ix with Some _ => true | None => false end.
Definition as_brep k := match k with n_brep b => Some b | _ => None end.
Definition as_full k := match k with n_full n => Some n | _ => None end.
Definition as_sub k := match k with n_sub n => Some n | _ => None end.
Lemma as_brep_sound k b : as_brep k = Some b -> k = n_brep b.
Proof. destruct k; try discriminate. now intros [= ->]. Qed.
Definition kit : formers name := {| rule_of := rules;
  hook := Some (kernel_hooks names as_brep as_full as_sub is_top known); evidence := no_evidence |}.
Lemma top_closed T : is_top T = true -> T = top_obj.
Proof. destruct T as [| | |[| | |] [| | | |] []]; try discriminate. reflexivity. Qed.
Lemma top_kept defs : plain names kit defs -> forall T, is_top T = true -> is_top (unfold_tm names defs T) = true.
Proof. intros separate T t. rewrite (top_closed T t). unfold top_obj. cbn [unfold_tm]. now rewrite (separate n_top d_nil _ eq_refl). Qed.
Lemma kit_natural : natural names kit.
Proof.
  intros defs k ix r separate bodies. destruct k as [|b|n|n].
  - destruct ix; try discriminate. intros [= <-]. reflexivity.
  - apply (brep_natural names n_brep name_eqb defs name_eqb_sound name_eqb_refl); [|exact bodies]. intros m i r' f. exact (separate (n_brep m) i r' f).
  - apply (full_natural names n_full is_top defs); [|exact bodies|exact (top_kept defs separate)].
    intros m i r' f. exact (separate (n_full m) i r' f).
  - apply (sub_natural names n_sub is_top defs); [|exact bodies|exact (top_kept defs separate)].
    intros m i r' f. exact (separate (n_sub m) i r' f).
Qed.
Lemma kit_stable : hook_stable (hook kit).
Proof. exact (kernel_stable names as_brep as_full as_sub is_top known name_eqb_refl). Qed.
Lemma kit_hooks_natural : hook_natural names kit.
Proof.
  assert (free : forall defs, plain names kit defs -> forall k ix, known k ix = true -> defs k = None).
  { intros defs s k ix kn. unfold known in kn. destruct (rules k ix) eqn:f; [exact (s k ix _ f)|discriminate]. }
  assert (grows : forall defs, plain names kit defs -> scoped_bodies names defs ->
    forall k ix, known k ix = true -> known k (unfold_data names defs ix) = true).
  { intros defs s b k ix kn. unfold known in *. destruct (rules k ix) eqn:f; [|discriminate].
    pose proof (kit_natural defs k ix _ s b f) as e. cbn [kit rule_of] in e. now rewrite e. }
  split.
  - intros defs t A s b. exact (kernel_cells_natural names as_brep as_full as_sub is_top known name_eqb_refl defs b
      (free defs s) (grows defs s b) (top_kept defs s) t A).
  - intros defs ms t s b. exact (kernel_objects_natural names n_brep as_brep as_brep_sound as_full as_sub is_top known name_eqb_refl defs b
      (fun m i r f => s (n_brep m) i r f) (free defs s) (grows defs s b) (top_kept defs s) ms t).
Qed.
Print Assumptions kit_stable. Print Assumptions kit_hooks_natural. Print Assumptions kernel_stable.

Definition infer ms (G : Ctx name) t := infer_kernel names kit 40 (top names ms (len G)) G t.
Definition judge ms (G : Ctx name) t := kernel_judge names kit (top names ms (len G)) G t.
Definition ctx (As : list (Ty name)) := fold_left (@extend name) As empty.
Definition Q := ctx [star]. Definition L := @var name 0.
Definition ixS := sub_ix Q [] top_obj L.
Definition S1 := sub_head n_sub s_form [[inv]] [] ixS (subs [L]).
Definition I1 := sub_head n_sub s_iota [[inv]] [] ixS (subs [L]).
(* SUB's mark, in the joint kernel *)
Definition G6 := ctx [star; arr star top_obj S1; arr star top_obj S1; arr (arr star top_obj S1) (var 1) (var 2)].
Definition w6 := whisk 2 top_obj S1 (subs [var 1; var 2]) (var 3) L I1.
(* FULL's mark, in the joint kernel *)
Definition A0 : Ty name := arr star top_obj L.
Definition Fu ms := full_at n_full ms (full_ix Q [] top_obj L A0 (var 1)) (subs [L]).
Definition Io ms := iota_at n_full ms (full_ix Q [] top_obj L A0 (var 1)) (subs [L]).
Definition G1 ms := ctx [star; arr star top_obj (Fu ms)].
Definition p1 ms := comp top_obj (Fu ms) (var 1) L (Io ms).
Goal (exists B, infer [] G6 w6 = Some B) /\ jinv (judge [] G6 w6) = true /\
  infer [] (G1 [inv]) (p1 [inv]) = Some (arr star top_obj L) /\ jinv (judge [] (G1 [inv]) (p1 [inv])) = true.
Proof. repeat split; try (eexists); vm_compute; reflexivity. Qed.
(* One 2-cell that both mark: c(x) = (x ◃ a) ▹ ι for a : f ⇒ g : L → Sub(M; [inv]) over (M, L, f, g, a).
   FULL gives ps, SUB gives inv. x is entry 5. *)
Definition M := @var name 0. Definition L' := @var name 1.
Definition SM := sub_head n_sub s_form [[inv]] [] ixS (subs [M]).
Definition IM := sub_head n_sub s_iota [[inv]] [] ixS (subs [M]).
Definition Q5 := ctx [star; star; arr star L' SM; arr star L' SM; arr (arr star L' SM) (var 2) (var 3)].
Definition lw : Ctx name := ctx [star; star; arr star (var 0) (var 1); star; arr star (var 1) (var 3); arr star (var 1) (var 3); arr (arr star (var 1) (var 3)) (var 4) (var 5)].
Definition left_whisk W X x Y f g a := coh lw (arr (arr star (var 0) (var 3)) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (comp (var 0) (var 1) (var 2) (var 3) (var 5))) (subs [W; X; x; Y; f; g; a]).
Definition c5 x := whisk 2 top_obj SM (subs [comp top_obj L' x SM (var 2); comp top_obj L' x SM (var 3)]) (left_whisk top_obj L' x SM (var 2) (var 3) (var 4)) M IM.
Definition A5 := whisk_ty 2 top_obj SM (subs [comp top_obj L' (var 5) SM (var 2); comp top_obj L' (var 5) SM (var 3)]) (left_whisk top_obj L' (var 5) SM (var 2) (var 3) (var 4)) M IM.
Definition ix5 := full_ix Q5 [] top_obj L' A5 (c5 (var 5)).
Definition F5 := full_at n_full [ps_mark] ix5 (id_sub_n name 5).
Definition I5 := iota_at n_full [ps_mark] ix5 (id_sub_n name 5).
Definition G5 := extend Q5 (arr star top_obj F5).
Definition t5 := c5 (comp top_obj F5 (var 5) L' I5).
Eval vm_compute in (infer [] Q5 F5, match infer [] G5 t5 with Some _ => true | None => false end).
Eval vm_compute in (full_cells names as_full is_top known t5 star, sub_cells names as_sub is_top known t5 star, judge [] G5 t5).
(* Objects: FULL's grade reaches BREP's recursion *)
Definition Qx := ctx [star; arr star top_obj L].
Definition obj x := full_at n_full [] (full_ix Qx [] top_obj L A0 (var 2)) (subs [L; x]).
Definition ixo := full_ix Q [] top_obj L star (obj (var 1)).
Definition Fo := full_at n_full [grpd 3] ixo (subs [L]).
Definition Io' := iota_at n_full [grpd 3] ixo (subs [L]).
Definition po := comp top_obj Fo (var 1) L Io'.
Definition Go := ctx [star; arr star top_obj Fo].
Definition nat_sig : Ctx name := ctx [star; star; arr star (var 0) (var 1); arr star (var 1) (var 1)].
Definition N a := forall_at n_brep nat_sig [] 1 1 (subs [a]).
Eval vm_compute in (infer [] Go (N (obj po)), object_grades (hook kit) [] (obj po), object_grades (hook kit) [] (N (obj po)), object_grades (hook kit) [] (N (obj (var 1)))).
