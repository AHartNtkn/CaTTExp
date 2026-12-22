From Stdlib Require Import Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith Subst GrayMarks GrayMarksSubst DesHeads DesInterfaces
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Definitions Kernel.Brep Kernel.BrepNatural
  Kernel.Substitution Kernel.Presupposition Kernel.Registry Kernel.Fuel Kernel.BrepResults
  Kernel.Full Kernel.FullMark Kernel.Sub Kernel.SubMark Kernel.SubNatural Kernel.SubResults Kernel.SubFuel.
Import ListNotations.

(* SUB in a kernel of its names and a ⊤ (as in Kernel/FullExamples.v, the
   ⊤ is a named former that nobody claims is terminal). *)
Inductive name := n_top | n_sub (n : sub_name).

Definition name_eqb a b :=
  match a, b with
  | n_top, n_top => true
  | n_sub p, n_sub q => sub_eqb p q
  | _, _ => false
  end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof. destruct a, b; cbn [name_eqb]; try discriminate; intros e; try reflexivity. f_equal. now apply sub_eqb_sound. Qed.
Lemma name_eqb_refl a : name_eqb a a = true.
Proof. destruct a; cbn [name_eqb]; [reflexivity|apply sub_eqb_refl]. Qed.

Definition names : Signature :=
  {| constants := name; eqb_const := name_eqb; eqb_const_sound := name_eqb_sound;
     const_ty := fun _ => star; valid := fun _ => Empty_set; valid_dec := fun _ => None |}.

Definition top_obj : Tm name := former n_top d_nil sub_empty.
Definition is_top (t : Tm name) := match t with former n_top d_nil sub_empty => true | _ => false end.

Definition rules (k : name) (ix : Data name) : option (rule name) :=
  match k, ix with
  | n_top, d_nil => Some (plain_rule 0 empty [] star [] no_verdict false)
  | n_sub n, ix => sub_rule n_sub is_top n ix
  | _, _ => None
  end.
Definition known k ix := match rules k ix with Some _ => true | None => false end.
Definition as_sub k := match k with n_sub n => Some n | _ => None end.

Definition hooks_of : hooks name :=
  {| cell_hook := sub_cells names as_sub is_top known; object_hook := fun _ _ => [] |}.
Definition kit : formers name := {| rule_of := rules; hook := Some hooks_of; evidence := no_evidence |}.

(* The obligations of the kit *)
Lemma top_closed T : is_top T = true -> T = top_obj.
Proof. destruct T as [| | |[|] [| | | |] []]; try discriminate. reflexivity. Qed.

Lemma kit_natural : natural names kit.
Proof.
  intros defs k ix r separate bodies. destruct k as [|n].
  - destruct ix; try discriminate. intros [= <-]. reflexivity.
  - apply (sub_natural names n_sub is_top defs); [|exact bodies|].
    + intros m ix' r' found. exact (separate (n_sub m) ix' r' found).
    + intros T top. rewrite (top_closed T top). unfold top_obj. cbn [unfold_tm].
      now rewrite (separate n_top d_nil _ eq_refl).
Qed.

Lemma no_objects ms t : object_grades (hook kit) ms t = declared_grades ms t.
Proof. unfold object_grades. cbn [hook kit hooks_of object_hook]. apply app_nil_r. Qed.

Lemma kit_stable : hook_stable (hook kit).
Proof.
  split.
  - intros r t A _ _. apply verdict_of_incl. intros m. apply sub_marks_subst. exact name_eqb_refl.
  - intros ms ns r t scope kept g here. rewrite no_objects in here.
    apply declared_at in here as (x & -> & here). now apply (kept x).
Qed.

Lemma kit_hooks_natural : hook_natural names kit.
Proof.
  assert (free : forall defs, plain names kit defs -> forall k ix, known k ix = true -> defs k = None).
  { intros defs separate k ix kn. unfold known in kn. destruct (rules k ix) eqn:found; [|discriminate].
    exact (separate k ix _ found). }
  assert (grows : forall defs, plain names kit defs -> scoped_bodies names defs ->
    forall k ix, known k ix = true -> known k (unfold_data names defs ix) = true).
  { intros defs separate bodies k ix kn. unfold known in *. destruct (rules k ix) eqn:found; [|discriminate].
    pose proof (kit_natural defs k ix _ separate bodies found) as e. cbn [kit rule_of] in e. now rewrite e. }
  assert (top : forall defs, plain names kit defs -> forall T, is_top T = true -> is_top (unfold_tm names defs T) = true).
  { intros defs separate T t. rewrite (top_closed T t). unfold top_obj. cbn [unfold_tm].
    now rewrite (separate n_top d_nil _ eq_refl). }
  split.
  - intros defs t A separate bodies. apply verdict_of_incl. intros m.
    exact (sub_marks_unfold names as_sub is_top known name_eqb_refl defs bodies
      (free defs separate) (grows defs separate bodies) (top defs separate) t A m).
  - intros defs ms t separate bodies g here. rewrite no_objects in here. rewrite no_objects.
    exists g. split; [reflexivity|]. apply declared_at in here as (x & -> & here). apply declared_at. now exists x.
Qed.

Lemma kit_results larger : kernel_le names (without_evidence kit) larger -> hook_stable (hook larger) ->
  evidence_good names larger ->
  forall k ix r, rules k ix = Some r -> head (rule_of larger) k ix = Some r -> result_typed names larger r ix.
Proof.
  intros _ _ _ k ix r found _. destruct k as [|n].
  - destruct ix; try discriminate. injection found as <-.
    intros env _ _ _ premises. exact (premise_last names larger _ _ _ _ _ _ _ premises).
  - exact (sub_results_typed names larger n_sub is_top n ix r found).
Qed.
Definition no_reserved (_ : name) := false.
Lemma kit_unreserved k ix r : rules k ix = Some r -> no_reserved k = false.
Proof. reflexivity. Qed.
Definition kit_conservative := registered_conservative names kit no_reserved
  kit_natural kit_stable kit_hooks_natural kit_results kit_unreserved.
Definition kit_type := registered_type names kit no_reserved
  kit_natural kit_stable kit_hooks_natural kit_results kit_unreserved.
Definition rank_of (k : name) := match k with n_top => 0 | n_sub n => sub_rank (s_kind n) end.
Lemma kit_ranked : ranked names kit rank_of.
Proof.
  intros k ix r found h here. destruct k as [|n].
  - destruct ix; try discriminate. injection found as <-. destruct here as [<-|[]]. cbn. lia.
  - exact (sub_ranked names n_sub is_top rank_of (fun _ => eq_refl) n ix r found h here).
Qed.

(* Examples *)
Definition here ms (G : Ctx name) := top names ms (len G).
Definition infer ms G t := infer_kernel names kit 40 (here ms G) G t.
Definition judge ms G t := kernel_judge names kit (here ms G) G t.
Definition rejected ms (G : Ctx name) t A := refuted names kit 40 (here ms G) G t A = true.
Lemma rejected_sound ms G t A : rejected ms G t A -> ok_tm names kit (here ms G) G t A -> False.
Proof. apply refuted_sound. exact name_eqb_refl. Qed.

Definition ctx (As : list (Ty name)) := fold_left (@extend name) As empty.
Abbreviation comp := (@comp name).
Abbreviation subs := (@subs name).
Definition one (t : Tm name) := subs [t].

Definition Q : Ctx name := ctx [star].
Definition ixS : Data name := sub_ix Q [] top_obj (var 0).
Definition Su ls tl (L : Tm name) := sub_head n_sub s_form ls tl ixS (one L).
Definition Io ls tl (L : Tm name) := sub_head n_sub s_iota ls tl ixS (one L).

(* Profiles: the level-1 cells inv (ls1), the groupoid core (tail inv), none *)
Definition ls1 : list (list mark) := [[inv]].
Example sub_typed : infer [] (ctx [star]) (Su ls1 [] (var 0)) = Some star /\
  infer [] (ctx [star]) (Io ls1 [] (var 0)) = Some (arr star (Su ls1 [] (var 0)) (var 0)).
Proof. split; vm_compute; reflexivity. Qed.

(* (SUB-uni): ⟨h⟩ and ε over P = (L, W, h) *)
Definition P3 := ctx [star; star; arr star (var 1) (var 0)].
Definition intro_ix := sub_over P3 [] Q [] (one (var 0)) top_obj (var 0) (d_tm (var 1) (d_tm (var 2) d_nil)).
Definition intro ls tl := sub_head n_sub s_intro ls tl intro_ix (id_sub_n name 3).
Definition eps ls tl := sub_head n_sub s_eps ls tl intro_ix (id_sub_n name 3).
(* With no requirement ⟨h⟩ forms; with the level premise "α ▹ h ms₁" checked
   and empty, too *)
Example intro_free : infer [] P3 (intro [] []) = Some (arr star (var 1) (Su [] [] (var 0))) /\
  infer [] P3 (intro [[]] []) = Some (arr star (var 1) (Su [[]] [] (var 0))).
Proof. split; vm_compute; reflexivity. Qed.
(* The level premise α ▹ h inv fails for a generic h, and so does the tail *)
Example intro_refused : rejected [] P3 (intro ls1 []) (arr star (var 1) (Su ls1 [] (var 0))) /\
  rejected [] P3 (intro [] [inv]) (arr star (var 1) (Su [] [inv] (var 0))).
Proof. split; vm_compute; reflexivity. Qed.
Example eps_inv : infer [] P3 (eps [] []) =
    Some (arr (arr star (var 1) (var 0)) (comp (var 1) (Su [] [] (var 0)) (intro [] []) (var 0) (Io [] [] (var 0))) (var 2)) /\
  jinv (judge [] P3 (eps [] [])) = true.
Proof. split; vm_compute; reflexivity. Qed.

(* (SUB-cons) at k = 1: e : f ; ι ⇒ g ; ι over P = (L, W, f, g, e), at the
   profile ls1, where ⟨–⟩ on cells needs a component premise *)
Definition S1 := Su ls1 [] (var 0).
Definition I1 := Io ls1 [] (var 0).
Definition e4 : Ty name := arr (arr star (var 1) (var 0)) (comp (var 1) S1 (var 2) (var 0) I1) (comp (var 1) S1 (var 3) (var 0) I1).
Definition P4 := ctx [star; star; arr star (var 1) S1; arr star (var 1) S1; e4].
Definition cons_ix := sub_over P4 [] Q [] (one (var 0)) top_obj (var 0) (d_tm (var 1) (d_sub (subs [var 2; var 3]) (d_tm (var 4) d_nil))).
Definition cons := sub_head n_sub s_cons ls1 [] cons_ix (id_sub_n name 5).
Definition cons_cmp := sub_head n_sub s_cons_cmp ls1 [] cons_ix (id_sub_n name 5).
Example cons_typed : infer [(4, inv)] P4 cons = Some (arr (arr star (var 1) S1) (var 2) (var 3)) /\
  jinv (judge [(4, inv)] P4 cons) = true.
Proof. split; vm_compute; reflexivity. Qed.
Example cons_cmp_typed : infer [(4, inv)] P4 cons_cmp =
    Some (arr e4 (whisk 2 (var 1) S1 (subs [var 2; var 3]) cons (var 0) I1) (var 4)) /\
  jinv (judge [(4, inv)] P4 cons_cmp) = true.
Proof. split; vm_compute; reflexivity. Qed.
(* e must be inv *)
Example cons_refused : rejected [] P4 cons (arr (arr star (var 1) S1) (var 2) (var 3)).
Proof. vm_compute. reflexivity. Qed.

(* The derived η_f : ⟨f ; ι⟩ ⇒ f, inv, at the profile ls1 *)
Definition P5 := ctx [star; star; arr star (var 1) S1].
Definition h5 := comp (var 1) S1 (var 2) (var 0) I1.
Definition eta5 := sub_eta_of n_sub ls1 [] P5 [] Q [] (one (var 0)) top_obj (var 0) (var 1) (var 2).
Definition eta_tri5 := sub_eta_triangle_of n_sub ls1 [] P5 [] Q [] (one (var 0)) top_obj (var 0) (var 1) (var 2).
Definition N5 := sub_intro_of n_sub ls1 [] P5 [] Q [] (one (var 0)) top_obj (var 0) (var 1) h5.
Example eta_typed : infer [] P5 eta5 = Some (arr (arr star (var 1) S1) N5 (var 2)) /\
  jinv (judge [] P5 eta5) = true /\ jinv (judge [] P5 eta_tri5) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
Example eta_triangle_typed : exists B, infer [] P5 eta_tri5 = Some B.
Proof. vm_compute. eexists. reflexivity. Qed.

(* (SUB-mark): θ ▹ ι is inv for a level-1 cell θ of 𝒦(⊤, Sub(L; ls1)) *)
Definition G6 := ctx [star; arr star top_obj S1; arr star top_obj S1; arr (arr star top_obj S1) (var 1) (var 2)].
Definition w6 := whisk 2 top_obj S1 (subs [var 1; var 2]) (var 3) (var 0) I1.
Example mark_typed : exists B, infer [] G6 w6 = Some B.
Proof. vm_compute. eexists. reflexivity. Qed.
Example mark_inv : jinv (judge [] G6 w6) = true.
Proof. vm_compute. reflexivity. Qed.
(* over a domain that is not ⊤ there is no mark *)
Definition G7 := ctx [star; star; arr star (var 1) S1; arr star (var 1) S1; arr (arr star (var 1) S1) (var 2) (var 3)].
Definition w7 := whisk 2 (var 1) S1 (subs [var 2; var 3]) (var 4) (var 0) I1.
Example mark_needs_top : jinv (judge [] G7 w7) = false.
Proof. vm_compute. reflexivity. Qed.

(* (SUB-tail): at the groupoid core every cell of 𝒦(W, Sub) is inv, and its
   image under ι too *)
Definition Sg := Su [] [inv] (var 0).
Definition Ig := Io [] [inv] (var 0).
Definition G8 := ctx [star; star; arr star (var 1) Sg; arr star (var 1) Sg; arr (arr star (var 1) Sg) (var 2) (var 3)].
Definition w8 := whisk 2 (var 1) Sg (subs [var 2; var 3]) (var 4) (var 0) Ig.
Example tail_inv : jinv (judge [] G8 (var 4)) = true /\ jinv (judge [] G8 w8) = true.
Proof. split; vm_compute; reflexivity. Qed.
(* at ls1 the tail is empty, so a cell of 𝒦(W, Sub) is not inv *)
Example no_tail : jinv (judge [] G7 (var 4)) = false.
Proof. vm_compute. reflexivity. Qed.

(* Profile entries are ∅ or inv only *)
Example profiles_refused : rules (n_sub (mk_sub s_form [[ps_mark]] [])) ixS = None /\
  rules (n_sub (mk_sub s_form [] [ps_mark])) ixS = None /\ rules (n_sub (mk_sub s_form [[grpd 0]] [grpd 3])) ixS = None.
Proof. repeat split; reflexivity. Qed.

(* η at the groupoid core: ⟨f ; ι⟩'s tail premise is met by the whisker clause *)
Definition P5g := ctx [star; star; arr star (var 1) Sg].
Definition eta5g := sub_eta_of n_sub [] [inv] P5g [] Q [] (one (var 0)) top_obj (var 0) (var 1) (var 2).
Definition tri5g := sub_eta_triangle_of n_sub [] [inv] P5g [] Q [] (one (var 0)) top_obj (var 0) (var 1) (var 2).
Definition N5g := sub_intro_of n_sub [] [inv] P5g [] Q [] (one (var 0)) top_obj (var 0) (var 1) (comp (var 1) Sg (var 2) (var 0) Ig).
Example core_eta : infer [] P5g eta5g = Some (arr (arr star (var 1) Sg) N5g (var 2)) /\
  jinv (judge [] P5g eta5g) = true /\ jinv (judge [] P5g tri5g) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
Example core_triangle : infer [] P5g tri5g = Some (arr
  (arr (whisk_ty 1 (var 1) Sg (subs [N5g; var 2]) N5g (var 0) Ig) (whisk 1 (var 1) Sg (subs [N5g; var 2]) N5g (var 0) Ig)
       (whisk 1 (var 1) Sg (subs [N5g; var 2]) (var 2) (var 0) Ig))
  (whisk 2 (var 1) Sg (subs [N5g; var 2]) eta5g (var 0) Ig)
  (sub_eps_of n_sub [] [inv] P5g [] Q [] (one (var 0)) top_obj (var 0) (var 1) (comp (var 1) Sg (var 2) (var 0) Ig))).
Proof. vm_compute. reflexivity. Qed.

(* A two-level profile ([], [inv]; ∅): the level-1 whisker has no mark, the level-2 one is inv,
   a level-2 cell of 𝒦(⊤, Sub) itself is not (no tail), and ⟨h⟩ needs the level-2 premise *)
Definition l2 : list (list mark) := [[]; [inv]].
Definition S2 := Su l2 [] (var 0).
Definition I2 := Io l2 [] (var 0).
Definition G9 := ctx [star; arr star top_obj S2; arr star top_obj S2; arr (arr star top_obj S2) (var 1) (var 2)].
Definition w9 := whisk 2 top_obj S2 (subs [var 1; var 2]) (var 3) (var 0) I2.
Definition c1 := arr (arr star top_obj S2) (var 1) (var 2).
Definition G10 := ctx [star; arr star top_obj S2; arr star top_obj S2; c1; c1; arr c1 (var 3) (var 4)].
Definition w10 := whisk 3 top_obj S2 (subs [var 1; var 2; var 3; var 4]) (var 5) (var 0) I2.
Example two_levels : jinv (judge [] G9 w9) = false /\ jinv (judge [] G10 w10) = true /\ jinv (judge [] G10 (var 5)) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.
Example two_levels_typed : (exists B, infer [] G9 w9 = Some B) /\ (exists B, infer [] G10 w10 = Some B).
Proof. split; vm_compute; eexists; reflexivity. Qed.
Definition intro2 := sub_head n_sub s_intro l2 [] intro_ix (id_sub_n name 3).
Definition P5b := ctx [star; star; arr star (var 1) S2].
Definition eta5b := sub_eta_of n_sub l2 [] P5b [] Q [] (one (var 0)) top_obj (var 0) (var 1) (var 2).
Example two_levels_intro : rejected [] P3 intro2 (arr star (var 1) S2) /\ (exists B, infer [] P5b eta5b = Some B).
Proof. split; [vm_compute; reflexivity|vm_compute; eexists; reflexivity]. Qed.

(* (SUB-cons) at k = 2 *)
Definition cuu := arr (arr star (var 1) S1) (var 2) (var 3).
Definition wu := whisk 2 (var 1) S1 (subs [var 2; var 3]) (var 4) (var 0) I1.
Definition wu' := whisk 2 (var 1) S1 (subs [var 2; var 3]) (var 5) (var 0) I1.
Definition wty2 := whisk_ty 2 (var 1) S1 (subs [var 2; var 3]) (var 4) (var 0) I1.
Definition P6 := ctx [star; star; arr star (var 1) S1; arr star (var 1) S1; cuu; cuu; arr wty2 wu wu'].
Definition c2_ix := sub_over P6 [] Q [] (one (var 0)) top_obj (var 0) (d_tm (var 1) (d_sub (subs [var 2; var 3; var 4; var 5]) (d_tm (var 6) d_nil))).
Definition cons2 := sub_head n_sub s_cons ls1 [] c2_ix (id_sub_n name 7).
Example cons_level2 : infer [(6, inv)] P6 cons2 = Some (arr cuu (var 4) (var 5)) /\ rejected [] P6 cons2 (arr cuu (var 4) (var 5)).
Proof. split; vm_compute; reflexivity. Qed.

Print Assumptions kit_conservative.
Print Assumptions kit_type.
Print Assumptions kit_ranked.
Print Assumptions eta_typed.
