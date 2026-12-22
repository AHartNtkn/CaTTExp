From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax TypingWith Subst GrayMarks GrayMarksSubst DesHeads DesInterfaces
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Definitions Kernel.Brep Kernel.BrepNatural
  Kernel.Substitution Kernel.Presupposition Kernel.Registry Kernel.Fuel Kernel.BrepResults
  Kernel.Full Kernel.FullMark Kernel.FullNatural Kernel.FullResults Kernel.FullFuel.
From Stdlib Require Import Lia.
Import ListNotations.

(* FULL in a kernel of its names and a ⊤. The kernel has no ⊤ yet
   (it is a finite limit, spec 06), so these examples name one: [top_obj], a
   former with no parameters. Nobody claims that it is terminal here; the
   examples test the rules and the FULL-mark hook. *)
Inductive name := n_top | n_full (n : full_name).

Definition name_eqb a b :=
  match a, b with
  | n_top, n_top => true
  | n_full p, n_full q => full_eqb p q
  | _, _ => false
  end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn [name_eqb]; try discriminate; intros e; try reflexivity; f_equal.
  now apply full_eqb_sound.
Qed.
Lemma name_eqb_refl a : name_eqb a a = true.
Proof. destruct a; cbn [name_eqb]; [reflexivity|apply full_eqb_refl]. Qed.

Definition names : Signature :=
  {| constants := name; eqb_const := name_eqb; eqb_const_sound := name_eqb_sound;
     const_ty := fun _ => star; valid := fun _ => Empty_set; valid_dec := fun _ => None |}.

Definition top_obj : Tm name := former n_top d_nil sub_empty.
Definition is_top (t : Tm name) := match t with former n_top d_nil sub_empty => true | _ => false end.

Definition rules (k : name) (ix : Data name) : option (rule name) :=
  match k, ix with
  | n_top, d_nil => Some (plain_rule 0 empty [] star [] no_verdict false)
  | n_full n, ix => full_rule n_full is_top n ix
  | _, _ => None
  end.
Definition known k ix := match rules k ix with Some _ => true | None => false end.
Definition as_full k := match k with n_full n => Some n | _ => None end.

Definition hooks_of : hooks name :=
  {| cell_hook := full_cells names as_full is_top known;
     object_hook := full_extra names as_full is_top known |}.
Definition kit : formers name := {| rule_of := rules; hook := Some hooks_of; evidence := no_evidence |}.

(* The obligations of the kit, from the generic lemmas *)
Lemma top_closed T : is_top T = true -> T = top_obj.
Proof. destruct T as [| | |[|] [| | | |] []]; try discriminate. reflexivity. Qed.

Lemma kit_natural : natural names kit.
Proof.
  intros defs k ix r separate bodies. destruct k as [|n].
  - destruct ix; try discriminate. intros [= <-]. reflexivity.
  - apply (full_natural names n_full is_top defs); [|exact bodies|].
    + intros m ix' r' found. exact (separate (n_full m) ix' r' found).
    + intros T top. rewrite (top_closed T top). unfold top_obj. cbn [unfold_tm]. now rewrite (separate n_top d_nil _ eq_refl).
Qed.

Lemma kit_stable : hook_stable (hook kit).
Proof.
  split.
  - intros r t A _ _. apply verdict_of_incl. intros m. apply full_marks_subst. exact name_eqb_refl.
  - intros ms ns r t scope kept g here. apply in_app_or in here as [here|here].
    + apply declared_at in here as (x & -> & here). now apply (kept x).
    + exists g. split; [reflexivity|]. apply in_or_app. right.
      exact (grades_of_incl _ _ (full_marks_subst names as_full is_top known name_eqb_refl r t) g here).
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
  { intros defs separate T t. rewrite (top_closed T t). unfold top_obj. cbn [unfold_tm]. now rewrite (separate n_top d_nil _ eq_refl). }
  split.
  - intros defs t A separate bodies. apply verdict_of_incl. intros m.
    exact (full_marks_unfold names as_full is_top known name_eqb_refl defs bodies
      (free defs separate) (grows defs separate bodies) (top defs separate) t m).
  - intros defs ms t separate bodies. apply grades_app.
    + intros g here. apply declared_at in here as (x & -> & here). exists g. split; [reflexivity|].
      apply declared_at. now exists x.
    + intros g here. exists g. split; [reflexivity|].
      exact (grades_of_incl _ _ (full_marks_unfold names as_full is_top known name_eqb_refl defs bodies
        (free defs separate) (grows defs separate bodies) (top defs separate) t) g here).
Qed.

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

(* The sub-object of the points x : ⊤ → L with x ms: Q = (L : ⋆), c(x) = x *)
Definition Q : Ctx name := ctx [star].
Definition A0 : Ty name := arr star top_obj (var 0).
Definition ixF : Data name := full_ix Q [] top_obj (var 0) A0 (var 1).
Definition Fu ms (L : Tm name) := full_at n_full ms ixF (one L).
Definition Io ms (L : Tm name) := iota_at n_full ms ixF (one L).

Example full_typed : infer [] (ctx [star]) (Fu [inv] (var 0)) = Some star.
Proof. vm_compute. reflexivity. Qed.
Example iota_typed : infer [] (ctx [star]) (Io [inv] (var 0)) = Some (arr star (Fu [inv] (var 0)) (var 0)).
Proof. vm_compute. reflexivity. Qed.
(* ⊤ is checked: Full over an object that is not ⊤ has no rule *)
Example full_needs_top :
  rules (n_full (mk_full f_form [inv])) (full_ix (ctx [star; star]) [] (var 1) (var 0) (arr star (var 1) (var 0)) (var 2)) = None.
Proof. reflexivity. Qed.

(* (FULL-mark): u ; ι is inv for a point u : ⊤ → Full *)
Definition G1 := ctx [star; arr star top_obj (Fu [inv] (var 0))].
Definition p1 := comp top_obj (Fu [inv] (var 0)) (var 1) (var 0) (Io [inv] (var 0)).
Example point_typed : infer [] G1 p1 = Some (arr star top_obj (var 0)).
Proof. vm_compute. reflexivity. Qed.
Example point_marked : jinv (judge [] G1 p1) = true.
Proof. vm_compute. reflexivity. Qed.
(* any bracketing, with an identity last factor skipped *)
Definition G1' := ctx [star; star; arr star top_obj (var 1); arr star (var 1) (Fu [inv] (var 0))].
Definition p1' := comp top_obj (var 1) (var 2) (var 0) (comp (var 1) (Fu [inv] (var 0)) (var 3) (var 0) (Io [inv] (var 0))).
Definition id0 (x : Tm name) := identity 0 sub_empty x.
Definition p1'' := comp top_obj (var 0) p1' (var 0) (id0 (var 0)).
Example nested_marked : jinv (judge [] G1' p1') = true /\ jinv (judge [] G1' p1'') = true.
Proof. split; vm_compute; reflexivity. Qed.
(* The domain must be ⊤: u ; ι for u : W → Full has no mark *)
Definition G2 := ctx [star; star; arr star (var 1) (Fu [inv] (var 0))].
Definition p2 := comp (var 1) (Fu [inv] (var 0)) (var 2) (var 0) (Io [inv] (var 0)).
Example map_typed : infer [] G2 p2 = Some (arr star (var 1) (var 0)).
Proof. vm_compute. reflexivity. Qed.
Example map_unmarked : judge [] G2 p2 = no_marks.
Proof. vm_compute. reflexivity. Qed.
(* A composite that does not end in ι has no mark *)
Definition G3 := ctx [star; arr star top_obj (var 0)].
Example other_unmarked : judge [] G3 (comp top_obj (var 0) (var 1) (var 0) (id0 (var 0))) = no_marks.
Proof. vm_compute. reflexivity. Qed.

(* (FULL-uni): ⟨h⟩ and ε_h for h : W → L, over P = (L, W, h) *)
Definition P3 := ctx [star; star; arr star (var 1) (var 0)].
Definition intro_ix (W h : Tm name) :=
  over_ix P3 [] Q [] (one (var 0)) top_obj (var 0) A0 (var 1) (d_tm W (d_tm h d_nil)).
Definition intro ms := former (n_full (mk_full f_intro ms)) (intro_ix (var 1) (var 2)) (id_sub_n name 3).
Definition eps ms := former (n_full (mk_full f_eps ms)) (intro_ix (var 1) (var 2)) (id_sub_n name 3).
Example intro_typed : infer [] P3 (intro []) = Some (arr star (var 1) (Fu [] (var 0))).
Proof. vm_compute. reflexivity. Qed.
Example eps_typed : infer [] P3 (eps []) =
  Some (arr (arr star (var 1) (var 0)) (comp (var 1) (Fu [] (var 0)) (intro []) (var 0) (Io [] (var 0))) (var 2)).
Proof. vm_compute. reflexivity. Qed.
Example eps_inv : jinv (judge [] P3 (eps [])) = true.
Proof. vm_compute. reflexivity. Qed.
(* The premise c(w ; h) inv: refused for an unmarked h *)
Example intro_refused : rejected [] P3 (intro [inv]) (arr star (var 1) (Fu [inv] (var 0))).
Proof. vm_compute. reflexivity. Qed.

(* (FULL-lift) at k = 1: α : u ; ι ⇒ u′ ; ι over P = (L, W, u, u′, α) *)
Definition Fu0 := Fu [] (var 0).
Definition Io0 := Io [] (var 0).
Definition al4 : Ty name := arr (arr star (var 1) (var 0)) (comp (var 1) Fu0 (var 2) (var 0) Io0) (comp (var 1) Fu0 (var 3) (var 0) Io0).
Definition P4 := ctx [star; star; arr star (var 1) Fu0; arr star (var 1) Fu0; al4].
Definition lift_ix := over_ix P4 [] Q [] (one (var 0)) top_obj (var 0) A0 (var 1)
  (d_tm (var 1) (d_sub (subs [var 2; var 3]) (d_tm (var 4) d_nil))).
Definition lift := former (n_full (mk_full f_lift [])) lift_ix (id_sub_n name 5).
Definition lift_cmp := former (n_full (mk_full f_lift_cmp [])) lift_ix (id_sub_n name 5).
Example lift_typed : infer [] P4 lift = Some (arr (arr star (var 1) Fu0) (var 2) (var 3)).
Proof. vm_compute. reflexivity. Qed.
Example lift_cmp_typed : infer [] P4 lift_cmp =
  Some (arr al4 (whisk 2 (var 1) Fu0 (subs [var 2; var 3]) lift (var 0) Io0) (var 4)) .
Proof. vm_compute. reflexivity. Qed.
(* (LIFT-inv): the lift is inv exactly when α is; E is always inv *)
Example lift_inv : jinv (judge [(4, inv)] P4 lift) = true /\ jinv (judge [] P4 lift) = false /\
  jinv (judge [] P4 lift_cmp) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.
(* A cell that is not between u ; ι and u′ ; ι is refused *)
Definition P4' := ctx [star; star; arr star (var 1) Fu0; arr star (var 1) Fu0;
  arr (arr star (var 1) (var 0)) (comp (var 1) Fu0 (var 3) (var 0) Io0) (comp (var 1) Fu0 (var 2) (var 0) Io0)].
Definition lift' := former (n_full (mk_full f_lift []))
  (over_ix P4' [] Q [] (one (var 0)) top_obj (var 0) A0 (var 1) (d_tm (var 1) (d_sub (subs [var 2; var 3]) (d_tm (var 4) d_nil))))
  (id_sub_n name 5).
Example lift_refused : rejected [] P4' lift' (arr (arr star (var 1) Fu0) (var 2) (var 3)).
Proof. vm_compute. reflexivity. Qed.

(* The derived η_f : ⟨f ; ι⟩ ⇒ f over P = (L, W, f), inv, with its triangle *)
Definition P5 := ctx [star; star; arr star (var 1) Fu0].
Definition f5 : Tm name := var 2.
Definition h5 := comp (var 1) Fu0 f5 (var 0) Io0.
Definition eta5 := eta_of n_full [] P5 [] Q [] (one (var 0)) top_obj (var 0) A0 (var 1) (var 1) f5.
Definition eta_tri5 := eta_triangle_of n_full [] P5 [] Q [] (one (var 0)) top_obj (var 0) A0 (var 1) (var 1) f5.
Definition N5 := intro_of n_full [] P5 [] Q [] (one (var 0)) top_obj (var 0) A0 (var 1) (var 1) h5.
Example eta_typed : infer [] P5 eta5 = Some (arr (arr star (var 1) Fu0) N5 f5).
Proof. vm_compute. reflexivity. Qed.
Example eta_inv : jinv (judge [] P5 eta5) = true /\ jinv (judge [] P5 eta_tri5) = true.
Proof. split; vm_compute; reflexivity. Qed.
Example eta_triangle_typed : exists B, infer [] P5 eta_tri5 = Some B.
Proof. vm_compute. eexists. reflexivity. Qed.

(* η at ms = [inv]: the premise of ⟨f ; ι⟩, (w ; f ; ι) inv, is met by (FULL-mark) *)
Definition FuI := Fu [inv] (var 0).
Definition IoI := Io [inv] (var 0).
Definition P5i := ctx [star; star; arr star (var 1) FuI].
Definition eta5i := eta_of n_full [inv] P5i [] Q [] (one (var 0)) top_obj (var 0) A0 (var 1) (var 1) (var 2).
Definition tri5i := eta_triangle_of n_full [inv] P5i [] Q [] (one (var 0)) top_obj (var 0) A0 (var 1) (var 1) (var 2).
Definition N5i := intro_of n_full [inv] P5i [] Q [] (one (var 0)) top_obj (var 0) A0 (var 1) (var 1) (comp (var 1) FuI (var 2) (var 0) IoI).
Example eta_marked_typed : infer [] P5i eta5i = Some (arr (arr star (var 1) FuI) N5i (var 2)) /\
  jinv (judge [] P5i eta5i) = true /\ jinv (judge [] P5i tri5i) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
Example eta_triangle_exact : infer [] P5 eta_tri5 = Some (arr
  (arr (whisk_ty 1 (var 1) Fu0 (subs [N5; f5]) N5 (var 0) Io0) (whisk 1 (var 1) Fu0 (subs [N5; f5]) N5 (var 0) Io0)
       (whisk 1 (var 1) Fu0 (subs [N5; f5]) f5 (var 0) Io0))
  (whisk 2 (var 1) Fu0 (subs [N5; f5]) eta5 (var 0) Io0)
  (eps_of n_full [] P5 [] Q [] (one (var 0)) top_obj (var 0) A0 (var 1) (var 1) h5)).
Proof. vm_compute. reflexivity. Qed.

(* (FULL-lift) at k = 2: α : u ▹ ι ⇒ u′ ▹ ι for 2-cells u, u′ : f ⇒ g *)
Definition cuu := arr (arr star (var 1) Fu0) (var 2) (var 3).
Definition wu := whisk 2 (var 1) Fu0 (subs [var 2; var 3]) (var 4) (var 0) Io0.
Definition wu' := whisk 2 (var 1) Fu0 (subs [var 2; var 3]) (var 5) (var 0) Io0.
Definition wty2 := whisk_ty 2 (var 1) Fu0 (subs [var 2; var 3]) (var 4) (var 0) Io0.
Definition P6 := ctx [star; star; arr star (var 1) Fu0; arr star (var 1) Fu0; cuu; cuu; arr wty2 wu wu'].
Definition lift2_ix := over_ix P6 [] Q [] (one (var 0)) top_obj (var 0) A0 (var 1)
  (d_tm (var 1) (d_sub (subs [var 2; var 3; var 4; var 5]) (d_tm (var 6) d_nil))).
Definition lift2 := former (n_full (mk_full f_lift [])) lift2_ix (id_sub_n name 7).
Definition lift2c := former (n_full (mk_full f_lift_cmp [])) lift2_ix (id_sub_n name 7).
Example lift_level2 : infer [] P6 lift2 = Some (arr cuu (var 4) (var 5)) /\
  jinv (judge [(6, inv)] P6 lift2) = true /\ jinv (judge [] P6 lift2) = false /\ jinv (judge [] P6 lift2c) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
Example lift_cmp_level2 : exists B, infer [] P6 lift2c = Some B.
Proof. vm_compute. eexists. reflexivity. Qed.

(* The rule obligations, and both theorems of Kernel/Registry.v for this kernel *)
Lemma kit_results larger : kernel_le names (without_evidence kit) larger -> hook_stable (hook larger) ->
  evidence_good names larger ->
  forall k ix r, rules k ix = Some r -> head (rule_of larger) k ix = Some r -> result_typed names larger r ix.
Proof.
  intros _ _ _ k ix r found _. destruct k as [|n].
  - destruct ix; try discriminate. injection found as <-.
    intros env _ _ _ premises. exact (premise_last names larger _ _ _ _ _ _ _ premises).
  - exact (full_results_typed names larger n_full is_top n ix r found).
Qed.
Definition no_reserved (_ : name) := false.
Lemma kit_unreserved k ix r : rules k ix = Some r -> no_reserved k = false.
Proof. reflexivity. Qed.
Definition kit_conservative := registered_conservative names kit no_reserved
  kit_natural kit_stable kit_hooks_natural kit_results kit_unreserved.
Definition kit_type := registered_type names kit no_reserved
  kit_natural kit_stable kit_hooks_natural kit_results kit_unreserved.
Definition full_rank_of (k : name) := match k with n_top => 0 | n_full n => full_rank (f_kind n) end.
Lemma kit_ranked : ranked names kit full_rank_of.
Proof.
  intros k ix r found h here. destruct k as [|n].
  - destruct ix; try discriminate. injection found as <-. destruct here as [<-|[]]. cbn. lia.
  - exact (full_ranked names n_full is_top full_rank_of (fun _ => eq_refl) n ix r found h here).
Qed.
Print Assumptions kit_conservative.
Print Assumptions kit_ranked.
Print Assumptions eta_inv.
