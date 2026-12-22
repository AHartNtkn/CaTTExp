From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax TypingWith Subst GrayMarks GrayMarksSubst DesHeads DesInterfaces
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Definitions Kernel.Brep Kernel.BrepNatural
  Kernel.Substitution Kernel.Presupposition Kernel.Registry Kernel.Fuel Kernel.BrepResults
  Kernel.BrepFuel Kernel.GAbs Kernel.GAbsNatural Kernel.GAbsResults Kernel.GAbsFuel.
From Stdlib Require Import Lia.
Import ListNotations.

(* (G-abs) in a kernel of its names, a ⊤ and a fibre. The kernel has no
   pullback head at a parameter-dependent cospan yet, so these examples name
   one: [Fb G Y q g] with its leg [Lg G Y q g] : Fb → Y, formers with the
   arity (G, Y, q : Y → G, g : ⊤ → G) and no other rule. Nobody claims here
   that they form a pullback, or that [top_obj] is terminal; the examples test
   the rules. *)
Inductive name := n_top | n_fib | n_leg | n_gabs (k : gabs_kind).

Definition name_eqb a b :=
  match a, b with
  | n_top, n_top | n_fib, n_fib | n_leg, n_leg => true
  | n_gabs p, n_gabs q => gabs_eqb p q
  | _, _ => false
  end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn [name_eqb]; try discriminate; intros e; try reflexivity; f_equal.
  now apply gabs_eqb_sound.
Qed.
Lemma name_eqb_refl a : name_eqb a a = true.
Proof. destruct a; cbn [name_eqb]; try reflexivity. apply gabs_eqb_refl. Qed.

Definition names : Signature :=
  {| constants := name; eqb_const := name_eqb; eqb_const_sound := name_eqb_sound;
     const_ty := fun _ => star; valid := fun _ => Empty_set; valid_dec := fun _ => None |}.

Definition ctx (As : list (Ty name)) := fold_left (@extend name) As empty.
Abbreviation comp := (@comp name).
Abbreviation subs := (@subs name).

Definition top_obj : Tm name := former n_top d_nil sub_empty.
Definition Fb (G Y q g : Tm name) : Tm name := former n_fib d_nil (subs [G; Y; q; g]).
Definition Lg (G Y q g : Tm name) : Tm name := former n_leg d_nil (subs [G; Y; q; g]).
Definition FC : Ctx name := ctx [star; star; arr star (var 1) (var 0); arr star top_obj (var 0)].

Definition rules (k : name) (ix : Data name) : option (rule name) :=
  match k, ix with
  | n_top, d_nil => Some (plain_rule 0 empty [] star [] no_verdict false)
  | n_fib, d_nil => Some (plain_rule 4 FC [] star [] no_verdict false)
  | n_leg, d_nil => Some (plain_rule 4 FC [] (arr star (former n_fib d_nil (id_sub_n name 4)) (var 1)) [] no_verdict false)
  | n_gabs k, ix => gabs_rule n_gabs top_obj Fb Lg k ix
  | _, _ => None
  end.
Definition kit : formers name := {| rule_of := rules; hook := None; evidence := no_evidence |}.

Lemma kit_natural : natural names kit.
Proof.
  intros defs k ix r separate bodies.
  assert (top_free : defs n_top = None) by exact (separate n_top d_nil _ eq_refl).
  assert (fib_free : defs n_fib = None) by exact (separate n_fib d_nil _ eq_refl).
  assert (leg_free : defs n_leg = None) by exact (separate n_leg d_nil _ eq_refl).
  destruct k as [| | |k].
  - destruct ix; try discriminate. intros [= <-]. reflexivity.
  - destruct ix; try discriminate. intros [= <-]. unfold plain_rule, unfold_rule, FC, ctx, top_obj.
    cbn. now rewrite top_free.
  - destruct ix; try discriminate. intros [= <-]. unfold plain_rule, unfold_rule, FC, ctx, top_obj.
    cbn. now rewrite top_free, fib_free.
  - apply (gabs_natural names n_gabs top_obj Fb Lg defs); [|exact bodies|..].
    + intros m ix' r' found. exact (separate (n_gabs m) ix' r' found).
    + unfold top_obj. cbn [unfold_tm]. now rewrite top_free.
    + intros G Y q g. unfold Fb. cbn [unfold_tm]. now rewrite fib_free.
    + intros G Y q g. unfold Lg. cbn [unfold_tm]. now rewrite leg_free.
Qed.
Lemma kit_stable : hook_stable (hook kit). Proof. apply no_hook_stable. Qed.
Lemma kit_hooks_natural : hook_natural names kit. Proof. now apply no_hook_natural. Qed.

Definition here ms (G : Ctx name) := top names ms (len G).
Definition infer ms G t := infer_kernel names kit 40 (here ms G) G t.
Definition judge ms G t := kernel_judge names kit (here ms G) G t.
Definition rejected ms (G : Ctx name) t A := refuted names kit 40 (here ms G) G t A = true.
Lemma rejected_sound ms G t A : rejected ms G t A -> ok_tm names kit (here ms G) G t A -> False.
Proof. apply refuted_sound. exact name_eqb_refl. Qed.

(* P = (G : ⋆ grpd_1, Y : ⋆, q : Y → G, Z : ⋆, f : Y → Z, ...); in P_g the
   point g is the variable len P, and F, I are the fibre and its leg there. *)
Definition gr : marks := [(0, grpd 1)].
Definition base : list (Ty name) := [star; star; arr star (var 1) (var 0); star].
Definition YZ : Ty name := arr star (var 1) (var 3).
Definition Fg p := Fb (var 0) (var 1) (var 2) (var p).
Definition Ig p := Lg (var 0) (var 1) (var 2) (var p).
Definition Pg (P : Ctx name) := extend P (arr star top_obj (var 0)).

(* abs and β at the body u = I ; f, over P = (G, Y, q, Z, f) *)
Definition P1 := ctx (base ++ [YZ]).
Definition u1 := comp (Fg 5) (var 1) (Ig 5) (var 3) (var 4).
Definition abs1 := abs_of n_gabs P1 gr (var 0) (var 1) (var 2) (var 3) u1.
Definition beta1 := beta_of n_gabs P1 gr (var 0) (var 1) (var 2) (var 3) u1.
Example abs_typed : infer gr P1 abs1 = Some YZ.
Proof. vm_compute. reflexivity. Qed.
Example beta_typed : infer gr (Pg P1) beta1 =
  Some (arr (arr star (Fg 5) (var 3)) (comp (Fg 5) (var 1) (Ig 5) (var 3) abs1) u1).
Proof. vm_compute. reflexivity. Qed.
Example beta_inv : jinv (judge gr (Pg P1) beta1) = true /\ jinv (judge gr P1 abs1) = false.
Proof. split; vm_compute; reflexivity. Qed.
(* G must be grpd_1: without the mark, abs is refused *)
Example abs_needs_grpd : rejected [] P1 abs1 YZ.
Proof. vm_compute. reflexivity. Qed.
(* G, Y, q and Z are judged over P, so none of them can mention g *)
(* in P_g, where var 5 is g: a Z or a Y mentioning g is refused *)
Definition abs_gZ := at_head n_gabs a_abs
  (gabs_ix (Pg P1) gr (var 0) (var 1) (var 2) (var 5) (d_tm u1 d_nil)) 6.
Definition abs_gY := at_head n_gabs a_abs
  (gabs_ix (Pg P1) gr (var 0) (var 5) (var 2) (var 3) (d_tm u1 d_nil)) 6.
Example abs_refuses_g : rejected gr (Pg P1) abs_gZ (arr star (var 1) (var 5)) /\
  rejected gr (Pg P1) abs_gY (arr star (var 5) (var 3)).
Proof. split; vm_compute; reflexivity. Qed.
(* The [grpd 1] premise itself, with index and world agreeing: no marks, or
   only grpd 2, is refused; grpd 0 is stronger and accepted *)
Definition abs_nm ms := at_head n_gabs a_abs (gabs_ix P1 ms (var 0) (var 1) (var 2) (var 3) (d_tm u1 d_nil)) 5.
Example abs_needs_grpd_premise : rejected [] P1 (abs_nm []) YZ /\
  rejected [(0, grpd 2)] P1 (abs_nm [(0, grpd 2)]) YZ /\ infer [(0, grpd 0)] P1 (abs_nm [(0, grpd 0)]) = Some YZ.
Proof. repeat split; vm_compute; reflexivity. Qed.
(* abs of the leg itself, at Z := Y *)
Definition abs_leg := abs_of n_gabs (ctx base) gr (var 0) (var 1) (var 2) (var 1) (Ig 4).
Example abs_leg_typed : infer gr (ctx base) abs_leg = Some (arr star (var 1) (var 1)).
Proof. vm_compute. reflexivity. Qed.

(* LIFT₁: θ : f ⇒ f′ over P, α := I ◃ θ over P_g; the lift is f ⇒ f′, inv
   exactly when α is, and its comparison E is inv *)
Definition cff : Ty name := arr YZ (var 4) (var 5).
Definition P2 := ctx (base ++ [YZ; YZ; cff]).
Definition b2 := subs [var 4; var 5].
Definition al2 := lwhisk 2 (Fg 7) (Ig 7) (var 1) (var 3) b2 (var 6).
Definition lift_ix2 := gabs_ix P2 gr (var 0) (var 1) (var 2) (var 3) (d_sub b2 (d_tm al2 d_nil)).
Definition lift2 := at_head n_gabs a_lift lift_ix2 7.
Definition cmp2 := at_head n_gabs a_lift_cmp lift_ix2 8.
Example whisker_typed : infer gr (Pg P2) al2 = Some (lwhisk_ty 2 (Fg 7) (Ig 7) (var 1) (var 3) b2 (var 6)).
Proof. vm_compute. reflexivity. Qed.
Example lift_typed : infer gr P2 lift2 = Some cff.
Proof. vm_compute. reflexivity. Qed.
Example lift_cmp_typed : infer gr (Pg P2) cmp2 =
  Some (arr (lwhisk_ty 2 (Fg 7) (Ig 7) (var 1) (var 3) b2 (var 6)) (lwhisk 2 (Fg 7) (Ig 7) (var 1) (var 3) b2 lift2) al2).
Proof. vm_compute. reflexivity. Qed.
Example lift_inv : jinv (judge ((6, inv) :: gr) P2 lift2) = true /\ jinv (judge gr P2 lift2) = false /\
  jinv (judge gr (Pg P2) cmp2) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
(* α must be a cell between I ◃ f and I ◃ f′: the reverse is refused *)
Definition P2' := ctx (base ++ [YZ; YZ; arr YZ (var 5) (var 4)]).
Definition al2' := lwhisk 2 (Fg 7) (Ig 7) (var 1) (var 3) (subs [var 5; var 4]) (var 6).
Definition lift2' := at_head n_gabs a_lift (gabs_ix P2' gr (var 0) (var 1) (var 2) (var 3) (d_sub b2 (d_tm al2' d_nil))) 7.
Example lift_refused : rejected gr P2' lift2' cff.
Proof. vm_compute. reflexivity. Qed.

(* LIFT₂: Θ : θ ⇛ θ′ between 2-cells f ⇒ f′, α := I ◃ Θ *)
Definition P3 := ctx (base ++ [YZ; YZ; cff; cff; arr cff (var 6) (var 7)]).
Definition b3 := subs [var 4; var 5; var 6; var 7].
Definition al3 := lwhisk 3 (Fg 9) (Ig 9) (var 1) (var 3) b3 (var 8).
Definition lift_ix3 := gabs_ix P3 gr (var 0) (var 1) (var 2) (var 3) (d_sub b3 (d_tm al3 d_nil)).
Definition lift3 := at_head n_gabs a_lift lift_ix3 9.
Definition cmp3 := at_head n_gabs a_lift_cmp lift_ix3 10.
Example lift_level2 : infer gr P3 lift3 = Some (arr cff (var 6) (var 7)) /\
  jinv (judge ((8, inv) :: gr) P3 lift3) = true /\ jinv (judge gr P3 lift3) = false /\
  jinv (judge gr (Pg P3) cmp3) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
Example lift_cmp_level2 : infer gr (Pg P3) cmp3 =
  Some (arr (lwhisk_ty 3 (Fg 9) (Ig 9) (var 1) (var 3) b3 (var 8)) (lwhisk 3 (Fg 9) (Ig 9) (var 1) (var 3) b3 lift3) al3).
Proof. vm_compute. reflexivity. Qed.

(* LIFT₃: Ξ : Θ ⇛ Θ′ between 3-cells θ ⇛ θ′, α := I ◃ Ξ *)
Definition ctt : Ty name := arr cff (var 6) (var 7).
Definition P7 := ctx (base ++ [YZ; YZ; cff; cff; ctt; ctt; arr ctt (var 8) (var 9)]).
Definition b7 := subs [var 4; var 5; var 6; var 7; var 8; var 9].
Definition al7 := lwhisk 4 (Fg 11) (Ig 11) (var 1) (var 3) b7 (var 10).
Definition lift_ix7 := gabs_ix P7 gr (var 0) (var 1) (var 2) (var 3) (d_sub b7 (d_tm al7 d_nil)).
Definition lift7 := at_head n_gabs a_lift lift_ix7 11.
Definition cmp7 := at_head n_gabs a_lift_cmp lift_ix7 12.
Example lift_level3 : infer gr P7 lift7 = Some (arr ctt (var 8) (var 9)) /\
  jinv (judge ((10, inv) :: gr) P7 lift7) = true /\ jinv (judge gr P7 lift7) = false /\
  jinv (judge gr (Pg P7) cmp7) = true /\
  infer gr (Pg P7) cmp7 =
    Some (arr (lwhisk_ty 4 (Fg 11) (Ig 11) (var 1) (var 3) b7 (var 10)) (lwhisk 4 (Fg 11) (Ig 11) (var 1) (var 3) b7 lift7) al7).
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The derived η_f : abs(I ; f) ⇒ f, inv, and its triangle *)
Definition eta1 := eta_of n_gabs Fb Lg P1 gr (var 0) (var 1) (var 2) (var 3) (var 4).
Definition tri1 := eta_triangle_of n_gabs Fb Lg P1 gr (var 0) (var 1) (var 2) (var 3) (var 4).
Example eta_typed : infer gr P1 eta1 = Some (arr YZ abs1 (var 4)) /\
  jinv (judge gr P1 eta1) = true /\ jinv (judge gr (Pg P1) tri1) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
Example eta_triangle_exact : infer gr (Pg P1) tri1 =
  Some (arr (arr (lwhisk_ty 1 (Fg 5) (Ig 5) (var 1) (var 3) (subs [abs1; var 4]) abs1)
                 (lwhisk 1 (Fg 5) (Ig 5) (var 1) (var 3) (subs [abs1; var 4]) abs1)
                 (lwhisk 1 (Fg 5) (Ig 5) (var 1) (var 3) (subs [abs1; var 4]) (var 4)))
            (lwhisk 2 (Fg 5) (Ig 5) (var 1) (var 3) (subs [abs1; var 4]) eta1) beta1).
Proof. vm_compute. reflexivity. Qed.

(* The rule obligations, and both theorems of Kernel/Registry.v for this kernel *)
Lemma kit_results larger : kernel_le names (without_evidence kit) larger -> hook_stable (hook larger) ->
  evidence_good names larger ->
  forall k ix r, rules k ix = Some r -> head (rule_of larger) k ix = Some r -> result_typed names larger r ix.
Proof.
  intros _ _ _ k ix r found _. destruct k as [| | |k].
  1-3: destruct ix; try discriminate; injection found as <-;
    intros env _ _ _ premises; exact (premise_last names larger _ _ _ _ _ _ _ premises).
  exact (gabs_results_typed names larger n_gabs top_obj Fb Lg k ix r found).
Qed.
Definition no_reserved (_ : name) := false.
Lemma kit_unreserved k ix r : rules k ix = Some r -> no_reserved k = false.
Proof. reflexivity. Qed.
Definition kit_conservative := registered_conservative names kit no_reserved
  kit_natural kit_stable kit_hooks_natural kit_results kit_unreserved.
Definition kit_type := registered_type names kit no_reserved
  kit_natural kit_stable kit_hooks_natural kit_results kit_unreserved.
Definition rank_of (k : name) := match k with n_top => 0 | n_fib => 1 | n_leg => 2 | n_gabs k => 3 + gabs_rank k end.
Lemma former_le k ix s n : sub_bound names rank_of s <= n -> S (rank_of k + data_bound names rank_of ix) <= n ->
  tm_bound names rank_of (former k ix s) <= n.
Proof. intros. simpl tm_bound. lia. Qed.
Lemma kit_ranked : ranked names kit rank_of.
Proof.
  intros k ix r found h here. destruct k as [| | |k].
  1-3: destruct ix; try discriminate; injection found as <-; destruct here as [<-|[]]; cbn; lia.
  refine (gabs_ranked names n_gabs top_obj Fb Lg rank_of 3 (fun _ => eq_refl) _ _ _ k ix r found h here).
  - cbn. lia.
  - intros G Y q g n a b c d. apply former_le; [apply (subs_le names rank_of); repeat constructor; lia|cbn; lia].
  - intros G Y q g n a b c d. apply former_le; [apply (subs_le names rank_of); repeat constructor; lia|cbn; lia].
Qed.
Print Assumptions kit_conservative.
Print Assumptions kit_type.
Print Assumptions kit_ranked.
Print Assumptions lift_level2.
