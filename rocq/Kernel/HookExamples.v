From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith CheckWith Subst GraySupport GrayMarks GrayMarksSubst DerivedWithBase
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution Kernel.Presupposition
  Kernel.Definitions Kernel.Registry.
Import ListNotations.

(* A small kernel that uses every part of the interface: a hook on cells, a hook
   on objects, a former with a premise and, in one example, evidence. It only tests the interface: nobody
   claims that its rules are sound.
     core x            an object, grpd (k+1) when x is grpd k
     inc x             core x -> x; every 1-cell that ends in it is ps
     agree[t](x,y,f)   t -> f, for a 1-cell t : x -> y that is ps, over x, y, f
     named             a name for definitions *)
Inductive toy := core | inc | agree | named.
Definition toy_eqb a b :=
  match a, b with core, core | inc, inc | agree, agree | named, named => true | _, _ => false end.
Lemma toy_eqb_sound a b : toy_eqb a b = true -> a = b.
Proof. now destruct a, b. Qed.
Lemma toy_eqb_refl a : toy_eqb a a = true.
Proof. now destruct a. Qed.
Definition toys : Signature :=
  {| constants := toy; eqb_const := toy_eqb; eqb_const_sound := toy_eqb_sound;
     const_ty := fun _ => star; valid := fun _ => Empty_set; valid_dec := fun _ => None |}.

Definition object : Ctx toy := extend empty star.
Definition arrow : Ctx toy := extend (extend object star) (arr star (var 0) (var 1)).
Definition one t : Sub toy := sub_extend sub_empty t.
Definition core_of t : Tm toy := former core d_nil (one t).
Definition inc_of t : Tm toy := former inc d_nil (one t).
Definition agree_of t x y f : Tm toy := former agree (d_tm t d_nil) (sub_extend (sub_extend (one x) y) f).

Definition plain_rule D A : rule toy :=
  {| parameters := 0; premises := []; arity := D; arity_marks := []; result := A;
     declared := no_marks; is_lift := false; shape := None |}.
Definition agree_rule t : rule toy :=
  {| parameters := 3; premises := [has_item arrow [] 0 (arr star (var 0) (var 1)) [ps_mark] false];
     arity := arrow; arity_marks := []; result := arr (arr star (var 0) (var 1)) t (var 2);
     declared := no_marks; is_lift := false; shape := None |}.
Definition toy_rule (k : toy) (ix : Data toy) : option (rule toy) :=
  match k, ix with
  | core, d_nil => Some (plain_rule object star)
  | inc, d_nil => Some (plain_rule object (arr star (core_of (var 0)) (var 0)))
  | agree, d_tm t d_nil => Some (agree_rule t)
  | _, _ => None
  end.

(* A composite ends in its last argument. *)
Fixpoint ends (t : Tm toy) : bool :=
  match t with
  | coh _ _ s => last_ends s
  | former inc _ _ => true
  | _ => false
  end
with last_ends (s : Sub toy) : bool :=
  match s with sub_empty => false | sub_extend _ t => ends t end.

(* The grades of an object, computed from the marks of its variables *)
Fixpoint core_grades (ms : marks) (t : Tm toy) : list nat :=
  match t with
  | former core _ (sub_extend _ u) => map S (declared_grades ms u ++ core_grades ms u)
  | _ => []
  end.

Definition toy_hooks : hooks toy :=
  {| cell_hook := fun t A => {| jinv := false; jps := ends t && Nat.eqb (dim toy A) 1 |};
     object_hook := core_grades |}.
Definition toy_kit : formers toy := {| rule_of := toy_rule; hook := Some toy_hooks; evidence := no_evidence |}.

(* The obligations of the hook *)
Lemma ends_subst : (forall A : Ty toy, True) /\ (forall t r, ends t = true -> ends (subst_tm toy t r) = true) /\
  (forall G : Ctx toy, True) /\ (forall s r, last_ends s = true -> last_ends (compose toy s r) = true).
Proof. apply syntax_ind; cbn [ends last_ends subst_tm compose]; intros; try exact I; try discriminate; auto. Qed.

Lemma ends_unfold defs : plain toys toy_kit defs ->
  (forall A : Ty toy, True) /\ (forall t, ends t = true -> ends (unfold_tm toys defs t) = true) /\
  (forall G : Ctx toy, True) /\ (forall s, last_ends s = true -> last_ends (unfold_sub toys defs s) = true).
Proof.
  intros separate. apply syntax_ind; cbn [ends last_ends unfold_tm unfold_sub]; intros; try exact I; try discriminate; auto.
  destruct k; try discriminate. now rewrite (separate inc d_nil _ eq_refl).
Qed.

Lemma succ_grades gs hs : grades_le gs hs -> grades_le (map S gs) (map S hs).
Proof.
  intros le g here. apply in_map_iff in here as (h & <- & here). apply le in here as (h' & less & here).
  exists (S h'). split; [lia|now apply in_map].
Qed.

Fixpoint core_grades_subst ms ns r t (scope : scoped_tm (sub_len toy r) t)
  (kept : keeps_objects (Some toy_hooks) ms ns r) {struct t} :
  grades_le (object_grades (Some toy_hooks) ms t) (object_grades (Some toy_hooks) ns (subst_tm toy t r)).
Proof.
  destruct t as [x|D A s|k|k ix s]; try (intros g []; fail).
  - intros g here. unfold object_grades in here. cbn in here. rewrite app_nil_r in here.
    apply (declared_at (K:=toy) ms (var x) g) in here as (y & [= <-] & here). exact (kept x g scope here).
  - destruct k, s as [|s u]; try (intros g []; fail). apply succ_grades.
    exact (core_grades_subst ms ns r u (proj2 scope) kept).
Qed.

Lemma toy_stable : hook_stable (hook toy_kit).
Proof.
  split.
  - intros r t A _ _. split; [intros [=]|]. cbn [toy_kit hook cell_marks toy_hooks cell_hook jps]. intros yes.
    apply andb_true_iff in yes as [last size].
    rewrite (proj1 (proj2 ends_subst) t r last), (subst_dim toys). exact size.
  - intros ms ns r t scope kept. now apply core_grades_subst.
Qed.

Lemma toy_hooks_natural : hook_natural toys toy_kit.
Proof.
  split.
  - intros defs t A separate _. split; [intros [=]|]. cbn [toy_kit hook cell_marks toy_hooks cell_hook jps]. intros yes.
    apply andb_true_iff in yes as [last size].
    now rewrite (proj1 (proj2 (ends_unfold defs separate)) t last), (unfold_dim toys).
  - intros defs ms t separate _. revert t. fix IH 1. intros [x|D A s|k|k ix s]; try (intros g []; fail).
    + apply grades_refl.
    + destruct k, s as [|s u]; try (intros g []; fail).
      cbn [unfold_tm]. rewrite (separate core d_nil _ eq_refl). apply succ_grades. exact (IH u).
Qed.

(* The obligations of the rules *)
Lemma toy_natural : natural toys toy_kit.
Proof.
  intros defs k ix r separate _. destruct k; destruct ix as [| | |t []|]; try discriminate; intros [= <-]; try reflexivity.
  pose proof (separate core d_nil _ eq_refl) as fresh.
  cbv [toy_kit rule_of toy_rule unfold_data unfold_rule plain_rule parameters premises map arity arity_marks result
    declared is_lift shape unfold_ctx unfold_ty unfold_tm unfold_sub object core_of one].
  now rewrite fresh.
Qed.

Lemma toy_results larger : kernel_le toys (without_evidence toy_kit) larger -> hook_stable (hook larger) ->
  evidence_good toys larger ->
  forall k ix r, toy_rule k ix = Some r -> head (rule_of larger) k ix = Some r -> result_typed toys larger r ix.
Proof.
  intros more stable good k ix r found _.
  assert (base : forall w, ok_ctx toys larger w object) by (repeat constructor).
  destruct k; destruct ix as [| | |t []|]; try discriminate; injection found as <-.
  - apply (result_typed_top toys larger stable good). constructor. apply base.
  - apply (result_typed_top toys larger stable good).
    assert (at_core : head (rule_of larger) core d_nil = Some (plain_rule object star))
      by (unfold head; pose proof (rules_grow more core d_nil _ eq_refl : rule_of larger core d_nil = _) as same; now rewrite same).
    apply ok_arr; [|apply ok_var; [apply base|reflexivity]].
    refine (ok_former toys larger _ object core d_nil _ (one (var 0)) at_core _ (no_premise _ _ _ _ _)).
    apply (ok_snoc toys larger _ object sub_empty empty (var 0) star []); [|apply ok_var; [apply base|reflexivity]|reflexivity].
    apply ok_nil; [apply base|reflexivity].
  - intros env _ _ _ premises. inversion premises as [| | | | |? ? ? ? ? u ? ? ? ? item typed]; subst.
    injection item as <-. cbn [agree_rule arity arity_marks result parameters].
    apply ok_arr; [exact typed|]. apply ok_var; [exact (ok_tm_ambient _ _ _ _ _ _ typed)|reflexivity].
Qed.

Definition toy_reserved k := match k with named => true | _ => false end.
Lemma toy_unreserved k ix r : toy_rule k ix = Some r -> toy_reserved k = false.
Proof. now destruct k. Qed.

(* Both theorems hold for this kernel with definitions. *)
Definition toy_conservative := registered_conservative toys toy_kit toy_reserved
  toy_natural toy_stable toy_hooks_natural toy_results toy_unreserved.
Definition toy_type := registered_type toys toy_kit toy_reserved
  toy_natural toy_stable toy_hooks_natural toy_results toy_unreserved.

(* Examples *)
Definition toy_world ms (G : Ctx toy) := top toys ms (len G).
Definition toy_infer ms G := infer_kernel toys toy_kit 2 (toy_world ms G) G.
Definition toy_refuted ms G := refuted toys toy_kit 2 (toy_world ms G) G.
Definition toy_judge ms G := kernel_judge toys toy_kit (toy_world ms G) G.

(* x, y, f : x -> y, z, g : y -> z *)
Definition two_arrows : Ctx toy := extend (extend arrow star) (arr star (var 1) (var 3)).
Definition composite x y f z g : Tm toy :=
  coh two_arrows (arr star (var 0) (var 3)) (sub_extend (sub_extend (sub_extend (sub_extend (one x) y) f) z) g).

(* x, y, f : y -> core x, g : x -> y *)
Definition around : Ctx toy :=
  extend (extend (extend object star) (arr star (var 1) (core_of (var 0)))) (arr star (var 0) (var 1)).
Definition into := composite (var 1) (core_of (var 0)) (var 2) (var 0) (inc_of (var 0)).
Definition from := composite (core_of (var 0)) (var 0) (inc_of (var 0)) (var 1) (var 3).

Example into_typed : toy_infer [] around into = Some (arr star (var 1) (var 0)).
Proof. vm_compute. reflexivity. Qed.
Example into_marked : toy_judge [] around into = {| jinv := false; jps := true |}.
Proof. vm_compute. reflexivity. Qed.
Example from_unmarked : toy_judge [] around from = no_marks.
Proof. vm_compute. reflexivity. Qed.

(* In a premise, a cell that ends in a parameter counts as ending in inc exactly
   when the argument does. *)
Definition whole := composite (var 0) (var 0) (coh object (arr star (var 0) (var 0)) (one (var 0))) (var 1) (var 2).
Example accepted_at_inc :
  toy_infer [] around (agree_of whole (core_of (var 0)) (var 0) (inc_of (var 0))) =
    Some (arr (arr star (core_of (var 0)) (var 0))
      (composite (core_of (var 0)) (core_of (var 0)) (coh object (arr star (var 0) (var 0)) (one (core_of (var 0))))
        (var 0) (inc_of (var 0))) (inc_of (var 0))).
Proof. vm_compute. reflexivity. Qed.
Example rejected_at_variable :
  toy_refuted [] around (agree_of whole (var 0) (var 1) (var 3))
    (subst_ty (arr (arr star (var 0) (var 1)) whole (var 2)) (sub_extend (sub_extend (one (var 0)) (var 1)) (var 3))) = true.
Proof. vm_compute. reflexivity. Qed.
Example accepted_at_marked_variable :
  toy_infer [(3, ps_mark)] around (agree_of (var 2) (var 0) (var 1) (var 3)) =
    Some (arr (arr star (var 0) (var 1)) (var 3) (var 3)).
Proof. vm_compute. reflexivity. Qed.

(* Evidence for the mark of a term is used wherever the term occurs, also in a
   premise. Here it only names the variable 3 of its context. *)
Definition supplied (w : world toy) (G : Ctx toy) (t : Tm toy) :=
  match t with var 3 => {| jinv := false; jps := Nat.eqb (len G) 4 |} | _ => no_marks end.
Example accepted_by_evidence :
  infer_kernel toys (with_evidence toy_kit supplied) 2 (toy_world [] around) around
    (agree_of (var 2) (var 0) (var 1) (var 3)) = Some (arr (arr star (var 0) (var 1)) (var 3) (var 3)).
Proof. vm_compute. reflexivity. Qed.
Example rejected_without_evidence :
  toy_refuted [] around (agree_of (var 2) (var 0) (var 1) (var 3))
    (arr (arr star (var 0) (var 1)) (var 3) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.

(* Object marks are computed from the marks of the variables. *)
Example core_grade : grades toys toy_kit (toy_world [(0, grpd 1)] object) (core_of (core_of (var 0))) = [3].
Proof. vm_compute. reflexivity. Qed.
Example no_grade : grades toys toy_kit (toy_world [] object) (core_of (core_of (var 0))) = [].
Proof. vm_compute. reflexivity. Qed.

(* A definition hides the end of its body, and unfolding shows it. *)
Definition hidden_request marked := Build_request toys object [] (arr star (core_of (var 0)) (var 0))
  {| jinv := false; jps := marked |} (inc_of (var 0)).
Definition hidden marked := define toys toy_kit toy_reserved 2 (fun _ => None) named (hidden_request marked).
Definition hidden_marks marked := match hidden marked with
  | Some defs => Some (kernel_judge toys (with_definitions toys toy_kit defs) (toy_world [] object) object
      (former named d_nil (one (var 0))))
  | None => None
  end.
Example hidden_end : hidden_marks false = Some no_marks /\ hidden_marks true = Some {| jinv := false; jps := true |}.
Proof. split; vm_compute; reflexivity. Qed.
