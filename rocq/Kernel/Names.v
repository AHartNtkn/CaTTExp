From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List PArith.BinPos Lia.
From CaTTExp Require Import TypingWith CheckWith Subst GraySupport GrayMarks GrayMarksSubst
  DesArity DesHeads DesInterfaces Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution Kernel.Presupposition
  Kernel.Definitions Kernel.Registry Kernel.Multimap Kernel.SlotCoh
  Kernel.Fuel Kernel.Brep Kernel.BrepNatural Kernel.BrepResults Kernel.BrepFuel
  Kernel.Cones Kernel.BrepPhi Kernel.BrepPhiNatural Kernel.BrepPhiTyped Kernel.BrepPhiFuel.
Import ListNotations.

(* The kernel's formers. A new former is a constructor here, a case of
   [primitive_rule], and a case of the two obligations below. *)
Inductive kernel_name :=
| primitive (name : des_name)
| multimap (name : mm_name)        (* chapter 8, Kernel/Multimap.v *)
| slot_coh                         (* chapter 8's (SLOT-coh), bare form, Kernel/SlotCoh.v *)
| brep (name : brep_name)          (* spec 09 §9.3, BREP at a sort, Kernel/Brep.v *)
| brep_phi (name : phi_name)       (* spec 09 §9.3, BREP at a cone target, Kernel/BrepPhi.v *)
| opaque (name : BinNums.positive).

Definition kernel_name_eqb a b :=
  match a, b with
  | primitive a, primitive b => des_eqb a b
  | multimap a, multimap b => mm_eqb a b
  | slot_coh, slot_coh => true
  | brep a, brep b => brep_eqb a b
  | brep_phi a, brep_phi b => phi_eqb a b
  | opaque a, opaque b => Pos.eqb a b
  | _, _ => false
  end.

Lemma kernel_name_eqb_sound a b : kernel_name_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn [kernel_name_eqb]; try discriminate; intros equal; f_equal.
  - now apply des_eqb_sound.
  - now apply mm_eqb_sound.
  - reflexivity.
  - now apply brep_eqb_sound.
  - now apply phi_eqb_sound.
  - now apply Pos.eqb_eq.
Qed.

Lemma kernel_name_eqb_refl a : kernel_name_eqb a a = true.
Proof. destruct a; [apply des_eqb_refl|apply mm_eqb_refl|reflexivity|apply brep_eqb_refl|apply phi_eqb_refl|apply Pos.eqb_refl]. Qed.

Definition kernel_names : Signature :=
  {| constants := kernel_name; eqb_const := kernel_name_eqb;
     eqb_const_sound := kernel_name_eqb_sound;
     const_ty := fun _ => star; valid := fun _ => Empty_set; valid_dec := fun _ => None |}.
Local Notation K := kernel_name.

Definition mm_view (k : K) : option mm_name := match k with multimap p => Some p | _ => None end.

Definition primitive_rule (k : K) (ix : Data K) : option (rule K) :=
  match k, ix with
  | primitive p, d_nil => Some (des_rule primitive p)
  | multimap p, d_nil => Some (mm_rule multimap p)
  | slot_coh, ix => slot_rule mm_view ix
  | brep b, ix => brep_rule brep kernel_name_eqb b ix
  | brep_phi b, ix => phi_rule brep_phi kernel_name_eqb b ix
  | _, _ => None
  end.
(* No former marks the terms that contain it yet. *)
Definition primitive_kit : formers K := {| rule_of := primitive_rule; hook := None; evidence := no_evidence |}.
Definition reserved_name (k : K) := match k with opaque _ => true | _ => false end.

Lemma primitive_unreserved k ix r : primitive_rule k ix = Some r -> reserved_name k = false.
Proof. destruct k; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|discriminate]. Qed.

(* Obligation 1: rules commute with unfolding. *)
Section Natural.
Context (defs : definitions kernel_names) (separate : plain kernel_names primitive_kit defs).

Lemma unfold_disk_ty n : unfold_ty kernel_names defs (disk_ty n) = disk_ty n.
Proof. induction n; [reflexivity|]. cbn [disk_ty unfold_ty unfold_tm]. now rewrite IHn. Qed.
Lemma unfold_disk n : unfold_ctx kernel_names defs (disk n) = disk n.
Proof. induction n; [reflexivity|]. cbn [disk unfold_ctx]. now rewrite IHn, !unfold_disk_ty. Qed.

Lemma unfold_des p args : unfold_tm kernel_names defs (apply_des primitive p args) =
  apply_des primitive p (unfold_sub kernel_names defs args).
Proof. unfold apply_des. cbn [unfold_tm unfold_data]. now rewrite (separate (primitive p) d_nil _ eq_refl). Qed.

Lemma unfold_arr A x y : unfold_ty kernel_names defs (arr A x y) =
  arr (unfold_ty kernel_names defs A) (unfold_tm kernel_names defs x) (unfold_tm kernel_names defs y).
Proof. reflexivity. Qed.
Lemma unfold_composition_context n :
  unfold_ctx kernel_names defs (composition_context n) = composition_context n.
Proof.
  change (extend (extend (unfold_ctx kernel_names defs (disk (S n))) (unfold_ty kernel_names defs (disk_ty n)))
    (arr (unfold_ty kernel_names defs (disk_ty n)) (var (S (n + n))) (var (3 + (n + n)))) = composition_context n).
  now rewrite unfold_disk, unfold_disk_ty.
Qed.
Lemma unfold_composition n bd f g alpha h beta :
  unfold_tm kernel_names defs (composition n bd f g alpha h beta) =
  composition n (unfold_sub kernel_names defs bd) (unfold_tm kernel_names defs f) (unfold_tm kernel_names defs g)
    (unfold_tm kernel_names defs alpha) (unfold_tm kernel_names defs h) (unfold_tm kernel_names defs beta).
Proof.
  unfold composition. cbn [unfold_tm unfold_ty unfold_sub].
  now rewrite unfold_composition_context, unfold_disk_ty.
Qed.
Lemma unfold_identity n bd f : unfold_tm kernel_names defs (identity n bd f) =
  identity n (unfold_sub kernel_names defs bd) (unfold_tm kernel_names defs f).
Proof. unfold identity. cbn [unfold_tm unfold_ty unfold_sub]. now rewrite unfold_disk, unfold_disk_ty. Qed.

Lemma unfold_des_rule p : unfold_rule kernel_names defs (des_rule primitive p) = des_rule primitive p.
Proof.
  destruct p as [kind n]. unfold unfold_rule, des_rule. cbn [parameters premises arity arity_marks
    result declared is_lift shape map]. f_equal; [apply unfold_disk|].
  destruct kind; unfold des_result; cbn [des_operation des_dimension inverse_result].
  - unfold inverse_result. cbn [unfold_ty unfold_tm]. now rewrite unfold_disk_ty.
  - unfold inverse_result. cbn [unfold_ty unfold_tm]. now rewrite unfold_disk_ty.
  - now rewrite unfold_arr, unfold_composition, unfold_identity, unfold_arr, unfold_disk_ty, unfold_des, !unfold_id_sub.
  - now rewrite unfold_arr, unfold_composition, unfold_identity, unfold_arr, unfold_disk_ty, unfold_des, !unfold_id_sub.
Qed.
End Natural.

Lemma primitive_natural : natural kernel_names primitive_kit.
Proof.
  intros defs k ix r separate bodies. destruct k as [p|p| |b|b|]; [| | | | |discriminate].
  5:{ exact (phi_natural kernel_names brep_phi defs (fun b' ix' r' found => separate (brep_phi b') ix' r' found)
        bodies kernel_name_eqb_refl b ix r). }
  4:{ exact (brep_natural kernel_names brep kernel_name_eqb defs kernel_name_eqb_sound kernel_name_eqb_refl (fun b' ix' r' found => separate (brep b') ix' r' found)
        bodies b ix r). }
  3:{ cbn [primitive_kit rule_of primitive_rule]. apply slot_natural.
      intros k q seen. destruct k; try discriminate. injection seen as ->.
      exact (separate (multimap q) d_nil _ eq_refl). }
  all: destruct ix; try discriminate;
    intros [= <-]; cbn [unfold_data primitive_kit rule_of primitive_rule].
  - now rewrite unfold_des_rule.
  - rewrite (unfold_mm_rule kernel_names defs multimap); [reflexivity|].
    intros q. exact (separate (multimap q) d_nil _ eq_refl).
Qed.

(* Obligation 2: results are well-formed types, in every larger kernel. *)
Lemma disk_ty_scope n bound : n + n <= bound -> scoped_ty bound (disk_ty (K:=K) n).
Proof.
  induction n as [|n IH]; intros enough; cbn [disk_ty scoped_ty scoped_tm]; [exact I|].
  split; [apply IH; lia|]. split; lia.
Qed.

Lemma disk_closed n : closed_context (disk (K:=K) n).
Proof.
  induction n as [|n IH]; cbn [disk]; [apply closed_context_extend; [intros i A [=]|exact I]|].
  repeat apply closed_context_extend; [exact IH|apply disk_ty_scope; rewrite disk_len; lia|].
  apply disk_ty_scope. cbn [len]. rewrite disk_len. lia.
Qed.

Lemma id_sub_scope n bound : n <= bound -> scoped_sub bound (id_sub_n K n).
Proof.
  induction n as [|n IH]; intros enough; [exact I|]. cbn [id_sub_n scoped_sub scoped_tm].
  split; [apply IH; lia|lia].
Qed.

Lemma des_scoped p : rule_scoped (des_rule primitive p) = true.
Proof.
  unfold rule_scoped, des_rule. cbn [parameters arity result].
  rewrite !andb_true_iff, Nat.leb_le, ctx_scope_test, (proj1 (scope_test _)).
  split; [lia|]. split; [apply disk_closed|].
  destruct p as [kind n]. unfold des_arity, des_result, des_top; cbn [des_dimension des_operation].
  rewrite disk_len.
  assert (small : scoped_sub (S (S n + S n)) (id_sub_n K (n + n))) by (apply id_sub_scope; lia).
  assert (all : scoped_sub (S (S n + S n)) (id_sub_n K (3 + (n + n)))) by (apply id_sub_scope; lia).
  destruct kind; cbn [inverse_result composition identity apply_des scoped_ty scoped_sub scoped_tm];
    repeat split; try assumption; try (apply disk_ty_scope; lia); try lia.
  all: cbn [scoped_tm]; lia.
Qed.

Lemma primitive_stable : hook_stable (hook primitive_kit).
Proof. apply no_hook_stable. Qed.
Lemma primitive_hooks_natural : hook_natural kernel_names primitive_kit.
Proof. now apply no_hook_natural. Qed.

Lemma primitive_results_typed (larger : formers K) :
  kernel_le kernel_names (without_evidence primitive_kit) larger -> hook_stable (hook larger) ->
  evidence_good kernel_names larger ->
  forall k ix r, primitive_rule k ix = Some r -> head (rule_of larger) k ix = Some r ->
  result_typed kernel_names larger r ix.
Proof.
  intros more stable good k ix r found _. destruct k as [p|p| |b|b|]; [| | | | |discriminate].
  5:{ exact (phi_results_typed kernel_names brep_phi larger b ix r found). }
  4:{ exact (brep_results_typed kernel_names larger brep kernel_name_eqb b ix r found). }
  3:{ exact (slot_result_typed kernel_names larger mm_view ix r found). }
  all: destruct ix; try discriminate; injection found as <-.
  2:{ assert (present : forall q, head (rule_of larger) (multimap q) d_nil = Some (mm_rule multimap q)).
      { intros q. unfold head.
        pose proof (rules_grow more (multimap q) d_nil _ eq_refl : rule_of larger (multimap q) d_nil = _) as same.
        rewrite same. now rewrite mm_scoped. }
      apply (result_typed_top kernel_names larger stable good).
      exact (mm_result_typed kernel_names larger multimap present _ p). }
  assert (present : forall q, head (rule_of larger) (primitive q) d_nil = Some (des_rule primitive q)).
  { intros q. unfold head.
    pose proof (rules_grow more (primitive q) d_nil _ eq_refl : rule_of larger (primitive q) d_nil = _) as same.
    rewrite same. now rewrite des_scoped. }
  apply (result_typed_top kernel_names larger stable good).
  exact (des_interfaces_wf kernel_names larger primitive present p).
Qed.

(* The kernel, with a table of opaque definitions. Typing and marks are stated
   for a context whose variables have the marks ms. *)
Definition kernel_definitions := definitions kernel_names.
Definition no_definitions : kernel_definitions := fun _ => None.
Definition kernel_formers (defs : kernel_definitions) := with_definitions kernel_names primitive_kit defs.
Definition kernel_world ms (G : Ctx K) : world kernel_name := top kernel_names ms (len G).
Definition kernel_typed defs ms G := ok_tm kernel_names (kernel_formers defs) (kernel_world ms G) G.
Definition infer_term fuel defs ms G := infer_kernel kernel_names (kernel_formers defs) fuel (kernel_world ms G) G.
Definition refuted_term fuel defs ms G := refuted kernel_names (kernel_formers defs) fuel (kernel_world ms G) G.
Definition judge_term defs ms G := kernel_judge kernel_names (kernel_formers defs) (kernel_world ms G) G.
Definition define_opaque fuel defs key := define kernel_names primitive_kit reserved_name fuel defs (opaque key).
Definition kernel_registered := registered kernel_names primitive_kit reserved_name.

Theorem infer_term_sound fuel defs ms G t A :
  infer_term fuel defs ms G t = Some A -> kernel_typed defs ms G t A.
Proof. apply infer_kernel_sound. Qed.

Theorem infer_term_complete defs ms G t A : kernel_typed defs ms G t A ->
  exists enough, forall fuel, enough <= fuel -> infer_term fuel defs ms G t = Some A.
Proof.
  intros d. exists (tm_depth kernel_names (kernel_formers defs) _ G t A d).
  apply infer_kernel_complete, kernel_name_eqb_refl.
Qed.

(* Fuel computed from the term decides typing (Kernel/Fuel.v). Ranks: BREP's
   kinds as in Kernel/BrepFuel.v and Kernel/BrepPhiFuel.v; every other former has rank 0, since its
   premises (only (SLOT-coh) has any) judge pieces of its index. *)
Definition kernel_rank (k : K) : nat :=
  match k with brep b => kind_rank (b_kind b) | brep_phi b => phi_rank b | _ => 0 end.

Lemma kernel_ranked defs : ranked kernel_names (kernel_formers defs) kernel_rank.
Proof.
  intros k ix r found h here.
  cbn [kernel_formers with_definitions rule_of] in found. unfold rule_with in found.
  destruct (defs k); [destruct ix; [injection found as <-; destruct here|discriminate..]|].
  destruct k as [p|p| |b|b|]; [| | | | |discriminate].
  5:{ exact (phi_ranked kernel_names brep_phi kernel_rank (fun _ => eq_refl) b ix r found h here). }
  - destruct ix; try discriminate. injection found as <-. destruct here.
  - destruct ix; try discriminate. injection found as <-. destruct p; destruct here.
  - cbn [primitive_kit rule_of primitive_rule] in found. unfold slot_rule in found.
    destruct ix as [|G ms rest| | |]; try discriminate. destruct ms; [|discriminate].
    destruct rest as [| |A rest| |]; try discriminate. destruct rest; try discriminate.
    destruct (slot_side mm_view G A); [|discriminate]. injection found as <-.
    cbn [premises In] in here.
    change (kernel_rank slot_coh + data_bound kernel_names kernel_rank (d_ctx G [] (d_ty A d_nil))) with
      (0 + Nat.max (ctx_bound kernel_names kernel_rank G) (Nat.max (ty_bound kernel_names kernel_rank A) 0)).
    destruct here as [<-|[<-|[]]]; cbn [premise_bound]; lia.
  - exact (brep_ranked kernel_names brep kernel_name_eqb kernel_rank (fun _ => eq_refl) b ix r found h here).
Qed.

Definition kernel_fuel (G : Ctx K) (t : Tm K) := fuel_for kernel_names kernel_rank G t.

Theorem kernel_typed_decided defs ms G t A :
  (kernel_typed defs ms G t A -> infer_term (kernel_fuel G t) defs ms G t = Some A) *
  (infer_term (kernel_fuel G t) defs ms G t = Some A -> kernel_typed defs ms G t A).
Proof. exact (fuel_decides kernel_names (kernel_formers defs) kernel_rank (kernel_ranked defs) kernel_name_eqb_refl _ G t A). Qed.

Theorem refuted_term_sound fuel defs ms G t A :
  refuted_term fuel defs ms G t A = true -> kernel_typed defs ms G t A -> False.
Proof. apply refuted_sound, kernel_name_eqb_refl. Qed.

Lemma kernel_good defs : evidence_good kernel_names (kernel_formers defs).
Proof. now apply plain_good. Qed.

(* Substituting a typed context for a context with marked variables *)
Theorem kernel_substitution defs ms ns D G t A s : kernel_typed defs ms D t A ->
  ok_sub kernel_names (kernel_formers defs) (kernel_world ns G) G s D ms ->
  kernel_typed defs ns G (subst_tm K t s) (subst_ty A s).
Proof.
  intros typed args. exact (ok_tm_subst kernel_names (kernel_formers defs) (kernel_formers defs)
    (good_grows _ _ (kernel_good defs)) primitive_stable ms D t A typed _ G s (fitting_top kernel_names ns G)
    (plain_moves kernel_names (kernel_formers defs) eq_refl _ _ _ _ _ _) args).
Qed.

Theorem kernel_type defs : kernel_registered defs -> forall ms G t A,
  kernel_typed defs ms G t A -> ok_ty kernel_names (kernel_formers defs) (kernel_world ms G) G A.
Proof.
  intros made ms G t A. apply (registered_type kernel_names primitive_kit reserved_name primitive_natural
    primitive_stable primitive_hooks_natural primitive_results_typed primitive_unreserved _ made).
  apply fitting_top.
Qed.

(* Unfolding every opaque definition gives a term of the kernel without
   definitions, with the unfolded type and at least the marks. *)
Theorem kernel_conservative defs : kernel_registered defs -> forall ms G t A,
  kernel_typed defs ms G t A ->
  kernel_typed no_definitions ms (unfold_ctx kernel_names defs G)
    (unfold_tm kernel_names defs t) (unfold_ty kernel_names defs A) *
  verdict_le (judge_term defs ms G t)
    (judge_term no_definitions ms (unfold_ctx kernel_names defs G) (unfold_tm kernel_names defs t)).
Proof.
  intros made ms G t A typed. unfold kernel_typed, judge_term, kernel_world in *.
  assert (size : len (K:=K) (unfold_ctx kernel_names defs G) = len G) by exact (unfold_len kernel_names defs G).
  rewrite size.
  pose proof (registered_conservative kernel_names primitive_kit reserved_name primitive_natural
    primitive_stable primitive_hooks_natural primitive_results_typed primitive_unreserved _ made _ G t A
    (fitting_top kernel_names ms G) typed) as result.
  rewrite unfold_top in result. exact result.
Qed.
