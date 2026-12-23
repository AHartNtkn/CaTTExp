From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Subst DerivedWithBase Pasting Duality PasteDual GraySupport GrayDual DesArity DesHeads DesInterfaces
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution Kernel.Dual Kernel.DualCoh Kernel.DualMarks Kernel.DualShapes Kernel.DualIndex
  Kernel.Definitions Kernel.Registry Kernel.Multimap Kernel.SlotCoh Kernel.Ind Kernel.BrepPhi Kernel.Brep Kernel.Full Kernel.Names.
Import ListNotations.

(* The transfer theorem of Kernel/Dual.v at the kernel's own table
   (Kernel/Names.v, without definitions), (DES) included: D sends a derivation of
   the kernel to a derivation over the dual of its table ([table_dual]), and the marks that
   the kernel finds are the same ([table_marks_dual]). The only hypothesis is that
   the action dk on names is an involution. The dual table is a table of its own: that its
   heads are terms of the kernel is ledger S64 (R-form) and is not proved here. *)
Local Notation K := kernel_name.
Local Notation sig := kernel_names.

Lemma id_args n : coh_args_sub (id_sub_n K n).
Proof. exact (args_id sig n). Qed.
Lemma mm_vars (rvs : list nat) : coh_args_sub (K:=K) (sub_rev rvs).
Proof. induction rvs; cbn; auto. Qed.
Lemma mm_args p : coh_args_ty (result (mm_rule multimap p)).
Proof.
  destruct p as [n|a b c]; cbn [mm_rule result]; [exact I|]. unfold psub_result. cbn. repeat split.
  unfold objlist. match goal with |- context [match ?l with _ => _ end] => destruct l as [|v [|w r]] end; cbn; repeat split; auto using mm_vars.
Qed.
Lemma identity_args n bd f : sub_len K bd = n + n -> coh_args_sub bd -> coh_args_tm f -> coh_args_tm (identity (K:=K) n bd f).
Proof.
  intros size b t. cbn [identity coh_args_tm coh_args_ty coh_args_sub sub_len]. rewrite disk_len, size.
  split; [exact (inhabits (disk_pasting n))|]. split; [split; [apply (disk_args sig)|split; exact I]|]. now split.
Qed.
Lemma composition_args n bd f g alpha h beta : sub_len K bd = n + n -> coh_args_sub bd ->
  coh_args_tm f -> coh_args_tm g -> coh_args_tm alpha -> coh_args_tm h -> coh_args_tm beta ->
  coh_args_tm (composition (K:=K) n bd f g alpha h beta).
Proof.
  intros size b. intros. cbn [composition coh_args_tm coh_args_ty coh_args_sub].
  split; [exact (inhabits (composition_pasting n))|]. split; [split; [apply (disk_args sig)|split; exact I]|].
  split; [|tauto]. unfold composition_context. cbn [sub_len len]. rewrite disk_len, size. lia.
Qed.
Lemma des_args p : coh_args_ty (result (des_rule primitive p)).
Proof.
  destruct p as [kind n]. cbn [des_rule result]. unfold des_result. cbn [des_operation des_dimension].
  pose proof (disk_args sig n) as d. pose proof (id_args (3 + (n + n))) as all. pose proof (id_args (n + n)) as bd.
  pose proof (id_sub_len (K:=K) (n + n)) as size.
  destruct kind; [cbn [inverse_result coh_args_ty coh_args_tm]; tauto..| |];
    (cbn [coh_args_ty]; split; [cbn [coh_args_tm]; tauto|split; [|apply identity_args; [exact size|exact bd|exact I]]];
     apply composition_args; try exact I; [exact size|exact bd|exact (conj I all)]).
Qed.

(* The shape that a head of the table shows is a variable of its arity. *)
Lemma table_shape k ix r u : primitive_rule k ix = Some r -> shape r = Some u ->
  exists i, u = var i /\ i < len (arity r).
Proof.
  destruct k as [p|p| |b|b|n|n|]; cbn [primitive_rule]; [| | | | | | |discriminate].
  - destruct ix; try discriminate. intros [= <-]. cbn [des_rule shape arity]. intros [= <-].
    exists (des_top p). split; [reflexivity|]. unfold des_arity, des_top. rewrite disk_len. lia.
  - destruct ix; try discriminate. intros [= <-]. destruct p; discriminate.
  - unfold slot_rule. intros found. repeat match type of found with context [match ?x with _ => _ end] => destruct x; try discriminate end.
    injection found as <-. discriminate.
  - unfold brep_rule. intros found. repeat match type of found with context [match ?x with _ => _ end] => destruct x; try discriminate end;
    injection found as <-; discriminate.
  - unfold phi_rule. intros found. repeat match type of found with context [match ?x with _ => _ end] => destruct x; try discriminate end;
    injection found as <-; discriminate.
  - unfold ind_rule. intros found. repeat match type of found with context [match ?x with _ => _ end] => destruct x; try discriminate end;
    injection found as <-; discriminate.
  - unfold full_rule. intros found. repeat match type of found with context [match ?x with _ => _ end] => destruct x; try discriminate end;
    injection found as <-; discriminate.
Qed.

Lemma table_index k ix r : primitive_rule k ix = Some r ->
  Forall (premise_args sig ix) (premises r) -> coh_args_data ix /\ coh_args_ty (result r).
Proof.
  destruct k as [p|p| |b|b|n|n|]; cbn [primitive_rule]; [| | | | | | |discriminate].
  - destruct ix; try discriminate. intros [= <-] _. split; [exact I|apply des_args].
  - destruct ix; try discriminate. intros [= <-] _. split; [exact I|apply mm_args].
  - apply (slot_index sig).
  - apply (brep_index sig brep kernel_name_eqb).
  - apply (phi_index sig brep_phi).
  - apply (ind_index sig ind).
  - apply (full_index sig full is_top).
Qed.

Section Dual.
Context (dk : K -> K).
Hypothesis dk_invol : forall k, dk (dk k) = k.
Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dctx := (dual_ctx dk (@pcd K) (@pct K) (@pcq K)).
Local Notation ddata := (dual_data dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dworld := (dual_world sig dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dkit := (dual_kit sig dk (@pcd K) (@pct K) (@pcq K) primitive_kit).
Local Notation dsub := (dual_sub dk (@pcd K) (@pct K) (@pcq K)).

(* A hook read through D is stable when the hook is: D commutes with
   substitution and keeps variables, so the declared grades are unchanged. *)
Lemma declared_dual ms (t : Tm K) : declared_grades ms (dtm t) = declared_grades ms t.
Proof. destruct t; reflexivity. Qed.
Lemma dual_hook_stable h : hook_stable h -> hook_stable (option_map (dual_hooks sig dk (@pcd K) (@pct K) (@pcq K)) h).
Proof.
  intros [cs os]. destruct (dual_subst dk (@pcd K) (@pct K) (@pcq K)) as (sty & stm & _ & _).
  split.
  - intros r t A st sA. destruct h as [h|]; cbn [option_map cell_marks dual_hooks cell_hook]; [|apply (cs r t A st sA)].
    rewrite stm, sty. apply (cs (dsub r) (dtm t) (dty A)).
    + rewrite (dual_sub_len dk (@pcd K) (@pct K) (@pcq K)). now apply (dual_scoped dk (@pcd K) (@pct K) (@pcq K)).
    + rewrite (dual_sub_len dk (@pcd K) (@pct K) (@pcq K)). now apply (dual_scoped dk (@pcd K) (@pct K) (@pcq K)).
  - intros ms ns r t st kept.
    assert (grades : forall ms u, object_grades (option_map (dual_hooks sig dk (@pcd K) (@pct K) (@pcq K)) h) ms u =
                                 object_grades h ms (dtm u)).
    { intros ms' u. unfold object_grades. rewrite declared_dual. now destruct h. }
    rewrite !grades, stm. apply os.
    + rewrite (dual_sub_len dk (@pcd K) (@pct K) (@pcq K)). now apply (dual_scoped dk (@pcd K) (@pct K) (@pcq K)).
    + intros x g bound here. rewrite (dual_sub_len dk (@pcd K) (@pct K) (@pcq K)) in bound.
      destruct (kept x g bound here) as (g' & le & at_x). exists g'. split; [exact le|].
      rewrite (dual_sub_lookup dk (@pcd K) (@pct K) (@pcq K)), <- grades. exact at_x.
Qed.
Lemma dual_shapes_scoped : shapes_scoped (rule_of dkit).
Proof.
  intros k ix r u found shown. change (option_map (dual_rule sig dk (@pcd K) (@pct K) (@pcq K)) (primitive_rule (dk k) (ddata ix)) = Some r) in found.
  destruct (primitive_rule (dk k) (ddata ix)) as [r0|] eqn:at_dual; [|discriminate found]. cbn [option_map] in found. injection found as <-.
  cbn [dual_rule shape arity] in *. change (option_map dtm (@shape K r0) = Some u) in shown. destruct (@shape K r0) as [u0|] eqn:here; [|discriminate shown].
  destruct (table_shape _ _ _ _ at_dual here) as (i & -> & bound). injection shown as <-.
  cbn [dual_tm scoped_tm]. now rewrite dual_ctx_len.
Qed.
Lemma table_shapes_args : shapes_args (rule_of primitive_kit).
Proof. intros k ix r u found here. destruct (table_shape _ _ _ _ found here) as (i & -> & _). exact I. Qed.

Let index_args := index_args_of sig primitive_kit table_index.
Lemma table_heads k ix r : coh_args_data ix -> head (rule_of primitive_kit) k ix = Some r ->
  head (rule_of dkit) (dk k) (ddata ix) = Some (dual_rule sig dk (@pcd K) (@pct K) (@pcq K) r).
Proof.
  intros args. exact (dual_kit_head sig dk (@pcd K) (@pct K) (@pcq K) dk_invol
    (pasting_data_invol sig dk dk_invol) primitive_kit k ix r args).
Qed.
Lemma table_types D t A : ok_tm sig primitive_kit (top sig [] (len D)) D t A ->
  ok_ty sig primitive_kit (top sig [] (len D)) D A.
Proof. exact (kernel_type no_definitions (nothing_defined _ _ _) [] D t A). Qed.

(* The marks that the table finds are those of the dual. *)
Lemma table_cases : cases_invariant sig primitive_kit dk.
Proof.
  intros D A t u A' t' u' past a test e.
  exact (shaped_cases_dual sig dk _ _ table_heads dual_shapes_scoped table_shapes_args D A t u A' t' u' past
    (ok_ty_args sig primitive_kit index_args _ _ _ a) (proj1 (typed_fits sig primitive_kit table_types) _ D a) test e).
Qed.
Theorem table_marks_dual w G t A : good sig w -> ok_tm sig primitive_kit w G t A ->
  kernel_judge sig dkit (dworld w) (dctx G) (dtm t) = kernel_judge sig primitive_kit w G t.
Proof.
  exact (judge_dual sig primitive_kit dk dk_invol index_args
    (coherence_of_cases sig primitive_kit dk dk_invol index_args table_cases) w G t A).
Qed.

(* A term of the table and its dual, in the dual of the table. *)
Theorem table_dual w G t A : good sig w -> ok_tm sig primitive_kit w G t A ->
  ok_tm sig dkit (dworld w) (dctx G) (dtm t) (dty A).
Proof.
  intros gw d.
  refine (dual_ok_tm sig primitive_kit dkit dk (@pcd K) (@pct K) (@pcq K) _ index_args
    table_marks_dual (object_dual sig primitive_kit dk dk_invol index_args)
    (shaped_coh_dual sig primitive_kit dkit (fun _ => I) (fun k none => match none with end) dk table_heads
       dual_shapes_scoped table_shapes_args index_args _ _ table_types) w G t A d gw).
  - intros k ix r env found hs.
    exact (table_heads k ix r (proj1 (index_args k ix r found (ok_premises_args sig primitive_kit index_args _ _ _ _ hs))) found).
  - apply dual_hook_stable. exact primitive_stable.
  - now apply plain_good.
Qed.

Corollary table_dual_top ms G t A : ok_tm sig primitive_kit (top sig ms (len G)) G t A ->
  ok_tm sig dkit (top sig ms (len G)) (dctx G) (dtm t) (dty A).
Proof. intros d. pose proof (table_dual _ G t A (good_top sig ms (len G)) d) as e. now rewrite dual_top in e. Qed.
End Dual.
