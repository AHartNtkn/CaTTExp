(* The ordinary last unit compares a representation morphism with the
   canonical lift. The comparison transports along any typed substitution
   into the generic test-morphism context. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Brep
  Core.StructureNames Core.Structures Core.Kernel Core.FibData Core.Contract
  Core.UniverseEquivalences Core.UniverseRepresentationLift Core.Variables
  Core.StructuresGrpd Core.Telescope Core.ContextCheckCache.
From CaTTExp Require Core.Fill.
Import ListNotations.

Local Abbreviation K := Fill.K.
Local Abbreviation st := (@structure Fill.fill_name).
Local Abbreviation cell := (@rule Fill.fill_name).
Local Abbreviation same := (same_head Fill.fill_eqb).
Local Abbreviation mm := (@multimap Fill.fill_name).
Local Abbreviation E := representation_signature.
Local Abbreviation ix := (sig_ix E).
Local Abbreviation R := (representations (ids 6)).
Local Abbreviation W := (@var K 6).
Local Abbreviation lift := (representation_lift (ids (len E))).

Definition representation_test_context : Ctx K := ucx st cell same mm false 6 ix E.
Definition representation_lift_comparison : Ty K :=
  eqv (hom W R) lift (uh E 6 6).

Definition representation_comparison : Tm K :=
  at_head st s_unit false 6 0 (d_ctx E nil (d_ty representation_lift_comparison d_nil))
    (sub_extend (ids (len representation_test_context)) (refl_ cell (hom W R) lift)).

Local Abbreviation U := representation_test_context.
Local Abbreviation B := (hom W R).
Local Abbreviation diagonal := (eqv B lift lift).

Local Lemma representation_test_context_prefix :
  ok_ctx K Fill.base (Brep.take 23 U).
Proof. change (ok_ctx K Fill.base E). exact representation_signature_ok. Qed.

(* Each morphism entry is checked over the available prefix. The soundness
   proof reuses the derivations of those prefixes when checking premises. *)
Lemma representation_test_context_ok : ok_ctx K Fill.base U.
Proof.
  rewrite <- (Telescope.take_all 40 U) at 1 by reflexivity.
  do 17 (eapply (check_ctx_entry_sound Fill.base 16);
    [|first [native_compute; reflexivity | vm_compute; reflexivity]]).
  exact representation_test_context_prefix.
Qed.

Lemma representation_comparison_row :
  term_rows K Fill.base (st (mk_st s_unit false 6 0))
    (d_ctx E [] (d_ty representation_lift_comparison d_nil)) =
  Some (mk_row [is_ctx E] (extend U diagonal) representation_lift_comparison).
Proof.
  cbn [term_rows Fill.base kernel kernel_rows grpd_rows st_rows s_kind s_first s_q s_i
    unit_parts framed].
  lazymatch goal with
  | |- context [structure_sig ?symbol ?rules ?names ?multimaps ?polarity ?q ?index] =>
      assert (read : structure_sig symbol rules names multimaps polarity q index = Some E)
        by exact representation_signature_read;
      rewrite read
  end.
  cbn [framed Nat.eqb].
  change (Brep.take 6 E) with (Brep.take 6 U).
  rewrite ids_len, Telescope.instantiate_self by (vm_compute; repeat constructor).
  f_equal.
Qed.

Local Lemma lookup_through_extensions (D : Ctx K) (types : list nat) (entry : nat -> Ty K) i A :
  lookup D i = Some A ->
  lookup (fold_left (fun C k => extend C (entry k)) types D) i = Some A.
Proof.
  revert D. induction types as [|k ks IH]; intros D found; cbn [fold_left].
  - exact found.
  - apply IH. now apply lookup_up.
Qed.

Lemma representation_context_contains i A :
  lookup E i = Some A -> lookup U i = Some A.
Proof. unfold representation_test_context, ucx. apply lookup_through_extensions. Qed.

Lemma representation_lift_in_test : ok_tm K Fill.base U lift B.
Proof.
  pose proof (ids_into K Fill.base E U representation_context_contains representation_signature_ok) as inclusion.
  pose proof (tm_subst K Fill.base E U _ inclusion
    (ctx_scope K Fill.base _ representation_signature_ok) _ _ representation_lift_ok) as d.
  now rewrite (proj1 (subst_ids _)), (proj1 (proj2 (subst_ids _))) in d.
Qed.

Local Lemma generic_arrow_reflexivity :
  ok_tm K Fill.base (ctx_of [star; star; ob 0 1])
    (refl_ cell (ob 0 1) (var 2)) (eqv (ob 0 1) (var 2) (var 2)).
Proof.
  assert (checked : checks K Fill.base 60 (ctx_of [star; star; ob 0 1])
    (refl_ cell (ob 0 1) (var 2)) (eqv (ob 0 1) (var 2) (var 2)) = true)
    by (vm_compute; reflexivity).
  exact (snd (checks_sound K Fill.base 60 _ _ _ checked)).
Qed.

Lemma representation_reflexivity_in_test :
  ok_tm K Fill.base U (refl_ cell B lift) diagonal.
Proof.
  pose proof representation_test_context_ok as formed.
  pose proof (typed_type K Fill.base _ _ _ formed representation_lift_in_test) as hom_typed.
  inversion hom_typed as [|? ? ? ? ? _ left right| |]; subst.
  assert (args : ok_sub K Fill.base U (subs [W; R; lift]) (ctx_of [star; star; ob 0 1])).
  { apply ok_snoc; [|exact representation_lift_in_test].
    apply ok_snoc; [|exact right].
    apply ok_snoc; [constructor|exact left]. }
  exact (tm_subst K Fill.base _ _ _ args eq_refl _ _ generic_arrow_reflexivity).
Qed.

Theorem representation_unit_from_test :
  ok_tm K Fill.base U representation_comparison representation_lift_comparison.
Proof.
  pose proof representation_test_context_ok as formed.
  pose proof (typed_type K Fill.base _ _ _ formed representation_lift_in_test) as hom_typed.
  assert (comparison_ty : ok_ty K Fill.base U representation_lift_comparison).
  { apply ok_eqv; [exact hom_typed|exact representation_lift_in_test|].
    apply ok_var. vm_compute. reflexivity. }
  assert (input : ok_sub K Fill.base U (ids (len U)) U) by (apply ids_into; auto).
  assert (result_fixed :
    subst_ty representation_lift_comparison
      (sub_extend (ids (len U)) (refl_ cell B lift)) = representation_lift_comparison).
  { rewrite (proj1 unused); [apply (proj1 (subst_ids _))|].
    rewrite ids_len. exact (ty_scope K Fill.base _ _ comparison_ty). }
  rewrite <- result_fixed. unfold representation_comparison, at_head.
  eapply ok_former with (r := mk_row [is_ctx E] (extend U diagonal)
    representation_lift_comparison).
  - exact representation_comparison_row.
  - constructor.
    + constructor.
      * constructor; [exact formed|].
        apply ok_eqv; [exact hom_typed|exact representation_lift_in_test|exact representation_lift_in_test].
      * assert (weakening : ok_sub K Fill.base (extend U diagonal) (ids (len U)) U).
        { apply ids_into; [now apply lookup_up|exact formed]. }
        pose proof (ty_subst K Fill.base _ _ _ weakening
          (ctx_scope K Fill.base _ formed) _ comparison_ty) as weakened.
        now rewrite (proj1 (subst_ids _)) in weakened.
    + constructor; [constructor; exact representation_signature_ok|constructor].
  - constructor; [exact input|].
    rewrite (proj1 (subst_ids _)). exact representation_reflexivity_in_test.
Qed.

Theorem representation_comparison_at D s :
  ok_sub K Fill.base D s U ->
  ok_tm K Fill.base D (subst_tm representation_comparison s)
    (subst_ty representation_lift_comparison s).
Proof.
  intros morphism.
  exact (tm_subst K Fill.base _ _ _ morphism
    (ctx_scope K Fill.base _ representation_test_context_ok) _ _ representation_unit_from_test).
Qed.

Print Assumptions representation_test_context_ok.
Print Assumptions representation_comparison_at.
