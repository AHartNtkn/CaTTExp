From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Subst GrayMarks DesArity DesHeads
  Kernel.Rules Kernel.Worlds Kernel.Definitions Kernel.Brep Kernel.BrepNatural Kernel.Full.
Import ListNotations.

(* The rules of Kernel/Full.v commute with unfolding (obligation 1 of
   Kernel/Definitions.v): a rule computed from unfolded data is the unfolded
   rule. *)
Section Natural.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (full : full_name -> K) (is_top : Tm K -> bool) (defs : definitions sig).
Hypothesis separate : forall n ix r, full_rule full is_top n ix = Some r -> defs (full n) = None.
Hypothesis bodies : scoped_bodies sig defs.
Hypothesis top_unfold : forall T, is_top T = true -> is_top (unfold_tm sig defs T) = true.

Local Abbreviation uty := (unfold_ty sig defs).
Local Abbreviation utm := (unfold_tm sig defs).
Local Abbreviation uctx := (unfold_ctx sig defs).
Local Abbreviation usub := (unfold_sub sig defs).
Local Abbreviation udata := (unfold_data sig defs).

Lemma u_data_ty A rest : udata (d_ty A rest) = d_ty (uty A) (udata rest). Proof. reflexivity. Qed.
Lemma u_full k ms ix s : defs (full (mk_full k ms)) = None ->
  utm (former (full (mk_full k ms)) ix s) = former (full (mk_full k ms)) (udata ix) (usub s).
Proof. intros free. cbn [unfold_tm]. now rewrite free. Qed.

Lemma u_full_ix Q qs T L A c : udata (full_ix Q qs T L A c) = full_ix (uctx Q) qs (utm T) (utm L) (uty A) (utm c).
Proof. reflexivity. Qed.
Lemma u_over_ix P ns Q qs v T L A c rest : udata (over_ix P ns Q qs v T L A c rest) =
  over_ix (uctx P) ns (uctx Q) qs (usub v) (utm T) (utm L) (uty A) (utm c) (udata rest).
Proof. reflexivity. Qed.

Ltac free_name k ix :=
  eapply (separate (mk_full k _) ix); unfold full_rule, full_ix, over_ix; cbn [f_kind f_marks]; cbv beta iota zeta;
  repeat match goal with H : _ = true |- _ => rewrite H end; reflexivity.

Ltac finish :=
  unfold plain_rule, unfold_rule;
  cbn [parameters premises arity arity_marks result declared is_lift shape map app unfold_premise];
  rewrite ?u_premises_app, ?u_cell_premises; cbn [map app unfold_premise];
  unfold full_at, iota_at, at_head, point_of;
  repeat (first [rewrite u_full by assumption
                | progress rewrite ?u_arr, ?u_star, ?u_var, ?u_comp, ?u_id_sub, ?u_cell_ty, ?(u_whisk_ty sig defs bodies), ?(u_whisk sig defs bodies),
                    ?u_sub_lookup, ?u_extend, ?(u_subst_tm sig defs bodies), ?(u_subst_ty sig defs bodies),
                    ?u_sub_ext, ?u_len, ?u_full_ix, ?u_over_ix, ?u_data_ctx, ?u_data_tm, ?u_data_ty, ?u_data_sub, ?u_data_nil]);
  reflexivity.

Theorem full_natural n ix r : full_rule full is_top n ix = Some r ->
  full_rule full is_top n (udata ix) = Some (unfold_rule sig defs r).
Proof.
  destruct n as [kind ms]. unfold full_rule. cbn [f_kind f_marks].
  destruct ix as [|P ns ix|? ?|? ?|? ?]; try discriminate.
  destruct ix as [|Q qs ix|? ?|T ix|? ?]; try discriminate; rewrite u_data_ctx.
  - (* the formers over P *)
    rewrite u_data_ctx. destruct ix as [|? ? ?|? ?|? ?|v ix]; try discriminate. rewrite u_data_sub.
    destruct ix as [|? ? ?|? ?|T ix|? ?]; try discriminate. rewrite u_data_tm.
    destruct ix as [|? ? ?|? ?|L ix|? ?]; try discriminate. rewrite u_data_tm.
    destruct ix as [|? ? ?|A ix|? ?|? ?]; try discriminate. rewrite u_data_ty.
    destruct ix as [|? ? ?|? ?|c rest|? ?]; try discriminate. rewrite u_data_tm.
    destruct (is_top T && Nat.eqb (sub_len K v) (len Q)) eqn:ok; [|discriminate].
    pose proof ok as ok'. apply andb_true_iff in ok' as [top size].
    rewrite (top_unfold T top), u_sub_len, u_len, size. cbn [andb].
    assert (form_free : defs (full (mk_full f_form ms)) = None)
      by free_name f_form (full_ix Q qs T L A c).
    assert (iota_free : defs (full (mk_full f_iota ms)) = None)
      by free_name f_iota (full_ix Q qs T L A c).
    destruct kind; try discriminate.
    + (* ⟨h⟩ *)
      destruct rest as [| | |W [| | |h [| | | |]|]|]; try discriminate.
      intros [= <-]. finish.
    + (* ε *)
      destruct rest as [| | |W [| | |h [| | | |]|]|]; try discriminate.
      assert (intro_free : defs (full (mk_full f_intro ms)) = None)
        by free_name f_intro (over_ix P ns Q qs v T L A c (d_tm W (d_tm h d_nil))).
      intros [= <-]. finish.
    + (* lift *)
      destruct rest as [| | |W [| | | |bnds [| | |al [| | | |]|]]|]; try discriminate.
      destruct (Nat.eqb (sub_len K bnds) (Nat.div2 (sub_len K bnds) + Nat.div2 (sub_len K bnds)) &&
                Nat.ltb 0 (Nat.div2 (sub_len K bnds))) eqn:lv; [|discriminate].
      do 3 (rewrite ?u_data_tm, ?u_data_sub, ?u_data_nil; cbv beta iota zeta). rewrite !u_sub_len, lv. intros [= <-]. finish.
    + (* E *)
      destruct rest as [| | |W [| | | |bnds [| | |al [| | | |]|]]|]; try discriminate.
      destruct (Nat.eqb (sub_len K bnds) (Nat.div2 (sub_len K bnds) + Nat.div2 (sub_len K bnds)) &&
                Nat.ltb 0 (Nat.div2 (sub_len K bnds))) eqn:lv; [|discriminate].
      assert (lift_free : defs (full (mk_full f_lift ms)) = None)
        by free_name f_lift (over_ix P ns Q qs v T L A c (d_tm W (d_sub bnds (d_tm al d_nil)))).
      do 3 (rewrite ?u_data_tm, ?u_data_sub, ?u_data_nil; cbv beta iota zeta). rewrite !u_sub_len, lv. intros [= <-]. finish.
  - (* the sub-object's own index *)
    rewrite u_data_tm.
    destruct ix as [|? ? ?|? ?|L ix|? ?]; try discriminate. rewrite u_data_tm.
    destruct ix as [|? ? ?|A ix|? ?|? ?]; try discriminate. rewrite u_data_ty.
    destruct ix as [|? ? ?|? ?|c ix|? ?]; try discriminate. rewrite u_data_tm.
    destruct ix; try discriminate. rewrite u_data_nil, u_len.
    destruct (is_top T) eqn:top; [|discriminate]. rewrite (top_unfold T top).
    assert (form_free : defs (full (mk_full f_form ms)) = None)
      by free_name f_form (full_ix P ns T L A c).
    destruct kind; try discriminate; intros [= <-]; finish.
Qed.
End Natural.
