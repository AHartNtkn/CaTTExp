From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Subst GrayMarks DesArity DesHeads
  Kernel.Rules Kernel.Worlds Kernel.Definitions Kernel.Brep Kernel.BrepNatural Kernel.Full Kernel.FullNatural Kernel.Sub.
Import ListNotations.

(* The rules of Kernel/Sub.v commute with unfolding (obligation 1 of
   Kernel/Definitions.v). *)
Section Natural.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (sub : sub_name -> K) (is_top : Tm K -> bool) (defs : definitions sig).
Hypothesis separate : forall n ix r, sub_rule sub is_top n ix = Some r -> defs (sub n) = None.
Hypothesis bodies : scoped_bodies sig defs.
Hypothesis top_unfold : forall T, is_top T = true -> is_top (unfold_tm sig defs T) = true.

Local Abbreviation uty := (unfold_ty sig defs).
Local Abbreviation utm := (unfold_tm sig defs).
Local Abbreviation uctx := (unfold_ctx sig defs).
Local Abbreviation usub := (unfold_sub sig defs).
Local Abbreviation udata := (unfold_data sig defs).
Local Abbreviation upremise := (unfold_premise sig defs).

Lemma u_sub_head k ls tl ix s : defs (sub (mk_sub k ls tl)) = None ->
  utm (sub_head sub k ls tl ix s) = sub_head sub k ls tl (udata ix) (usub s).
Proof. intros free. unfold sub_head. cbn [unfold_tm]. now rewrite free. Qed.
Lemma u_sub_ix Q qs T L : udata (sub_ix Q qs T L) = sub_ix (uctx Q) qs (utm T) (utm L).
Proof. reflexivity. Qed.
Lemma u_sub_over P ns Q qs v T L rest : udata (sub_over P ns Q qs v T L rest) =
  sub_over (uctx P) ns (uctx Q) qs (usub v) (utm T) (utm L) (udata rest).
Proof. reflexivity. Qed.
Lemma u_gen p i : usub (gen_bnds p i) = gen_bnds p i.
Proof. unfold gen_bnds. rewrite (u_subs sig defs), map_map. reflexivity. Qed.
Lemma u_disk_bd P D W p i : uctx (disk_bd P D W p i) = disk_bd (uctx P) (utm D) (utm W) p i.
Proof.
  induction i as [|i IH]; [reflexivity|]. cbn [disk_bd]. rewrite !(u_extend sig defs), IH, !(u_cell_ty sig defs), u_gen.
  reflexivity.
Qed.
Lemma u_disk_over P D W j : uctx (disk_over P D W j) = disk_over (uctx P) (utm D) (utm W) j.
Proof. unfold disk_over. rewrite (u_extend sig defs), u_disk_bd, (u_cell_ty sig defs), u_gen, (u_len sig defs). reflexivity. Qed.
Lemma u_level_premises P ns T W X h j ls :
  map upremise (level_premises P ns T W X h j ls) = level_premises (uctx P) ns (utm T) (utm W) (utm X) (utm h) j ls.
Proof.
  revert j. induction ls as [|ms ls IH]; intros j; [reflexivity|]. cbn [level_premises map].
  rewrite IH. f_equal. unfold level_premise. cbn [unfold_premise].
  rewrite u_disk_over, (u_whisk sig defs bodies), (u_whisk_ty sig defs bodies), u_gen, (u_var sig defs), (u_len sig defs).
  reflexivity.
Qed.
Lemma u_tail_premises P ns W X h n tl :
  map upremise (tail_premises P ns W X h n tl) = tail_premises (uctx P) ns (utm W) (utm X) (utm h) n tl.
Proof.
  destruct tl as [|m tl]; [reflexivity|]. unfold tail_premises. cbn [map unfold_premise].
  rewrite u_disk_over, (u_whisk sig defs bodies), (u_whisk_ty sig defs bodies), u_gen, !(u_var sig defs),
    (u_extend sig defs), (u_len sig defs). reflexivity.
Qed.

Ltac free_name k ix :=
  eapply (separate (mk_sub k _ _) ix); unfold sub_rule, profile_ok, sub_ix, sub_over; cbn [s_kind s_levels s_tail];
  repeat match goal with H : negb _ = false |- _ => rewrite H end; cbv beta iota zeta;
  repeat match goal with H : _ = true |- _ => rewrite H end; reflexivity.

Ltac finish :=
  unfold plain_rule, unfold_rule;
  cbn [parameters premises arity arity_marks result declared is_lift shape map app unfold_premise];
  rewrite ?u_premises_app; cbn [map app unfold_premise];
  rewrite ?u_premises_app, ?u_cell_premises, ?u_level_premises, ?u_tail_premises; cbn [map app unfold_premise];
  repeat (first [rewrite u_sub_head by assumption
                | progress rewrite ?(u_arr sig defs), ?(u_star sig defs), ?(u_var sig defs), ?(u_comp sig defs),
                    ?(u_id_sub sig defs), ?(u_cell_ty sig defs), ?(u_whisk_ty sig defs bodies), ?(u_whisk sig defs bodies),
                    ?(u_sub_lookup sig defs), ?(u_subst_tm sig defs bodies), ?(u_len sig defs),
                    ?u_sub_ix, ?u_sub_over]);
  reflexivity.

Theorem sub_natural n ix r : sub_rule sub is_top n ix = Some r ->
  sub_rule sub is_top n (udata ix) = Some (unfold_rule sig defs r).
Proof.
  destruct n as [kind ls tl]. unfold sub_rule, profile_ok. cbn [s_kind s_levels s_tail].
  destruct (negb (forallb entry_ok ls && entry_ok tl)) eqn:pf; [discriminate|].
  destruct ix as [|P ns ix|? ?|? ?|? ?]; try discriminate.
  destruct ix as [|Q qs ix|? ?|T ix|? ?]; try discriminate; rewrite (u_data_ctx sig defs).
  - rewrite (u_data_ctx sig defs). destruct ix as [|? ? ?|? ?|? ?|v ix]; try discriminate. rewrite (u_data_sub sig defs).
    destruct ix as [|? ? ?|? ?|T ix|? ?]; try discriminate. rewrite (u_data_tm sig defs).
    destruct ix as [|? ? ?|? ?|L rest|? ?]; try discriminate. rewrite (u_data_tm sig defs).
    destruct (is_top T && Nat.eqb (sub_len K v) (len Q)) eqn:ok; [|discriminate].
    pose proof ok as ok'. apply andb_true_iff in ok' as [top size].
    rewrite (top_unfold T top), (u_sub_len sig defs), (u_len sig defs), size. cbn [andb].
    assert (form_free : defs (sub (mk_sub s_form ls tl)) = None) by free_name s_form (sub_ix Q qs T L).
    assert (iota_free : defs (sub (mk_sub s_iota ls tl)) = None) by free_name s_iota (sub_ix Q qs T L).
    destruct kind; try discriminate.
    + destruct rest as [| | |W [| | |h [| | | |]|]|]; try discriminate.
      intros [= <-]. rewrite !(u_data_tm sig defs), (u_data_nil sig defs). finish.
    + destruct rest as [| | |W [| | |h [| | | |]|]|]; try discriminate.
      assert (intro_free : defs (sub (mk_sub s_intro ls tl)) = None)
        by free_name s_intro (sub_over P ns Q qs v T L (d_tm W (d_tm h d_nil))).
      intros [= <-]. rewrite !(u_data_tm sig defs), (u_data_nil sig defs). finish.
    + destruct rest as [| | |W [| | | |bnds [| | |e [| | | |]|]]|]; try discriminate.
      destruct (Nat.eqb (sub_len K bnds) (Nat.div2 (sub_len K bnds) + Nat.div2 (sub_len K bnds)) &&
                Nat.ltb 0 (Nat.div2 (sub_len K bnds))) eqn:lv; [|discriminate].
      do 3 (rewrite ?(u_data_tm sig defs), ?(u_data_sub sig defs), ?(u_data_nil sig defs); cbv beta iota zeta).
      rewrite !(u_sub_len sig defs), lv. intros [= <-]. finish.
    + destruct rest as [| | |W [| | | |bnds [| | |e [| | | |]|]]|]; try discriminate.
      destruct (Nat.eqb (sub_len K bnds) (Nat.div2 (sub_len K bnds) + Nat.div2 (sub_len K bnds)) &&
                Nat.ltb 0 (Nat.div2 (sub_len K bnds))) eqn:lv; [|discriminate].
      assert (cons_free : defs (sub (mk_sub s_cons ls tl)) = None)
        by free_name s_cons (sub_over P ns Q qs v T L (d_tm W (d_sub bnds (d_tm e d_nil)))).
      do 3 (rewrite ?(u_data_tm sig defs), ?(u_data_sub sig defs), ?(u_data_nil sig defs); cbv beta iota zeta).
      rewrite !(u_sub_len sig defs), lv. intros [= <-]. finish.
  - rewrite (u_data_tm sig defs).
    destruct ix as [|? ? ?|? ?|L ix|? ?]; try discriminate. rewrite (u_data_tm sig defs).
    destruct ix; try discriminate. rewrite (u_data_nil sig defs), (u_len sig defs).
    destruct (is_top T) eqn:top; [|discriminate]. rewrite (top_unfold T top).
    assert (form_free : defs (sub (mk_sub s_form ls tl)) = None) by free_name s_form (sub_ix P ns T L).
    destruct kind; try discriminate; intros [= <-]; finish.
Qed.
End Natural.
