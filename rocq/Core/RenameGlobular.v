(* The globular side condition and its strict tests do not see a renaming of
   declared names. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From CaTTExp Require Import Core.Syntax Core.Kernel Core.Typing Core.Cells Core.Contract
  Core.ContractDeep Core.ContractStrict Core.Side Core.PlanarRule Core.PlanarTree
  Core.RenameHeads Core.Relabel.
From CaTTExp Require Import Core.RenameContraction.
Import ListNotations.
Section Renaming.
Context {M N : Type} {eqM : M -> M -> bool} {eqN : N -> N -> bool} {rho : M -> N} `{same_f : respects _ _ eqM eqN rho}.
Local Abbreviation K := (head M).
Local Abbreviation L := (head N).
Local Abbreviation label := (rename_head rho).
Local Abbreviation rctx := (relabel_ctx label).
Local Abbreviation rty := (relabel_ty label).
Local Abbreviation rtm := (relabel_tm label).
Local Abbreviation rsub := (relabel_sub label).
Local Abbreviation rdata := (relabel_data label).
Local Abbreviation cell := (@Kernel.rule M).
Local Abbreviation cell' := (@Kernel.rule N).
Local Abbreviation same := (same_head eqM).
Local Abbreviation same' := (same_head eqN).
Local Lemma same_relabel a b : same' (label a) (label b) = same a b.
Proof. destruct a, b; try reflexivity; apply same_f. Qed.

Local Lemma pick_relabel keep s : pick (rsub keep) s = pick keep s.
Proof.
  induction keep as [|r IH t]; [reflexivity|].
  change (Old.sub_extend (pick (rsub r) s)
    (match rtm t with var i => Old.sub_lookup _ s i | _ => Old.var 0 end) =
    Old.sub_extend (pick r s) (match t with var i => Old.sub_lookup _ s i | _ => Old.var 0 end)).
  rewrite IH. now destruct t.
Qed.
Local Fixpoint read_ty_relabel A : read_ty (rty A) = read_ty A
with read_tm_relabel t : read_tm (rtm t) = read_tm t
with read_ctx_relabel D : read_ctx (rctx D) = read_ctx D
with read_sub_relabel s : read_sub (rsub s) = read_sub s.
Proof.
  - destruct A as [|B t u [|g]|B t u]; [reflexivity| |reflexivity|];
      cbn [relabel_ty read_ty];
      fold (relabel_tm label);
      now rewrite read_ty_relabel, !read_tm_relabel.
  - destruct t as [i|D A s|k ix s]; [reflexivity| |].
    + change (Old.coh (read_ctx (rctx D)) (read_ty (rty A)) (read_sub (rsub s)) =
        Old.coh (read_ctx D) (read_ty A) (read_sub s)).
      now rewrite read_ctx_relabel, read_ty_relabel, read_sub_relabel.
    + destruct ix as [|D ls rest| | |]; try reflexivity.
      destruct rest as [| |A rest| |]; try reflexivity.
      destruct rest as [|D0 ls' rest| | |]; try reflexivity.
      destruct rest as [| |A0 rest| |]; try reflexivity.
      destruct rest as [| | | |keep rest]; try reflexivity.
      change (Old.coh (read_ctx (rctx D0)) (read_ty (rty A0)) (pick (rsub keep) (read_sub (rsub s))) =
        Old.coh (read_ctx D0) (read_ty A0) (pick keep (read_sub s))).
      now rewrite read_ctx_relabel, read_ty_relabel, read_sub_relabel, pick_relabel.
  - destruct D as [|D A]; [reflexivity|].
    change (Old.extend (read_ctx (rctx D)) (read_ty (rty A)) = Old.extend (read_ctx D) (read_ty A)).
    now rewrite read_ctx_relabel, read_ty_relabel.
  - destruct s as [|s t]; [reflexivity|].
    change (Old.sub_extend (read_sub (rsub s)) (read_tm (rtm t)) = Old.sub_extend (read_sub s) (read_tm t)).
    now rewrite read_sub_relabel, read_tm_relabel.
Qed.
Local Lemma last_relabel A : last_gaps (rty A) = last_gaps A.
Proof. induction A; cbn [last_gaps relabel_ty]; congruence. Qed.
Local Lemma side_cells_relabel D A : side_cells (rctx D) (rty A) = side_cells D A.
Proof.
  unfold side_cells. rewrite read_ctx_relabel.
  destruct A as [|B t u [|g]|B t u]; try reflexivity.
  - cbn [relabel_ty]. fold (relabel_tm label). now rewrite read_ty_relabel, !read_tm_relabel.
  - pose proof (read_ty_relabel B) as b.
    destruct B; cbn [relabel_ty] in *; fold (relabel_tm label) in *;
      now rewrite ?relabel_len, ?b, ?read_tm_relabel.
Qed.
Lemma globular_accept_relabel D A : globular_accept (rctx D) (rty A) = globular_accept D A.
Proof.
  unfold globular_accept, side, is_pasting.
  rewrite side_cells_relabel, last_relabel, (proj1 (proj2 (proj2 (plain_relabel label)))).
  now rewrite (proj1 (proj2 (proj2 (RenameContraction.pure_relabel (rho := rho))))).
Qed.
Local Lemma head_relabel k : Contract.is_plain cell' same' (label k) = Contract.is_plain cell same k.
Proof. exact (same_relabel k (cell plain_name)). Qed.
Local Lemma phead_relabel k : ContractDeep.plain_head cell' same' (label k) = ContractDeep.plain_head cell same k.
Proof. exact (same_relabel k (cell plain_name)). Qed.

Local Lemma pdeep_relabel :
  (forall A, pdeep_ty cell' same' (rty A) = pdeep_ty cell same A) /\
  (forall t, pdeep_tm cell' same' (rtm t) = pdeep_tm cell same t) /\
  (forall D, pdeep_ctx cell' same' (rctx D) = pdeep_ctx cell same D) /\
  (forall s, pdeep_sub cell' same' (rsub s) = pdeep_sub cell same s) /\
  (forall ix, pdeep_data cell' same' (rdata ix) = pdeep_data cell same ix).
Proof.
  apply syntax_data_ind; intros;
    repeat match goal with |- context [arrg _ _ _ ?g] => is_var g; destruct g end;
    cbn [pdeep_ty pdeep_tm pdeep_ctx pdeep_sub pdeep_data relabel_ty relabel_tm
      relabel_ctx relabel_sub relabel_data];
    fold (relabel_ty label) (relabel_tm label) (relabel_ctx label) (relabel_sub label) (relabel_data label);
    fold (pdeep_ty cell' same') (pdeep_tm cell' same') (pdeep_ctx cell' same')
      (pdeep_sub cell' same') (pdeep_data cell' same')
      (pdeep_ty cell same) (pdeep_tm cell same) (pdeep_ctx cell same)
      (pdeep_sub cell same) (pdeep_data cell same);
    try rewrite phead_relabel;
    repeat match goal with IH : _ = _ |- _ => progress rewrite IH end;
    reflexivity.
Qed.
Lemma globular_half_relabel D A :
  globular_half_with cell' same' (rctx D) (rty A) = globular_half_with cell same D A.
Proof.
  unfold globular_half_with.
  destruct pdeep_relabel as [ta [_ [ct _]]].
  now rewrite ct, ta, globular_accept_relabel.
Qed.

Local Lemma vty_relabel A : v_ty (rty A) = v_ty A.
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; try reflexivity;
    destruct t, u; cbn [relabel_ty relabel_tm v_ty]; now rewrite IH.
Qed.
Local Lemma vctx_relabel D : v_ctx (rctx D) = v_ctx D.
Proof. induction D; cbn [relabel_ctx v_ctx]; now rewrite ?IHD, ?vty_relabel. Qed.

Section Strict.
Variable strict : bool.
Local Fixpoint wmty_relabel A : wm_ty cell' same' strict (rty A) = wm_ty cell same strict A
with wmtm_relabel t : wm_tm cell' same' strict (rtm t) = wm_tm cell same strict t
with wmctx_relabel D : wm_ctx cell' same' strict (rctx D) = wm_ctx cell same strict D
with wmsub_relabel s : wm_sub cell' same' strict (rsub s) = wm_sub cell same strict s
with wmdata_relabel d : wm_data cell' same' strict (rdata d) = wm_data cell same strict d.
Proof.
  - destruct A as [|B t u [|g]|B t u]; cbn [wm_ty relabel_ty]; [reflexivity|..];
      fold (relabel_tm label); now rewrite wmty_relabel, !wmtm_relabel.
  - destruct t as [i|D A s|k ix s]; [reflexivity|exact (wmsub_relabel s)|].
    change ((Contract.is_plain cell' same' (label k) && (wm_sub cell' same' strict (rsub s) &&
      (negb strict || wm_data cell' same' strict (rdata ix)))) =
      (Contract.is_plain cell same k && (wm_sub cell same strict s && (negb strict || wm_data cell same strict ix)))).
    now rewrite head_relabel, wmsub_relabel, wmdata_relabel.
  - destruct D as [|D A]; [reflexivity|].
    change ((wm_ctx cell' same' strict (rctx D) && wm_ty cell' same' strict (rty A)) =
      (wm_ctx cell same strict D && wm_ty cell same strict A)).
    now rewrite wmctx_relabel, wmty_relabel.
  - destruct s as [|s t]; [reflexivity|].
    change ((wm_sub cell' same' strict (rsub s) && wm_tm cell' same' strict (rtm t)) =
      (wm_sub cell same strict s && wm_tm cell same strict t)).
    now rewrite wmsub_relabel, wmtm_relabel.
  - destruct d as [|D ls d| | |]; try reflexivity.
    destruct d as [| |A rest| |]; try reflexivity.
    change (((if strict then v_ctx (rctx D) else wm_ctx cell' same' strict (rctx D)) &&
      wm_ty cell' same' strict (rty A)) =
      ((if strict then v_ctx D else wm_ctx cell same strict D) && wm_ty cell same strict A)).
    now rewrite wmty_relabel, vctx_relabel, wmctx_relabel.
Qed.
End Strict.
Lemma classic_relabel D A :
  Generic.classic cell' same' (rctx D) (rty A) = Generic.classic cell same D A.
Proof. unfold Generic.classic. now rewrite wmctx_relabel, wmty_relabel. Qed.
End Renaming.

Print Assumptions globular_accept_relabel.
Print Assumptions classic_relabel.
