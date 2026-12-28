(* The rows of first and last structures under a renaming of declared names, without data
   (Structures.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.Brep Core.Telescope
  Core.Contract Core.Structures Core.Relabel Core.RenameHeads .
From CaTTExp Require Import Core.RelabelTyping Core.RenameRows Core.RenameContraction Core.RenameSignatures Core.RenameActions.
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
Local Abbreviation st := (@structure M).
Local Abbreviation st' := (@structure N).
Local Abbreviation cell := (@rule M).
Local Abbreviation cell' := (@rule N).
Local Abbreviation mm := (@multimap M).
Local Abbreviation mm' := (@multimap N).
Local Abbreviation same := (same_head eqM).
Local Abbreviation same' := (same_head eqN).
Local Abbreviation cast_ty := (proj1 (relabel_substitution label)).
Local Abbreviation cast_tm := (proj1 (proj2 (relabel_substitution label))).
Local Abbreviation cast_sub := (proj2 (proj2 (relabel_substitution label))).
Local Abbreviation fold_sub_nat := RenameActions.fold_sub_nat.
Local Abbreviation fold_ctx_nat := RenameActions.fold_ctx_nat.
Local Abbreviation one_at_relabel := (RenameActions.one_at_relabel (rho := rho)).
Local Abbreviation tsub_relabel := (RenameActions.tsub_relabel (rho := rho)).
Local Abbreviation at_head_relabel := (RenameActions.at_head_relabel (rho := rho)).
Local Abbreviation used := (RenameSignatures.uses_relabel (rho := rho)).
Local Abbreviation sort_at_relabel := (RenameSignatures.sort_at_relabel (rho := rho)).
Local Abbreviation sort_entry_relabel := (RenameSignatures.sort_entry_relabel (rho := rho)).

Local Lemma op_entry_relabel q D i : op_entry q (rctx D) i = op_entry q D i.
Proof. unfold op_entry. rewrite relabel_lookup. now destruct (lookup D i) as [[| |]|]. Qed.
Local Lemma gen_term_relabel first q ix E i :
  rtm (gen_term st first q ix E i) = gen_term st' first q (rdata ix) (rctx E) i.
Proof.
  unfold gen_term. rewrite relabel_lookup.
  destruct (lookup E i) as [[| |]|]; cbn [option_map]; now rewrite at_head_relabel, (relabel_ids (rho := rho)).
Qed.
Lemma gen_sub_relabel first q ix E :
  rsub (gen_sub st first q ix E) = gen_sub st' first q (rdata ix) (rctx E).
Proof.
  unfold gen_sub. rewrite relabel_len, <- (relabel_ids (rho := rho)).
  apply fold_sub_nat, gen_term_relabel.
Qed.
Local Lemma mor_ty_relabel q E j k :
  rty (mor_ty st cell same mm q E j k) = mor_ty st' cell' same' mm' q (rctx E) j k.
Proof.
  unfold mor_ty. rewrite relabel_lookup.
  destruct (lookup E k) as [[|A s t g|A s t]|]; cbn [option_map]; try reflexivity.
  all: rewrite (comp_ty_relabel _ _ _ _ _ _ _ _ (hv q j) (hv q j)); try reflexivity.
  all: now rewrite (relabel_ids (rho := rho)), tsub_relabel.
Qed.
Lemma ncx_relabel q E j :
  rctx (ncx st cell same mm q E j) = ncx st' cell' same' mm' q (rctx E) j.
Proof.
  unfold ncx. rewrite <- (relabel_take (rho := rho)), <- (relabel_ids (rho := rho)).
  rewrite <- instantiate_relabel.
  apply fold_ctx_nat, mor_ty_relabel.
Qed.
Lemma one_sub_relabel q E j :
  rsub (one_sub st cell same mm q E j) = one_sub st' cell' same' mm' q (rctx E) j.
Proof.
  unfold one_sub. rewrite (fold_sub_nat _ (one_at st' cell' same' mm' q (rctx E))), (fold_sub_nat _ (@var L)), (relabel_ids (rho := rho));
    [reflexivity|now intros|apply one_at_relabel].
Qed.
Lemma lift_sub_relabel first q ix E :
  rsub (lift_sub st first q ix E) = lift_sub st' first q (rdata ix) (rctx E).
Proof.
  unfold lift_sub. rewrite relabel_len, <- (relabel_ids (rho := rho)).
  apply fold_sub_nat. intros i. rewrite relabel_lookup.
  destruct (lookup E i) as [[| |]|]; cbn [option_map]; now rewrite at_head_relabel, (relabel_ids (rho := rho)).
Qed.
Lemma ucx_relabel first q ix E :
  rctx (ucx st cell same mm first q ix E) = ucx st' cell' same' mm' first q (rdata ix) (rctx E).
Proof.
  unfold ucx. rewrite relabel_len.
  apply fold_ctx_nat. intros i. rewrite relabel_lookup.
  destruct (lookup E i) as [[|A s t g|A s t]|]; cbn [option_map]; [| | |reflexivity].
  1: destruct first; cbn [relabel_ty relabel_tm]; fold (relabel_tm label);
      now rewrite at_head_relabel, (relabel_ids (rho := rho)).
  all: try (unfold uh; rewrite relabel_len); destruct first;
    rewrite (comp_ty_relabel _ _ _ _ _ _ _ _ (fun k => var (len E + (k - q))) (fun k => var (len E + (k - q))));
    try reflexivity; now rewrite (relabel_ids (rho := rho)), gen_sub_relabel.
Qed.
Local Definition frame_rename (f : @frame K * Ty K) :=
  let '(G,g,prem,A) := f in (rctx G, rsub g, map (relabel_premise label) prem, rty A).
Lemma framed_relabel q E rest :
  framed q (rctx E) (rdata rest) = option_map frame_rename (framed q E rest).
Proof.
  destruct rest as [|G [|x xs] rest|A rest| |]; try reflexivity.
  - destruct rest as [| | | |s rest]; try reflexivity.
    destruct rest as [| |C tail| |]; try reflexivity. destruct tail; try reflexivity.
    cbn [framed relabel_data]. fold (relabel_ctx label) (relabel_sub label).
    rewrite relabel_len, relabel_sub_len. destruct (_ && _); [|reflexivity].
    cbn [option_map frame_rename map relabel_premise]. now rewrite (relabel_take (rho := rho)).
  - destruct rest; try reflexivity.
    cbn [framed relabel_data option_map frame_rename map].
    now rewrite (relabel_take (rho := rho)), (relabel_ids (rho := rho)).
Qed.
Lemma place_relabel E G g s :
  rsub (place E G g s) = place (rctx E) (rctx G) (rsub g) (rsub s).
Proof.
  unfold place. rewrite !relabel_len, !relabel_sub_len, <- (relabel_ids (rho := rho)).
  apply fold_sub_nat. intros i. now rewrite cast_tm, relabel_sub_lookup, extend_sub_relabel.
Qed.
Local Definition pair_tm_rename (x : Tm K * Tm K) := (rtm (fst x), rtm (snd x)).
Local Lemma bottom_of_relabel C : bottom_of (rty C) = option_map pair_tm_rename (bottom_of C).
Proof.
  induction C as [|B IH t u [|g]|B IH t u]; try reflexivity.
  all: destruct B; try reflexivity; exact IH.
Qed.
Local Lemma bottom_map_relabel C : bottom_map (rty C) = bottom_map C.
Proof.
  induction C as [|B IH t u [|g]|B IH t u]; try reflexivity.
  all: destruct B; try reflexivity; exact IH.
Qed.
Local Lemma tau_carrier_relabel p r q E t :
  tau_carrier p r q (rctx E) (rtm t) = tau_carrier p r q E t.
Proof.
  destruct t; try reflexivity. cbn [tau_carrier relabel_tm]. now rewrite relabel_len, sort_at_relabel.
Qed.
Local Lemma tau_entry_relabel p r q E t :
  tau_entry p r q (rctx E) (rtm t) = tau_entry p r q E t.
Proof. destruct t; try reflexivity. cbn [tau_entry relabel_tm]. now rewrite relabel_len. Qed.
Lemma c_covariant_relabel p r q E C :
  c_covariant st' same' mm' p r q (rctx E) (rty C) = c_covariant st same mm p r q E C.
Proof.
  unfold c_covariant. rewrite relabel_len, bottom_of_relabel, bottom_map_relabel.
  destruct (bottom_of C) as [[src tgt]|]; cbn [option_map pair_tm_rename]; [|reflexivity].
  assert (fixed : forall t, negb (uses_from p (rtm t)) = negb (uses_from p t))
    by (intros t; now rewrite (proj1 (used p))).
  rewrite !(proj1 (used _)), tau_carrier_relabel.
  erewrite open_head_relabels; [reflexivity| |exact fixed].
  apply oleaf_relabels; [apply tau_entry_relabel|exact fixed].
Qed.
Lemma structure_sig_relabel first q ix :
  structure_sig st' cell' same' mm' first q (rdata ix) =
  option_map rctx (structure_sig st cell same mm first q ix).
Proof.
  destruct ix as [|E [|l ls] tail| | |]; try reflexivity. destruct tail; try reflexivity.
  cbn [relabel_data structure_sig]. fold (relabel_ctx label). rewrite signature_relabel.
  now destruct (signature st cell same mm first q E).
Qed.

Local Ltac reduce_row := unfold relabel_row, mk_row;
  cbn [premises arity result option_map relabel_premise map relabel_ty relabel_tm relabel_ctx relabel_sub relabel_data];
  fold (relabel_ctx label) (relabel_ty label) (relabel_tm label) (relabel_sub label) (relabel_data label).
Local Ltac read_signature f q ix :=
  rewrite (structure_sig_relabel f q ix);
  destruct (structure_sig st cell same mm f q ix) as [E|]; cbn [option_map]; [|reflexivity].
Local Ltac read_frame q E rest :=
  rewrite (framed_relabel q E rest);
  destruct (framed q E rest) as [[[[G s] ps] C]|]; cbn [option_map frame_rename]; [|reflexivity].
Local Ltac compare_component :=
  lazymatch goal with
  | |- context [comp_ty st' cell' same' mm' ?q _ ?i _ _ _ ?hm ?hc] =>
      rewrite (comp_ty_relabel q _ i _ _ _ _ _ hm hc)
  end.
Lemma st_rows_relabel b ix :
  st_rows st' cell' same' mm' b (rdata ix) = option_map (relabel_row label) (st_rows st cell same mm b ix).
Proof.
  destruct b as [[| | | | | | |] first q i]; cbn [s_kind s_first s_q s_i st_rows].
  - read_signature first q ix. rewrite sort_entry_relabel.
    destruct (sort_entry q E i); [|reflexivity].
    reduce_row. now rewrite (relabel_take (rho := rho)).
  - read_signature first q ix. rewrite relabel_lookup, op_entry_relabel.
    destruct (lookup E i), (op_entry q E i); try reflexivity.
    reduce_row. now rewrite (relabel_take (rho := rho)), cast_ty, gen_sub_relabel.
  - read_signature first q ix. rewrite sort_entry_relabel.
    destruct (sort_entry q E i), first; try reflexivity;
      reduce_row; now rewrite at_head_relabel, (relabel_ids (rho := rho)).
  - read_signature first q ix. rewrite relabel_lookup, op_entry_relabel.
    destruct (lookup E i), (op_entry q E i); try reflexivity.
    destruct first; reduce_row; compare_component;
      try intros k; now rewrite ?at_head_relabel, ?gen_sub_relabel, ?(relabel_ids (rho := rho)), ?relabel_len.
  - destruct ix as [|E0 [|l ls] rest| | |]; try reflexivity.
    cbn [relabel_data st_rows s_kind s_first s_q s_i].
    fold (relabel_ctx label) (relabel_data label).
    pose proof (structure_sig_relabel first q (d_ctx E0 [] d_nil)) as renamed.
    cbn [relabel_data] in renamed. fold (relabel_ctx label) in renamed. rewrite renamed.
    destruct (structure_sig st cell same mm first q (d_ctx E0 [] d_nil)) as [E|];
      cbn [option_map]; [|reflexivity].
    read_frame q E rest.
    destruct (i =? 0); [|reflexivity]. reduce_row.
    now rewrite cast_ty, place_relabel, lift_sub_relabel, instantiate_relabel, ucx_relabel, relabel_sub_len.
  - destruct ix as [|E [|l ls] rest| | |]; try reflexivity.
    cbn [relabel_data st_rows s_kind s_first s_q s_i].
    fold (relabel_ctx label) (relabel_data label). read_frame q E rest.
    rewrite any_signature_relabel, relabel_len, relabel_sub_len, c_covariant_relabel.
    destruct (_ && _); [|reflexivity]. reduce_row.
    now rewrite cast_ty, place_relabel, one_sub_relabel, !relabel_len, instantiate_relabel, ncx_relabel, ?relabel_sub_len.
  - destruct ix as [|E [|l ls] rest| | |]; try reflexivity.
    cbn [relabel_data st_rows s_kind s_first s_q s_i].
    fold (relabel_ctx label) (relabel_data label). read_frame q E rest.
    rewrite any_signature_relabel, relabel_len, relabel_sub_len, c_covariant_relabel.
    destruct (_ && _); [|reflexivity]. reduce_row.
    now rewrite !cast_ty, !place_relabel, !one_sub_relabel, !relabel_len, instantiate_relabel, ?relabel_sub_len.
  - destruct ix as [|E0 [|l ls] rest| | |]; try reflexivity.
    cbn [relabel_data st_rows s_kind s_first s_q s_i].
    fold (relabel_ctx label) (relabel_data label).
    pose proof (structure_sig_relabel first q (d_ctx E0 [] d_nil)) as renamed.
    cbn [relabel_data] in renamed. fold (relabel_ctx label) in renamed. rewrite renamed.
    destruct (structure_sig st cell same mm first q (d_ctx E0 [] d_nil)) as [E|];
      cbn [option_map]; [|reflexivity].
    read_frame q E rest.
    destruct (i =? 0); [|reflexivity]. reduce_row.
    now rewrite !cast_ty, !place_relabel, !lift_sub_relabel, instantiate_relabel, !relabel_len, relabel_sub_len.
Qed.
End Renaming.

Print Assumptions st_rows_relabel.
