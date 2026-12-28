(* The rows of first and last structures under a renaming of declared names, with data
   on their carriers (StructuresGrpd.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.Brep Core.Telescope
  Core.Contract Core.Structures Core.StructuresGrpd Core.Relabel
  Core.RenameHeads.
From CaTTExp Require Import Core.RelabelTyping Core.RenameRows Core.RenameContraction Core.RenameSignatures Core.RenameActions Core.RenameStructureRows Core.RenameGrades.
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
Local Abbreviation at_head_relabel := (RenameActions.at_head_relabel (rho := rho)).
Local Abbreviation sort_entry_relabel := (RenameSignatures.sort_entry_relabel (rho := rho)).

Local Lemma lift_sub_d_relabel first q ix E n0 :
  rsub (lift_sub_d st first q ix E n0) =
  lift_sub_d st' first q (rdata ix) (rctx E) n0.
Proof.
  unfold lift_sub_d. rewrite relabel_len, <- (relabel_ids (rho := rho)).
  apply RenameActions.fold_sub_nat. intros i. rewrite relabel_lookup.
  destruct (lookup E i) as [[| |]|]; cbn [option_map]; now rewrite at_head_relabel, (relabel_ids (rho := rho)).
Qed.

Local Lemma ucx_d_relabel first q ix E n0 :
  rctx (ucx_d st cell same mm first q ix E n0) =
  ucx_d st' cell' same' mm' first q (rdata ix) (rctx E) n0.
Proof.
  unfold ucx_d. rewrite relabel_len.
  apply RenameActions.fold_ctx_nat. intros i. rewrite relabel_lookup.
  destruct (lookup E i) as [[|A s t g|A s t]|]; cbn [option_map]; [| | |reflexivity].
  1: destruct first; cbn [relabel_ty relabel_tm]; fold (relabel_tm label);
    now rewrite at_head_relabel, (relabel_ids (rho := rho)).
  all: unfold uh; rewrite relabel_len; destruct first;
    rewrite (comp_ty_relabel _ _ _ _ _ _ _ _
      (fun k => var (len E + (k - q))) (fun k => var (len E + (k - q))));
    try reflexivity; now rewrite (relabel_ids (rho := rho)), gen_sub_relabel.
Qed.

Local Ltac reduce_graded_row :=
  unfold relabel_row, mk_row;
  cbn [premises arity result option_map relabel_premise map relabel_ty relabel_tm relabel_ctx relabel_sub relabel_data];
  fold (relabel_ctx label) (relabel_ty label) (relabel_tm label) (relabel_sub label) (relabel_data label).

Local Ltac graded_frame q E :=
  lazymatch goal with
  | |- _ = ?rhs =>
      lazymatch rhs with
      | context [framed q E ?rest] =>
          let renamed := fresh "renamed" in
          pose proof (framed_relabel (rho := rho) q E rest) as renamed;
          cbn [relabel_data] in renamed;
          fold (relabel_ctx label) (relabel_ty label) (relabel_tm label)
            (relabel_sub label) (relabel_data label) in renamed;
          rewrite renamed;
          destruct (framed q E rest) as [[[[G s] ps] C]|];
            cbn [option_map RenameStructureRows.frame_rename]; try reflexivity
      end
  end.

Local Ltac compare_graded_component :=
  lazymatch goal with
  | |- context [comp_ty st' cell' same' mm' ?q _ ?i _ _ _ ?hm ?hc] =>
      rewrite (comp_ty_relabel q _ i _ _ _ _ _ hm hc)
  end.

Lemma grpd_rows_relabel b ix :
  grpd_rows st' cell' same' mm' b (rdata ix) =
    option_map (relabel_row label) (grpd_rows st cell same mm b ix).
Proof.
  destruct ix as [|E0 [|l ls] rest| | |]; try apply st_rows_relabel.
  destruct rest as [|D [|l ls] rest| | |]; try apply st_rows_relabel.
  destruct rest as [|E1 ls rest|A rest|ts rest|u rest]; try apply st_rows_relabel;
    destruct b as [[| | | | | | |] first q i];
    cbn [grpd_rows relabel_data s_kind s_first s_q s_i];
    fold (relabel_ctx label) (relabel_ty label) (relabel_tm label)
      (relabel_sub label) (relabel_data label);
    rewrite data_ok_relabel;
    destruct (data_ok st cell same mm first q E0 D); try reflexivity.
  all: try rewrite <- (RenameGrades.grade_app_ctx_relabel (rho := rho)).
  1: rewrite sort_entry_relabel; destruct (sort_entry q E0 i); try reflexivity;
     reduce_graded_row; now rewrite (relabel_take (rho := rho)).
  1: rewrite relabel_lookup, (RenameStructureRows.op_entry_relabel (rho := rho));
     destruct (lookup (app_ctx E0 D) i), (op_entry q (app_ctx E0 D) i); try reflexivity;
     reduce_graded_row; now rewrite (relabel_take (rho := rho)), cast_ty, gen_sub_relabel.
  1: rewrite sort_entry_relabel; destruct (sort_entry q E0 i), first; try reflexivity;
     reduce_graded_row; now rewrite at_head_relabel, (relabel_ids (rho := rho)).
  1: rewrite relabel_lookup, (RenameStructureRows.op_entry_relabel (rho := rho));
     destruct (lookup E0 i), (op_entry q E0 i); try reflexivity;
     destruct first; reduce_graded_row; compare_graded_component;
     try intros k; now rewrite ?at_head_relabel, ?gen_sub_relabel, ?(relabel_ids (rho := rho)), ?relabel_len.
  all: graded_frame q (app_ctx E0 D).
  all: destruct (i =? 0); try reflexivity; reduce_graded_row;
    now rewrite ?cast_ty, ?place_relabel, ?lift_sub_d_relabel,
      ?instantiate_relabel, ?ucx_d_relabel, ?relabel_len, ?relabel_sub_len.
Qed.
End Renaming.

Print Assumptions grpd_rows_relabel.
