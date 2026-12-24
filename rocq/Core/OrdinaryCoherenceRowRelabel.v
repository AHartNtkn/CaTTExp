(* The ordinary coherence rows under the injection into a declaration table. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.Cells
  Core.Contract Core.UniverseDeclarations Core.UniverseProgramRelabel Core.OrdinaryHeadRelabel.
From CaTTExp Require Import Core.TypingRelabel Core.OrdinaryContractionRelabel.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation L := (head declaration_name).
Local Abbreviation label := (@ordinary_head_in declaration_name).
Local Abbreviation rc := (@rule Empty_set).
Local Abbreviation rc' := (@rule declaration_name).
Local Abbreviation rctx := (relabel_ctx label).
Local Abbreviation rty := (relabel_ty label).
Local Abbreviation rtm := (relabel_tm label).
Local Abbreviation rsub := (relabel_sub label).
Local Abbreviation rdata := (relabel_data label).
Local Abbreviation same := bare_same.
Local Abbreviation same' := (same_head declaration_eqb).

Local Lemma same_relabel a b : same' (label a) (label b) = same a b.
Proof. destruct a, b; try reflexivity; contradiction. Qed.
Local Definition equality := relabel_eqb label same same' same_relabel.
Local Abbreviation cmp_ty := (proj1 equality).
Local Abbreviation cmp_ctx := (proj1 (proj2 (proj2 equality))).
Local Abbreviation cmp_sub := (proj1 (proj2 (proj2 (proj2 equality)))).
Local Abbreviation cv := (proj1 (relabel_substitution label)).
Local Abbreviation ct := (proj1 (proj2 (relabel_substitution label))).
Local Lemma extra_relabel a : in_patterns (label a) = in_patterns a.
Proof. destruct a; try reflexivity; contradiction. Qed.
Local Lemma plain_head_relabel k : is_plain rc' same' (label k) = is_plain rc same k.
Proof. apply (same_relabel k (rc plain_name)). Qed.

Local Lemma mixed_relabel :
  (forall A, mixed_ty_with rc' same' in_patterns (rty A) = mixed_ty_with rc same in_patterns A) /\
  (forall t, mixed_tm_with rc' same' in_patterns (rtm t) = mixed_tm_with rc same in_patterns t) /\
  (forall D, mixed_ctx_with rc' same' in_patterns (rctx D) = mixed_ctx_with rc same in_patterns D) /\
  (forall s, mixed_sub_with rc' same' in_patterns (rsub s) = mixed_sub_with rc same in_patterns s).
Proof.
  assert (all : (forall A, mixed_ty_with rc' same' in_patterns (rty A) = mixed_ty_with rc same in_patterns A) /\
    (forall t, mixed_tm_with rc' same' in_patterns (rtm t) = mixed_tm_with rc same in_patterns t) /\
    (forall D, mixed_ctx_with rc' same' in_patterns (rctx D) = mixed_ctx_with rc same in_patterns D) /\
    (forall s, mixed_sub_with rc' same' in_patterns (rsub s) = mixed_sub_with rc same in_patterns s) /\
    (forall i : Data K, True)).
  { apply syntax_data_ind.
    - reflexivity.
    - intros A IA t It u Iu g. cbn [relabel_ty mixed_ty_with].
      fold (relabel_tm label). now rewrite IA, It, Iu.
    - intros A IA t It u Iu. cbn [relabel_ty mixed_ty_with].
      fold (relabel_tm label). now rewrite IA, It, Iu.
    - reflexivity.
    - intros D _ A _ s Is. exact Is.
    - intros k ix _ s Is.
      change ((is_plain rc' same' (label k) || in_patterns (label k)) &&
        mixed_sub_with rc' same' in_patterns (rsub s) =
        (is_plain rc same k || in_patterns k) && mixed_sub_with rc same in_patterns s).
      now rewrite Is, plain_head_relabel, extra_relabel.
    - reflexivity.
    - intros D ID A IA.
      change (mixed_ctx_with rc' same' in_patterns (rctx D) && mixed_ty_with rc' same' in_patterns (rty A) =
        mixed_ctx_with rc same in_patterns D && mixed_ty_with rc same in_patterns A).
      now rewrite ID, IA.
    - reflexivity.
    - intros s Is t It.
      change (mixed_sub_with rc' same' in_patterns (rsub s) && mixed_tm_with rc' same' in_patterns (rtm t) =
        mixed_sub_with rc same in_patterns s && mixed_tm_with rc same in_patterns t).
      now rewrite Is, It.
    - exact I.
    - intros. exact I.
    - intros. exact I.
    - intros. exact I.
    - intros. exact I. }
  intuition.
Qed.

Local Lemma listed_relabel D ls : listed (rctx D) ls = listed D ls.
Proof.
  unfold listed. rewrite relabel_len. f_equal. apply filter_ext. intros c.
  unfold eqv_entry. rewrite relabel_lookup. destruct (lookup D c) as [[| |]|]; reflexivity.
Qed.
Local Lemma is_pattern_relabel P b : is_pattern rc' same' (rctx P) (rtm b) = is_pattern rc same P b.
Proof.
  destruct b as [| |k ix s]; [reflexivity..|].
  change (is_plain rc' same' (label k) && eqb_sub L same' (rsub s) (ids (len (rctx P))) =
    is_plain rc same k && eqb_sub K same s (ids (len P))).
  rewrite relabel_len, <- (OrdinaryContractionRelabel.ids_relabel (len P)) at 1.
  now rewrite cmp_sub, plain_head_relabel.
Qed.
Local Lemma has_arrows_relabel A : has_arrows (rty A) = has_arrows A.
Proof. destruct A as [|? ? ? []|]; reflexivity. Qed.

Lemma coherence_row_relabel accept accept' :
  (forall D A, accept' (rctx D) (rty A) = accept D A) -> forall c ix,
  coh_rows_with rc' same' in_patterns accept' c (rdata ix) =
    option_map (relabel_row label) (coh_rows_with rc same in_patterns accept c ix).
Proof.
  intros accepts c ix. destruct c as [|comparison|comparison].
  - destruct ix as [|D [|x xs] rest| | |]; try reflexivity.
    destruct rest as [| |A rest| |]; try reflexivity.
    destruct rest as [|D0 [|x xs] rest| | |]; try reflexivity.
    destruct rest as [| |A0 rest| |]; try reflexivity.
    destruct rest as [| | | |keep rest]; try reflexivity.
    destruct rest; try reflexivity.
    cbn [coh_rows_with relabel_data].
    rewrite ordinary_full_contraction_relabel.
    destruct (full_contraction rc D) as [[[G k] l]|]; cbn [option_map OrdinaryContractionRelabel.mapped_cone]; [|reflexivity].
    rewrite cmp_sub, cmp_ctx, <- cv, cmp_ty.
    destruct mixed_relabel as [mt [_ [mD _]]]. rewrite !mD, mt, accepts.
    now destruct (_ && _).
  - destruct ix as [|D ls rest| | |]; try reflexivity.
    destruct rest as [| |A rest| |]; try reflexivity.
    destruct rest as [|D0 [|x xs] rest| | |]; try reflexivity.
    destruct rest as [|P [|x xs] rest| | |]; try reflexivity.
    destruct rest as [| |B rest| |]; try reflexivity.
    destruct rest as [| | |b rest|]; try reflexivity.
    destruct rest as [| | | |s rest]; try reflexivity.
    destruct rest; try reflexivity.
    cbn [coh_rows_with relabel_data].
    rewrite ordinary_contraction_relabel.
    destruct (contraction rc (marked ls) D) as [[[G k] l]|]; cbn [option_map OrdinaryContractionRelabel.mapped_cone]; [|reflexivity].
    rewrite cmp_ctx, <- !cv, !cmp_ty, listed_relabel, is_pattern_relabel.
    fold (relabel_ty label) (relabel_tm label) (relabel_ctx label) (relabel_sub label) (relabel_data label).
    pose proof (cmp_ty A star) as is_star.
    change (eqb_ty L same' (rty A) star = eqb_ty K same A star) in is_star.
    rewrite is_star.
    destruct (_ && _); [|reflexivity].
    destruct comparison; [|reflexivity].
    unfold relabel_row. cbn [option_map arity result premises map relabel_premise relabel_ty relabel_tm relabel_data].
    fold (relabel_ty label) (relabel_tm label) (relabel_ctx label) (relabel_sub label).
    rewrite cv. try rewrite ct. reflexivity.
  - destruct ix as [| |A rest| |]; try reflexivity. destruct rest; try reflexivity.
    cbn [coh_rows_with relabel_data].
    rewrite OrdinaryContractionRelabel.generic_relabel, cmp_ty, has_arrows_relabel, OrdinaryContractionRelabel.poles_relabel, relabel_len.
    destruct (_ && _); [|reflexivity].
    destruct comparison; unfold relabel_row; cbn [option_map arity result premises map relabel_premise relabel_ty relabel_tm relabel_data];
      fold (relabel_ty label) (relabel_tm label) (relabel_ctx label) (relabel_sub label);
      rewrite <- ordinary_inverse_context_relabel; try reflexivity.
    rewrite ordinary_arrow_of_relabel. try rewrite OrdinaryContractionRelabel.poles_relabel, relabel_len.
    cbn [relabel_tm relabel_data]. now rewrite OrdinaryContractionRelabel.ids_relabel.
Qed.
Print Assumptions coherence_row_relabel.
