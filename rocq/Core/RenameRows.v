(* The rows of multimaps, products, descent, (fill) and (img) under a renaming of declared names. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.Brep
  Core.Multimap Core.Contract Core.Desc Core.Products Core.FibData
  Core.FillRows Core.ImgRows Core.Relabel Core.RenameHeads.
From CaTTExp Require Import Core.RelabelTyping.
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
Local Abbreviation rix := (relabel_data label).

Lemma relabel_ids n : rsub (ids n) = ids n.
Proof. induction n; cbn [ids relabel_sub relabel_tm]; congruence. Qed.
Lemma relabel_sub_rev vs : rsub (sub_rev vs) = sub_rev vs.
Proof. induction vs; cbn [sub_rev relabel_sub relabel_tm]; congruence. Qed.
Lemma relabel_stars n : rctx (stars n) = stars n.
Proof. induction n; cbn [stars relabel_ctx relabel_ty]; congruence. Qed.
Lemma relabel_objlist vs : rtm (objlist (@multimap M) vs) = objlist (@multimap N) vs.
Proof. destruct vs as [|v [|w rest]]; cbn [objlist sub_of relabel_tm]; try reflexivity.
  unfold sub_of. now rewrite relabel_sub_rev.
Qed.
Lemma relabel_take n D : rctx (Brep.take n D) = Brep.take n (rctx D).
Proof.
  induction D as [|D IH A]; cbn [Brep.take relabel_ctx]; [reflexivity|].
  cbn [len]. rewrite (relabel_len label D).
  now destruct (Nat.leb (S (len D)) n).
Qed.
Lemma relabel_fold_ctx As D :
  rctx (fold_left extend As D) = fold_left extend (map rty As) (rctx D).
Proof. revert D. induction As; intros D; cbn; auto. Qed.
Lemma relabel_fold_sub ts s :
  rsub (fold_left sub_extend ts s) = fold_left sub_extend (map rtm ts) (rsub s).
Proof. revert s. induction ts; intros s; cbn; auto. Qed.

Lemma multimap_row_relabel m ix :
  mm_rows (@multimap N) m (rix ix) =
  option_map (relabel_row label) (mm_rows (@multimap M) m ix).
Proof.
  destruct ix; destruct m; try reflexivity.
  - change (Some {| premises := []; arity := stars (S (S n)); result := star |} =
      Some {| premises := []; arity := rctx (stars (S (S n))); result := star |}).
    now rewrite relabel_stars.
  - unfold mm_rows, relabel_row, psub_arity, psub_result, psub_f_ty, psub_g_ty, mm_hom.
    cbn [relabel_data relabel_row option_map arity premises result relabel_ctx relabel_ty relabel_tm].
    try rewrite relabel_stars. try rewrite !relabel_objlist. reflexivity.
Qed.

Lemma product_row_relabel p ix :
  prod_rows (@product N) (@structure N) (@rule N)
    (@multimap N) p (rix ix) =
  option_map (relabel_row label) (prod_rows (@product M) (@structure M)
    (@rule M) (@multimap M) p ix).
Proof.
  destruct ix; destruct p as [[|n]|[|n]]; reflexivity.
Qed.

Local Abbreviation desc_at N := (@desc_rows (head N) (@structure N) (@rule N) (@descent N)).
Local Abbreviation d_type N := (@glued_type (head N) (@structure N) (@rule N) (@descent N)).
Local Abbreviation d_args N := (@fib_args (head N) (@structure N) (@rule N) (@descent N)).
Local Lemma relabel_descent_args g i :
  rsub (d_args M g i) = d_args N g i.
Proof.
  induction i as [|i IH]; [destruct g; reflexivity|].
  cbn [fib_args relabel_sub]. rewrite IH.
  unfold symbol. destruct g; reflexivity.
Qed.
Local Lemma relabel_glue_type g i :
  d_type N g i = option_map rty (d_type M g i).
Proof.
  unfold glued_type.
  assert (base : rctx (FibData.fib (@structure M) (@rule M)) =
    FibData.fib (@structure N) (@rule N)) by reflexivity.
  destruct (i <? 6).
  - rewrite <- base, relabel_lookup.
    destruct (lookup (FibData.fib (@structure M) (@rule M)) (3 + i)); cbn [option_map]; auto.
    now rewrite (proj1 (relabel_substitution label)), relabel_descent_args.
  - destruct i as [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]; destruct g; reflexivity.
Qed.
Lemma descent_row_relabel d ix :
  desc_at N d (rix ix) =
  option_map (relabel_row label) (desc_at M d ix).
Proof.
  destruct ix; try reflexivity. unfold desc_rows. rewrite relabel_glue_type.
  destruct (d_type M (d_glue d) (d_part d)); [now destruct (d_glue d)|reflexivity].
Qed.
(* The two rows of (fill) have no index and no declared constant in them: both sides compute *)
Local Abbreviation fill_at_ N := (@fill_rows (head N) (@structure N) (@rule N) (@multimap N) (@shape N) (@product N) (@cone_list N) (@filling N)).
Lemma fill_row_relabel f ix : fill_at_ N f (rix ix) = option_map (relabel_row label) (fill_at_ M f ix).
Proof. destruct ix; try reflexivity. destruct f; vm_compute; reflexivity. Qed.
(* and so do those of (img) *)
Local Abbreviation image_at_ N := (@image_rows (head N) (@structure N) (@rule N) (@multimap N) (@shape N) (@product N) (@cone_list N) (@image N)).
Lemma image_row_relabel b ix : image_at_ N b (rix ix) = option_map (relabel_row label) (image_at_ M b ix).
Proof. destruct ix; try reflexivity. destruct b; vm_compute; reflexivity. Qed.
End Renaming.

Print Assumptions multimap_row_relabel.
Print Assumptions product_row_relabel.
Print Assumptions descent_row_relabel.
Print Assumptions fill_row_relabel.
Print Assumptions image_row_relabel.
