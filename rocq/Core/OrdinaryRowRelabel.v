(* Computation of ordinary rows under the injection into a declaration table. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.Brep
  Core.Multimap Core.Contract Core.Desc Core.Products Core.FibData
  Core.UniverseProgramRelabel Core.OrdinaryHeadRelabel Core.UniverseDeclarations.
From CaTTExp Require Import Core.TypingRelabel.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation L := (head declaration_name).
Local Abbreviation label := (@ordinary_head_in declaration_name).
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
Lemma relabel_objlist vs : rtm (objlist (@multimap Empty_set) vs) = objlist (@multimap declaration_name) vs.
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
  mm_rows (@multimap declaration_name) m (rix ix) =
  option_map (relabel_row label) (mm_rows (@multimap Empty_set) m ix).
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
  prod_rows (@product declaration_name) (@structure declaration_name) (@rule declaration_name)
    (@multimap declaration_name) p (rix ix) =
  option_map (relabel_row label) (prod_rows (@product Empty_set) (@structure Empty_set)
    (@rule Empty_set) (@multimap Empty_set) p ix).
Proof.
  destruct ix; destruct p as [[|n]|[|n]]; reflexivity.
Qed.

Local Abbreviation desc_at N := (@desc_rows (head N) (@structure N) (@rule N) (@descent N)).
Local Abbreviation d_type N := (@glued_type (head N) (@structure N) (@rule N) (@descent N)).
Local Abbreviation d_args N := (@fib_args (head N) (@structure N) (@rule N) (@descent N)).
Local Lemma relabel_descent_args g i :
  rsub (d_args Empty_set g i) = d_args declaration_name g i.
Proof.
  induction i as [|i IH]; [destruct g; reflexivity|].
  cbn [fib_args relabel_sub]. rewrite IH.
  unfold symbol. destruct g; reflexivity.
Qed.
Local Lemma relabel_glue_type g i :
  d_type declaration_name g i = option_map rty (d_type Empty_set g i).
Proof.
  unfold glued_type.
  assert (base : rctx (FibData.fib (@structure Empty_set) (@rule Empty_set)) =
    FibData.fib (@structure declaration_name) (@rule declaration_name)) by reflexivity.
  destruct (i <? 6).
  - rewrite <- base, relabel_lookup.
    destruct (lookup (FibData.fib (@structure Empty_set) (@rule Empty_set)) (3 + i)); cbn [option_map]; auto.
    now rewrite (proj1 (relabel_substitution label)), relabel_descent_args.
  - destruct i as [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]; destruct g; reflexivity.
Qed.
Lemma descent_row_relabel d ix :
  desc_at declaration_name d (rix ix) =
  option_map (relabel_row label) (desc_at Empty_set d ix).
Proof.
  destruct ix; try reflexivity. unfold desc_rows. rewrite relabel_glue_type.
  destruct (d_type Empty_set (d_glue d) (d_part d)); [now destruct (d_glue d)|reflexivity].
Qed.

Print Assumptions multimap_row_relabel.
Print Assumptions product_row_relabel.
Print Assumptions descent_row_relabel.
