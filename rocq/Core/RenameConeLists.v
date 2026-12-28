(* The rows of cone lists under a renaming of declared names. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.Contract Core.Brep
  Core.Multimap Core.ConeLists Core.RenameHeads Core.Relabel.
From CaTTExp Require Import Core.RelabelTyping Core.RenameRows Core.RenameContraction.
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
Local Abbreviation mm := (@multimap M).
Local Abbreviation mm' := (@multimap N).
Local Abbreviation vw := (@as_multimap M).
Local Abbreviation vw' := (@as_multimap N).
Local Abbreviation cell := (@rule M).
Local Abbreviation cell' := (@rule N).
Local Abbreviation cl := (@cone_list M).
Local Abbreviation cl' := (@cone_list N).

Lemma uses_from_relabel q :
  (forall t, uses_from q (rtm t) = uses_from q t) /\
  (forall s, sub_uses q (rsub s) = sub_uses q s).
Proof.
  assert (all : (forall A : Ty K, True) /\
    (forall t, uses_from q (rtm t) = uses_from q t) /\
    (forall s, sub_uses q (rsub s) = sub_uses q s)).
  { apply syntax_ind; intros; try exact I; try assumption; try reflexivity.
    change (sub_uses q (rsub s) || uses_from q (rtm t) =
      sub_uses q s || uses_from q t). now rewrite H, H0. }
  exact (proj2 all).
Qed.
Local Lemma terms_relabel s : terms_of (rsub s) = map rtm (terms_of s).
Proof.
  induction s; cbn [relabel_sub terms_of]; [reflexivity|].
  now rewrite map_app, IHs.
Qed.
Local Lemma view_relabel k : vw' (label k) = vw k.
Proof. destruct k; try reflexivity; apply same_f. Qed.
Local Lemma items_relabel t : items vw' (rtm t) = map rtm (items vw t).
Proof.
  destruct t as [| |k ix s]; try reflexivity.
  destruct ix; cbn [items relabel_tm relabel_data]; try reflexivity.
  rewrite view_relabel. destruct (vw k) as [[| |]|]; try reflexivity; apply terms_relabel.
Qed.
Local Definition split_rename (lr : list (Tm K) * list (Tm K)) :=
  let '(l,r) := lr in (map rtm l, map rtm r).
Local Lemma existsb_uses_map q ts :
  existsb (uses_from q) (map rtm ts) = existsb (uses_from q) ts.
Proof.
  induction ts; cbn [map existsb]; [reflexivity|].
  now rewrite (proj1 (uses_from_relabel q)), IHts.
Qed.
Local Lemma split_relabel q ts :
  split_at q (map rtm ts) = option_map split_rename (split_at q ts).
Proof.
  induction ts as [|t ts IH]; cbn [map split_at]; [reflexivity|].
  assert (var_test : ConeLists.is_var q (rtm t) = ConeLists.is_var q t) by now destruct t.
  rewrite var_test. destruct (ConeLists.is_var q t).
  - rewrite existsb_uses_map. now destruct (existsb (uses_from q) ts).
  - rewrite (proj1 (uses_from_relabel q)), IH.
    destruct (uses_from q t); [reflexivity|].
    now destruct (split_at q ts) as [[l r]|].
Qed.
Local Definition op_rename (p : list (Tm K) * list (Tm K) * Tm K) :=
  let '(l,r,T) := p in (map rtm l, map rtm r, rtm T).
Local Lemma op_parts_relabel q A : op_parts vw' q (rty A) = option_map op_rename (op_parts vw q A).
Proof.
  destruct A as [|B S T [|g]|]; try reflexivity.
  all: destruct B; try reflexivity.
  cbn [op_parts relabel_ty]. fold (relabel_tm label).
  rewrite (proj1 (uses_from_relabel q)), items_relabel, split_relabel.
  destruct (uses_from q T); [reflexivity|]. now destruct (split_at q (items vw S)) as [[l r]|].
Qed.
Local Lemma all_some_l_map {A B : Type} (f : A -> B) os :
  all_some_l (map (option_map f) os) = option_map (map f) (all_some_l os).
Proof.
  induction os as [|[a|] os IH]; cbn [map option_map all_some_l]; try reflexivity.
  rewrite IH. now destruct (all_some_l os).
Qed.
Lemma cl_ops_relabel q D :
  cl_ops vw' q (rctx D) = option_map (map op_rename) (cl_ops vw q D).
Proof.
  unfold cl_ops. rewrite relabel_len, relabel_lookup.
  assert (sort : (match option_map rty (lookup D q) with Some star => true | _ => false end) =
    (match lookup D q with Some star => true | _ => false end)) by now destruct (lookup D q) as [[| |]|].
  rewrite sort. destruct (_ && _); [|reflexivity].
  rewrite <- all_some_l_map, map_map.
  apply f_equal, map_ext. intros i. rewrite relabel_lookup.
  destruct (lookup D i); cbn [option_map]; [apply op_parts_relabel|reflexivity].
Qed.

Local Lemma sl_relabel ts : rsub (sl ts) = sl (map rtm ts).
Proof. apply (relabel_fold_sub (rho := rho)). Qed.
Local Lemma lst_relabel ts : rtm (lst mm ts) = lst mm' (map rtm ts).
Proof.
  destruct ts as [|x [|y ts]]; cbn [lst map relabel_tm]; try reflexivity.
  change (former (mm' (mm_list (length (x :: y :: ts) - 2))) d_nil (rsub (sl (x :: y :: ts))) =
    former (mm' (mm_list (length (map rtm (x :: y :: ts)) - 2))) d_nil (sl (map rtm (x :: y :: ts)))).
  now rewrite sl_relabel, length_map.
Qed.
Local Lemma hom_relabel vs z : rty (ConeLists.hom mm vs z) = ConeLists.hom mm' vs z.
Proof.
  change (arr star (rtm (objlist mm vs)) (var z) = arr star (objlist mm' vs) (var z)).
  now rewrite (relabel_objlist (rho := rho)).
Qed.
Local Lemma at_relabel k E s : rtm (at_ cl k E s) = at_ cl' k (rctx E) (rsub s).
Proof. reflexivity. Qed.
Local Lemma stars_relabel n : map rty (repeat star n) = repeat star n.
Proof. induction n; cbn [repeat map relabel_ty]; congruence. Qed.
Local Lemma lift_ctx_relabel q E n ops :
  rctx (lift_ctx mm q E n ops) = lift_ctx mm' q (rctx E) n (map op_rename ops).
Proof.
  unfold lift_ctx. rewrite !(relabel_fold_ctx (rho := rho)), stars_relabel, (relabel_take (rho := rho)), !map_map.
  apply f_equal2; [|reflexivity].
  apply map_ext. intros [[l r] T]. cbn [op_rename relabel_ty]. fold (relabel_tm label).
  now rewrite lst_relabel, !map_app, (RenameContraction.map_vars_relabel (rho := rho)).
Qed.
Local Lemma cone_tree_relabel n l r :
  rctx (tree mm n l r) = tree mm' n (map rtm l) (map rtm r).
Proof.
  unfold tree. rewrite !length_map, !(relabel_fold_ctx (rho := rho)), stars_relabel. cbn [map].
  now rewrite !hom_relabel.
Qed.
Local Lemma cone_tree_ty_relabel n l r :
  rty (tree_ty mm n l r) = tree_ty mm' n (map rtm l) (map rtm r).
Proof. unfold tree_ty. now rewrite !length_map, hom_relabel. Qed.
Local Lemma after_relabel n ws l r U T f g :
  rtm (after mm cell n ws l r U T f g) =
  after mm' cell' n (map rtm ws) (map rtm l) (map rtm r) (rtm U) (rtm T) (rtm f) (rtm g).
Proof.
  unfold after. now rewrite (coh_relabel (rho := rho)), cone_tree_relabel, cone_tree_ty_relabel, sl_relabel, !map_app.
Qed.

Local Definition cone_unit_arity {H : Type} (mm : mm_name -> H) (cell : coh_name -> H)
    (cl : cl_name -> H) q E n ops :=
  let m := length ops in let ws := map var (seq q n) in let p := q + n + m in
  let U := at_ cl (cl_form q) E (ids q) in let L := lift_ctx mm q E n ops in
  fold_left extend
    (map (fun j => match nth_error ops j with
      | Some (l, r, T) => eqv (arr star (lst mm (l ++ ws ++ r)) T)
          (after mm cell n ws l r U T (var p) (at_ cl (cl_gen q j) E (ids q))) (var (q + n + j))
      | None => star end) (seq 0 m)) (extend L (arr star (lst mm ws) U)).
Local Lemma cone_unit_arity_relabel q E n ops :
  rctx (cone_unit_arity mm cell cl q E n ops) =
    cone_unit_arity mm' cell' cl' q (rctx E) n (map op_rename ops).
Proof.
  unfold cone_unit_arity. rewrite length_map, (relabel_fold_ctx (rho := rho)), map_map.
  cbn [relabel_ctx relabel_ty]. fold (relabel_ctx label) (relabel_tm label).
  rewrite lift_ctx_relabel, lst_relabel, (RenameContraction.map_vars_relabel (rho := rho)), at_relabel, (relabel_ids (rho := rho)).
  apply f_equal2; [|reflexivity].
  apply map_ext. intros j. rewrite nth_error_map.
  destruct (nth_error ops j) as [[[l r] T]|]; [|reflexivity].
  cbn [option_map op_rename relabel_ty]. fold (relabel_tm label).
  rewrite lst_relabel, !map_app, after_relabel, (RenameContraction.map_vars_relabel (rho := rho)).
  now rewrite !at_relabel, !(relabel_ids (rho := rho)).
Qed.
Local Definition cone_unit_sub {H : Type} (cl : cl_name -> H) q (E : Ctx H) n m :=
  let p := q + n + m in let sx := d_ctx E [] d_nil in
  sl (map var (seq 0 p) ++ [former (cl (cl_lift q n)) sx (ids p)] ++
    map (fun j => former (cl (cl_cell q n j)) sx (ids p)) (seq 0 m)).
Local Lemma cone_unit_sub_relabel q E n m :
  rsub (cone_unit_sub cl q E n m) = cone_unit_sub cl' q (rctx E) n m.
Proof.
  unfold cone_unit_sub. rewrite sl_relabel, !map_app, (RenameContraction.map_vars_relabel (rho := rho)).
  cbn [map relabel_tm relabel_data]. fold (relabel_sub label) (relabel_ctx label).
  rewrite (relabel_ids (rho := rho)), map_map. apply f_equal, f_equal. cbn [app]. f_equal.
  apply map_ext. intros j. cbn [relabel_tm relabel_data].
  fold (relabel_sub label) (relabel_ctx label). now rewrite (relabel_ids (rho := rho)).
Qed.

Local Notation rowsN mm view cell cl := (cl_rows mm view cell cl) (only parsing).
Local Ltac unfold_row := unfold relabel_row;
  cbn [option_map premises arity result map relabel_premise relabel_ty relabel_ctx relabel_tm relabel_data relabel_sub];
  fold (relabel_ty label) (relabel_ctx label) (relabel_tm label) (relabel_sub label).
Local Ltac read_ops q E :=
  cbn [cl_rows relabel_data];
  rewrite cl_ops_relabel;
  destruct (cl_ops vw q E) as [ops|]; cbn [option_map]; [|reflexivity].
Local Ltac read_nth ops j :=
  rewrite nth_error_map; destruct (nth_error ops j) as [[[l r] T]|];
  cbn [option_map op_rename]; [|reflexivity].
Lemma cone_list_row_relabel b ix :
  rowsN mm' vw' cell' cl' b (relabel_data label ix) =
    option_map (relabel_row label) (rowsN mm vw cell cl b ix).
Proof.
  destruct ix as [|E [|i labels_tail] tail| | |]; try reflexivity.
  destruct tail as [| |C tail| |]; try reflexivity.
  - destruct b as [q|q j|q n|q n j|q n|q n]; try reflexivity.
    + read_ops q E. unfold_row. now rewrite (relabel_take (rho := rho)).
    + read_ops q E. read_nth ops j. unfold_row.
      rewrite (relabel_take (rho := rho)), lst_relabel, !map_app. cbn [map].
      fold (relabel_tm label). now rewrite at_relabel, (relabel_ids (rho := rho)).
    + read_ops q E. unfold_row.
      now rewrite lift_ctx_relabel, lst_relabel, (RenameContraction.map_vars_relabel (rho := rho)),
        at_relabel, (relabel_ids (rho := rho)).
    + read_ops q E. read_nth ops j. unfold_row.
      rewrite lift_ctx_relabel, !length_map, lst_relabel, !map_app,
        !(RenameContraction.map_vars_relabel (rho := rho)), after_relabel, (RenameContraction.map_vars_relabel (rho := rho)), !at_relabel, !(relabel_ids (rho := rho)).
      reflexivity.
  - destruct tail; try reflexivity.
    destruct b as [q|q j|q n|q n j|q n|q n]; try reflexivity;
      cbn [cl_rows relabel_data]; rewrite cl_ops_relabel;
      destruct (cl_ops vw q E) as [ops|]; cbn [option_map]; try reflexivity.
    all: fold (cone_unit_arity mm' cell' cl' q (rctx E) n (map op_rename ops))
      (cone_unit_arity mm cell cl q E n ops).
    all: fold (cone_unit_sub cl' q (rctx E) n (length (map op_rename ops)))
      (cone_unit_sub cl q E n (length ops)).
    all: unfold_row; rewrite cone_unit_arity_relabel, length_map;
      try rewrite lift_ctx_relabel;
      fold (relabel_data label);
      rewrite !(proj1 (relabel_substitution label)), !cone_unit_sub_relabel;
      unfold cone_unit_arity, cone_unit_sub; now rewrite ?length_map.
Qed.
End Renaming.

Print Assumptions cone_list_row_relabel.
