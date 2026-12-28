(* The rows of shapes, with their moves and restrictions, under a renaming of
   declared names. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.Contract
  Core.Structures Core.ShapeInputs Core.Multimap Core.RenameHeads
  Core.Relabel.
From CaTTExp Require Import Core.RelabelTyping Core.RenameRows Core.RenameContraction Core.RenamePlanar.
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
Local Abbreviation st := (@structure M).
Local Abbreviation st' := (@structure N).
Local Abbreviation mm := (@multimap M).
Local Abbreviation mm' := (@multimap N).
Local Abbreviation cell := (@rule M).
Local Abbreviation cell' := (@rule N).
Local Abbreviation sh := (@shape M).
Local Abbreviation sh' := (@shape N).
Local Abbreviation cv := (proj1 (relabel_substitution label)).

Local Lemma map_vars_relabel xs : map rtm (map var xs) = map var xs.
Proof. apply (RenameContraction.map_vars_relabel (rho := rho)). Qed.
Local Lemma cx_relabel As : rctx (cx As) = cx (map rty As).
Proof. apply (relabel_fold_ctx (rho := rho)). Qed.
Local Lemma sl_relabel ts : rsub (sl ts) = sl (map rtm ts).
Proof. apply (relabel_fold_sub (rho := rho)). Qed.
Local Lemma lst_relabel ts : rtm (lst mm ts) = lst mm' (map rtm ts).
Proof.
  destruct ts as [|x [|y ts]]; cbn [lst map relabel_tm]; try reflexivity.
  change (former (mm' (mm_list (length (x :: y :: ts) - 2))) d_nil (rsub (sl (x :: y :: ts))) =
    former (mm' (mm_list (length (map rtm (x :: y :: ts)) - 2))) d_nil (sl (map rtm (x :: y :: ts)))).
  now rewrite sl_relabel, length_map.
Qed.
Local Lemma hom_relabel vs i : rty (ShapeInputs.hom mm vs i) = ShapeInputs.hom mm' vs i.
Proof.
  unfold ShapeInputs.hom. change (arr star (rtm (objlist mm vs)) (var i) = arr star (objlist mm' vs) (var i)).
  now rewrite (relabel_objlist (rho := rho)).
Qed.
Local Lemma gty_relabel B g b i : rty (gty B g b i) = gty (rty B) g b i.
Proof. induction i; [reflexivity|]. cbn [gty relabel_ty relabel_tm]. now rewrite IHi. Qed.
Local Lemma globe_relabel B g b i : map rty (globe B g b i) = globe (rty B) g b i.
Proof.
  unfold globe. rewrite map_app. cbn [map]. rewrite gty_relabel. f_equal.
  induction (seq 0 i); cbn [flat_map map app]; [reflexivity|]. now rewrite gty_relabel, IHl.
Qed.
Local Lemma disk_sig_relabel i : rctx (disk_sig mm i) = disk_sig mm' i.
Proof. unfold disk_sig. rewrite cx_relabel. cbn [app map]. now rewrite globe_relabel, hom_relabel. Qed.
Local Lemma disk_relabel k : rtm (disk st mm k) = disk st' mm' k.
Proof.
  change (former (st' (mk_st s_form true 0 0)) (d_ctx (rctx (disk_sig mm k)) [] d_nil) sub_empty = disk st' mm' k).
  now rewrite disk_sig_relabel.
Qed.
Local Lemma dgen_relabel k i : rtm (dgen st mm k i) = dgen st' mm' k i.
Proof.
  change (former (st' (mk_st s_gen true 0 i)) (d_ctx (rctx (disk_sig mm k)) [] d_nil) sub_empty = dgen st' mm' k i).
  now rewrite disk_sig_relabel.
Qed.
Local Lemma repeat_star_relabel n : map rty (repeat star n) = repeat star n.
Proof. induction n; cbn [repeat map relabel_ty]; congruence. Qed.
Local Lemma ty_at_relabel n As j : rty (ty_at n As j) = ty_at n (map rty As) j.
Proof.
  unfold ty_at. generalize (j - S n). induction As; intros []; cbn; auto.
Qed.
Local Lemma mv_ctx_relabel n g As l : rctx (mv_ctx n g As l) = mv_ctx n g (map rty As) l.
Proof.
  unfold mv_ctx. rewrite cx_relabel, !map_app, repeat_star_relabel. cbn [map relabel_ty relabel_tm].
  rewrite ty_at_relabel. reflexivity.
Qed.
Local Lemma mv_ty_relabel n g As l : rty (mv_ty n g As l) = mv_ty n g (map rty As) l.
Proof. unfold mv_ty. cbn [relabel_ty relabel_tm]. now rewrite ty_at_relabel. Qed.

Local Lemma move_aux_relabel n g As l args :
  rtm (coh_ cell (mv_ctx n g As l) (mv_ty n g As l) (sl args)) =
  coh_ cell' (mv_ctx n g (map rty As) l) (mv_ty n g (map rty As) l) (sl (map rtm args)).
Proof. now rewrite (coh_relabel (rho := rho)), mv_ctx_relabel, mv_ty_relabel, sl_relabel. Qed.
Local Lemma level_relabel n g l As :
  map rty (level mm cell n g l As) = level mm' cell' n g l (map rty As).
Proof.
  destruct l as [|l].
  - unfold level, base_ty. cbn [map relabel_ty relabel_tm]. now rewrite !hom_relabel.
  - cbn [level map relabel_ty relabel_tm].
    fold (relabel_ty label) (relabel_tm label).
    rewrite !ty_at_relabel, !move_aux_relabel, !map_app, !map_vars_relabel.
    reflexivity.
Qed.
Local Lemma levels_relabel n g l :
  map rty (levels mm cell n g l) = levels mm' cell' n g l.
Proof.
  induction l; cbn [levels map]; [reflexivity|].
  now rewrite map_app, level_relabel, IHl.
Qed.
Local Lemma move_at_relabel n g l args t :
  rtm (move_at mm cell n g l args t) =
    move_at mm' cell' n g l (map rtm args) (rtm t).
Proof. unfold move_at. now rewrite move_aux_relabel, levels_relabel, map_app. Qed.
Local Lemma tree_ctx_relabel a c l : rctx (tree_ctx mm a c l) = tree_ctx mm' a c l.
Proof.
  unfold tree_ctx. rewrite cx_relabel, !map_app, repeat_star_relabel, globe_relabel, hom_relabel.
  cbn [map]. now rewrite hom_relabel.
Qed.
Local Lemma sl_vars_relabel l : rsub (sl (map var l)) = sl (map var l).
Proof. now rewrite sl_relabel, map_vars_relabel. Qed.
Local Lemma tree_ty_relabel a c l : rty (tree_ty mm cell a c l) = tree_ty mm' cell' a c l.
Proof.
  induction l as [|l IH].
  - unfold tree_ty, restr_ty. apply hom_relabel.
  - cbn [tree_ty relabel_ty].
    fold (relabel_ty label) (relabel_tm label).
    now rewrite cv, !(coh_relabel (rho := rho)), tree_ctx_relabel, !IH, !sl_vars_relabel.
Qed.
Local Lemma outer_objs_relabel a c D : map rtm (outer_objs a c D) = outer_objs a c (rtm D).
Proof. unfold outer_objs. now rewrite map_app, map_vars_relabel, <- (map_vars_relabel (seq a c)). Qed.
Local Lemma gens_at_relabel k e : map rtm (gens_at st mm k e) = gens_at st' mm' k e.
Proof. unfold gens_at. rewrite map_map. apply map_ext. intros i. exact (dgen_relabel k (S i)). Qed.
Local Lemma restr_relabel a c k f e :
  rtm (restr st mm cell a c k f e) = restr st' mm' cell' a c k (rtm f) e.
Proof.
  unfold restr. rewrite (coh_relabel (rho := rho)), tree_ctx_relabel, tree_ty_relabel, sl_relabel,
    map_app, outer_objs_relabel, disk_relabel.
  rewrite map_app, gens_at_relabel. reflexivity.
Qed.
Local Lemma mty_relabel a c : rty (mty mm a c) = mty mm' a c.
Proof. unfold mty, XY. cbn [relabel_ty relabel_tm]. now rewrite (relabel_objlist (rho := rho)). Qed.
Local Lemma alpha_ctx_relabel k a c :
  rctx (alpha_ctx mm k a c) = alpha_ctx mm' k a c.
Proof. unfold alpha_ctx. now rewrite cx_relabel, map_app, repeat_star_relabel, globe_relabel, mty_relabel. Qed.
Local Lemma fmap_relabel k a c : rty (fmap st mm k a c) = fmap st' mm' k a c.
Proof.
  unfold fmap, XDY. cbn [relabel_ty relabel_tm].
  now rewrite lst_relabel, outer_objs_relabel, disk_relabel.
Qed.
Local Lemma nth_relabel n ts : rtm (nth n ts (var 0)) = nth n (map rtm ts) (var 0).
Proof.
  revert ts. induction n; intros [|x ts]; cbn [nth map relabel_tm]; auto.
Qed.
Local Lemma flat_map_relabel_map {A B C : Type} (f : A -> list B) (g : B -> C) xs :
  map g (flat_map f xs) = flat_map (fun x => map g (f x)) xs.
Proof. induction xs; cbn [flat_map map]; [reflexivity|now rewrite map_app, IHxs]. Qed.
Local Lemma kappa_relabel k a c f e ks :
  rty (kappa_ty st mm cell k a c f e ks) = kappa_ty st' mm' cell' k a c (rtm f) e (map rtm ks).
Proof.
  unfold kappa_ty. destruct (lvl k e) as [|j].
  - change (eqv (rty (mty mm a c)) (rtm (restr st mm cell a c k f e)) (var (S (a + c) + e)) =
      eqv (mty mm' a c) (restr st' mm' cell' a c k (rtm f) e) (var (S (a + c) + e))).
    now rewrite mty_relabel, restr_relabel.
  - cbn [relabel_ty]. fold (relabel_ty label) (relabel_tm label).
    rewrite gty_relabel, mty_relabel.
    assert (rest : map rtm (flat_map (fun i =>
       [restr st mm cell a c k f (2*i); var (S (a+c) + 2*i); nth (2*i) ks (var 0);
        restr st mm cell a c k f (2*i+1); var (S (a+c) + 2*i+1); nth (2*i+1) ks (var 0)]) (seq 0 (S j))) =
       flat_map (fun i =>
       [restr st' mm' cell' a c k (rtm f) (2*i); var (S (a+c) + 2*i); nth (2*i) (map rtm ks) (var 0);
        restr st' mm' cell' a c k (rtm f) (2*i+1); var (S (a+c) + 2*i+1); nth (2*i+1) (map rtm ks) (var 0)]) (seq 0 (S j))).
    { rewrite flat_map_relabel_map. apply RenamePlanar.flat_map_ext. intros i.
      cbn [map]. now rewrite !restr_relabel, !nth_relabel. }
    destruct (c =? 0); rewrite move_at_relabel, restr_relabel, map_app, rest;
      try rewrite map_vars_relabel; try reflexivity.
    cbn [map]. unfold XY. now rewrite (relabel_objlist (rho := rho)).
Qed.

Local Lemma lift_tm_relabel k a c : rtm (lift_tm mm sh k a c) = lift_tm mm' sh' k a c.
Proof.
  unfold lift_tm. cbn [relabel_tm relabel_data].
  fold (relabel_sub label). rewrite (relabel_ids (rho := rho)), <- alpha_ctx_relabel, relabel_len. reflexivity.
Qed.
Local Lemma lcell_relabel k a c e : rtm (lcell mm sh k a c e) = lcell mm' sh' k a c e.
Proof.
  unfold lcell. cbn [relabel_tm relabel_data].
  fold (relabel_sub label). rewrite (relabel_ids (rho := rho)), <- alpha_ctx_relabel, relabel_len. reflexivity.
Qed.
Local Lemma lift_sub_relabel k a c : rsub (lift_sub mm sh k a c) = lift_sub mm' sh' k a c.
Proof.
  unfold lift_sub. rewrite sl_relabel, !map_app, map_vars_relabel.
  cbn [map]. fold (relabel_tm label). rewrite lift_tm_relabel, map_map.
  rewrite <- alpha_ctx_relabel, relabel_len. apply f_equal, f_equal.
  cbn [app]. f_equal. apply map_ext; intros i; apply lcell_relabel.
Qed.
Local Lemma unit_ctx_relabel k a c :
  rctx (unit_ctx st mm cell k a c) = unit_ctx st' mm' cell' k a c.
Proof.
  unfold unit_ctx. rewrite cx_relabel, !map_app, repeat_star_relabel, globe_relabel, mty_relabel.
  cbn [map]. rewrite fmap_relabel, map_map. rewrite <- alpha_ctx_relabel, relabel_len.
  apply f_equal, f_equal. cbn [app]. f_equal. f_equal. apply map_ext. intros i.
  rewrite kappa_relabel, map_map. now f_equal.
Qed.

Lemma shape_row_relabel b ix :
  sh_rows st' mm' cell' sh' b (relabel_data label ix) =
    option_map (relabel_row label) (sh_rows st mm cell sh b ix).
Proof.
  destruct b as [k a c|k a c e|k a c|k a c].
  - destruct ix; try reflexivity.
    unfold sh_rows, relabel_row. cbn [relabel_data option_map premises arity result map].
    now rewrite alpha_ctx_relabel, fmap_relabel.
  - destruct ix; try reflexivity.
    cbn [relabel_data sh_rows]. destruct (e <? n_cells k); [|reflexivity].
    unfold relabel_row. cbn [option_map premises arity result map].
    rewrite alpha_ctx_relabel, kappa_relabel, lift_tm_relabel, map_map.
    f_equal. f_equal. f_equal. apply map_ext. intros i. symmetry. apply lcell_relabel.
  - destruct ix as [| |C tail| |]; try reflexivity. destruct tail; try reflexivity.
    cbn [sh_rows relabel_data]. unfold relabel_row.
    cbn [option_map premises arity result map relabel_premise relabel_ctx].
    fold (relabel_ctx label) (relabel_ty label). now rewrite unit_ctx_relabel, cv, lift_sub_relabel.
  - destruct ix as [| |C tail| |]; try reflexivity. destruct tail; try reflexivity.
    cbn [sh_rows relabel_data]. unfold relabel_row.
    cbn [option_map premises arity result map relabel_premise relabel_ctx relabel_ty relabel_tm relabel_sub].
    fold (relabel_ctx label) (relabel_ty label) (relabel_sub label) (relabel_data label).
    rewrite unit_ctx_relabel, alpha_ctx_relabel, !cv, !lift_sub_relabel.
    now rewrite <- alpha_ctx_relabel, relabel_len.
Qed.
End Renaming.

Print Assumptions shape_row_relabel.
