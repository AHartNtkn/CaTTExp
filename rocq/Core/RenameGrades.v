(* The data of a graded carrier (StructuresGrpd.v) under a renaming of declared names. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.Cells Core.Contract Core.Brep
  Core.CarrierData Core.Structures Core.StructuresGrpd Core.Relabel
  Core.RenameHeads.
From CaTTExp Require Import Core.RenameContraction Core.RenameRows Core.RenamePlanar Core.RenameSignatures.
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
Local Abbreviation cell := (@rule M).
Local Abbreviation cell' := (@rule N).

Local Lemma ar2_relabel i j : rty (@ar2 K i j) = @ar2 L i j.
Proof. reflexivity. Qed.
Local Lemma ghom_relabel i : rty (@ghom K i) = @ghom L i.
Proof. induction i; cbn [ghom relabel_ty relabel_tm]; now rewrite ?IHi. Qed.
Local Lemma gpre_relabel i : map rty (@gpre K i) = @gpre L i.
Proof.
  unfold gpre. cbn [map app relabel_ty]. f_equal. f_equal.
  induction (seq 0 i) as [|j js IH]; cbn [flat_map app map]; [reflexivity|].
  now rewrite ghom_relabel, IH.
Qed.
Local Lemma Eglobe_relabel k : rctx (@Eglobe K k) = @Eglobe L k.
Proof. unfold Eglobe, cxs. now rewrite (relabel_fold_ctx (rho := rho)), map_app, gpre_relabel; cbn [map]; rewrite ghom_relabel. Qed.
Local Lemma Epar_relabel k : rctx (@Epar K k) = @Epar L k.
Proof. unfold Epar, cxs. now rewrite (relabel_fold_ctx (rho := rho)), gpre_relabel. Qed.
Local Lemma lh_relabel k q i E s :
  rtm (lh st k q i E s) = lh st' k q i (rctx E) (rsub s).
Proof. reflexivity. Qed.
Local Lemma sbs_relabel ts : rsub (sbs ts) = sbs (map rtm ts).
Proof. apply (relabel_fold_sub (rho := rho)). Qed.
Local Lemma Ck_relabel k X : rtm (Ck st k X) = Ck st' k (rtm X).
Proof. unfold Ck. now rewrite lh_relabel, Eglobe_relabel, sbs_relabel. Qed.
Local Lemma gk_relabel k j X : rtm (gk st k j X) = gk st' k j (rtm X).
Proof. unfold gk. now rewrite lh_relabel, Eglobe_relabel, sbs_relabel. Qed.
Local Lemma Pj_relabel j X : rtm (Pj st j X) = Pj st' j (rtm X).
Proof. unfold Pj. now rewrite lh_relabel, Epar_relabel, sbs_relabel. Qed.
Local Lemma mapped_gk k X js : map rtm (map (fun i => gk st k i X) js) = map (fun i => gk st' k i (rtm X)) js.
Proof. rewrite map_map. apply map_ext. intros i. apply gk_relabel. Qed.
Local Lemma gsub_relabel k X : rsub (gsub st k X) = gsub st' k (rtm X).
Proof.
  unfold gsub. rewrite sbs_relabel, map_app. cbn [map]. now rewrite Ck_relabel, mapped_gk.
Qed.
Local Lemma hom_at_relabel k j X : rty (hom_at st k j X) = hom_at st' k j (rtm X).
Proof. unfold hom_at. now rewrite (proj1 (relabel_substitution label)), ghom_relabel, gsub_relabel. Qed.
Local Lemma grpd_k_relabel j X n :
  map rty (grpd_k st cell j X n) = grpd_k st' cell' j (rtm X) n.
Proof.
  unfold grpd_k. cbn [map relabel_ty]. fold (relabel_tm label).
  now rewrite (arrow_of_relabel (rho := rho)), !hom_at_relabel, !gk_relabel.
Qed.

Local Definition dparts_rename (xs : Tm K * list (Tm K) * Tm K * Ty K) :=
  let '(W, ps, ev, H) := xs in (rtm W, map rtm ps, rtm ev, rty H).
Local Lemma dparts_relabel n X :
  dparts st' n (rtm X) = dparts_rename (dparts st n X).
Proof.
  destruct n; [reflexivity|]. cbn [dparts dparts_rename].
  now rewrite Ck_relabel, mapped_gk, gk_relabel, hom_at_relabel.
Qed.
Local Lemma delta_relabel n X : rtm (delta_n st n X) = delta_n st' n (rtm X).
Proof.
  unfold delta_n. rewrite dparts_relabel.
  destruct (dparts st n X) as [[[W bnd] ev] H].
  cbn [dparts_rename]. rewrite lh_relabel, Epar_relabel, sbs_relabel, !map_app.
  cbn [map]. now rewrite !RenameContraction.unit_relabel.
Qed.
Local Lemma trunc_n_relabel n X l : map rty (trunc_n st n X l) = trunc_n st' n (rtm X) l.
Proof.
  unfold trunc_n. rewrite dparts_relabel.
  destruct (dparts st n X) as [[[W bnd] ev] H].
  cbn [dparts_rename map relabel_ty]. fold (relabel_tm label).
  lazymatch goal with |- _ = ?rhs =>
  change ([arr star (rtm (Pj st (n+2) X)) (rtm W);
    eqv (arr star (rtm (Pj st (n+2) X)) (rtm (Pj st (n+2) X)))
      (rtm (comp (Pj st (n+2) X) W (var l) (Pj st (n+2) X) (delta_n st n X)))
      (rtm (one (Pj st (n+2) X)))] = rhs) end.
  unfold one. rewrite !Pj_relabel, (RenameContraction.unit_relabel (rho := rho)).
  change (rtm (comp (Pj st (n+2) X) W (var l) (Pj st (n+2) X) (delta_n st n X))) with
    (comp (rtm (Pj st (n+2) X)) (rtm W) (var l) (rtm (Pj st (n+2) X)) (rtm (delta_n st n X))).
  now rewrite !Pj_relabel, delta_relabel.
Qed.
Lemma datum_relabel g X n : map rty (datum st cell g X n) = datum st' cell' g (rtm X) n.
Proof. destruct g as [j|[|[|n0]]]; [apply grpd_k_relabel|reflexivity..|apply trunc_n_relabel]. Qed.
Lemma grade_of_relabel A : grade_of (rty A) = grade_of A.
Proof.
  destruct A as [|B a b [|g]|H a b]; [reflexivity|..].
  - destruct B, a; try reflexivity. destruct d; cbn [grade_of relabel_ty relabel_tm relabel_data]; try reflexivity.
    fold (relabel_ctx label). now rewrite relabel_len.
  - destruct B, a; try reflexivity. now destruct d.
  - cbn [grade_of relabel_ty]. now rewrite RenameContraction.dim_relabel.
Qed.

Local Abbreviation same' := (same_head eqN).
Local Abbreviation eq_ty_relabel :=
  (proj1 (RenameSignatures.equality_relabel (rho := rho))).
Local Abbreviation bool_list_ext := RenameSignatures.bool_list_ext.
Local Abbreviation bool_exists_ext := RenameSignatures.bool_exists_ext.

Local Lemma eqb_tys_relabel As Bs :
  eqb_tys same' (map rty As) (map rty Bs) = eqb_tys (same_head eqM) As Bs.
Proof.
  revert Bs. induction As as [|A As IH]; intros [|B Bs]; cbn [map eqb_tys];
    try reflexivity. now rewrite eq_ty_relabel, IH.
Qed.

Local Lemma datum_at_relabel first q E0 E i :
  datum_at st' cell' same' first q (rctx E0) (rctx E) i =
  datum_at st cell (same_head eqM) first q E0 E i.
Proof.
  unfold datum_at. rewrite !relabel_lookup.
  destruct (lookup E i), (lookup E (S i)); cbn [option_map]; try reflexivity.
  rewrite grade_of_relabel, relabel_len.
  destruct (grade_of t) as [g|]; [|reflexivity].
  f_equal. apply bool_exists_ext. intros j.
  rewrite (RenameSignatures.sort_entry_relabel (rho := rho)).
  change (@var L j) with (rtm (@var K j)).
  rewrite <- (datum_relabel g (var j) i).
  change (eqb_tys same' [rty t; rty t0] (map rty (datum st cell g (var j) i)))
    with (eqb_tys same' (map rty [t; t0]) (map rty (datum st cell g (var j) i))).
  now rewrite eqb_tys_relabel.
Qed.

Local Lemma grade_app_ctx_relabel E0 D :
  rctx (app_ctx E0 D) = app_ctx (rctx E0) (rctx D).
Proof. induction D; cbn [app_ctx relabel_ctx]; congruence. Qed.

Lemma data_ok_relabel first q E0 D :
  data_ok st' cell' same' (@multimap N) first q (rctx E0) (rctx D) =
  data_ok st cell (same_head eqM) (@multimap M) first q E0 D.
Proof.
  unfold data_ok. rewrite !relabel_len, (RenameSignatures.unbased_relabel (rho := rho)).
  do 3 f_equal. apply bool_list_ext. intros k.
  now rewrite <- grade_app_ctx_relabel, datum_at_relabel.
Qed.
End Renaming.

Print Assumptions datum_relabel.
Print Assumptions data_ok_relabel.
