(* The action of a morphism on the entries of a structure (whiskerings, S(h), the types
   of the cells of a morphism) commutes with a renaming of declared names. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Kernel Core.Typing Core.Cells Core.Brep Core.Telescope
  Core.Contract Core.ContractInduction Core.Multimap Core.Structures
  Core.RenameHeads  Core.Relabel.
From CaTTExp Require Import Core.RenameRows Core.RenameContraction Core.RenameSignatures Core.RenamePlanar.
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

Local Lemma fold_commutes {A B I : Type} (r : A -> B) (f : A -> I -> A) (g : B -> I -> B) :
  (forall a i, r (f a i) = g (r a) i) -> forall xs a, r (fold_left f xs a) = fold_left g xs (r a).
Proof. intros closes xs. induction xs as [|i xs IHxs]; intros a; cbn [fold_left]; [reflexivity|]. now rewrite IHxs, closes. Qed.
Local Lemma fold_sub_nat f g (xs : list nat) s :
  (forall i, rtm (f i) = g i) ->
  rsub (fold_left (fun a i => sub_extend a (f i)) xs s) = fold_left (fun a i => sub_extend a (g i)) xs (rsub s).
Proof.
  intros f_eq. apply fold_commutes. intros a i.
  change (sub_extend (rsub a) (rtm (f i)) = sub_extend (rsub a) (g i)).
  now rewrite f_eq.
Qed.
Local Lemma fold_ctx_nat f g (xs : list nat) D :
  (forall i, rty (f i) = g i) ->
  rctx (fold_left (fun a i => extend a (f i)) xs D) = fold_left (fun a i => extend a (g i)) xs (rctx D).
Proof.
  intros f_eq. apply fold_commutes. intros a i.
  change (extend (rctx a) (rty (f i)) = extend (rctx a) (g i)).
  now rewrite f_eq.
Qed.

Lemma extend_sub_relabel s n m : rsub (extend_sub s n m) = extend_sub (rsub s) n m.
Proof. induction m; cbn [extend_sub relabel_sub relabel_tm]; congruence. Qed.
Lemma instantiate_relabel D q s E : rctx (instantiate D q s E) = instantiate (rctx D) q (rsub s) (rctx E).
Proof.
  induction E as [|E IH B]; cbn [instantiate relabel_ctx]; [reflexivity|].
  cbn [len]. rewrite relabel_len. destruct (S (len E) <=? q); [reflexivity|].
  change (extend (rctx (instantiate D q s E)) (rty (subst_ty B (extend_sub s (len D) (len E - q)))) =
    extend (instantiate (rctx D) q (rsub s) (rctx E))
      (subst_ty (rty B) (extend_sub (rsub s) (len (rctx D)) (len E - q)))).
  now rewrite IH, cast_ty, extend_sub_relabel, relabel_len.
Qed.
Local Lemma ids_relabel n : rsub (ids n) = ids n.
Proof. apply (relabel_ids (rho := rho)). Qed.
Local Lemma one_relabel t : rtm (one t) = one (rtm t).
Proof. unfold one. apply ((RenameContraction.unit_relabel (rho := rho)) star t). Qed.
Local Lemma tsub_relabel q j : rsub (tsub q j) = tsub q j.
Proof. unfold tsub. now rewrite extend_sub_relabel, ids_relabel. Qed.
Local Lemma at_head_relabel name first q i ix s :
  rtm (at_head st name first q i ix s) = at_head st' name first q i (rdata ix) (rsub s).
Proof. reflexivity. Qed.
Local Lemma prefix_args_relabel q D e src tgt hm hc hm' hc' p :
  (forall i, rtm (hm i) = hm' i) -> (forall i, rtm (hc i) = hc' i) ->
  rsub (prefix_args q D e src tgt hm hc p) =
  prefix_args q (rctx D) e (rsub src) (rsub tgt) hm' hc' (rtm p).
Proof.
  intros hm_eq hc_eq. unfold prefix_args.
  cbn [relabel_sub]. fold (relabel_sub label).
  f_equal.
  rewrite fold_sub_nat with (g := fun k => match lookup (rctx D) k with Some star => hm' k | _ => hc' k end).
  2: intros i; rewrite relabel_lookup; destruct (lookup D i) as [[| |]|]; cbn [option_map]; auto.
  rewrite fold_sub_nat with (g := fun k => subst_tm (var k) (rsub tgt)).
  2: intros i; exact (cast_tm (var i) tgt).
  rewrite fold_sub_nat with (g := fun k => subst_tm (var k) (rsub src)).
  2: intros i; exact (cast_tm (var i) src).
  now rewrite ids_relabel.
Qed.
Local Lemma open_top_relabel q t : open_top q (rtm t) = open_top q t.
Proof. unfold open_top. now rewrite (proj1 (RenameContraction.variables_relabel (rho := rho))). Qed.
Local Lemma open_index_relabel q D t : rdata (open_index q D t) = open_index q (rctx D) (rtm t).
Proof.
  unfold open_index. cbn [relabel_data relabel_ty].
  fold (relabel_ctx label) (relabel_tm label).
  now rewrite open_top_relabel, (relabel_take (rho := rho)), cast_tm, tsub_relabel.
Qed.
Local Lemma shat_relabel q D src tgt hm hc hm' hc' t :
  (forall i, rtm (hm i) = hm' i) -> (forall i, rtm (hc i) = hc' i) ->
  shat st' same' mm' q (rctx D) (rsub src) (rsub tgt) hm' hc' (rtm t) =
    option_map rtm (shat st same mm q D src tgt hm hc t).
Proof.
  intros hm_eq hc_eq. unfold shat. rewrite classify_relabel.
  destruct (classify st same mm q D t) as [[k| |]|]; cbn [option_map]; try reflexivity.
  - now rewrite hm_eq.
  - cbn [relabel_tm]. fold (relabel_sub label) (relabel_data label).
    now rewrite open_index_relabel, open_top_relabel, (prefix_args_relabel _ _ _ _ _ _ _ _ _ _ hm_eq hc_eq), one_relabel, cast_tm.
Qed.

Local Lemma via_relabel co P ls A D B r s :
  rtm (via cell co P ls A D B r s) =
    via cell' co (rctx P) ls (rty A) (rctx D) (rty B) (rsub r) (rsub s).
Proof.
  unfold via. rewrite (contraction_relabel (rho := rho)).
  destruct (contraction cell (marked ls) P) as [[[Z k] l]|]; cbn [option_map RenameContraction.mapped_cone]; [|reflexivity].
  unfold via_ix. cbn [relabel_tm relabel_data].
  fold (relabel_ctx label) (relabel_ty label) (relabel_tm label) (relabel_sub label).
  now rewrite (coh_relabel (rho := rho)), relabel_len, ids_relabel.
Qed.
Local Lemma start_relabel P B a :
  rsub (start cell P B a) = start cell' (rctx P) (rty B) (rtm a).
Proof.
  unfold start. cbn [relabel_sub]. fold (relabel_tm label) (relabel_sub label).
  now rewrite relabel_len, ids_relabel, refl_relabel.
Qed.
Local Lemma disk_relabel A : rctx (disk A) = disk (rty A).
Proof.
  unfold disk. cbn [relabel_ctx].
  now rewrite (RenameContraction.poles_relabel (rho := rho)), (RenameContraction.generic_relabel (rho := rho)).
Qed.
Local Lemma motive_relabel P B a : rctx (motive_ctx P B a) = motive_ctx (rctx P) (rty B) (rtm a).
Proof. unfold motive_ctx. cbn [relabel_ctx relabel_ty relabel_tm]. now rewrite relabel_len. Qed.
Local Lemma ind_ctx_relabel P B a A :
  rctx (ind_ctx cell P B a A) = ind_ctx cell' (rctx P) (rty B) (rtm a) (rty A).
Proof.
  unfold ind_ctx.
  change (extend (rctx (motive_ctx P B a)) (rty (subst_ty A (start cell P B a))) =
    extend (motive_ctx (rctx P) (rty B) (rtm a)) (subst_ty (rty A) (start cell' (rctx P) (rty B) (rtm a)))).
  now rewrite motive_relabel, cast_ty, start_relabel.
Qed.
Local Lemma ind_relabel P B a A co s :
  rtm (ind cell P B a A co s) = ind cell' (rctx P) (rty B) (rtm a) (rty A) co (rsub s).
Proof.
  unfold ind, base_ty, ind_labels.
  rewrite via_relabel, ind_ctx_relabel, disk_relabel, (RenameContraction.generic_relabel (rho := rho)), relabel_len.
  cbn [relabel_sub relabel_tm]. fold (relabel_sub label).
  now rewrite <- (RenameContraction.boundary_relabel (rho := rho)), cast_ty, start_relabel.
Qed.
Local Lemma rel_relabel d A x y : rty (rel d A x y) = rel d (rty A) (rtm x) (rtm y).
Proof. now destruct d. Qed.
Local Lemma cx_relabel As : rctx (cx As) = cx (map rty As).
Proof. apply (relabel_fold_ctx (rho := rho)). Qed.
Local Lemma sb_relabel ts : rsub (sb ts) = sb (map rtm ts).
Proof. apply (relabel_fold_sub (rho := rho)). Qed.
Local Lemma comp_relabel X Y f Z g :
  rtm (comp X Y f Z g) = comp (rtm X) (rtm Y) (rtm f) (rtm Z) (rtm g).
Proof. reflexivity. Qed.
Local Lemma map_var_relabel ixs : map rtm (map var ixs) = map var ixs.
Proof. apply (RenameContraction.map_vars_relabel (rho := rho)). Qed.
Local Lemma map_flat_relabel {A B C : Type} (f : A -> list B) (g : B -> C) xs :
  map g (flat_map f xs) = flat_map (fun x => map g (f x)) xs.
Proof. induction xs; cbn [map flat_map]; [reflexivity|now rewrite map_app, IHxs]. Qed.
Local Lemma nth_relabel n ts : rtm (nth n ts (var 0)) = nth n (map rtm ts) (var 0).
Proof. revert ts. induction n; intros [|x ts]; cbn [map nth relabel_tm]; auto. Qed.
Local Lemma psub_at_relabel i n cur aso Z f g :
  rtm (psub_at mm i n cur aso Z f g) =
    psub_at mm' i n (map rtm cur) (map rtm aso) (rtm Z) (rtm f) (rtm g).
Proof.
  unfold psub_at. cbn [relabel_tm relabel_data]. fold (relabel_sub label).
  rewrite sb_relabel, !map_app, firstn_map, skipn_map. cbn [map].
  now rewrite !nth_relabel.
Qed.
Local Definition map_cf (cf : list (Tm K) * Tm K) : list (Tm L) * Tm L :=
  (map rtm (fst cf), rtm (snd cf)).
Local Lemma lpre_relabel ps sa sb0 hs hs' Z g :
  (forall i, rtm (hs i) = hs' i) ->
  rtm (lpre mm ps sa sb0 hs Z g) =
  lpre mm' ps (map rtm sa) (map rtm sb0) hs' (rtm Z) (rtm g).
Proof.
  intros h. unfold lpre. cbv zeta.
  lazymatch goal with
  | |- rtm (snd (fold_left ?f ?xs ?a)) = snd (fold_left ?g ?ys ?b) =>
    change (snd (map_cf (fold_left f xs a)) = snd (fold_left g ys b));
    erewrite (fold_commutes map_cf f g); [reflexivity|]
  end.
  intros [cur f] i. unfold map_cf. cbn [fst snd].
  destruct (carries (nth i ps p_const)); cbn [fst snd]; [|reflexivity].
  rewrite !map_app, firstn_map, skipn_map, psub_at_relabel, h. cbn [map].
  now rewrite nth_relabel.
Qed.
Local Lemma wtys_relabel side dirs k : rty (@wtys K side dirs k) = @wtys L side dirs k.
Proof.
  induction k; [now destruct side|].
  change (rty (rel (nth k dirs true) (wtys side dirs k) (var (4 + 2*k)) (var (5 + 2*k))) =
    rel (nth k dirs true) (wtys side dirs k) (var (4 + 2*k)) (var (5 + 2*k))).
  now rewrite rel_relabel, IHk.
Qed.
Local Lemma wctx_relabel side dirs : rctx (@wctx K side dirs) = @wctx L side dirs.
Proof.
  unfold wctx. rewrite cx_relabel, !map_app. cbn [map].
  rewrite map_flat_relabel, wtys_relabel.
  assert (first : map rty (@wpre K side) = @wpre L side) by now destruct side.
  rewrite first. do 2 f_equal. apply f_equal2; [|reflexivity].
  apply RenamePlanar.flat_map_ext. intros i. cbn [map]. now rewrite wtys_relabel.
Qed.
Local Lemma wplace_relabel n : rsub (@wplace K n) = @wplace L n.
Proof. unfold wplace. now rewrite sb_relabel, map_app, map_var_relabel. Qed.
Local Lemma wpaste_relabel dirs : rctx (@wpaste K dirs) = @wpaste L dirs.
Proof.
  unfold wpaste. cbv zeta. rewrite cx_relabel, !map_app. cbn [map].
  rewrite map_flat_relabel, cast_ty, wtys_relabel, wplace_relabel.
  do 2 f_equal. apply f_equal2; [|reflexivity].
  apply RenamePlanar.flat_map_ext. intros i. cbn [map]. now rewrite cast_ty, wtys_relabel, wplace_relabel.
Qed.
Local Lemma wcoh_relabel side dirs R t : rtm (wcoh side dirs R t) = wcoh side dirs (rty R) (rtm t).
Proof.
  unfold wcoh. cbv zeta. destruct side; cbn [relabel_tm];
    fold (relabel_ctx label) (relabel_ty label) (relabel_sub label);
    now rewrite ?wctx_relabel, ?wpaste_relabel, ?cast_ty, ?wplace_relabel, sb_relabel, !map_app, map_var_relabel.
Qed.
Local Definition action_agree (R : Ty K * (Tm K -> Tm K)) (S : Ty L * (Tm L -> Tm L)) :=
  rty (fst R) = fst S /\ forall a, rtm (snd R a) = snd S (rtm a).
Local Lemma wlvl_relabel side dirs k : action_agree (wlvl cell side dirs k) (wlvl cell' side dirs k).
Proof.
  induction k as [|k [type move]]; [split; [now destruct side|intros a; now destruct side]|].
  unfold action_agree. cbn [wlvl].
  destruct (wlvl cell side dirs k) as [R W], (wlvl cell' side dirs k) as [R' W'].
  cbn [fst snd] in type, move.
  destruct (nth k dirs true); cbn [action_agree fst snd]; split.
  - cbn [relabel_ty]. fold (relabel_ty label) (relabel_tm label). now rewrite type, !move.
  - intros t. rewrite wcoh_relabel. cbn [relabel_ty]. fold (relabel_ty label) (relabel_tm label). now rewrite type, !move.
  - cbn [relabel_ty]. fold (relabel_ty label) (relabel_tm label). now rewrite type, !move.
  - intros t. rewrite ind_relabel, wctx_relabel, wtys_relabel.
    cbn [relabel_ty relabel_sub relabel_tm].
    fold (relabel_ty label) (relabel_sub label) (relabel_tm label).
    now rewrite type, !move, ids_relabel, refl_relabel, type, move.
Qed.
Local Definition pair_rename (p : Tm K * Tm K) := (rtm (fst p), rtm (snd p)).
Local Lemma flat_pairs_relabel ps :
  map rtm (flat_map (fun '(a,b) => [a;b]) ps) =
  flat_map (fun '(a,b) => [a;b]) (map pair_rename ps).
Proof. induction ps as [|[a b] ps IH]; cbn [map flat_map app pair_rename fst snd]; [reflexivity|now rewrite IH]. Qed.
Local Lemma whisk_at_relabel side dirs args uvs c :
  rtm (whisk_at cell side dirs args uvs c) =
    whisk_at cell' side dirs (map rtm args) (map pair_rename uvs) (rtm c).
Proof.
  unfold whisk_at. rewrite cast_tm, (proj2 (wlvl_relabel side dirs (length dirs))).
  now rewrite sb_relabel, !map_app, flat_pairs_relabel.
Qed.
Local Lemma whiskN_relabel dirs w x h y uvs c :
  rtm (whiskN cell dirs w x h y uvs c) =
    whiskN cell' dirs (rtm w) (rtm x) (rtm h) (rtm y) (map pair_rename uvs) (rtm c).
Proof. apply whisk_at_relabel. Qed.

Local Lemma etys_relabel m B k : rty (etys m B k) = etys m (rty B) k.
Proof. induction k; cbn [etys relabel_ty relabel_tm]; now rewrite ?IHk. Qed.
Local Lemma ectx_relabel pre B k : rctx (ectx pre B k) = ectx (map rty pre) (rty B) k.
Proof.
  unfold ectx. rewrite cx_relabel, !map_app, length_map, map_flat_relabel.
  cbn [map]. rewrite etys_relabel. f_equal. f_equal.
  apply f_equal2; [|reflexivity]. apply RenamePlanar.flat_map_ext.
  intros i. cbn [map]. now rewrite etys_relabel.
Qed.
Local Lemma elvl_relabel pre B R W W' :
  (forall a, rtm (W a) = W' (rtm a)) -> forall k,
  action_agree (elvl cell pre B R W k) (elvl cell' (map rty pre) (rty B) (rty R) W' k).
Proof.
  intros initial k. induction k as [|k [type move]]; [now split|].
  unfold action_agree. cbn [elvl].
  destruct (elvl cell pre B R W k) as [T act],
    (elvl cell' (map rty pre) (rty B) (rty R) W' k) as [T' act'].
  cbn [fst snd] in type, move. rewrite length_map.
  cbn [action_agree fst snd]; split.
  - cbn [relabel_ty]. fold (relabel_ty label) (relabel_tm label).
    now rewrite type, !move.
  - intros t. rewrite ind_relabel, ectx_relabel, etys_relabel.
    cbn [relabel_ty relabel_sub relabel_tm].
    fold (relabel_ty label) (relabel_sub label) (relabel_tm label).
    now rewrite type, !move, ids_relabel, refl_relabel, type, move.
Qed.
Local Lemma lslots_relabel n : map rty (@lslots K n) = @lslots L n.
Proof.
  unfold lslots. rewrite !map_app, map_map.
  assert (stars : map rty (repeat star n) = repeat star n).
  { induction n; cbn [map repeat relabel_ty]; congruence. }
  now rewrite !stars.
Qed.
Local Lemma lgen_relabel n vs : rtm (lgen mm n vs) = lgen mm' n (map rtm vs).
Proof. unfold lgen. cbn [relabel_tm relabel_data]. fold (relabel_sub label). now rewrite sb_relabel. Qed.
Local Lemma lsrc_relabel ps : map rtm (@lsrc K ps) = @lsrc L ps.
Proof. unfold lsrc. rewrite map_map. apply map_ext. intros i. now destruct (carries _). Qed.
Local Lemma llvl_relabel ps k : action_agree (llvl cell mm ps k) (llvl cell' mm' ps k).
Proof.
  unfold llvl.
  pose proof (elvl_relabel (@lslots K (length ps))
    (arr star (lgen mm (length ps) (map var (seq 0 (length ps)))) (var (3 * length ps)))
    (arr star (lgen mm (length ps) (lsrc ps)) (var (3 * length ps)))
    (fun t => lpre mm (gparts ps) (lsrc ps) (map var (seq 0 (length ps)))
      (fun i => var (2 * length ps + i)) (var (3 * length ps)) t)
    (fun t => lpre mm' (gparts ps) (lsrc ps) (map var (seq 0 (length ps)))
      (fun i => var (2 * length ps + i)) (var (3 * length ps)) t)) as compare.
  cbn [relabel_ty relabel_tm] in compare. fold (relabel_tm label) in compare.
  rewrite lslots_relabel, !lgen_relabel, lsrc_relabel, map_var_relabel in compare.
  apply compare. intros a.
  now rewrite (lpre_relabel _ _ _ _ (fun i => var (2 * length ps + i))) by reflexivity;
    rewrite lsrc_relabel, map_var_relabel.
Qed.
Local Lemma linst_relabel ps sa sb0 hs hs' Z :
  (forall i, rtm (hs i) = hs' i) ->
  map rtm (linst ps sa sb0 hs Z) = linst ps (map rtm sa) (map rtm sb0) hs' (rtm Z).
Proof.
  intros h. unfold linst. rewrite !map_app, !map_map. f_equal.
  - apply map_ext. intros i. destruct (carries _); now rewrite nth_relabel.
  - f_equal.
    + apply map_ext. intros i. apply nth_relabel.
    + f_equal. apply map_ext. intros i. destruct (carries _); [apply h|].
      change (rtm (one (nth i sa (var 0))) = one (nth i (map rtm sa) (var 0))).
      now rewrite one_relabel, nth_relabel.
Qed.
Local Lemma lwhisk_relabel ps sa sb0 hs hs' Z uvs c :
  (forall i, rtm (hs i) = hs' i) ->
  rtm (lwhisk cell mm ps sa sb0 hs Z uvs c) =
    lwhisk cell' mm' ps (map rtm sa) (map rtm sb0) hs' (rtm Z) (map pair_rename uvs) (rtm c).
Proof.
  intros hs_eq. unfold lwhisk. rewrite length_map, cast_tm.
  rewrite (proj2 (llvl_relabel ps (length uvs))).
  now rewrite sb_relabel, !map_app, (linst_relabel _ _ _ _ _ _ hs_eq), flat_pairs_relabel.
Qed.
Local Lemma ltype_relabel ps sa sb0 hs hs' Z uvs :
  (forall i, rtm (hs i) = hs' i) ->
  rty (ltype cell mm ps sa sb0 hs Z uvs) =
    ltype cell' mm' ps (map rtm sa) (map rtm sb0) hs' (rtm Z) (map pair_rename uvs).
Proof.
  intros hs_eq. unfold ltype. rewrite length_map, cast_ty.
  rewrite (proj1 (llvl_relabel ps (length uvs))).
  now rewrite sb_relabel, !map_app, (linst_relabel _ _ _ _ _ _ hs_eq), flat_pairs_relabel.
Qed.

Local Lemma arrg_relabel A t u g : rty (arrg A t u g) = arrg (rty A) (rtm t) (rtm u) g.
Proof. reflexivity. Qed.
Local Lemma wsrc_relabel ps : map rtm (@wsrc K ps) = @wsrc L ps.
Proof. unfold wsrc. rewrite map_map. apply map_ext. intros i. now destruct (carries _). Qed.
Local Lemma wH_relabel ps : rty (wH mm ps) = wH mm' ps.
Proof. unfold wH. cbn [relabel_ty]. fold (relabel_tm label). now rewrite lgen_relabel, map_var_relabel. Qed.
Local Lemma wCk_relabel ps g i : rty (wCk mm ps g i) = wCk mm' ps g i.
Proof. induction i; cbn [wCk]; rewrite arrg_relabel; [now rewrite wH_relabel|now rewrite IHi]. Qed.
Local Lemma wcol_relabel ps g k : map rty (wcol mm ps g k) = wcol mm' ps g k.
Proof.
  unfold wcol. rewrite map_app, map_flat_relabel. cbn [map]. rewrite wCk_relabel. f_equal.
  apply RenamePlanar.flat_map_ext. intros i. cbn [map]. now rewrite wCk_relabel.
Qed.
Local Lemma wbase_relabel ps cl : map rty (Structures.wbase mm ps cl) = Structures.wbase mm' ps (map rty cl).
Proof.
  unfold Structures.wbase. rewrite !map_app, map_map. cbn [map]. rewrite wH_relabel.
  assert (stars : forall n, map rty (repeat (@star K) n) = repeat star n) by (induction n; cbn [map repeat relabel_ty]; congruence).
  now rewrite !stars.
Qed.
Local Lemma wL_relabel ps cl t : rtm (wL mm ps cl t) = wL mm' ps (map rty cl) (rtm t).
Proof.
  unfold wL. rewrite length_map. rewrite (lpre_relabel _ _ _ _ (fun i => var (wZ ps + (3 + length cl) + wrk ps i))) by reflexivity.
  now rewrite wsrc_relabel, map_var_relabel.
Qed.
Local Lemma wA1_relabel ps g cl : rty (wA1 mm ps g cl) = wA1 mm' ps g (map rty cl).
Proof.
  unfold wA1. rewrite arrg_relabel, !wL_relabel. cbn [relabel_ty]. fold (relabel_tm label).
  now rewrite lgen_relabel, wsrc_relabel.
Qed.
Local Lemma wAk_relabel ps g k : forall cl, rty (wAk cell mm ps g k cl) = wAk cell' mm' ps g k (map rty cl).
Proof.
  induction k as [|k IH]; intros cl; [apply wA1_relabel|].
  cbn [wAk]. rewrite arrg_relabel, IH. cbn [relabel_tm]. fold (relabel_ctx label) (relabel_ty label) (relabel_sub label).
  rewrite !(RenameContraction.coh_relabel (rho := rho)), !cx_relabel, !wbase_relabel, wcol_relabel, IH, wcol_relabel, !sb_relabel, !map_app, !map_var_relabel, !length_map.
  assert (lw : length (wcol mm ps g k) = length (wcol mm' ps g k)) by now rewrite <- wcol_relabel, length_map.
  cbn [map relabel_tm]. rewrite !map_map, lw. reflexivity.
Qed.
Local Lemma wargs_relabel ps j t : map rtm (@wargs K ps j t) = @wargs L ps j (rtm t).
Proof. unfold wargs. rewrite !map_app, !map_map. reflexivity. Qed.
Local Lemma lcoh_relabel ps j t : rtm (lcoh cell mm ps j t) = lcoh cell' mm' ps j (rtm t).
Proof.
  unfold lcoh, wpat. cbn [fst snd]. rewrite (RenameContraction.coh_relabel (rho := rho)).
  now rewrite cx_relabel, wbase_relabel, wAk_relabel, !wcol_relabel, sb_relabel, wargs_relabel.
Qed.
Local Lemma alvl_relabel ps k : action_agree (alvl cell mm ps k) (alvl cell' mm' ps k).
Proof.
  induction k as [|k [type move]]; [apply llvl_relabel|].
  cbn [alvl]. destruct (alvl cell mm ps k) as [R W], (alvl cell' mm' ps k) as [R' W'].
  cbn [fst snd] in type, move. split; cbn [fst snd].
  - cbn [relabel_ty]. fold (relabel_ty label) (relabel_tm label). now rewrite type, !move.
  - intros a. destruct (wcar ps); [reflexivity|apply lcoh_relabel].
Qed.
Local Lemma aty_relabel n j : rty (aty mm n j) = aty mm' n j.
Proof.
  induction j; cbn [aty relabel_ty]; fold (relabel_ty label) (relabel_tm label); [|now rewrite IHj].
  now rewrite lgen_relabel, map_var_relabel.
Qed.
Local Lemma apre_relabel n p : map rty (apre mm n p) = apre mm' n p.
Proof.
  unfold apre. rewrite map_app, lslots_relabel, map_flat_relabel. f_equal.
  apply RenamePlanar.flat_map_ext. intros i. cbn [map]. now rewrite aty_relabel.
Qed.
Local Lemma plvl_relabel ps p k : action_agree (plvl cell mm ps p k) (plvl cell' mm' ps p k).
Proof.
  unfold plvl. destruct (Nat.leb k p); [apply alvl_relabel|].
  pose proof (alvl_relabel ps p) as [type move].
  pose proof (elvl_relabel (apre mm (length ps) p) (aty mm (length ps) p) (fst (alvl cell mm ps p))
    (snd (alvl cell mm ps p)) (snd (alvl cell' mm' ps p)) move (k - p)) as e.
  now rewrite apre_relabel, aty_relabel, type in e.
Qed.
Local Lemma lwhiskP_relabel ps p sa sb0 hs hs' Z uvs c :
  (forall i, rtm (hs i) = hs' i) ->
  rtm (lwhiskP cell mm ps p sa sb0 hs Z uvs c) =
    lwhiskP cell' mm' ps p (map rtm sa) (map rtm sb0) hs' (rtm Z) (map pair_rename uvs) (rtm c).
Proof.
  intros hs_eq. unfold lwhiskP. rewrite length_map, cast_tm.
  rewrite (proj2 (plvl_relabel ps p (length uvs))).
  now rewrite sb_relabel, !map_app, (linst_relabel _ _ _ _ _ _ hs_eq), flat_pairs_relabel.
Qed.
Local Lemma ltypeP_relabel ps p sa sb0 hs hs' Z uvs :
  (forall i, rtm (hs i) = hs' i) ->
  rty (ltypeP cell mm ps p sa sb0 hs Z uvs) =
    ltypeP cell' mm' ps p (map rtm sa) (map rtm sb0) hs' (rtm Z) (map pair_rename uvs).
Proof.
  intros hs_eq. unfold ltypeP. rewrite length_map, cast_ty.
  rewrite (proj1 (plvl_relabel ps p (length uvs))).
  now rewrite sb_relabel, !map_app, (linst_relabel _ _ _ _ _ _ hs_eq), flat_pairs_relabel.
Qed.
Local Lemma all_eqv_relabel ds : all_eqv (map (RenameSignatures.level_relabel (rho := rho)) ds) = all_eqv ds.
Proof. unfold all_eqv. induction ds as [|[[d x] y] ds IH]; cbn [map forallb RenameSignatures.level_relabel]; [reflexivity|now rewrite IH]. Qed.

Local Lemma dirs_of_relabel ds :
  dirs_of (map (RenameSignatures.level_relabel (rho := rho)) ds) = dirs_of ds.
Proof. unfold dirs_of. now rewrite map_map; apply map_ext; intros [[d u] v]. Qed.
Local Lemma ends_of_relabel ds :
  ends_of (map (RenameSignatures.level_relabel (rho := rho)) ds) = map pair_rename (ends_of ds).
Proof. unfold ends_of. now rewrite !map_map; apply map_ext; intros [[d u] v]. Qed.
Local Lemma at_tgt_relabel tgt ds :
  at_tgt (rsub tgt) (map (RenameSignatures.level_relabel (rho := rho)) ds) =
    map (RenameSignatures.level_relabel (rho := rho)) (at_tgt tgt ds).
Proof.
  unfold at_tgt. rewrite !map_map. apply map_ext. intros [[d u] v].
  cbn [RenameSignatures.level_relabel]. now rewrite !cast_tm.
Qed.
Local Lemma mapped_subst ts s :
  map (fun t => subst_tm t (rsub s)) (map rtm ts) = map rtm (map (fun t => subst_tm t s) ts).
Proof. rewrite !map_map. apply map_ext. intro t. symmetry. apply cast_tm. Qed.
Local Lemma lmaps_relabel q D src tgt hm hc hm' hc' ts i :
  (forall k, rtm (hm k) = hm' k) -> (forall k, rtm (hc k) = hc' k) ->
  rtm (lmaps st same mm q D src tgt hm hc ts i) =
  lmaps st' same' mm' q (rctx D) (rsub src) (rsub tgt) hm' hc' (map rtm ts) i.
Proof.
  intros hm_eq hc_eq. unfold lmaps.
  rewrite <- nth_relabel, (shat_relabel _ _ _ _ _ _ _ _ _ hm_eq hc_eq).
  now destruct (shat st same mm q D src tgt hm hc (nth i ts (var 0))).
Qed.
Lemma over_map_relabel A e p B :
  over_map cell' (rty A) (rtm e) (rtm p) (rtm B) = option_map rtm (over_map cell A e p B).
Proof.
  unfold over_map. rewrite cshape_of_relabel.
  destruct (cshape_of A) as [[|S0 T0|ds S0 T0]|]; cbn [option_map RenameSignatures.shape_rename]; try reflexivity.
  now rewrite whisk_at_relabel, dirs_of_relabel, ends_of_relabel.
Qed.
Lemma signature_relabel first q D :
  signature st' cell' same' mm' first q (rctx D) = signature st cell same mm first q D.
Proof. apply signature_relabel_from, over_map_relabel. Qed.
Local Lemma pre_relabel a b h T t :
  rtm (pre a b h T t) = pre (rtm a) (rtm b) (option_map rtm h) (rtm T) (rtm t).
Proof. now destruct h. Qed.
Local Lemma wat_relabel a b h T ds t :
  rtm (wat cell a b h T ds t) =
    wat cell' (rtm a) (rtm b) (option_map rtm h) (rtm T) (map (RenameSignatures.level_relabel (rho := rho)) ds) (rtm t).
Proof.
  unfold wat. destruct h as [h|]; [|reflexivity].
  cbn [option_map]. now rewrite dirs_of_relabel, ends_of_relabel, whiskN_relabel.
Qed.
Local Lemma wtower_relabel a b h T base rest R W W' :
  (forall x, rtm (W x) = W' (rtm x)) ->
  rty (wtower cell a b h T base rest R W) =
    wtower cell' (rtm a) (rtm b) (option_map rtm h) (rtm T)
      (map (RenameSignatures.level_relabel (rho := rho)) base)
      (map (RenameSignatures.level_relabel (rho := rho)) rest) (rty R) W'.
Proof.
  revert base R W W'. induction rest as [|[[d x] y] rest IH]; intros base R W W' W_eq; [reflexivity|].
  cbn [wtower map RenameSignatures.level_relabel].
  pose proof (map_app (RenameSignatures.level_relabel (rho := rho)) base [(d,x,y)]) as append.
  cbn [map RenameSignatures.level_relabel] in append.
  rewrite <- append, <- !W_eq, <- rel_relabel.
  apply IH. intro z. now rewrite wat_relabel, map_app.
Qed.

Lemma whisk_relabel q D src tgt hm hc hm' hc' A c :
  (forall i, rtm (hm i) = hm' i) -> (forall i, rtm (hc i) = hc' i) ->
  rtm (whisk st cell same mm q D src tgt hm hc A c) =
  whisk st' cell' same' mm' q (rctx D) (rsub src) (rsub tgt) hm' hc' (rty A) (rtm c).
Proof.
  intros hm_eq hc_eq. unfold whisk.
  rewrite cshape_of_relabel.
  destruct (cshape_of A) as [[|S0 T0|ds S0 T0]|]; cbn [option_map RenameSignatures.shape_rename]; try reflexivity.
  - rewrite classify_relabel, (RenameSignatures.list_parts_relabel (rho := rho)), (RenameSignatures.list_args_relabel (rho := rho)).
    destruct (classify st same mm q D S0), (list_parts st same mm q D S0),
      (Structures.list_args same mm S0); cbn [option_map];
      try now rewrite pre_relabel, !cast_tm, (shat_relabel _ _ _ _ _ _ _ _ _ hm_eq hc_eq).
    rewrite !mapped_subst, <- cast_tm.
    apply lpre_relabel. intros i. now apply lmaps_relabel.
  - rewrite classify_relabel, (RenameSignatures.list_parts_relabel (rho := rho)), (RenameSignatures.list_args_relabel (rho := rho)).
    destruct (classify st same mm q D S0), (list_parts st same mm q D S0),
      (Structures.list_args same mm S0); cbn [option_map];
      try (rewrite (shat_relabel _ _ _ _ _ _ _ _ _ hm_eq hc_eq); destruct (shat st same mm q D src tgt hm hc S0);
        cbn [option_map]; try reflexivity; now rewrite whiskN_relabel, !cast_tm, dirs_of_relabel, at_tgt_relabel, ends_of_relabel).
    rewrite !mapped_subst, <- cast_tm, at_tgt_relabel, ends_of_relabel, all_eqv_relabel, dirs_of_relabel.
    destruct (all_eqv ds); [apply lwhisk_relabel|apply lwhiskP_relabel]; intros i; now apply lmaps_relabel.
Qed.
Lemma ctype_relabel q D src tgt hm hc hm' hc' A :
  (forall i, rtm (hm i) = hm' i) -> (forall i, rtm (hc i) = hc' i) ->
  rty (ctype st cell same mm q D src tgt hm hc A) =
  ctype st' cell' same' mm' q (rctx D) (rsub src) (rsub tgt) hm' hc' (rty A).
Proof.
  intros hm_eq hc_eq. unfold ctype. rewrite cshape_of_relabel.
  destruct (cshape_of A) as [[|S0 T0|ds S0 T0]|]; cbn [option_map RenameSignatures.shape_rename]; try reflexivity.
  - change (arr star (rtm (subst_tm S0 src)) (rtm (subst_tm T0 tgt)) =
      arr star (subst_tm (rtm S0) (rsub src)) (subst_tm (rtm T0) (rsub tgt))).
    now rewrite !cast_tm.
  - rewrite classify_relabel, (RenameSignatures.list_parts_relabel (rho := rho)), (RenameSignatures.list_args_relabel (rho := rho)).
    destruct (classify st same mm q D S0), (list_parts st same mm q D S0),
      (Structures.list_args same mm S0); cbn [option_map];
      try (rewrite (shat_relabel _ _ _ _ _ _ _ _ _ hm_eq hc_eq), <- !cast_tm, at_tgt_relabel;
        apply wtower_relabel; intros; apply pre_relabel).
    rewrite !mapped_subst, <- cast_tm, at_tgt_relabel, ends_of_relabel, all_eqv_relabel, dirs_of_relabel.
    destruct (all_eqv ds); [apply ltype_relabel|apply ltypeP_relabel]; intros i; now apply lmaps_relabel.
Qed.

Local Lemma hv_term q j k : rtm (@hv K q j k) = @hv L q j k.
Proof. reflexivity. Qed.
Local Lemma nat_head_relabel q D e A :
  rdata (nat_head st cell same mm q D e A) =
    nat_head st' cell' same' mm' q (rctx D) e (rty A).
Proof.
  unfold nat_head. cbn [relabel_data relabel_ty].
  fold (relabel_ctx label) (relabel_ty label).
  rewrite (relabel_take (rho := rho)), (ctype_relabel _ _ _ _ _ _ (hv q e) (hv q e)); try (intros i; apply hv_term).
  now rewrite ids_relabel, tsub_relabel, (relabel_take (rho := rho)).
Qed.
Local Lemma one_f_relabel fuel q D k :
  rtm (one_f st cell same mm fuel q D k) = one_f st' cell' same' mm' fuel q (rctx D) k.
Proof.
  revert k. induction fuel as [|fuel IH]; intros k; [reflexivity|].
  cbn [one_f]. rewrite relabel_lookup.
  destruct (lookup D k) as [[|B u v g|B u v]|]; cbn [option_map]; try reflexivity.
  all: cbn [relabel_tm relabel_sub relabel_ty];
    fold (relabel_data label) (relabel_sub label) (relabel_tm label) (relabel_ty label).
  all: rewrite nat_head_relabel, ids_relabel.
  all: lazymatch goal with
    | |- context [rtm (whisk st cell same mm ?q0 ?D0 ?s0 ?s1 ?m0 ?c0 ?A ?t0)] =>
      pose proof (whisk_relabel q0 D0 s0 s1 m0 c0
        (fun m => one (var m)) (one_f st' cell' same' mm' fuel q0 (rctx D0))
        A t0 (fun i => one_relabel (var i)) IH) as mapped;
      rewrite ids_relabel in mapped;
      now rewrite mapped
    end.
Qed.
Local Lemma one_at_relabel q D k :
  rtm (one_at st cell same mm q D k) = one_at st' cell' same' mm' q (rctx D) k.
Proof. apply one_f_relabel. Qed.
Lemma comp_ty_relabel q D e A src tgt hm hc hm' hc' :
  (forall i, rtm (hm i) = hm' i) -> (forall i, rtm (hc i) = hc' i) ->
  rty (comp_ty st cell same mm q D e A src tgt hm hc) =
    comp_ty st' cell' same' mm' q (rctx D) e (rty A) (rsub src) (rsub tgt) hm' hc'.
Proof.
  intros hm_eq hc_eq. unfold comp_ty. cbn [relabel_ty relabel_tm].
  fold (relabel_ty label) (relabel_tm label) (relabel_data label) (relabel_sub label).
  rewrite (ctype_relabel q D src tgt hm hc hm' hc' A hm_eq hc_eq), nat_head_relabel,
    (prefix_args_relabel _ _ _ _ _ _ _ _ _ _ hm_eq hc_eq),
    (whisk_relabel _ _ _ _ _ _ _ _ _ _ hm_eq hc_eq).
  rewrite (whisk_relabel _ _ _ _ _ _ (fun k => one (subst_tm (var k) (rsub src)))
    (fun k => subst_tm (one_at st' cell' same' mm' q (rctx D) k) (rsub src))).
  - now rewrite !cast_tm.
  - intros k. now rewrite one_relabel, cast_tm.
  - intros k. now rewrite cast_tm, one_at_relabel.
Qed.
End Renaming.

Print Assumptions whisk_relabel.
Print Assumptions ctype_relabel.
Print Assumptions comp_ty_relabel.
