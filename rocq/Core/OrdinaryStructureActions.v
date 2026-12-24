(* Transport the generated action on a structure's entries under relabelling. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Kernel Core.Typing Core.Cells Core.Brep Core.Telescope
  Core.Contract Core.ContractInduction Core.Multimap Core.Structures
  Core.OrdinaryHeadRelabel Core.UniverseDeclarations Core.UniverseProgramRelabel.
From CaTTExp Require Import Core.OrdinaryRowRelabel Core.OrdinaryContractionRelabel Core.OrdinaryStructureRecognizers Core.OrdinaryPlanarRelabel.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation L := (head declaration_name).
Local Abbreviation label := (@ordinary_head_in declaration_name).
Local Abbreviation rctx := (relabel_ctx label).
Local Abbreviation rty := (relabel_ty label).
Local Abbreviation rtm := (relabel_tm label).
Local Abbreviation rsub := (relabel_sub label).
Local Abbreviation rdata := (relabel_data label).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation st' := (@structure declaration_name).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation cell' := (@rule declaration_name).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation mm' := (@multimap declaration_name).
Local Abbreviation same := bare_same.
Local Abbreviation same' := (same_head declaration_eqb).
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
Proof. apply relabel_ids. Qed.
Local Lemma one_relabel t : rtm (one t) = one (rtm t).
Proof. unfold one. apply (OrdinaryContractionRelabel.unit_relabel star t). Qed.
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
Local Lemma ext_index_relabel q D d t : rdata (ext_index q D d t) = ext_index q (rctx D) d (rtm t).
Proof.
  unfold ext_index. cbn [relabel_data relabel_ty].
  fold (relabel_ctx label) (relabel_tm label). now rewrite relabel_take, cast_tm, tsub_relabel.
Qed.
Local Lemma open_top_relabel q D t : open_top q (rctx D) (rtm t) = open_top q D t.
Proof. unfold open_top. now rewrite (proj1 OrdinaryContractionRelabel.variables_relabel). Qed.
Local Lemma open_index_relabel q D t : rdata (open_index q D t) = open_index q (rctx D) (rtm t).
Proof.
  unfold open_index. cbn [relabel_data relabel_ty].
  fold (relabel_ctx label) (relabel_tm label).
  now rewrite open_top_relabel, relabel_take, cast_tm, tsub_relabel.
Qed.
Local Lemma open_action_relabel q D src tgt hm hc hm' hc' t :
  (forall i, rtm (hm i) = hm' i) -> (forall i, rtm (hc i) = hc' i) ->
  rtm (open_action st q D src tgt hm hc t) =
    open_action st' q (rctx D) (rsub src) (rsub tgt) hm' hc' (rtm t).
Proof.
  intros hm_eq hc_eq. unfold open_action. cbn [relabel_tm].
  fold (relabel_sub label) (relabel_data label).
  now rewrite open_index_relabel, open_top_relabel, (prefix_args_relabel _ _ _ _ _ _ _ _ _ _ hm_eq hc_eq),
    one_relabel, cast_tm.
Qed.
Local Lemma shat_relabel q D src tgt hm hc hm' hc' t :
  (forall i, rtm (hm i) = hm' i) -> (forall i, rtm (hc i) = hc' i) ->
  shat st' same' mm' q (rctx D) (rsub src) (rsub tgt) hm' hc' (rtm t) =
    option_map rtm (shat st same mm q D src tgt hm hc t).
Proof.
  intros hm_eq hc_eq. unfold shat. rewrite classify_relabel.
  destruct (classify st same mm q D t) as [[k|k d| |]|]; cbn [option_map]; try reflexivity.
  - now rewrite hm_eq.
  - cbn [relabel_tm]. fold (relabel_sub label) (relabel_data label).
    now rewrite ext_index_relabel, (prefix_args_relabel _ _ _ _ _ _ _ _ _ _ hm_eq hc_eq), one_relabel, cast_tm.
  - now rewrite (open_action_relabel _ _ _ _ _ _ _ _ _ hm_eq hc_eq).
Qed.

Local Lemma via_relabel co P ls A D B r s :
  rtm (via cell co P ls A D B r s) =
    via cell' co (rctx P) ls (rty A) (rctx D) (rty B) (rsub r) (rsub s).
Proof.
  unfold via. rewrite ordinary_contraction_relabel.
  destruct (contraction cell (marked ls) P) as [[[Z k] l]|]; cbn [option_map OrdinaryContractionRelabel.mapped_cone]; [|reflexivity].
  unfold via_ix. cbn [relabel_tm relabel_data].
  fold (relabel_ctx label) (relabel_ty label) (relabel_tm label) (relabel_sub label).
  now rewrite ordinary_coh_relabel, relabel_len, ids_relabel.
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
  now rewrite OrdinaryContractionRelabel.poles_relabel, OrdinaryContractionRelabel.generic_relabel.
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
  rewrite via_relabel, ind_ctx_relabel, disk_relabel, OrdinaryContractionRelabel.generic_relabel, relabel_len.
  cbn [relabel_sub relabel_tm]. fold (relabel_sub label).
  now rewrite <- OrdinaryContractionRelabel.boundary_relabel, cast_ty, start_relabel.
Qed.
Local Lemma rel_relabel d A x y : rty (rel d A x y) = rel d (rty A) (rtm x) (rtm y).
Proof. now destruct d. Qed.
Local Lemma cx_relabel As : rctx (cx As) = cx (map rty As).
Proof. apply relabel_fold_ctx. Qed.
Local Lemma sb_relabel ts : rsub (sb ts) = sb (map rtm ts).
Proof. apply relabel_fold_sub. Qed.
Local Lemma comp_relabel X Y f Z g :
  rtm (comp X Y f Z g) = comp (rtm X) (rtm Y) (rtm f) (rtm Z) (rtm g).
Proof. reflexivity. Qed.
Local Lemma mv_relabel d X Y a a' ea b b' eb m :
  rtm (mv cell d X Y a a' ea b b' eb m) =
    mv cell' d (rtm X) (rtm Y) (rtm a) (rtm a') (rtm ea) (rtm b) (rtm b') (rtm eb) (rtm m).
Proof. destruct d; unfold mv; now rewrite ordinary_coh_relabel. Qed.
Local Lemma whiskR_relabel d a b f g al c h :
  rtm (whiskR cell d a b f g al c h) =
    whiskR cell' d (rtm a) (rtm b) (rtm f) (rtm g) (rtm al) (rtm c) (rtm h).
Proof. destruct d; unfold whiskR; now rewrite ordinary_coh_relabel. Qed.

Local Lemma map_var_relabel ixs : map rtm (map var ixs) = map var ixs.
Proof. apply OrdinaryContractionRelabel.map_vars_relabel. Qed.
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
Local Lemma wtys_relabel dirs k : rty (@wtys K dirs k) = @wtys L dirs k.
Proof.
  induction k; [reflexivity|].
  change (rty (rel (nth k dirs true) (wtys dirs k) (var (4 + 2*k)) (var (5 + 2*k))) =
    rel (nth k dirs true) (wtys dirs k) (var (4 + 2*k)) (var (5 + 2*k))).
  now rewrite rel_relabel, IHk.
Qed.
Local Lemma wctx_relabel dirs : rctx (@wctx K dirs) = @wctx L dirs.
Proof.
  unfold wctx. rewrite cx_relabel, !map_app. cbn [map].
  rewrite map_flat_relabel, wtys_relabel. f_equal.
  apply f_equal. apply f_equal2; [|reflexivity].
  apply OrdinaryPlanarRelabel.flat_map_ext. intros i. cbn [map]. now rewrite wtys_relabel.
Qed.
Local Definition action_agree (R : Ty K * (Tm K -> Tm K)) (S : Ty L * (Tm L -> Tm L)) :=
  rty (fst R) = fst S /\ forall a, rtm (snd R a) = snd S (rtm a).
Local Lemma wlvl_relabel dirs k : action_agree (wlvl cell dirs k) (wlvl cell' dirs k).
Proof.
  induction k as [|k [type move]]; [now split|].
  unfold action_agree. cbn [wlvl].
  destruct (wlvl cell dirs k) as [R W], (wlvl cell' dirs k) as [R' W'].
  cbn [fst snd] in type, move.
  destruct (nth k dirs true); cbn [action_agree fst snd]; split.
  - fold (relabel_ty label) (relabel_tm label).
    cbn [relabel_ty]. fold (relabel_ty label) (relabel_tm label).
    now rewrite type, !move.
  - intros t.
    cbn [relabel_tm relabel_ty]. fold (relabel_ctx label) (relabel_ty label) (relabel_tm label) (relabel_sub label).
    rewrite wctx_relabel, type, !move, sb_relabel, !map_app, map_var_relabel. reflexivity.
  - fold (relabel_ty label) (relabel_tm label).
    cbn [relabel_ty]. fold (relabel_ty label) (relabel_tm label).
    now rewrite type, !move.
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
Local Lemma whiskN_relabel dirs w x h y uvs c :
  rtm (whiskN cell dirs w x h y uvs c) =
    whiskN cell' dirs (rtm w) (rtm x) (rtm h) (rtm y) (map pair_rename uvs) (rtm c).
Proof.
  unfold whiskN. rewrite cast_tm.
  rewrite (proj2 (wlvl_relabel dirs (length dirs))).
  rewrite sb_relabel, !map_app, flat_pairs_relabel. reflexivity.
Qed.

Local Lemma etys_relabel m B k : rty (etys m B k) = etys m (rty B) k.
Proof. induction k; cbn [etys relabel_ty relabel_tm]; now rewrite ?IHk. Qed.
Local Lemma ectx_relabel pre B k : rctx (ectx pre B k) = ectx (map rty pre) (rty B) k.
Proof.
  unfold ectx. rewrite cx_relabel, !map_app, length_map, map_flat_relabel.
  cbn [map]. rewrite etys_relabel. f_equal. f_equal.
  apply f_equal2; [|reflexivity]. apply OrdinaryPlanarRelabel.flat_map_ext.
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

Local Lemma dirs_of_relabel ds :
  dirs_of (map OrdinaryStructureRecognizers.level_relabel ds) = dirs_of ds.
Proof. unfold dirs_of. now rewrite map_map; apply map_ext; intros [[d u] v]. Qed.
Local Lemma ends_of_relabel ds :
  ends_of (map OrdinaryStructureRecognizers.level_relabel ds) = map pair_rename (ends_of ds).
Proof. unfold ends_of. now rewrite !map_map; apply map_ext; intros [[d u] v]. Qed.
Local Lemma at_tgt_relabel tgt ds :
  at_tgt (rsub tgt) (map OrdinaryStructureRecognizers.level_relabel ds) =
    map OrdinaryStructureRecognizers.level_relabel (at_tgt tgt ds).
Proof.
  unfold at_tgt. rewrite !map_map. apply map_ext. intros [[d u] v].
  cbn [OrdinaryStructureRecognizers.level_relabel]. now rewrite !cast_tm.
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
Local Lemma pre_relabel a b h T t :
  rtm (pre a b h T t) = pre (rtm a) (rtm b) (option_map rtm h) (rtm T) (rtm t).
Proof. now destruct h. Qed.
Local Lemma wat_relabel a b h T ds t :
  rtm (wat cell a b h T ds t) =
    wat cell' (rtm a) (rtm b) (option_map rtm h) (rtm T) (map OrdinaryStructureRecognizers.level_relabel ds) (rtm t).
Proof.
  unfold wat. destruct h as [h|]; [|reflexivity].
  cbn [option_map]. now rewrite dirs_of_relabel, ends_of_relabel, whiskN_relabel.
Qed.
Local Lemma wtower_relabel a b h T base rest R W W' :
  (forall x, rtm (W x) = W' (rtm x)) ->
  rty (wtower cell a b h T base rest R W) =
    wtower cell' (rtm a) (rtm b) (option_map rtm h) (rtm T)
      (map OrdinaryStructureRecognizers.level_relabel base)
      (map OrdinaryStructureRecognizers.level_relabel rest) (rty R) W'.
Proof.
  revert base R W W'. induction rest as [|[[d x] y] rest IH]; intros base R W W' W_eq; [reflexivity|].
  cbn [wtower map OrdinaryStructureRecognizers.level_relabel].
  pose proof (map_app OrdinaryStructureRecognizers.level_relabel base [(d,x,y)]) as append.
  cbn [map OrdinaryStructureRecognizers.level_relabel] in append.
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
  destruct (cshape_of A) as [[|S0 T0|ds S0 T0]|]; cbn [option_map OrdinaryStructureRecognizers.shape_rename]; try reflexivity.
  - rewrite classify_relabel, OrdinaryStructureRecognizers.list_parts_relabel, OrdinaryStructureRecognizers.list_args_relabel.
    destruct (classify st same mm q D S0), (list_parts st same mm q D S0),
      (Structures.list_args same mm S0); cbn [option_map];
      try now rewrite pre_relabel, !cast_tm, (shat_relabel _ _ _ _ _ _ _ _ _ hm_eq hc_eq).
    rewrite !mapped_subst, <- cast_tm.
    apply lpre_relabel. intros i. now apply lmaps_relabel.
  - rewrite classify_relabel, OrdinaryStructureRecognizers.list_parts_relabel, OrdinaryStructureRecognizers.list_args_relabel.
    destruct (classify st same mm q D S0), (list_parts st same mm q D S0),
      (Structures.list_args same mm S0); cbn [option_map];
      try (rewrite (shat_relabel _ _ _ _ _ _ _ _ _ hm_eq hc_eq); destruct (shat st same mm q D src tgt hm hc S0);
        cbn [option_map]; try reflexivity; now rewrite whiskN_relabel, !cast_tm, dirs_of_relabel, at_tgt_relabel, ends_of_relabel).
    rewrite !mapped_subst, <- cast_tm, at_tgt_relabel, ends_of_relabel.
    apply lwhisk_relabel. intros i. now apply lmaps_relabel.
Qed.
Lemma ctype_relabel q D src tgt hm hc hm' hc' A :
  (forall i, rtm (hm i) = hm' i) -> (forall i, rtm (hc i) = hc' i) ->
  rty (ctype st cell same mm q D src tgt hm hc A) =
  ctype st' cell' same' mm' q (rctx D) (rsub src) (rsub tgt) hm' hc' (rty A).
Proof.
  intros hm_eq hc_eq. unfold ctype. rewrite cshape_of_relabel.
  destruct (cshape_of A) as [[|S0 T0|ds S0 T0]|]; cbn [option_map OrdinaryStructureRecognizers.shape_rename]; try reflexivity.
  - change (arr star (rtm (subst_tm S0 src)) (rtm (subst_tm T0 tgt)) =
      arr star (subst_tm (rtm S0) (rsub src)) (subst_tm (rtm T0) (rsub tgt))).
    now rewrite !cast_tm.
  - rewrite classify_relabel, OrdinaryStructureRecognizers.list_parts_relabel, OrdinaryStructureRecognizers.list_args_relabel.
    destruct (classify st same mm q D S0), (list_parts st same mm q D S0),
      (Structures.list_args same mm S0); cbn [option_map];
      try (rewrite (shat_relabel _ _ _ _ _ _ _ _ _ hm_eq hc_eq), <- !cast_tm, at_tgt_relabel;
        apply wtower_relabel; intros; apply pre_relabel).
    rewrite !mapped_subst, <- cast_tm, at_tgt_relabel, ends_of_relabel.
    apply ltype_relabel. intros i. now apply lmaps_relabel.
Qed.

Local Lemma hv_term q j k : rtm (@hv K q j k) = @hv L q j k.
Proof. reflexivity. Qed.
Local Lemma nat_head_relabel q D e A :
  rdata (nat_head st cell same mm q D e A) =
    nat_head st' cell' same' mm' q (rctx D) e (rty A).
Proof.
  unfold nat_head. cbn [relabel_data relabel_ty].
  fold (relabel_ctx label) (relabel_ty label).
  rewrite relabel_take, (ctype_relabel _ _ _ _ _ _ (hv q e) (hv q e)); try (intros i; apply hv_term).
  now rewrite ids_relabel, tsub_relabel, relabel_take.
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
Print Assumptions whisk_relabel.
Print Assumptions ctype_relabel.
Print Assumptions comp_ty_relabel.
