(* The tests of a signature of a first or last structure do not see a renaming of
   declared names: shapes of entries, formers at open places, sources and targets. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.Contract Core.Brep
  Core.Multimap Core.Structures Core.RenameHeads  Core.Relabel.
From CaTTExp Require Import Core.RenameContraction.
Import ListNotations.
Section Renaming.
Context {M N : Type} {eqM : M -> M -> bool} {eqN : N -> N -> bool} {rho : M -> N} `{same_f : respects _ _ eqM eqN rho}.
Local Abbreviation K := (head M).
Local Abbreviation L := (head N).
Local Abbreviation label := (rename_head rho).
Local Abbreviation rctx := (relabel_ctx label).
Local Abbreviation rdata := (relabel_data label).
Local Abbreviation rty := (relabel_ty label).
Local Abbreviation rtm := (relabel_tm label).
Local Abbreviation rsub := (relabel_sub label).
Local Abbreviation st := (@structure M).
Local Abbreviation st' := (@structure N).
Local Abbreviation mm := (@multimap M).
Local Abbreviation mm' := (@multimap N).
Local Abbreviation cell := (@rule M).
Local Abbreviation cell' := (@rule N).
Local Abbreviation same := (same_head eqM).
Local Abbreviation same' := (same_head eqN).
Local Lemma same_relabel a b : same' (label a) (label b) = same a b.
Proof. destruct a, b; try reflexivity; apply same_f. Qed.
Local Definition equality_relabel := relabel_eqb label same same' same_relabel.

Local Lemma uses_relabel q :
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
Local Lemma mentions_relabel j t : mentions j (rtm t) = mentions j t.
Proof. unfold mentions. now rewrite (proj1 (RenameContraction.variables_relabel (rho := rho))). Qed.
Local Definition level_relabel (entry : bool * Tm K * Tm K) :=
  let '(d,a,b) := entry in (d,rtm a,rtm b).
Local Definition map_tower (x : list (bool * Tm K * Tm K) * Tm K * Tm K) :=
  let '(ds,src,dst) := x in (map level_relabel ds, rtm src, rtm dst).
Lemma tower_relabel A : tower (rty A) = option_map map_tower (tower A).
Proof.
  induction A as [|B IH s t [|g]|B IH s t]; try reflexivity.
  - destruct B; [reflexivity|..].
    all: lazymatch type of IH with
    | tower (rty ?B) = _ =>
        change (option_map (fun '(ds,src,dst) => (ds ++ [(true,rtm s,rtm t)],src,dst))
            (tower (rty B)) =
          option_map map_tower (option_map (fun '(ds,src,dst) => (ds ++ [(true,s,t)],src,dst)) (tower B)));
        rewrite IH;
        destruct (tower B) as [[[ds src] dst]|]; cbn [option_map map_tower];
        try reflexivity; now rewrite map_app
    end.
  - destruct B; reflexivity.
  - destruct B; try reflexivity.
    all: lazymatch type of IH with
    | tower (rty ?B) = _ =>
        change (option_map (fun '(ds,src,dst) => (ds ++ [(false,rtm s,rtm t)],src,dst))
          (tower (rty B)) =
          option_map map_tower (option_map (fun '(ds,src,dst) => (ds ++ [(false,s,t)],src,dst)) (tower B)));
        rewrite IH; destruct (tower B) as [[[ds src] dst]|]; cbn [option_map map_tower];
        try reflexivity; now rewrite map_app
    end.
Qed.
Local Definition shape_rename (c : @cshape K) : @cshape L :=
  match c with c_sort => c_sort | c_op s t => c_op (rtm s) (rtm t)
  | c_cells ds s t => c_cells (map level_relabel ds) (rtm s) (rtm t) end.
Local Definition packed_shape {H : Type} (w : option (list (bool * Tm H * Tm H) * Tm H * Tm H)) :=
  match w with
  | Some ([],src,dst) => Some (c_op src dst)
  | Some (ds,src,dst) => if upright (map (fun '(d,_,_) => d) ds) then Some (c_cells ds src dst) else None
  | None => None
  end.
Local Lemma shape_rename_tower w :
  packed_shape (option_map map_tower w) = option_map shape_rename (packed_shape w).
Proof.
  assert (flags : forall ds, map (fun '(d, _, _) => d) (map level_relabel ds) = map (fun '(d, _, _) => d) ds).
  { induction ds as [|[[d a] b] ds IH]; cbn; [reflexivity|now rewrite IH]. }
  destruct w as [[[[|[[d a] b] ds] src] dst]|]; cbn [option_map packed_shape map_tower]; try reflexivity.
  pose proof (flags ((d,a,b)::ds)) as each. cbn [map level_relabel] in *.
  rewrite each. now destruct (upright _).
Qed.
Lemma cshape_of_relabel A : cshape_of (rty A) = option_map shape_rename (cshape_of A).
Proof.
  destruct A as [|B s t g|B s t]; [reflexivity|..].
  - change (packed_shape (tower (rty (arrg B s t g))) = option_map shape_rename (packed_shape (tower (arrg B s t g)))).
    now rewrite tower_relabel, shape_rename_tower.
  - change (packed_shape (tower (rty (eqv B s t))) = option_map shape_rename (packed_shape (tower (eqv B s t)))).
    now rewrite tower_relabel, shape_rename_tower.
Qed.
Local Lemma sub_list_relabel s : sub_list (rsub s) = map rtm (sub_list s).
Proof.
  induction s; cbn [sub_list relabel_sub]; [reflexivity|]. now rewrite map_app, IHs.
Qed.
Local Lemma list_args_relabel t :
  Structures.list_args same' mm' (rtm t) = option_map (map rtm) (Structures.list_args same mm t).
Proof.
  destruct t as [| |k ix s]; try reflexivity.
  destruct ix; cbn [relabel_data relabel_tm list_args]; try reflexivity.
  fold (relabel_sub label).
  rewrite relabel_sub_len.
  assert (test : same' (label k) (mm' (mm_list (sub_len s - 2))) =
    same k (mm (mm_list (sub_len s - 2)))) by exact (same_relabel k (mm (mm_list (sub_len s - 2)))).
  now rewrite test, sub_list_relabel; destruct (_ && _).
Qed.
Local Lemma sort_at_relabel q E i : sort_at q (rctx E) i = sort_at q E i.
Proof.
  unfold sort_at. rewrite relabel_lookup. now destruct (lookup E i) as [[| |]|].
Qed.
Local Lemma sort_entry_relabel q E i : sort_entry q (rctx E) i = sort_entry q E i.
Proof. apply sort_at_relabel. Qed.
Local Lemma carrier_leaf_relabel q E t : carrier_leaf q (rctx E) (rtm t) = carrier_leaf q E t.
Proof. destruct t; try reflexivity; apply sort_at_relabel. Qed.

Local Lemma entry_leaf_relabel q E t : entry_leaf q (rctx E) (rtm t) = entry_leaf q E t.
Proof. destruct t; try reflexivity. cbn [relabel_tm entry_leaf]. now rewrite relabel_len. Qed.

Local Lemma bool_list_ext {A : Type} (f g : A -> bool) xs :
  (forall x, f x = g x) -> forallb f xs = forallb g xs.
Proof. intros same0. induction xs; cbn [forallb]; [reflexivity|now rewrite same0, IHxs]. Qed.
Local Lemma bool_exists_ext {A : Type} (f g : A -> bool) xs :
  (forall x, f x = g x) -> existsb f xs = existsb g xs.
Proof. intros same0. induction xs; cbn [existsb]; [reflexivity|now rewrite same0, IHxs]. Qed.
Section Recognizers.
Variables (ns : bool -> nat -> Ctx K -> bool) (ns' : bool -> nat -> Ctx L -> bool)
  (po : bool -> nat -> Ctx K -> nat -> bool) (po' : bool -> nat -> Ctx L -> nat -> bool).
Hypothesis ns_relabel : forall f q E, ns' f q (rctx E) = ns f q E.
Hypothesis po_relabel : forall f q E j, po' f q (rctx E) j = po f q E j.

Local Lemma open_args_relabel leaf leaf' fixed fixed' :
  (forall t, leaf' (rtm t) = leaf t) -> (forall t, fixed' (rtm t) = fixed t) ->
  forall f q E ts,
    open_args_at po' leaf' fixed' f q (rctx E) (map rtm ts) =
    open_args_at po leaf fixed f q E ts.
Proof.
  intros leaves constants f q E ts. unfold open_args_at.
  revert ts. generalize (seq 0 q). intro entries.
  induction entries as [|j js IH]; intros [|t ts]; cbn [map combine forallb fst snd]; try reflexivity.
  now rewrite po_relabel, leaves, constants, IH.
Qed.
Local Lemma carrier_index_test k f q E :
  existsb (fun i => sort_entry q (rctx E) i && same' (label k) (st' (mk_st s_form f q i)))
    (seq q (len E - q)) =
  existsb (fun i => sort_entry q E i && same k (st (mk_st s_form f q i))) (seq q (len E - q)).
Proof.
  apply bool_exists_ext. intros i. rewrite sort_entry_relabel.
  pose proof (same_relabel k (st (mk_st s_form f q i))) as names.
  exact (f_equal (fun b => sort_entry q E i && b) names).
Qed.
Local Lemma open_head_relabel leaf leaf' fixed fixed' :
  (forall t, leaf' (rtm t) = leaf t) -> (forall t, fixed' (rtm t) = fixed t) ->
  forall t, open_head_at st' same' ns' po' leaf' fixed' (rtm t) =
    open_head_at st same ns po leaf fixed t.
Proof.
  intros leaves constants [i|D A s|k ix s]; try reflexivity.
  destruct ix as [|E [|x xs] tail| | |]; try reflexivity. destruct tail; try reflexivity.
  cbn [open_head_at relabel_tm relabel_data]. fold (relabel_ctx label) (relabel_sub label).
  rewrite relabel_sub_len, relabel_len, sub_list_relabel.
  apply bool_exists_ext. intro f.
  now rewrite ns_relabel, carrier_index_test, (open_args_relabel _ _ _ _ leaves constants).
Qed.
Local Lemma open_leaf_relabel leaf leaf' fixed fixed' :
  (forall t, leaf' (rtm t) = leaf t) -> (forall t, fixed' (rtm t) = fixed t) ->
  forall t, oleaf_at st' same' ns' po' leaf' fixed' (rtm t) =
    oleaf_at st same ns po leaf fixed t.
Proof.
  intros leaves constants. fix read 1. intros [i|D A s|k ix s]; [apply (leaves (var i))|reflexivity|].
  destruct ix as [|E [|x xs] tail| | |]; try reflexivity. destruct tail; try reflexivity.
  cbn [oleaf_at relabel_tm relabel_data]. fold (relabel_ctx label) (relabel_sub label).
  rewrite relabel_sub_len, relabel_len.
  apply bool_exists_ext. intros f. rewrite ns_relabel, carrier_index_test.
  set (q := sub_len s).
  assert (args : (fix go r := match r with
    | sub_empty => true
    | sub_extend rs a => go rs && (fixed' a || (po' f q (rctx E) (sub_len rs) && oleaf_at st' same' ns' po' leaf' fixed' a))
    end) (rsub s) = (fix go r := match r with
    | sub_empty => true
    | sub_extend rs a => go rs && (fixed a || (po f q E (sub_len rs) && oleaf_at st same ns po leaf fixed a))
    end) s).
  { clearbody q. induction s as [|r IH a]; [reflexivity|].
    cbn [relabel_sub]. fold (relabel_sub label) (relabel_tm label).
    now rewrite IH, constants, po_relabel, relabel_sub_len, (read a). }
  now rewrite args.
Qed.

Local Lemma only_at_relabel j t :
  only_at_g st' same' mm' ns' po' j (rtm t) =
    only_at_g st same mm ns po j t.
Proof.
  assert (at_point : forall a, at_j st' same' ns' po' j (rtm a) = at_j st same ns po j a).
  { intros a. unfold at_j. apply open_leaf_relabel.
    - intros b. now destruct b.
    - intro b. now rewrite mentions_relabel. }
  unfold only_at_g. rewrite mentions_relabel, list_args_relabel.
  destruct (Structures.list_args same mm t); cbn [option_map]; [|now rewrite at_point].
  f_equal. induction l; cbn [map forallb]; [reflexivity|].
  now rewrite at_point, mentions_relabel, IHl.
Qed.
Local Lemma param_open_g_relabel first q E j :
  param_open_g st' same' mm' ns' po' first q (rctx E) j =
    param_open_g st same mm ns po first q E j.
Proof.
  unfold param_open_g. rewrite relabel_len. apply bool_list_ext. intros e. rewrite relabel_lookup.
  destruct (lookup E e) as [A|]; cbn [option_map]; [|reflexivity].
  rewrite cshape_of_relabel. destruct (cshape_of A) as [[|S0 T0|ds S0 T0]|]; cbn [option_map shape_rename];
    destruct first; now rewrite ?only_at_relabel, ?mentions_relabel.
Qed.
End Recognizers.

Section ReadNested.
Variables (ns : bool -> nat -> Ctx K -> bool) (ns' : bool -> nat -> Ctx L -> bool)
  (po : bool -> nat -> Ctx K -> nat -> bool) (po' : bool -> nat -> Ctx L -> nat -> bool).
Hypothesis ns_relabel : forall f q E, ns' f q (rctx E) = ns f q E.
Hypothesis po_relabel : forall f q E j, po' f q (rctx E) j = po f q E j.
Local Definition nbasic_nonvar {H : Type} (st0 : st_name -> H) eqK ns0 po0 q E t :=
  if negb (uses_from q t) then Some p_const else
  if open_head_at st0 eqK ns0 po0 (oleaf_at st0 eqK ns0 po0 (entry_leaf q E) (fun a => negb (uses_from q a)))
    (fun a => negb (uses_from q a)) t then Some p_open else None.
Local Lemma nbasic_nonvar_relabel q E t :
  nbasic_nonvar st' same' ns' po' q (rctx E) (rtm t) =
  nbasic_nonvar st same ns po q E t.
Proof.
  unfold nbasic_nonvar. rewrite (proj1 (uses_relabel q)).
  assert (fixed : forall t, negb (uses_from q (rtm t)) = negb (uses_from q t))
    by (intros a; now rewrite (proj1 (uses_relabel q))).
  assert (leaves : forall a,
    oleaf_at st' same' ns' po' (entry_leaf q (rctx E)) (fun a => negb (uses_from q a)) (rtm a) =
    oleaf_at st same ns po (entry_leaf q E) (fun a => negb (uses_from q a)) a).
  { apply (open_leaf_relabel ns ns' po po' ns_relabel po_relabel); [apply entry_leaf_relabel|exact fixed]. }
  now rewrite (open_head_relabel ns ns' po po' ns_relabel po_relabel _ _ _ _ leaves fixed).
Qed.
Local Lemma nbasic_g_relabel q E t :
  nbasic_g st' same' ns' po' q (rctx E) (rtm t) = nbasic_g st same ns po q E t.
Proof.
  destruct t as [i|D A s|k ix s]; [|apply nbasic_nonvar_relabel|apply nbasic_nonvar_relabel].
  cbn [nbasic_g relabel_tm]. now rewrite sort_at_relabel.
Qed.
Local Lemma nparts_g_relabel q E ts :
  nparts_g st' same' ns' po' q (rctx E) (map rtm ts) = nparts_g st same ns po q E ts.
Proof. induction ts; cbn [map nparts_g]; [reflexivity|now rewrite nbasic_g_relabel, IHts]. Qed.
Local Lemma nested_entry_g_relabel f q E A :
  nested_entry_g st' same' mm' ns' po' f q (rctx E) (rty A) =
  nested_entry_g st same mm ns po f q E A.
Proof.
  unfold nested_entry_g. rewrite cshape_of_relabel.
  destruct (cshape_of A) as [[|src dst|ds src dst]|]; cbn [option_map shape_rename]; try reflexivity.
  - rewrite list_args_relabel, !nbasic_g_relabel. destruct (Structures.list_args same mm src) as [l|],
      (nbasic_g st same ns po q E dst); cbn [option_map]; try reflexivity.
    + now rewrite nparts_g_relabel.
  - now rewrite !nbasic_g_relabel.
Qed.
Lemma nested_sig_g_relabel f q E :
  nested_sig_g st' same' mm' ns' po' f q (rctx E) = nested_sig_g st same mm ns po f q E.
Proof.
  unfold nested_sig_g. rewrite relabel_len. f_equal. apply bool_list_ext. intros j.
  rewrite relabel_lookup. destruct (lookup E j); cbn [option_map]; [apply nested_entry_g_relabel|reflexivity].
Qed.
End ReadNested.
Local Lemma depth_relabel :
  (forall A, nd_ty (rty A) = nd_ty A) /\
  (forall t, nd_tm (rtm t) = nd_tm t) /\
  (forall D, nd_ctx (rctx D) = nd_ctx D) /\
  (forall s, nd_sub (rsub s) = nd_sub s) /\
  (forall ix, nd_data (rdata ix) = nd_data ix).
Proof.
  apply syntax_data_ind; intros; cbn [relabel_ty relabel_tm relabel_ctx relabel_sub relabel_data
    nd_ty nd_tm nd_ctx nd_sub nd_data];
    fold (relabel_ty label) (relabel_tm label) (relabel_ctx label) (relabel_sub label) (relabel_data label);
    fold (@nd_ty K) (@nd_tm K) (@nd_ctx K) (@nd_sub K) (@nd_data K)
      (@nd_ty L) (@nd_tm L) (@nd_ctx L) (@nd_sub L) (@nd_data L);
    repeat match goal with IH : _ = _ |- _ => progress rewrite IH end;
    reflexivity.
Qed.
Lemma lv_relabel n :
  ((forall f q E, fst (lv st' same' mm' n) f q (rctx E) = fst (lv st same mm n) f q E) /\
   (forall f q E j, snd (lv st' same' mm' n) f q (rctx E) j = snd (lv st same mm n) f q E j)).
Proof.
  induction n as [|n [ns po]]; [now split|]. split; cbn [lv fst snd]; intros.
  - now apply nested_sig_g_relabel.
  - now apply param_open_g_relabel.
Qed.
Lemma nested_sig_relabel first q E :
  nested_sig st' same' mm' first q (rctx E) = nested_sig st same mm first q E.
Proof.
  unfold nested_sig. rewrite (proj1 (proj2 (proj2 depth_relabel))).
  apply (proj1 (lv_relabel (S (nd_ctx E)))).
Qed.
Lemma param_open_relabel first q E j :
  param_open st' same' mm' first q (rctx E) j = param_open st same mm first q E j.
Proof.
  unfold param_open. rewrite (proj1 (proj2 (proj2 depth_relabel))).
  apply (proj2 (lv_relabel (S (nd_ctx E)))).
Qed.

Local Abbreviation eq_ctx_relabel := (proj1 (proj2 (proj2 equality_relabel))).
Local Abbreviation eq_ty_relabel := (proj1 equality_relabel).
Local Abbreviation eq_tm_relabel := (proj1 (proj2 equality_relabel)).
Local Ltac exact_span_pattern t :=
  destruct t as [| |k d s]; try reflexivity;
  destruct d as [|D [|tag tags] d| | |]; try reflexivity;
  destruct d; try reflexivity;
  destruct s as [|s g]; try reflexivity;
  destruct s as [|s B]; try reflexivity;
  destruct s as [|s f]; try reflexivity;
  destruct s as [|s P]; try reflexivity;
  destruct s as [|s A]; try reflexivity;
  destruct s; try reflexivity.
Local Definition ext_rename (x : Tm K * Tm K * Tm K * Tm K * Tm K) :=
  let '(coeff,base,n,carrier,m) := x in (rtm coeff,rtm base,rtm n,rtm carrier,rtm m).
Local Lemma ext_signature_relabel dir :
  rctx (@ext_sig K dir) = @ext_sig L dir.
Proof. destruct dir; reflexivity. Qed.
Local Lemma ext_test_relabel D dir :
  eqb_ctx L same' (rctx D) (ext_sig dir) = eqb_ctx K same D (ext_sig dir).
Proof. rewrite <- ext_signature_relabel. apply eq_ctx_relabel. Qed.
Local Lemma ext_args_relabel t : ext_args st' same' (rtm t) = option_map ext_rename (ext_args st same t).
Proof.
  exact_span_pattern t.
  cbn [ext_args relabel_tm relabel_data relabel_sub].
  fold (relabel_ctx label) (relabel_tm label).
  pose proof (same_relabel k (st (mk_st s_form false 5 5))) as name.
  change (same' (label k) (st' (mk_st s_form false 5 5)) = same k (st (mk_st s_form false 5 5))) in name.
  now rewrite name, !ext_test_relabel; destruct (_ && _).
Qed.
Lemma open_head_relabels leaf leaf' fixed fixed' :
  (forall t, leaf' (rtm t) = leaf t) -> (forall t, fixed' (rtm t) = fixed t) ->
  forall t, open_head st' same' mm' leaf' fixed' (rtm t) = open_head st same mm leaf fixed t.
Proof. apply (open_head_relabel _ _ _ _ nested_sig_relabel param_open_relabel). Qed.
Lemma oleaf_relabels leaf leaf' fixed fixed' :
  (forall t, leaf' (rtm t) = leaf t) -> (forall t, fixed' (rtm t) = fixed t) ->
  forall t, oleaf st' same' mm' leaf' fixed' (rtm t) = oleaf st same mm leaf fixed t.
Proof. apply (open_leaf_relabel _ _ _ _ nested_sig_relabel param_open_relabel). Qed.
Local Lemma fixed_relabel q t : negb (uses_from q (rtm t)) = negb (uses_from q t).
Proof. now rewrite (proj1 (uses_relabel q)). Qed.
Lemma classify_relabel q D t :
  classify st' same' mm' q (rctx D) (rtm t) = classify st same mm q D t.
Proof.
  assert (open : open_head st' same' mm' (open_leaf st' same' mm' q (rctx D)) (fun a => negb (uses_from q a)) (rtm t) =
    open_head st same mm (open_leaf st same mm q D) (fun a => negb (uses_from q a)) t).
  { apply open_head_relabels; [|apply fixed_relabel].
    apply oleaf_relabels; [apply entry_leaf_relabel|apply fixed_relabel]. }
  pose proof (fixed_relabel q t) as constant.
  destruct t; [cbn [classify relabel_tm]; now rewrite sort_at_relabel|..];
    unfold classify; cbn [relabel_tm] in *; fold (relabel_ctx label) (relabel_ty label) (relabel_sub label) (relabel_data label) in *;
    now rewrite constant, open.
Qed.
Local Lemma ext_source_relabel q D t : ext_source st' same' q (rctx D) (rtm t) = ext_source st same q D t.
Proof.
  unfold ext_source. rewrite ext_args_relabel.
  destruct (ext_args st same t) as [[[[[coeff base] n] X] m]|]; cbn [option_map ext_rename]; [|reflexivity].
  destruct X, m; cbn [relabel_tm]; try reflexivity.
  fold (relabel_tm label). rewrite !(proj1 (uses_relabel q)), sort_at_relabel, relabel_lookup.
  destruct (lookup D n1) as [[|B s u [|g]|]|]; cbn [option_map]; try reflexivity.
  all: destruct B, s; try reflexivity.
  cbn [relabel_ty relabel_tm]. fold (relabel_tm label). now rewrite eq_tm_relabel.
Qed.
Local Lemma prod_source_relabel q D t :
  prod_source st' same' q (rctx D) (rtm t) = prod_source st same q D t.
Proof.
  destruct t as [| |k ix s]; try reflexivity.
  destruct ix as [|E [|i tail] ix| | |]; try reflexivity. destruct ix; try reflexivity.
  cbn [prod_source relabel_tm relabel_data]. fold (relabel_ctx label) (relabel_sub label).
  pose proof (same_relabel k (st (mk_st s_form false 2 2))) as name.
  change (same' (label k) (st' (mk_st s_form false 2 2)) = same k (st (mk_st s_form false 2 2))) in name.
  assert (signature_test : eqb_ctx L same' (rctx E) prod_sig = eqb_ctx K same E prod_sig).
  { change (eqb_ctx L same' (rctx E) (rctx prod_sig) = eqb_ctx K same E prod_sig).
    apply eq_ctx_relabel. }
  rewrite name, signature_test, sub_list_relabel.
  induction (sub_list s) as [|a xs IH]; cbn [map filter forallb]; [reflexivity|].
  rewrite carrier_leaf_relabel, (proj1 (uses_relabel q)).
  assert (filtered : filter (carrier_leaf q (rctx D)) (map rtm xs) =
    map rtm (filter (carrier_leaf q D) xs)).
  { clear IH. induction xs; cbn [map filter]; [reflexivity|].
    now rewrite carrier_leaf_relabel, IHxs; destruct (carrier_leaf q D a0). }
  assert (condition : forallb (fun a => carrier_leaf q (rctx D) a || negb (uses_from q a)) (map rtm xs) =
     forallb (fun a => carrier_leaf q D a || negb (uses_from q a)) xs).
  { clear IH filtered. induction xs; cbn [map forallb]; [reflexivity|].
    now rewrite carrier_leaf_relabel, (proj1 (uses_relabel q)), IHxs. }
  rewrite filtered, condition. destruct (carrier_leaf q D a); cbn [length]; now rewrite length_map.
Qed.

Local Lemma all_parts_relabel q D ts :
  all_parts st' same' mm' q (rctx D) (map rtm ts) = all_parts st same mm q D ts.
Proof. induction ts; cbn [map all_parts]; [reflexivity|]. now rewrite classify_relabel, IHts. Qed.
Local Lemma list_parts_relabel q D t :
  list_parts st' same' mm' q (rctx D) (rtm t) = list_parts st same mm q D t.
Proof.
  unfold list_parts. rewrite list_args_relabel.
  destruct (Structures.list_args same mm t); cbn [option_map]; [apply all_parts_relabel|reflexivity].
Qed.
Local Lemma ends_ok_relabel first q D s t :
  ends_ok st' same' mm' first q (rctx D) (rtm s) (rtm t) = ends_ok st same mm first q D s t.
Proof.
  unfold ends_ok. rewrite !classify_relabel.
  destruct (classify st same mm q D s) as [[| |]|],
    (classify st same mm q D t) as [[| |]|], first; try reflexivity;
    now rewrite prod_source_relabel, ext_source_relabel.
Qed.
Local Lemma covariant_ends_relabel q D s t :
  covariant_ends st' same' mm' q (rctx D) (rtm s) (rtm t) =
  covariant_ends st same mm q D s t.
Proof. unfold covariant_ends. now rewrite !classify_relabel. Qed.
Local Lemma op_ends_relabel first q D s t :
  op_ends_ok st' same' mm' first q (rctx D) (rtm s) (rtm t) = op_ends_ok st same mm first q D s t.
Proof.
  unfold op_ends_ok. rewrite classify_relabel.
  destruct (classify st same mm q D s); [apply ends_ok_relabel|].
  now rewrite list_parts_relabel, classify_relabel.
Qed.
Local Lemma op_covariant_relabel q D s t :
  op_covariant_ends st' same' mm' q (rctx D) (rtm s) (rtm t) =
  op_covariant_ends st same mm q D s t.
Proof.
  unfold op_covariant_ends. rewrite classify_relabel.
  destruct (classify st same mm q D s); [apply covariant_ends_relabel|].
  now rewrite list_parts_relabel, classify_relabel.
Qed.
Local Lemma all_eqv_relabel ds : all_eqv (map level_relabel ds) = all_eqv ds.
Proof. unfold all_eqv. induction ds as [|[[d x] y] ds IH]; cbn [map forallb level_relabel]; [reflexivity|now rewrite IH]. Qed.
Local Lemma cell_source_relabel q D ds s :
  cell_source_ok st' same' mm' q (rctx D) (map level_relabel ds) (rtm s) =
  cell_source_ok st same mm q D ds s.
Proof. unfold cell_source_ok. now rewrite classify_relabel, all_eqv_relabel. Qed.
Local Lemma entry_ok_relabel first q D A :
  entry_ok st' same' mm' first q (rctx D) (rty A) = entry_ok st same mm first q D A.
Proof.
  unfold entry_ok. rewrite cshape_of_relabel.
  destruct (cshape_of A) as [[|src tgt|ds src tgt]|]; cbn [option_map shape_rename];
    now rewrite ?op_ends_relabel, ?cell_source_relabel.
Qed.
Local Lemma covariant_entry_relabel q D A :
  covariant_entry st' same' mm' q (rctx D) (rty A) = covariant_entry st same mm q D A.
Proof.
  unfold covariant_entry. rewrite cshape_of_relabel.
  destruct (cshape_of A) as [[|src tgt|ds src tgt]|]; cbn [option_map shape_rename];
    now rewrite ?op_covariant_relabel, ?cell_source_relabel.
Qed.
Local Lemma carrier_end_relabel q D A : carrier_end st' same' mm' q (rctx D) (rty A) = carrier_end st same mm q D A.
Proof.
  unfold carrier_end. rewrite cshape_of_relabel.
  destruct (cshape_of A) as [[|src tgt|ds src tgt]|]; cbn [option_map shape_rename]; now rewrite ?classify_relabel.
Qed.
Local Lemma base_map_relabel q D j A : base_map st' same' mm' q (rctx D) j (rty A) = base_map st same mm q D j A.
Proof.
  destruct A as [|B a b [|g]|B a b]; try reflexivity; destruct B; try reflexivity.
  cbn [base_map relabel_ty]. fold (relabel_tm label). now rewrite !classify_relabel.
Qed.
Local Lemma base_of_relabel q D k : base_of st' same' mm' q (rctx D) k = option_map rtm (base_of st same mm q D k).
Proof.
  unfold base_of. rewrite relabel_lookup. destruct (lookup D (S k)) as [A|]; cbn [option_map]; [|reflexivity].
  rewrite base_map_relabel. destruct (base_map st same mm q D (S k) A); [|reflexivity].
  destruct A as [|B a b [|g]|B a b]; try reflexivity; now destruct B.
Qed.
(* The whiskering in the cell over a base is an action, treated in RenameActions.v. *)
Section OverBase.
Hypothesis over_map_relabel : forall A e p B,
  over_map cell' (rty A) (rtm e) (rtm p) (rtm B) = option_map rtm (over_map cell A e p B).
Local Lemma over_cell_relabel q D j A A' :
  over_cell st' cell' same' mm' q (rctx D) j (rty A) (rty A') = over_cell st cell same mm q D j A A'.
Proof.
  unfold over_cell. rewrite carrier_end_relabel. destruct (carrier_end st same mm q D A) as [k|]; [|reflexivity].
  rewrite base_of_relabel. destruct (base_of st same mm q D k) as [B|]; cbn [option_map]; [|reflexivity].
  destruct A' as [| |C l w]; try reflexivity. cbn [relabel_ty]. fold (relabel_tm label).
  pose proof (over_map_relabel A (var j) (var (S k)) B) as moved. cbn [relabel_tm] in moved. rewrite moved.
  destruct (over_map cell A (var j) (var (S k)) B); cbn [option_map]; [|reflexivity].
  now rewrite eq_tm_relabel, mentions_relabel.
Qed.
Local Lemma covered_relabel q D j A :
  covered st' cell' same' mm' q (rctx D) j (rty A) = covered st cell same mm q D j A.
Proof.
  unfold covered. rewrite carrier_end_relabel. destruct (carrier_end st same mm q D A) as [k|]; [|reflexivity].
  rewrite base_of_relabel. destruct (base_of st same mm q D k); cbn [option_map]; [|reflexivity].
  rewrite relabel_lookup. destruct (lookup D (S j)); cbn [option_map]; [apply over_cell_relabel|reflexivity].
Qed.
Local Lemma over_base_relabel q D j A :
  over_base st' cell' same' mm' q (rctx D) j (rty A) = over_base st cell same mm q D j A.
Proof.
  unfold over_base. rewrite base_map_relabel. destruct j as [|i]; [reflexivity|]. rewrite relabel_lookup.
  destruct (lookup D i); cbn [option_map]; [now rewrite over_cell_relabel|reflexivity].
Qed.
Lemma signature_relabel_from first q D :
  signature st' cell' same' mm' first q (rctx D) = signature st cell same mm first q D.
Proof.
  unfold signature. rewrite relabel_len. f_equal. apply bool_list_ext. intros i.
  rewrite relabel_lookup. destruct (lookup D i); cbn [option_map]; [|reflexivity].
  unfold entry_at. now rewrite !entry_ok_relabel, covariant_entry_relabel, over_base_relabel, covered_relabel.
Qed.
End OverBase.
Lemma unbased_relabel first q D :
  unbased st' same' mm' first q (rctx D) = unbased st same mm first q D.
Proof.
  unfold unbased. rewrite relabel_len. f_equal. apply bool_list_ext. intros i.
  rewrite relabel_lookup. destruct (lookup D i); cbn [option_map]; [apply entry_ok_relabel|reflexivity].
Qed.
Lemma any_signature_relabel q D :
  any_signature st' same' mm' q (rctx D) = any_signature st same mm q D.
Proof.
  unfold any_signature. rewrite relabel_len. f_equal. apply bool_list_ext. intros i.
  rewrite relabel_lookup. destruct (lookup D i); cbn [option_map]; [apply covariant_entry_relabel|reflexivity].
Qed.
End Renaming.

Print Assumptions nested_sig_relabel.
Print Assumptions param_open_relabel.
Print Assumptions signature_relabel_from.
Print Assumptions any_signature_relabel.
