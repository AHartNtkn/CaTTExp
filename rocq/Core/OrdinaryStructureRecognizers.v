(* Read a structure signature identically after injecting its ordinary heads. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.Contract Core.Brep
  Core.Multimap Core.Structures Core.OrdinaryHeadRelabel Core.UniverseDeclarations Core.UniverseProgramRelabel.
From CaTTExp Require Import Core.OrdinaryContractionRelabel.
From CaTTExp Require Core.PullbackShape.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation L := (head declaration_name).
Local Abbreviation label := (@ordinary_head_in declaration_name).
Local Abbreviation rctx := (relabel_ctx label).
Local Abbreviation rdata := (relabel_data label).
Local Abbreviation rty := (relabel_ty label).
Local Abbreviation rtm := (relabel_tm label).
Local Abbreviation rsub := (relabel_sub label).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation st' := (@structure declaration_name).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation mm' := (@multimap declaration_name).
Local Abbreviation same := bare_same.
Local Abbreviation same' := (same_head declaration_eqb).
Local Lemma same_relabel a b : same' (label a) (label b) = same a b.
Proof. destruct a, b; try reflexivity; contradiction. Qed.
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
Proof. unfold mentions. now rewrite (proj1 OrdinaryContractionRelabel.variables_relabel). Qed.
Local Lemma ty_mentions_relabel j A : ty_mentions j (rty A) = ty_mentions j A.
Proof. unfold ty_mentions. now rewrite OrdinaryContractionRelabel.ty_vars_relabel. Qed.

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
Local Lemma explicit_inputs_relabel t :
  Structures.explicit_inputs same' mm' (rtm t) = option_map (map rtm) (Structures.explicit_inputs same mm t).
Proof.
  destruct t as [| |k ix s]; try reflexivity.
  destruct ix; try reflexivity.
  destruct s; [|apply list_args_relabel].
  cbn [relabel_tm relabel_data relabel_sub explicit_inputs].
  pose proof (same_relabel k (mm mm_nil)) as is_empty.
  change (same' (label k) (mm' mm_nil) = same k (mm mm_nil)) in is_empty.
  now rewrite is_empty; destruct (same k (mm mm_nil)).
Qed.
Local Lemma sort_at_relabel q E i : sort_at q (rctx E) i = sort_at q E i.
Proof.
  unfold sort_at. rewrite relabel_lookup. now destruct (lookup E i) as [[| |]|].
Qed.
Local Lemma sort_entry_relabel q E i : sort_entry q (rctx E) i = sort_entry q E i.
Proof. apply sort_at_relabel. Qed.
Local Lemma carrier_leaf_relabel q E t : carrier_leaf q (rctx E) (rtm t) = carrier_leaf q E t.
Proof. destruct t; try reflexivity; apply sort_at_relabel. Qed.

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
  unfold param_open_g. rewrite relabel_len. apply f_equal2.
  - apply bool_list_ext. intros k. rewrite relabel_lookup.
    destruct (lookup E k); cbn [option_map]; [now rewrite ty_mentions_relabel|reflexivity].
  - apply bool_list_ext. intros e. rewrite relabel_lookup.
    destruct (lookup E e); cbn [option_map]; [|reflexivity].
    rewrite cshape_of_relabel. destruct (cshape_of t) as [[|S0 T0|ds S0 T0]|]; cbn [option_map shape_rename];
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
  if open_head_at st0 eqK ns0 po0 (oleaf_at st0 eqK ns0 po0 (carrier_leaf q E) (fun a => negb (uses_from q a)))
    (fun a => negb (uses_from q a)) t then Some p_open else None.
Local Lemma nbasic_nonvar_relabel q E t :
  nbasic_nonvar st' same' ns' po' q (rctx E) (rtm t) =
  nbasic_nonvar st same ns po q E t.
Proof.
  unfold nbasic_nonvar. rewrite (proj1 (uses_relabel q)).
  assert (fixed : forall t, negb (uses_from q (rtm t)) = negb (uses_from q t))
    by (intros a; now rewrite (proj1 (uses_relabel q))).
  assert (leaves : forall a,
    oleaf_at st' same' ns' po' (carrier_leaf q (rctx E)) (fun a => negb (uses_from q a)) (rtm a) =
    oleaf_at st same ns po (carrier_leaf q E) (fun a => negb (uses_from q a)) a).
  { apply (open_leaf_relabel ns ns' po po' ns_relabel po_relabel); [apply carrier_leaf_relabel|exact fixed]. }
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
Print Assumptions nested_sig_relabel.
Print Assumptions param_open_relabel.

Definition span_rename (span : @PullbackShape.pullback_span K) : @PullbackShape.pullback_span L :=
  PullbackShape.span_at (PullbackShape.reverse_comparison span)
    (rtm (PullbackShape.left_object span)) (rtm (PullbackShape.base_object span))
    (rtm (PullbackShape.left_map span)) (rtm (PullbackShape.right_object span))
    (rtm (PullbackShape.right_map span)).
Local Lemma pb_signature_relabel dir :
  rctx (@PullbackShape.pullback_signature_at K dir) = @PullbackShape.pullback_signature_at L dir.
Proof. destruct dir; reflexivity. Qed.
Local Abbreviation eq_ctx_relabel := (proj1 (proj2 (proj2 equality_relabel))).
Local Abbreviation eq_ty_relabel := (proj1 equality_relabel).
Local Abbreviation eq_tm_relabel := (proj1 (proj2 equality_relabel)).
Local Lemma pb_test_relabel D dir :
  eqb_ctx L same' (rctx D) (PullbackShape.pullback_signature_at dir) =
    eqb_ctx K same D (PullbackShape.pullback_signature_at dir).
Proof. rewrite <- pb_signature_relabel. apply eq_ctx_relabel. Qed.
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
Lemma read_pullback_relabel t :
  PullbackShape.read_pullback st' same' (rtm t) =
    option_map span_rename (PullbackShape.read_pullback st same t).
Proof.
  exact_span_pattern t.
  cbn [PullbackShape.read_pullback relabel_tm relabel_data relabel_sub].
  fold (relabel_ctx label) (relabel_tm label).
  pose proof (same_relabel k (st (mk_st s_form false 5 5))) as name.
  change (same' (label k) (st' (mk_st s_form false 5 5)) = same k (st (mk_st s_form false 5 5))) in name.
  rewrite name, !pb_test_relabel.
  destruct (same k _), (eqb_ctx K same D (PullbackShape.pullback_signature_at false)),
    (eqb_ctx K same D (PullbackShape.pullback_signature_at true)); reflexivity.
Qed.
Local Lemma tm_in_relabel q :
  (forall t, tm_in q (rtm t) = tm_in q t) /\
  (forall s, sub_in q (rsub s) = sub_in q s).
Proof.
  assert (all : (forall A : Ty K, True) /\
    (forall t, tm_in q (rtm t) = tm_in q t) /\
    (forall s, sub_in q (rsub s) = sub_in q s)).
  { apply syntax_ind; intros; try exact I; try assumption; try reflexivity.
    change (sub_in q (rsub s) && tm_in q (rtm t) = sub_in q s && tm_in q t).
    now rewrite H, H0. }
  exact (proj2 all).
Qed.
Local Lemma carrier_map_entry_relabel q D A P f :
  PullbackShape.carrier_map_entry same' q (rctx D) (rtm A) (rtm P) (rtm f) =
  PullbackShape.carrier_map_entry same q D A P f.
Proof.
  destruct A, f; try reflexivity.
  cbn [PullbackShape.carrier_map_entry relabel_tm]. fold (relabel_tm label).
  rewrite sort_at_relabel, relabel_lookup.
  destruct (lookup D n0) as [T|]; cbn [option_map]; [|reflexivity].
  pose proof (eq_ty_relabel T (arr star (var n) P)) as eq.
  change (eqb_ty L same' (rty T) (arr star (var n) (rtm P)) =
    eqb_ty K same T (arr star (var n) P)) in eq.
  now rewrite eq.
Qed.
Local Lemma fixed_base_leg_relabel q D A P f :
  PullbackShape.fixed_base_leg same' q (rctx D) (rtm A) (rtm P) (rtm f) =
  PullbackShape.fixed_base_leg same q D A P f.
Proof. unfold PullbackShape.fixed_base_leg. now rewrite !(proj1 (uses_relabel q)), carrier_map_entry_relabel. Qed.
Lemma fixed_base_pullback_relabel q D t :
  PullbackShape.fixed_base_pullback st' same' q (rctx D) (rtm t) =
  PullbackShape.fixed_base_pullback st same q D t.
Proof.
  unfold PullbackShape.fixed_base_pullback. rewrite read_pullback_relabel, relabel_len.
  destruct (PullbackShape.read_pullback st same t); cbn [option_map span_rename PullbackShape.span_at PullbackShape.base_object PullbackShape.left_object PullbackShape.right_object PullbackShape.left_map PullbackShape.right_map]; [|reflexivity].
  now rewrite (proj1 (tm_in_relabel (len D))), (proj1 (uses_relabel q)), !fixed_base_leg_relabel.
Qed.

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
Lemma open_source_relabel q D t :
  open_source st' same' mm' q (rctx D) (rtm t) = open_source st same mm q D t.
Proof.
  unfold open_source, open_head, open_leaf, oleaf.
  rewrite fixed_base_pullback_relabel. f_equal.
  apply (open_head_relabel _ _ _ _ nested_sig_relabel param_open_relabel).
  - apply (open_leaf_relabel _ _ _ _ nested_sig_relabel param_open_relabel).
    + apply carrier_leaf_relabel.
    + intros a. now rewrite (proj1 (uses_relabel q)).
  - intros a. now rewrite (proj1 (uses_relabel q)).
Qed.

Local Definition extension_case {H : Type}
  (eqK : H -> H -> bool) q (D : Ctx H) (parts : option (Tm H * Tm H * Tm H * Tm H * Tm H)) :=
  match parts with
  | Some (coeff, base, n, var k, var d) =>
      if negb (uses_from q coeff || uses_from q base || uses_from q n) &&
        sort_at q D k && (k <? d) && (q <=? d) &&
        match lookup D d with
        | Some (arr star (var k') base') => (k =? k') && eqb_tm H eqK base' base
        | _ => false end
      then Some (p_ext k d) else None
  | _ => None end.
Local Lemma extension_case_relabel q D parts :
  extension_case same' q (rctx D) (option_map ext_rename parts) = extension_case same q D parts.
Proof.
  destruct parts as [[[[[coeff base] n] X] m]|]; [|reflexivity].
  destruct X, m; cbn [option_map ext_rename extension_case relabel_tm]; try reflexivity.
  fold (relabel_tm label). rewrite !(proj1 (uses_relabel q)), sort_at_relabel, relabel_lookup.
  destruct (lookup D n1) as [[|B s t [|g]|]|]; cbn [option_map]; try reflexivity.
  all: destruct B, s; try reflexivity.
  cbn [relabel_ty relabel_tm]. fold (relabel_tm label). now rewrite eq_tm_relabel.
Qed.
Local Definition classify_nonvar {H : Type} (st0 : st_name -> H) eqK mm0 q D t :=
  if negb (uses_from q t) then Some p_const else
  if open_source st0 eqK mm0 q D t then Some p_open else extension_case eqK q D (ext_args st0 eqK t).
Local Lemma classify_nonvar_relabel q D t :
  classify_nonvar st' same' mm' q (rctx D) (rtm t) =
  classify_nonvar st same mm q D t.
Proof.
  unfold classify_nonvar.
  now rewrite (proj1 (uses_relabel q)), open_source_relabel, ext_args_relabel, extension_case_relabel.
Qed.
Lemma classify_relabel q D t :
  classify st' same' mm' q (rctx D) (rtm t) = classify st same mm q D t.
Proof.
  destruct t; [cbn [classify relabel_tm]; now rewrite sort_at_relabel|..];
    apply classify_nonvar_relabel.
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
  destruct (classify st same mm q D s) as [[| | |]|],
    (classify st same mm q D t) as [[| | |]|], first; try reflexivity;
    now rewrite prod_source_relabel.
Qed.
Local Lemma covariant_ends_relabel ext q D s t :
  covariant_ends st' same' mm' ext q (rctx D) (rtm s) (rtm t) =
  covariant_ends st same mm ext q D s t.
Proof. unfold covariant_ends. now rewrite !classify_relabel. Qed.
Local Lemma op_ends_relabel first q D s t :
  op_ends_ok st' same' mm' first q (rctx D) (rtm s) (rtm t) = op_ends_ok st same mm first q D s t.
Proof.
  unfold op_ends_ok. rewrite classify_relabel.
  destruct (classify st same mm q D s); [apply ends_ok_relabel|].
  now rewrite list_parts_relabel, classify_relabel.
Qed.
Local Lemma op_covariant_relabel ext q D s t :
  op_covariant_ends st' same' mm' ext q (rctx D) (rtm s) (rtm t) =
  op_covariant_ends st same mm ext q D s t.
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
Local Lemma covariant_entry_relabel ext q D A :
  covariant_entry st' same' mm' ext q (rctx D) (rty A) = covariant_entry st same mm ext q D A.
Proof.
  unfold covariant_entry. rewrite cshape_of_relabel.
  destruct (cshape_of A) as [[|src tgt|ds src tgt]|]; cbn [option_map shape_rename];
    now rewrite ?op_covariant_relabel, ?cell_source_relabel.
Qed.
Lemma signature_relabel first q D :
  signature st' same' mm' first q (rctx D) = signature st same mm first q D.
Proof.
  unfold signature. rewrite relabel_len. f_equal. apply bool_list_ext. intros i.
  rewrite relabel_lookup. destruct (lookup D i); cbn [option_map]; [apply entry_ok_relabel|reflexivity].
Qed.
Lemma any_signature_relabel ext q D :
  any_signature st' same' mm' ext q (rctx D) = any_signature st same mm ext q D.
Proof.
  unfold any_signature. rewrite relabel_len. f_equal. apply bool_list_ext. intros i.
  rewrite relabel_lookup. destruct (lookup D i); cbn [option_map]; [apply covariant_entry_relabel|reflexivity].
Qed.
Print Assumptions signature_relabel.
Print Assumptions any_signature_relabel.
