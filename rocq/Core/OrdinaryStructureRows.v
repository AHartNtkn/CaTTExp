(* The rows of first and last structures under ordinary head relabelling. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.Brep Core.Telescope
  Core.Contract Core.Structures Core.UniverseProgramRelabel Core.OrdinaryHeadRelabel Core.UniverseDeclarations.
From CaTTExp Require Core.PullbackShape.
From CaTTExp Require Import Core.TypingRelabel Core.OrdinaryRowRelabel Core.OrdinaryContractionRelabel Core.OrdinaryStructureRecognizers Core.OrdinaryStructureActions.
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
Local Abbreviation fold_sub_nat := OrdinaryStructureActions.fold_sub_nat.
Local Abbreviation fold_ctx_nat := OrdinaryStructureActions.fold_ctx_nat.
Local Abbreviation one_at_relabel := OrdinaryStructureActions.one_at_relabel.
Local Abbreviation tsub_relabel := OrdinaryStructureActions.tsub_relabel.
Local Abbreviation at_head_relabel := OrdinaryStructureActions.at_head_relabel.
Local Abbreviation used := OrdinaryStructureRecognizers.uses_relabel.
Local Abbreviation sort_at_relabel := OrdinaryStructureRecognizers.sort_at_relabel.
Local Abbreviation sort_entry_relabel := OrdinaryStructureRecognizers.sort_entry_relabel.
Local Abbreviation tm_in_relabel := OrdinaryStructureRecognizers.tm_in_relabel.
Local Abbreviation eq_ty_relabel := (proj1 OrdinaryStructureRecognizers.equality_relabel).
Local Abbreviation eq_tm_relabel := (proj1 (proj2 OrdinaryStructureRecognizers.equality_relabel)).
Local Abbreviation comp_relabel := OrdinaryStructureActions.comp_relabel.
Local Abbreviation forallb_pointwise := OrdinaryStructureRecognizers.bool_list_ext.

Local Lemma op_entry_relabel q D i : op_entry q (rctx D) i = op_entry q D i.
Proof. unfold op_entry. rewrite relabel_lookup. now destruct (lookup D i) as [[| |]|]. Qed.
Local Lemma gen_term_relabel first q ix E i :
  rtm (gen_term st first q ix E i) = gen_term st' first q (rdata ix) (rctx E) i.
Proof.
  unfold gen_term. rewrite relabel_lookup.
  destruct (lookup E i) as [[| |]|]; cbn [option_map]; now rewrite at_head_relabel, relabel_ids.
Qed.
Lemma gen_sub_relabel first q ix E :
  rsub (gen_sub st first q ix E) = gen_sub st' first q (rdata ix) (rctx E).
Proof.
  unfold gen_sub. rewrite relabel_len, <- relabel_ids.
  apply fold_sub_nat, gen_term_relabel.
Qed.
Local Lemma mor_ty_relabel q E j k :
  rty (mor_ty st cell same mm q E j k) = mor_ty st' cell' same' mm' q (rctx E) j k.
Proof.
  unfold mor_ty. rewrite relabel_lookup.
  destruct (lookup E k) as [[|A s t g|A s t]|]; cbn [option_map]; try reflexivity.
  all: rewrite (comp_ty_relabel _ _ _ _ _ _ _ _ (hv q j) (hv q j)); try reflexivity.
  all: now rewrite relabel_ids, tsub_relabel.
Qed.
Lemma ncx_relabel q E j :
  rctx (ncx st cell same mm q E j) = ncx st' cell' same' mm' q (rctx E) j.
Proof.
  unfold ncx. rewrite <- relabel_take, <- relabel_ids.
  rewrite <- instantiate_relabel.
  apply fold_ctx_nat, mor_ty_relabel.
Qed.
Lemma one_sub_relabel q E j :
  rsub (one_sub st cell same mm q E j) = one_sub st' cell' same' mm' q (rctx E) j.
Proof.
  unfold one_sub. rewrite (fold_sub_nat _ (one_at st' cell' same' mm' q (rctx E))), (fold_sub_nat _ (@var L)), relabel_ids;
    [reflexivity|now intros|apply one_at_relabel].
Qed.
Lemma lift_sub_relabel first q ix E :
  rsub (lift_sub st first q ix E) = lift_sub st' first q (rdata ix) (rctx E).
Proof.
  unfold lift_sub. rewrite relabel_len, <- relabel_ids.
  apply fold_sub_nat. intros i. rewrite relabel_lookup.
  destruct (lookup E i) as [[| |]|]; cbn [option_map]; now rewrite at_head_relabel, relabel_ids.
Qed.
Lemma ucx_relabel first q ix E :
  rctx (ucx st cell same mm first q ix E) = ucx st' cell' same' mm' first q (rdata ix) (rctx E).
Proof.
  unfold ucx. rewrite relabel_len.
  apply fold_ctx_nat. intros i. rewrite relabel_lookup.
  destruct (lookup E i) as [[|A s t g|A s t]|]; cbn [option_map]; [| | |reflexivity].
  1: destruct first; cbn [relabel_ty relabel_tm]; fold (relabel_tm label);
      now rewrite at_head_relabel, relabel_ids.
  all: try (unfold uh; rewrite relabel_len); destruct first;
    rewrite (comp_ty_relabel _ _ _ _ _ _ _ _ (fun k => var (len E + (k - q))) (fun k => var (len E + (k - q))));
    try reflexivity; now rewrite relabel_ids, gen_sub_relabel.
Qed.
Local Lemma bang_entry_relabel q E s i :
  rty (bang_entry st cell same mm q E s i) =
    bang_entry st' cell' same' mm' q (rctx E) (rsub s) i.
Proof.
  unfold bang_entry, bang. rewrite relabel_lookup, relabel_len.
  destruct (lookup E i) as [[|B t u g|B t u]|]; cbn [option_map]; try reflexivity.
  1: cbn [relabel_ty relabel_tm]; fold (relabel_tm label); now rewrite relabel_sub_lookup.
  all: rewrite (comp_ty_relabel _ _ _ _ _ _ _ _ (fun k => var (len E + (k - q))) (fun k => var (len E + (k - q))));
    try reflexivity; now rewrite relabel_ids.
Qed.
Lemma based_relabel q E s :
  rctx (based st cell same mm q E s) = based st' cell' same' mm' q (rctx E) (rsub s).
Proof. unfold based. rewrite relabel_len. apply fold_ctx_nat, bang_entry_relabel. Qed.
Local Lemma app_ctx_relabel G D : rctx (app_ctx G D) = app_ctx (rctx G) (rctx D).
Proof. induction D; cbn [app_ctx relabel_ctx]; congruence. Qed.
Local Lemma base_ok_relabel q E s :
  base_ok q (rctx E) (rsub s) = base_ok q E s.
Proof.
  unfold base_ok. rewrite relabel_len, relabel_sub_len. f_equal. f_equal.
  - apply forallb_pointwise. intros i. rewrite <- relabel_sub_lookup. now destruct (sub_lookup s i).
  - apply forallb_pointwise. intros i. now rewrite <- relabel_sub_lookup, (proj1 (used q)).
Qed.

Local Definition frame_rename (f : @frame K * Ty K) :=
  let '(G,g,prem,A) := f in (rctx G, rsub g, map (relabel_premise label) prem, rty A).
Lemma framed_relabel q E rest :
  framed q (rctx E) (rdata rest) = option_map frame_rename (framed q E rest).
Proof.
  destruct rest as [|G [|x xs] rest|A rest| |]; try reflexivity.
  - destruct rest as [| | | |s rest]; try reflexivity.
    destruct rest as [| |C tail| |]; try reflexivity. destruct tail; try reflexivity.
    cbn [framed relabel_data]. fold (relabel_ctx label) (relabel_sub label).
    rewrite relabel_len, relabel_sub_len. destruct (_ && _); [|reflexivity].
    cbn [option_map frame_rename map relabel_premise]. now rewrite relabel_take.
  - destruct rest; try reflexivity.
    cbn [framed relabel_data option_map frame_rename map].
    now rewrite relabel_take, relabel_ids.
Qed.
Lemma place_relabel E G g s :
  rsub (place E G g s) = place (rctx E) (rctx G) (rsub g) (rsub s).
Proof.
  unfold place. rewrite !relabel_len, !relabel_sub_len, <- relabel_ids.
  apply fold_sub_nat. intros i. now rewrite cast_tm, relabel_sub_lookup, extend_sub_relabel.
Qed.
Local Definition pair_tm_rename (x : Tm K * Tm K) := (rtm (fst x), rtm (snd x)).
Local Lemma bottom_of_relabel C : bottom_of (rty C) = option_map pair_tm_rename (bottom_of C).
Proof.
  induction C as [|B IH t u [|g]|B IH t u]; try reflexivity.
  all: destruct B; try reflexivity; exact IH.
Qed.
Local Lemma has_map_bottom_relabel C : has_map_bottom (rty C) = has_map_bottom C.
Proof. induction C as [|B IH t u [|g]|B IH t u]; try reflexivity; destruct B; try reflexivity; exact IH. Qed.
Local Lemma tau_carrier_relabel p r q E t :
  tau_carrier p r q (rctx E) (rtm t) = tau_carrier p r q E t.
Proof.
  destruct t; try reflexivity. cbn [tau_carrier relabel_tm]. now rewrite relabel_len, sort_at_relabel.
Qed.
Local Lemma tau_leg_relabel p r q E x f :
  tau_pullback_leg p r q (rctx E) (rtm x) (rtm f) = tau_pullback_leg p r q E x f.
Proof. unfold tau_pullback_leg. now rewrite !(proj1 (used p)), tau_carrier_relabel. Qed.
Local Lemma tau_pullback_relabel p r q E t :
  tau_pullback st' same' p r q (rctx E) (rtm t) = tau_pullback st same p r q E t.
Proof.
  unfold tau_pullback. rewrite read_pullback_relabel.
  destruct (PullbackShape.read_pullback st same t);
    cbn [option_map span_rename PullbackShape.span_at PullbackShape.base_object PullbackShape.left_object
      PullbackShape.right_object PullbackShape.left_map PullbackShape.right_map]; [|reflexivity].
  now rewrite (proj1 (used p)), !tau_leg_relabel.
Qed.
Local Lemma tau_extension_relabel p r q E t :
  (match ext_args st' same' (rtm t) with
    | Some (coeff, base, m, X, _) =>
      negb (uses_from p coeff || uses_from p base || uses_from p m) && tau_carrier p r q (rctx E) X
    | None => false end) =
  match ext_args st same t with
    | Some (coeff, base, m, X, _) =>
      negb (uses_from p coeff || uses_from p base || uses_from p m) && tau_carrier p r q E X
    | None => false end.
Proof.
  rewrite OrdinaryStructureRecognizers.ext_args_relabel.
  destruct (ext_args st same t) as [[[[[coeff base] m] X] a]|];
    cbn [option_map OrdinaryStructureRecognizers.ext_rename]; [|reflexivity].
  now rewrite !(proj1 (used p)), tau_carrier_relabel.
Qed.
Local Lemma tau_open_relabel p r q E t :
  open_head st' same' mm' (oleaf st' same' mm' (tau_carrier p r q (rctx E)) (fun a => negb (uses_from p a)))
    (fun a => negb (uses_from p a)) (rtm t) =
  open_head st same mm (oleaf st same mm (tau_carrier p r q E) (fun a => negb (uses_from p a)))
    (fun a => negb (uses_from p a)) t.
Proof.
  unfold open_head, oleaf.
  apply (OrdinaryStructureRecognizers.open_head_relabel _ _ _ _ nested_sig_relabel param_open_relabel).
  - apply (OrdinaryStructureRecognizers.open_leaf_relabel _ _ _ _ nested_sig_relabel param_open_relabel).
    + apply tau_carrier_relabel.
    + intros a. now rewrite (proj1 (used p)).
  - intros a. now rewrite (proj1 (used p)).
Qed.
Lemma c_covariant_relabel p r q E C :
  c_covariant st' same' mm' p r q (rctx E) (rty C) = c_covariant st same mm p r q E C.
Proof.
  unfold c_covariant. rewrite relabel_len, bottom_of_relabel.
  destruct (bottom_of C) as [[src tgt]|]; cbn [option_map pair_tm_rename]; [|reflexivity].
  now rewrite !tau_extension_relabel, tau_open_relabel, tau_pullback_relabel, has_map_bottom_relabel,
    !(proj1 (used _)), tau_carrier_relabel.
Qed.
Local Lemma post_eq_relabel a x f g e b p :
  rtm (post_eq cell a x f g e b p) =
    post_eq cell' (rtm a) (rtm x) (rtm f) (rtm g) (rtm e) (rtm b) (rtm p).
Proof. unfold post_eq. now rewrite ordinary_coh_relabel. Qed.
Local Definition projected_rename (x : Ty K * Tm K) := (rty (fst x), rtm (snd x)).
Local Lemma projected_entry_relabel q E s i A :
  projected_entry cell' q (rctx E) (rsub s) i (rty A) =
    option_map projected_rename (projected_entry cell q E s i A).
Proof.
  destruct A as [|B src dst [|g]|B f g]; [reflexivity|..].
  - destruct B, dst; try reflexivity.
    cbn [projected_entry relabel_ty relabel_tm].
    fold (relabel_tm label) (relabel_sub label).
    rewrite sort_at_relabel. unfold bang. rewrite relabel_len. try rewrite relabel_sub_lookup.
    destruct (sort_at q E n); cbn [option_map projected_rename fst snd]; [|reflexivity].
    unfold projected_rename; cbn [fst snd relabel_ty]. fold (relabel_tm label). now rewrite comp_relabel, relabel_sub_lookup.
  - now destruct B, dst.
  - destruct B as [|B src dst [|g0]|]; try reflexivity.
    destruct B, dst; try reflexivity.
    cbn [projected_entry relabel_ty relabel_tm].
    fold (relabel_tm label) (relabel_sub label).
    rewrite sort_at_relabel. unfold bang. rewrite relabel_len. try rewrite relabel_sub_lookup.
    destruct (sort_at q E n); cbn [option_map projected_rename fst snd]; [|reflexivity].
    unfold projected_rename; cbn [fst snd relabel_ty]. fold (relabel_tm label). now rewrite post_eq_relabel, !comp_relabel, !relabel_sub_lookup.
  all: now destruct B, dst.
Qed.
Local Lemma based_comparison_relabel q E s F j A :
  based_comparison cell' same' q (rctx E) (rsub s) (rctx F) j (rty A) =
  based_comparison cell same q E s F j A.
Proof.
  destruct A as [| |B t u]; try reflexivity. destruct j; [reflexivity|].
  cbn [based_comparison relabel_ty]. fold (relabel_ty label) (relabel_tm label).
  rewrite (proj1 (tm_in_relabel j)), relabel_lookup.
  destruct (lookup F j); cbn [option_map]; [|reflexivity].
  rewrite projected_entry_relabel. destruct (projected_entry cell q E s j t0) as [[C a]|];
    cbn [option_map projected_rename fst snd]; [|reflexivity].
  now rewrite eq_ty_relabel, eq_tm_relabel.
Qed.
Local Lemma first_suffix_relabel q E s D :
  first_suffix st' cell' same' mm' q (rctx E) (rsub s) (rctx D) =
  first_suffix st cell same mm q E s D.
Proof.
  unfold first_suffix. rewrite <- based_relabel, <- app_ctx_relabel, !relabel_len.
  apply forallb_pointwise. intros j. rewrite relabel_lookup.
  destruct (lookup (app_ctx (based st cell same mm q E s) D) j); cbn [option_map]; [|reflexivity].
  now rewrite OrdinaryStructureRecognizers.entry_ok_relabel, based_comparison_relabel.
Qed.
Local Lemma based_signature_relabel first q E s D :
  based_signature st' cell' same' mm' first q (rctx E) (rsub s) (rctx D) =
  option_map rctx (based_signature st cell same mm first q E s D).
Proof.
  unfold based_signature.
  rewrite relabel_len, base_ok_relabel, <- based_relabel, <- app_ctx_relabel,
    any_signature_relabel, first_suffix_relabel.
  now destruct (_ && _).
Qed.
Lemma structure_sig_relabel first q ix :
  structure_sig st' cell' same' mm' first q (rdata ix) =
  option_map rctx (structure_sig st cell same mm first q ix).
Proof.
  destruct ix as [|E [|l ls] tail| | |]; try reflexivity. destruct tail as [| | | |s tail]; try reflexivity.
  - cbn [relabel_data structure_sig]. rewrite signature_relabel. now destruct (signature st same mm first q E).
  - destruct tail as [|D [|l ls] tail| | |]; try reflexivity.
    + apply (based_signature_relabel first q E s empty).
    + destruct tail; try reflexivity. apply based_signature_relabel.
Qed.

Local Lemma unit_parts_relabel rest :
  unit_parts (rdata rest) = let '(D,C) := unit_parts rest in (rdata D,rdata C).
Proof.
  destruct rest as [| | | |s tail]; try reflexivity.
  destruct tail as [|D [|l ls] tail| | |]; try reflexivity. now destruct tail.
Qed.

Local Ltac reduce_row := unfold relabel_row, mk_row;
  cbn [premises arity result option_map relabel_premise map relabel_ty relabel_tm relabel_ctx relabel_sub relabel_data];
  fold (relabel_ctx label) (relabel_ty label) (relabel_tm label) (relabel_sub label) (relabel_data label).
Local Ltac read_signature f q ix :=
  rewrite (structure_sig_relabel f q ix);
  destruct (structure_sig st cell same mm f q ix) as [E|]; cbn [option_map]; [|reflexivity].
Local Ltac read_frame q E rest :=
  rewrite (framed_relabel q E rest);
  destruct (framed q E rest) as [[[[G s] ps] C]|]; cbn [option_map frame_rename]; [|reflexivity].
Local Ltac compare_component :=
  lazymatch goal with
  | |- context [comp_ty st' cell' same' mm' ?q _ ?i _ _ _ ?hm ?hc] =>
      rewrite (comp_ty_relabel q _ i _ _ _ _ _ hm hc)
  end.
Lemma st_rows_relabel b ix :
  st_rows st' cell' same' mm' b (rdata ix) = option_map (relabel_row label) (st_rows st cell same mm b ix).
Proof.
  destruct b as [[| | | | | | |] first q i]; cbn [s_kind s_first s_q s_i st_rows].
  - read_signature first q ix. rewrite sort_entry_relabel.
    destruct (sort_entry q E i); [|reflexivity].
    reduce_row. now rewrite relabel_take.
  - read_signature first q ix. rewrite relabel_lookup, op_entry_relabel.
    destruct (lookup E i), (op_entry q E i); try reflexivity.
    reduce_row. now rewrite relabel_take, cast_ty, gen_sub_relabel.
  - read_signature first q ix. rewrite sort_entry_relabel.
    destruct (sort_entry q E i), first; try reflexivity;
      reduce_row; now rewrite at_head_relabel, relabel_ids.
  - read_signature first q ix. rewrite relabel_lookup, op_entry_relabel.
    destruct (lookup E i), (op_entry q E i); try reflexivity.
    destruct first; reduce_row; compare_component;
      try intros k; now rewrite ?at_head_relabel, ?gen_sub_relabel, ?relabel_ids, ?relabel_len.
  - destruct ix as [|E0 [|l ls] rest| | |]; try reflexivity.
    cbn [relabel_data st_rows s_kind s_first s_q s_i].
    fold (relabel_ctx label) (relabel_data label). rewrite (unit_parts_relabel rest).
    destruct (unit_parts rest) as [base motive].
    pose proof (structure_sig_relabel first q (d_ctx E0 [] base)) as renamed.
    cbn [relabel_data] in renamed. fold (relabel_ctx label) in renamed. rewrite renamed.
    destruct (structure_sig st cell same mm first q (d_ctx E0 [] base)) as [E|];
      cbn [option_map]; [|reflexivity].
    read_frame q E motive.
    destruct (i =? 0); [|reflexivity]. reduce_row.
    now rewrite cast_ty, place_relabel, lift_sub_relabel, instantiate_relabel, ucx_relabel, relabel_sub_len.
  - destruct ix as [|E [|l ls] rest| | |]; try reflexivity.
    cbn [relabel_data st_rows s_kind s_first s_q s_i].
    fold (relabel_ctx label) (relabel_data label). read_frame q E rest.
    rewrite any_signature_relabel, relabel_len, relabel_sub_len, c_covariant_relabel.
    destruct (_ && _); [|reflexivity]. reduce_row.
    now rewrite cast_ty, place_relabel, one_sub_relabel, !relabel_len, instantiate_relabel, ncx_relabel, ?relabel_sub_len.
  - destruct ix as [|E [|l ls] rest| | |]; try reflexivity.
    cbn [relabel_data st_rows s_kind s_first s_q s_i].
    fold (relabel_ctx label) (relabel_data label). read_frame q E rest.
    rewrite any_signature_relabel, relabel_len, relabel_sub_len, c_covariant_relabel.
    destruct (_ && _); [|reflexivity]. reduce_row.
    now rewrite !cast_ty, !place_relabel, !one_sub_relabel, !relabel_len, instantiate_relabel, ?relabel_sub_len.
  - destruct ix as [|E0 [|l ls] rest| | |]; try reflexivity.
    cbn [relabel_data st_rows s_kind s_first s_q s_i].
    fold (relabel_ctx label) (relabel_data label). rewrite (unit_parts_relabel rest).
    destruct (unit_parts rest) as [base motive].
    pose proof (structure_sig_relabel first q (d_ctx E0 [] base)) as renamed.
    cbn [relabel_data] in renamed. fold (relabel_ctx label) in renamed. rewrite renamed.
    destruct (structure_sig st cell same mm first q (d_ctx E0 [] base)) as [E|];
      cbn [option_map]; [|reflexivity].
    read_frame q E motive.
    destruct (i =? 0); [|reflexivity]. reduce_row.
    now rewrite !cast_ty, !place_relabel, !lift_sub_relabel, instantiate_relabel, !relabel_len, relabel_sub_len.
Qed.
Print Assumptions st_rows_relabel.
