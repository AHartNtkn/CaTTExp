(* Observe both inverse fields of the degeneracy after the prescribed prefix. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsolutePositiveSectionComparison
  ConeSubstitution PasteSubstitution SourceSubstitution ContractionReflexivityTyping DirectedInverseProofTransport GroupoidEvaluation EqualityTelescopeFormation LiftRenaming MorphismSourceWeakening PlacesAmbientSyntax CarrierSourceFormation
  MorphismTelescopeFormation OrdinaryMorphismFormation OrdinaryOpenMorphism RecordedSignatureSyntax
  AbsolutePositiveDiagonalComparison AbsoluteParallelTyping AbsolutePositiveDelta DirectedLevelPost
  PlanarPostcompositionTyping ProductProjectionTyping PrefixedMapIdentityInverse RenamingSound Presupposition ResultTypeFormation TypedRenaming
  RuleWidths SimultaneousWhiskTyping SimultaneousWhiskArguments
  VerticalCellPullback VerticalGroupoidDatum.
Import ListNotations.
Local Abbreviation v := var.

Local Definition degenerate_open_prefix C W q :=
  thenm (wk 8 W) (wk 8 C) (v 7) (wk 8 q) (v 3).

Local Definition degenerate_open_cell g C W q :=
  pre (wk 8 W) (degenerate_open_prefix C W q) (Cel (Hom (Some ([v 7],wk 8 C)) g [(To,v 6,v 5)]) (v 4)).

Local Definition degenerate_seed_prefix C W q :=
  thenm W C C q (id_ob C).

Local Definition degenerate_seed_cell g C W q :=
  pre W (degenerate_seed_prefix C W q) (idc (Cel (Hom (Some ([C],C)) g []) (id_ob C))).

Local Definition degenerate_first_motive g C W q := inverse1 g (degenerate_open_cell g C W q).
Local Definition degenerate_first_seed g C W q :=
  prefixed_map_identity_inverse g W C C (degenerate_seed_prefix C W q) (id_ob C).

Local Definition degenerate_second_motive g C W q :=
  let P := cell_sg g 1 C in let args := cell_degeneracy_args g 0 C in
  let e := ordinary_open_morphism_section P args (degenerate_first_motive g C W q)
    (degenerate_first_seed g C W q) in
  inverse2 g (degenerate_open_cell g C W q) e.

Local Lemma degenerate_open_cell_instance g C W q s :
  g <= 1 -> length s = 8 ->
  sub_cel (at_ s) (degenerate_open_cell g C W q) =
  pre W (thenm W C (at_ s 7) q (at_ s 3))
    (Cel (Hom (Some ([at_ s 7],C)) g [(To,at_ s 6,at_ s 5)]) (at_ s 4)).
Proof.
  intros gap width. unfold degenerate_open_cell,degenerate_open_prefix.
  rewrite subst_pre_unary by (cbn; lia).
  rewrite subst_thenm.
  change (sub_hom (at_ s) (Hom (Some ([v 7],wk 8 C)) g [(To,v 6,v 5)])) with
    (Hom (Some ([at_ s 7],sub (at_ s) (wk 8 C))) g [(To,at_ s 6,at_ s 5)]).
  rewrite <- width. now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma degenerate_point_shape g C W q :
  g <= 1 ->
  let P := cell_sg g 1 C in let args := cell_degeneracy_args g 0 C in
  sub_cel (at_ (morphism_point P args)) (degenerate_open_cell g C W q) =
    degenerate_seed_cell g C W q.
Proof.
  intros gap P args.
  rewrite degenerate_open_cell_instance by (assumption || reflexivity).
  destruct g as [|[|g]]; [reflexivity|reflexivity|lia].
Qed.

Local Lemma degenerate_lift_shape g C W q :
  g <= 1 ->
  let P := cell_sg g 1 C in let args := cell_degeneracy_args g 0 C in
  sub_cel (at_ (lifts P args (sg_mor P) ++ gens P)) (degenerate_open_cell g C W q) =
    restricted_evaluation g 0 C W (thenm W C (cell_object g 1 C) q (cell_degeneracy_map g 0 C)).
Proof.
  intros gap P args.
  assert (pw : sg_size P = 4) by reflexivity.
  assert (mw : sg_mor P = 4) by reflexivity.
  set (h := lifts P args (sg_mor P)).
  assert (hw : length h = 4) by (unfold h; now rewrite LiftRenaming.lifts_length).
  assert (gw : length (gens P) = 4) by (unfold gens; now rewrite length_map,length_rev,length_seq).
  change (lifts P args (sg_mor P)) with h.
  rewrite degenerate_open_cell_instance by (assumption || now rewrite length_app,hw,gw).
  assert (target_slot : forall i, i < 4 -> at_ (h++gens P) (4+i) = gen P (3-i)).
  { intros i inside. rewrite <- hw at 1.
    rewrite AbsolutePositiveDiagonalComparison.at_shifted_suffix,AbsoluteParallelTyping.nth_gens
      by now rewrite pw.
    now rewrite pw. }
  pose proof (target_slot 3 ltac:(lia)) as a7.
  pose proof (target_slot 2 ltac:(lia)) as a6.
  pose proof (target_slot 1 ltac:(lia)) as a5.
  pose proof (target_slot 0 ltac:(lia)) as a4.
  cbn [Nat.add Nat.sub] in a7,a6,a5,a4.
  rewrite a7,a6,a5,a4.
  assert (apex : at_ (h++gens P) 3 = cell_degeneracy_map g 0 C).
  { rewrite AbsolutePositiveDiagonalComparison.at_prefix_component by lia.
    rewrite AbsolutePositiveDelta.nth_parallel_last by lia.
    unfold h,cell_degeneracy_map. fold P args.
    apply AbsolutePositiveDiagonalComparison.diagonal_lifts_apex. lia. }
  rewrite apex. unfold restricted_evaluation.
  destruct (ev g 1 C) as [K t] eqn:ev_shape.
  assert (raw : K = Hom (Some ([gen P 0],C)) g [(To,gen P 1,gen P 2)]).
  { change K with (hom_of (Cel K t)). rewrite <- ev_shape.
    rewrite VerticalGroupoidDatum.vertical_ev_shape,DirectedLevelPost.directed_level_hom_snoc. reflexivity. }
  assert (top : t = gen P 3).
  { change t with (term (Cel K t)). rewrite <- ev_shape. reflexivity. }
  subst K t. reflexivity.
Qed.

Local Lemma degenerate_open_cell_shape g C W q :
  g <= 1 ->
  let h := degenerate_open_prefix C W q in
  let W' := wk 8 W in let C' := wk 8 C in
  let x := thenm W' (v 7) C' h (v 6) in let y := thenm W' (v 7) C' h (v 5) in
  degenerate_open_cell g C W q =
    Cel (view (cell To g (maps [W'] C') x y)) (term (degenerate_open_cell g C W q)).
Proof. intro gap. destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. Qed.

Local Lemma degenerate_open_cell_typed Sigma Gamma g C W q :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma q (maps [W] C)) ->
  let P := cell_sg g 1 C in let args := cell_degeneracy_args g 0 C in
  let F := morphism_frame P args in
  derivable Sigma (j_ctx (F++Gamma)) ->
  let c := degenerate_open_cell g C W q in
  derivable Sigma (j_tm (F++Gamma) (term c) (ty_of (hom_of c))).
Proof.
  intros checked gap Ct Wt qt P args F frame c.
  set (D := F++Gamma).
  set (U := v 7).
  set (W' := wk 8 W). set (C' := wk 8 C).
  set (A := cell To g (maps [U] C') (v 6) (v 5)).
  assert (length_F : length F = 8) by reflexivity.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame Ct) as Ct'.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame Wt) as Wt'.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame qt) as qt'.
  rewrite length_F in Ct',Wt',qt'. fold D W' C' in Ct',Wt',qt'.
  assert (Ut : derivable Sigma (j_tm D U star)).
  { exact (variable_derivable Sigma D 7 star frame eq_refl). }
  assert (ht : derivable Sigma (j_tm D (v 3) (maps [C'] U))).
  { assert (lookup : nth_error D 3 = Some (maps [wk 4 C] (v 3))).
    { unfold D. rewrite nth_error_app1 by lia. unfold F.
      exact (AbsolutePositiveSectionComparison.cell_tail_frame_lookup g 1 C args eq_refl). }
    pose proof (variable_derivable Sigma D 3 (maps [wk 4 C] (v 3)) frame lookup) as bound.
    change (derivable Sigma (j_tm D (v 3) (maps [wk 4 (wk 4 C)] U))) in bound.
    rewrite wk_add in bound. exact bound. }
  assert (top : derivable Sigma (j_tm D (v 4) A)).
  { pose proof (variable_derivable Sigma D 4 (absolute_parallel_first_ty g 1 C) frame eq_refl) as bound.
    change (derivable Sigma (j_tm D (v 4) (wk_ty 5 (absolute_parallel_first_ty g 1 C)))) in bound.
    rewrite absolute_parallel_first_level in bound.
    change (derivable Sigma (j_tm D (v 4) (cell To g (maps [U] (wk 5 (wk 3 C))) (v 6) (v 5)))) in bound.
    rewrite wk_add in bound. exact bound. }
  assert (prefix : derivable Sigma (j_tm D (degenerate_open_prefix C W q) (maps [W'] U))).
  { apply planar_postcomposition_typed; try assumption. now constructor. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked top)) as form.
  set (H := Hom (Some ([U],C')) g [(To,v 6,v 5)]).
  change (derivable Sigma (j_tm D (v 4) (ty_of H))) in top.
  change (derivable Sigma (j_ty D (ty_of H))) in form.
  assert (plugs : typed_input_plugs Sigma D [U] [Some ([W'],degenerate_open_prefix C W q)])
    by (constructor; [now constructor|exact prefix|constructor]).
  unfold c,degenerate_open_cell. fold H W'.
  exact (Logic.proj2 (simultaneous_whisk_typed Sigma D [U] C' g [(To,v 6,v 5)]
    [Some ([W'],degenerate_open_prefix C W q)] (v 4) checked gap plugs form top)).
Qed.

Local Lemma degenerate_cell_inverse_actions g C W q rho e :
  g <= 1 ->
  let c := degenerate_open_cell g C W q in
  sub_ty rho (inverse1 g c) = inverse1 g (sub_cel rho c) /\
  sub_ty rho (inverse2 g c e) = inverse2 g (sub_cel rho c) (sub rho e).
Proof.
  intros gap c. unfold c. rewrite degenerate_open_cell_shape by exact gap.
  apply directed_inverse_pair_substitution.
Qed.

Local Lemma degenerate_inverse_bases g C W q e :
  g <= 1 ->
  let c := degenerate_open_cell g C W q in
  (of_maps (inverse1 g c) /\ base_type (inverse1 g c) = ([wk 8 W],wk 8 C)) /\
  (of_maps (inverse2 g c e) /\ base_type (inverse2 g c e) = ([wk 8 W],wk 8 C)).
Proof.
  intros gap c. unfold c. rewrite degenerate_open_cell_shape by exact gap.
  destruct (directed_cell_inverse_shape g (maps [wk 8 W] (wk 8 C))
    (thenm (wk 8 W) (v 7) (wk 8 C) (degenerate_open_prefix C W q) (v 6))
    (thenm (wk 8 W) (v 7) (wk 8 C) (degenerate_open_prefix C W q) (v 5))
    (term (degenerate_open_cell g C W q))) as [first second].
  rewrite first,second. repeat split; exact I || reflexivity.
Qed.

Local Lemma degenerate_fixed_source_motive_natural g C W A :
  of_maps A -> base_type A = ([wk 8 W], wk 8 C) ->
  let P := cell_sg g 1 C in displayed_natural P A no_families.
Proof.
  intros maps base P. apply displayed_maps; [exact maps| |].
  - rewrite base. cbn [fst].
    change (Forall (over_ctx 8) [wk 8 W]). constructor; [now exists W|constructor].
  - rewrite base. cbn [snd]. apply cov_fixed,fixed_over. rewrite app_nil_r.
    change (over_ctx 8 (wk 8 C)). now exists C.
Qed.

Local Lemma degenerate_open_motive_natural g C W A :
  of_maps A -> base_type A = ([wk 8 W],wk 8 C) ->
  let P := cell_sg g 1 C in
  displayed_natural (wk_sg 8 P) (sub_ty (up_sub 8 (shift_variables 8)) A) no_families.
Proof.
  intros maps base P.
  assert (lifted : forall t, sub (up_sub 8 (shift_variables 8)) (wk 8 t) = wk 8 (wk 8 t)).
  { intro t. rewrite sub_wk_ambient. unfold shift_variables. now rewrite <- wk_as_sub. }
  apply displayed_maps; [now apply of_maps_substitution| |].
  - rewrite base_type_substitution,base by exact maps. cbn [fst map].
    unfold sub_args. cbn [map]. rewrite lifted.
    change (Forall (over_ctx 8) [wk 8 (wk 8 W)]).
    constructor; [now exists (wk 8 W)|constructor].
  - rewrite base_type_substitution,base by exact maps. cbn [snd].
    apply cov_fixed,fixed_over. rewrite app_nil_r.
    rewrite lifted.
    change (over_ctx 8 (wk 8 (wk 8 C))). now exists (wk 8 C).
Qed.

Local Definition degenerate_point_first g C W q :=
  let P := cell_sg g 1 C in let args := cell_degeneracy_args g 0 C in
  con (ordinary_motive (eMor P args)) (degenerate_first_motive g C W q)
    (degenerate_first_seed g C W q) (morphism_point P args).

Local Definition degenerate_second_seed g C W q :=
  let P := cell_sg g 1 C in let args := cell_degeneracy_args g 0 C in
  let m := degenerate_first_motive g C W q in let e := degenerate_first_seed g C W q in
  let a := thenm W C C (degenerate_seed_prefix C W q) (id_ob C) in
  let beta := conb (ordinary_motive (eMor P args)) m e in
  directed_inverse_proof_transport false g (maps [W] C) a a (term (degenerate_seed_cell g C W q))
    e (degenerate_point_first g C W q) beta
    (prefixed_map_identity_comparison g W C C (degenerate_seed_prefix C W q) (id_ob C)).

Definition vertical_degeneracy_pair g C W q :=
  let P := cell_sg g 1 C in let args := cell_degeneracy_args g 0 C in
  let h := lifts P args (sg_mor P) ++ gens P in
  let E := ordinary_motive (eMor P args) in
  (con E (degenerate_first_motive g C W q) (degenerate_first_seed g C W q) h,
   con E (degenerate_second_motive g C W q) (degenerate_second_seed g C W q) h).

Theorem vertical_degeneracy_pair_typed Sigma Gamma g C W q :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma C star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma q (maps [W] C)) ->
  let h := thenm W C (cell_object g 1 C) q (cell_degeneracy_map g 0 C) in
  let '(f,s) := vertical_degeneracy_pair g C W q in
  derivable Sigma (j_tm Gamma f (fst (restricted_groupoid_datum g 0 C W h))) /\
  derivable Sigma (j_tm Gamma s (snd (restricted_groupoid_datum g 0 C W h) f)).
Proof.
  intros checked gap Ct Wt qt h.
  set (P := cell_sg g 1 C).
  set (args := cell_degeneracy_args g 0 C).
  set (F := morphism_frame P args).
  set (point := morphism_point P args).
  set (inst := lifts P args (sg_mor P) ++ gens P).
  set (G := degenerate_open_cell g C W q).
  set (K := degenerate_seed_cell g C W q).
  set (M := degenerate_first_motive g C W q).
  set (R := degenerate_second_motive g C W q).
  set (e := degenerate_first_seed g C W q).
  set (p := degenerate_point_first g C W q).
  set (r := degenerate_second_seed g C W q).
  set (D := ordinary_motive (eMor P args)).
  set (o := ordinary_open_morphism_section P args M e).
  pose proof (cell_degeneracy_args_typed Sigma Gamma g 0 C checked gap Ct) as model.
  fold P args in model.
  destruct (AbsolutePositiveSectionComparison.absolute_cell_frame Sigma Gamma g 1 C args
    checked gap Ct model) as (contract & frame & pointt & instt).
  cbv zeta in contract,frame,pointt,instt. fold P F point inst in contract,frame,pointt,instt.
  assert (width : length F = 8) by reflexivity.
  assert (plen : length point = length F) by reflexivity.
  assert (ilen : length inst = length F) by reflexivity.
  pose proof (degenerate_point_shape g C W q gap) as pointed.
  pose proof (degenerate_lift_shape g C W q gap) as instantiated.
  cbv zeta in pointed,instantiated. fold P args point inst G K h in pointed,instantiated.
  assert (Ktyped : derivable Sigma (j_tm Gamma (id_ob C) (maps [C] C)))
    by now apply object_identity_typed.
  assert (prefix_t : derivable Sigma (j_tm Gamma (degenerate_seed_prefix C W q) (maps [W] C))).
  { apply planar_postcomposition_typed; try assumption. now constructor. }
  destruct (prefixed_map_identity_inverse_typed Sigma Gamma g W C C (degenerate_seed_prefix C W q)
    (id_ob C) checked gap Wt Ct Ct prefix_t Ktyped) as [et rt].
  change (derivable Sigma (j_tm Gamma e (inverse1 g K))) in et.
  change (derivable Sigma (j_tm Gamma
    (prefixed_map_identity_comparison g W C C (degenerate_seed_prefix C W q) (id_ob C))
    (inverse2 g K e))) in rt.
  pose proof (degenerate_open_cell_typed Sigma Gamma g C W q checked gap Ct Wt qt frame) as Gt.
  cbv zeta in Gt. fold P args F G in Gt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked Gt)) as Gty.
  assert (Mt : derivable Sigma (j_ty (F++Gamma) M)).
  { unfold M,degenerate_first_motive. fold G. unfold G in Gty |- *.
    rewrite degenerate_open_cell_shape in Gty |- * by exact gap.
    destruct g as [|[|g]]; try lia; now apply directed_cell_inverse_formed. }
  assert (point_M : M[^point] = inverse1 g K).
  { unfold M,degenerate_first_motive.
    rewrite (Logic.proj1 (degenerate_cell_inverse_actions g C W q (at_ point) (var 0) gap)).
    fold G. now rewrite pointed. }
  destruct (degenerate_inverse_bases g C W q o gap) as [[Mmaps Mbase] [Rmaps Rbase]].
  cbv zeta in Mmaps,Mbase,Rmaps,Rbase. fold G M in Mmaps,Mbase. fold G in Rmaps,Rbase.
  assert (Mnat : displayed_natural P M no_families) by now apply (degenerate_fixed_source_motive_natural g C W).
  rewrite <- point_M in et.
  destruct (ordinary_morphism_contraction_rules Sigma Gamma P args M e contract Mt Mnat et) as [beta first].
  fold D point p in beta.
  assert (operation : operation_entries (entries P))
    by apply AbsolutePositiveSectionComparison.absolute_cell_operation_entries.
  assert (ctx : derivable Sigma (j_ctx (sg_ctx (entries P)++Gamma)))
    by exact (morphism_frame_context Sigma Gamma P args frame).
  assert (open_M : derivable Sigma (j_tm (F++Gamma) o M)).
  { apply (ordinary_open_morphism_section_typed Sigma Gamma Last (entries P) args M e);
      try assumption.
    change (Sg Last (entries P)) with P. fold F. rewrite width.
    now apply (degenerate_open_motive_natural g C W). }
  assert (Rt : derivable Sigma (j_ty (F++Gamma) R)).
  { unfold R,degenerate_second_motive. fold P args M e o G.
    unfold M,degenerate_first_motive in open_M. fold G in open_M.
    unfold G in Gt,Gty,open_M |- *.
    rewrite degenerate_open_cell_shape in Gt,Gty,open_M |- * by exact gap.
    destruct g as [|[|g]]; try lia; apply directed_cell_inverse_comparison_formed; try assumption; discriminate. }
  assert (rpoint : R[^point] = inverse2 g K p).
  { unfold R,degenerate_second_motive. fold P args M e o.
    rewrite (Logic.proj2 (degenerate_cell_inverse_actions g C W q (at_ point) o gap)).
    fold G. unfold o. rewrite pointed,OrdinaryOpenMorphism.ordinary_open_morphism_section_instance by exact plen.
    reflexivity. }
  assert (seed2 : derivable Sigma (j_tm Gamma r (R[^point]))).
  { rewrite rpoint. unfold r,degenerate_second_seed; fold P args M e p K D.
    rewrite point_M in beta. rewrite point_M in et.
    set (a := thenm W C C (degenerate_seed_prefix C W q) (id_ob C)).
    assert (Kshape : K = Cel (view (cell To g (maps [W] C) a a)) (term K)).
    { unfold K,degenerate_seed_cell,a.
      destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
    assert (Kinv : inverse1 g K = cell Eq g (maps [W] C) a a).
    { rewrite Kshape at 1. reflexivity. }
    assert (Kcmp : inverse2 g K e =
      cell Eq g (cell To g (maps [W] C) a a)
        (arrow_of (Hom (Some ([W],C)) g []) a a e) (term K)).
    { rewrite Kshape at 1. reflexivity. }
    rewrite Kcmp in rt.
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked rt)))
      as [_ Kt].
    pose proof (first point pointt) as pt.
    fold p in pt. rewrite point_M in pt.
    set (T := DirectedInverseProofTransport.inv_cell g (maps [W] C) a a (term K)).
    assert (KT : K = T) by exact Kshape.
    assert (et' : derivable Sigma (j_tm Gamma e (inverse1 g T))) by now rewrite <- KT.
    assert (pt' : derivable Sigma (j_tm Gamma p (inverse1 g T))) by now rewrite <- KT.
    assert (bt : derivable Sigma (j_tm Gamma (conb D M e)
      (cell Eq g (inverse1 g T) p e))).
    { rewrite <- KT,Kinv. rewrite Kinv in beta. exact beta. }
    assert (rt' : derivable Sigma (j_tm Gamma
      (prefixed_map_identity_comparison g W C C (degenerate_seed_prefix C W q) (id_ob C))
      (inverse2 g T e))).
    { now rewrite <- KT,Kcmp. }
    pose proof (directed_inverse_proof_transport_typed Sigma Gamma false g (maps [W] C)
      a a (term K) e p (conb D M e)
      (prefixed_map_identity_comparison g W C C (degenerate_seed_prefix C W q) (id_ob C))
      checked ltac:(discriminate) Kt et' pt' bt rt') as carried.
    cbv zeta in carried. fold T in carried. now rewrite <- KT in carried. }
  assert (Rnat : displayed_natural P R no_families).
  { unfold R,degenerate_second_motive. fold P args M e o G.
    now apply (degenerate_fixed_source_motive_natural g C W). }
  destruct (ordinary_morphism_contraction_rules Sigma Gamma P args R r contract Rt Rnat seed2) as [_ second].
  specialize (first inst instt). specialize (second inst instt).
  assert (instance_M : M[^inst] = fst (restricted_groupoid_datum g 0 C W h)).
  { unfold M,degenerate_first_motive.
    rewrite (Logic.proj1 (degenerate_cell_inverse_actions g C W q (at_ inst) (var 0) gap)).
    fold G. now rewrite instantiated. }
  assert (instance_R : R[^inst] = snd (restricted_groupoid_datum g 0 C W h) (con D M e inst)).
  { unfold R,degenerate_second_motive. fold P args M e o.
    rewrite (Logic.proj2 (degenerate_cell_inverse_actions g C W q (at_ inst) o gap)).
    fold G. unfold o. rewrite instantiated,OrdinaryOpenMorphism.ordinary_open_morphism_section_instance by exact ilen.
    reflexivity. }
  unfold vertical_degeneracy_pair. cbv zeta. fold P args D M R e r inst h.
  split.
  - now rewrite instance_M in first.
  - now rewrite instance_R in second.
Qed.
