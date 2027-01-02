(* The ordinary contraction section over its own generic morphism frame. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import SimultaneousWhiskDiskTyping RenamingInduction DirectedMoverInstanceExtend DirectedMoverSyntax DirectedIdentityMover Substitution RecordedSignatureFormation OrdinaryFixedCellReturn ContractionReflexivityTyping SubstitutionContractions TypedRenaming RenamingSound PlacesAmbientSyntax CertifiedLiftRow ConeSubstitution MorphismContextSubstitution
  MorphismSourceWeakening MorphismTelescopeFormation OperationFramePlugs OrdinaryMorphismFormation
  Presupposition RecordedSignatureSyntax RenamingSyntax RuleWidths SignatureContextSubstitution
  SignaturePlacedContextSubstitution SourceSubstitution SubstitutionJudgment.
Import ListNotations.

Local Lemma generic_variables_under_shift n k :
  sub_args (up_sub n (shift_variables k)) (vs 0 n) = vs 0 n.
Proof.
  unfold sub_args,vs. rewrite map_map. apply map_ext_in. intros i found.
  apply in_seq in found. cbn [sub tr_tm]. apply PlacesAmbientSyntax.up_sub_keeps. lia.
Qed.

Lemma operation_morphism_frame_weaken Sigma Gamma d es s k :
  definitions_ok Sigma -> operation_entries es ->
  derivable Sigma (j_ctx (sg_ctx es ++ Gamma)) ->
  derivable Sigma (j_args Gamma s (sg_ctx es)) ->
  let P := Sg d es in
  morphism_frame (wk_sg k P) (wks k s) = sub_ctx (shift_variables k) (morphism_frame P s) /\
  morphism_point (wk_sg k P) (wks k s) = wks k (morphism_point P s).
Proof.
  intros checked fragment ctx model P.
  destruct (operation_signature_scopes Sigma Gamma d es checked fragment ctx) as (place & scope & display).
  pose proof (arguments_length _ _ _ _ model) as width. rewrite sg_ctx_length in width.
  pose proof (weakened_morphism_identity_at_placement (length Gamma) d es k s
    place scope display width) as id.
  set (W := wk_sg k P). fold P W in id.
  change (one_mor d (entries W) (wks k s) = wks k (one_mor d es s)) in id.
  assert (wd : dir_of W = d) by (unfold W,P; reflexivity).
  assert (wk_n : sg_size W = sg_size P).
  { unfold W,P,sg_size. exact (weakened_signature_size d es k). }
  split.
  - unfold morphism_frame. fold W P.
    rewrite wk_n,wd,id,sub_ctx_app,sg_ctx_length.
    set (n := sg_size P). fold n.
    assert (Wctx : sg_ctx (entries W) = sub_ctx (shift_variables k) (sg_ctx es)).
    { unfold W,P. rewrite ConeSubstitution.wk_sg_as_sub.
      exact (placed_signature_context_action (shift_variables k) d AnySignature [] [] None es place [] es eq_refl). }
    rewrite Wctx.
    set (Q := wk_sg n P).
    assert (qshape : Sg d (entries Q) = Q) by (unfold Q,P; reflexivity).
    assert (qplace : all_entries AnySignature [] [] None (entries Q))
      by exact (morphism_placement_weakening n d es AnySignature place).
    assert (q_width : total entry_size (entries Q) = n) by exact (weakened_signature_size d es n).
    assert (q_mor : total mor_size (entries Q) = total mor_size es) by exact (weakened_signature_mor_size d es n).
    pose proof (mor_ctx_placed_substitution (up_sub n (shift_variables k)) AnySignature d (entries Q)
      (wks n s) (vs 0 n) (wks n (one_mor d es s)) qplace) as action.
    unfold wks in action. rewrite !length_map, telescope_variables_length,one_mor_length,q_width,q_mor in action.
    specialize (action ltac:(exact width) eq_refl eq_refl).
    rewrite qshape in action.
    assert (shift_s : forall xs, sub_args (up_sub n (shift_variables k)) (wks n xs) = wks n (wks k xs)).
    { intro xs. unfold sub_args,wks. rewrite !map_map. apply map_ext.
      intro x. rewrite sub_wk_ambient. unfold shift_variables. now rewrite <- wk_as_sub. }
    assert (shift_Q : sub_sg (up_sub n (shift_variables k)) Q = wk_sg n W).
    { unfold Q,W. rewrite !ConeSubstitution.wk_sg_as_sub.
      change (sub_sg (up_sub n (shift_variables k)) (sub_sg (shift_variables n) P) =
        sub_sg (shift_variables n) (sub_sg (shift_variables k) P)).
      pose proof (sub_tm_comp (gen P 0) (shift_variables n) (up_sub n (shift_variables k))
        (fun i => var (n + (k+i))) ltac:(intro i; change (up_sub n (shift_variables k) (n+i) = var (n+(k+i))); rewrite up_sub_shift; reflexivity)) as a.
      pose proof (sub_tm_comp (gen P 0) (shift_variables k) (shift_variables n)
        (fun i => var (n + (k+i))) ltac:(intro i; reflexivity)) as b.
      rewrite <- b in a.
      change (gen (sub_sg (up_sub n (shift_variables k)) (sub_sg (shift_variables n) P)) 0 =
        gen (sub_sg (shift_variables n) (sub_sg (shift_variables k) P)) 0) in a.
      injection a as same. exact (f_equal (Sg d) same). }
    fold (wks n s) (wks n (one_mor d es s)) in action.
    change (mor_ctx (wk_sg n W) (wks n (wks k s)) (vs 0 n) (wks n (wks k (one_mor d es s))) ++ sub_ctx (shift_variables k) (sg_ctx es) =
      sub_ctx (up_sub n (shift_variables k)) (mor_ctx Q (wks n s) (vs 0 n) (wks n (one_mor d es s))) ++ sub_ctx (shift_variables k) (sg_ctx es)).
    now rewrite action,shift_Q,!shift_s,generic_variables_under_shift.
  - unfold morphism_point. fold W P. rewrite wd,id. apply eq_sym, map_app.
Qed.

Definition ordinary_open_morphism_section P s C seed :=
  let k := length (morphism_frame P s) in
  con (ordinary_motive (eMor (wk_sg k P) (wks k s)))
    (sub_ty (up_sub k (shift_variables k)) C) (wk k seed) (vs 0 k).

Local Lemma weaken_open_type_cancel k C args :
  length args = k ->
  sub_ty (up_sub k (at_ args)) (sub_ty (up_sub k (shift_variables k)) C) = C.
Proof.
  intro size. transitivity (sub_ty var C); [|apply sub_ty_identity; intro i; reflexivity].
  apply sub_ty_comp. intro i.
  destruct (Nat.lt_ge_cases i k) as [lt|ge].
  - rewrite PlacesAmbientSyntax.up_sub_keeps by exact lt.
    change (up_sub k (at_ args) i = var i). now apply PlacesAmbientSyntax.up_sub_keeps.
  - replace i with (k+(i-k)) by lia. rewrite up_sub_shift.
    unfold shift_variables.
    change (sub (up_sub k (at_ args)) (var (k+(k+(i-k)))) = var (k+(i-k))).
    change (up_sub k (at_ args) (k+(k+(i-k))) = var (k+(i-k))).
    rewrite up_sub_shift, (morphism_arguments_lookup_ambient _ k) by exact size.
    reflexivity.
Qed.

Local Lemma weaken_open_type_generic k C :
  (sub_ty (up_sub k (shift_variables k)) C)[^vs 0 k] = C.
Proof.
  transitivity (sub_ty var C); [|apply sub_ty_identity; intro i; reflexivity].
  apply sub_ty_comp. intro i.
  destruct (Nat.lt_ge_cases i k) as [lt|ge].
  - rewrite PlacesAmbientSyntax.up_sub_keeps by exact lt.
    change (at_ (vs 0 k) i = var i).
    exact (telescope_variable_lookup 0 k i lt).
  - replace i with (k+(i-k)) by lia. rewrite up_sub_shift.
    change (at_ (vs 0 k) (k+(k+(i-k))) = var (k+(i-k))).
    rewrite (morphism_arguments_lookup_ambient _ k) by apply telescope_variables_length.
    reflexivity.
Qed.

Lemma ordinary_open_morphism_section_instance P s C seed args :
  length args = length (morphism_frame P s) ->
  (ordinary_open_morphism_section P s C seed)[!args] =
  con (ordinary_motive (eMor P s)) C seed args.
Proof.
  intro width. unfold ordinary_open_morphism_section.
  set (k := length (morphism_frame P s)). fold k in width.
  rewrite SubstitutionContractions.substitute_con_syntax.
  assert (frame_size : tel_size (eMor (wk_sg k P) (wks k s)) = k).
  { change (sg_size (wk_sg k P) + sg_mor (wk_sg k P) = k).
    unfold k. rewrite morphism_frame_width. destruct P as [d es].
    unfold sg_size. rewrite MorphismSourceWeakening.weakened_signature_size,RuleWidths.wk_signature_mor_length.
    reflexivity. }
  change (con (ordinary_motive (eMor (sub_sg (at_ args) (wk_sg k P))
    (sub_args (at_ args) (wks k s))))
      (sub_ty (up_sub (tel_size (eMor (wk_sg k P) (wks k s))) (at_ args)) (sub_ty (up_sub k (shift_variables k)) C))
      ((wk k seed)[!args]) (sub_args (at_ args) (vs 0 k)) =
      con (ordinary_motive (eMor P s)) C seed args).
  rewrite frame_size.
  rewrite weaken_open_type_cancel by exact width.
  rewrite CertifiedLiftRow.instantiate_component_variables by exact width.
  unfold wks. rewrite CertifiedLiftRow.instantiate_shifted_arguments by exact width.
  rewrite <- width at 2. rewrite SourceSubstitution.subst_args_cancel_wk.
  assert (shape : sub_sg (at_ args) (wk_sg k P) = P).
  { destruct P as [d es]. apply CertifiedLiftRow.instantiate_shifted_signature. exact width. }
  now rewrite shape.
Qed.

Local Lemma generic_cell_motive P s k g B x M :
  let W := wk_sg k P in
  length (morphism_frame W (wks k s)) = length (morphism_frame P s) ->
  let n := length (morphism_frame P s) in
  sub_ty (up_sub n (shift_variables k)) (ordinary_fixed_cell_return_motive P s g B x M) =
    ordinary_fixed_cell_return_motive W (wks k s) g (wk_ty k B) (wk k x)
      (sub (up_sub n (shift_variables k)) M).
Proof.
  intros W width n. unfold ordinary_fixed_cell_return_motive. fold W n. rewrite width.
  change (cell Eq g (sub_ty (up_sub n (shift_variables k)) (wk_ty n B))
    (sub (up_sub n (shift_variables k)) M) (sub (up_sub n (shift_variables k)) (wk n x)) =
    cell Eq g (wk_ty n (wk_ty k B)) (sub (up_sub n (shift_variables k)) M) (wk n (wk k x))).
  rewrite sub_wk_ambient. replace (sub (shift_variables k) x) with (wk k x) by exact (wk_as_sub k x).
  f_equal.
  unfold wk_ty. rewrite !ren_ty_as_sub.
  rewrite (sub_ty_comp B _ _ (shift_variables (n+k))).
  - symmetry. apply sub_ty_comp. intro i. change (var (n+(k+i)) = var (n+k+i)). f_equal. lia.
  - intro i. change (up_sub n (shift_variables k) (n+i) = var (n+k+i)).
    rewrite up_sub_shift. cbn [shift_variables wk ren tr_tm]. f_equal. lia.
Qed.

Theorem ordinary_open_morphism_section_typed Sigma Gamma d es s C seed :
  definitions_ok Sigma -> operation_entries es ->
  derivable Sigma (j_ctx (sg_ctx es ++ Gamma)) ->
  derivable Sigma (j_args Gamma s (sg_ctx es)) ->
  let P := Sg d es in let F := morphism_frame P s in
  derivable Sigma (j_ty (F++Gamma) C) ->
  displayed_natural (wk_sg (length F) P)
    (sub_ty (up_sub (length F) (shift_variables (length F))) C) no_families ->
  derivable Sigma (j_tm Gamma seed (C[^ morphism_point P s])) ->
  derivable Sigma (j_tm (F++Gamma) (ordinary_open_morphism_section P s C seed) C).
Proof.
  intros checked fragment source_ctx model P F Ct natural seed_t.
  set (k := length F).
  set (W := wk_sg k P).
  set (sw := wks k s).
  set (Fw := morphism_frame W sw).
  pose proof (type_context _ _ _ Ct) as frame.
  pose proof (morphism_frame_width P s) as size.
  fold F k in size.
  destruct (operation_frame_generic_arguments Sigma Gamma d es s checked fragment model frame)
    as [Wctx [Wmodel _]].
  cbv zeta in Wctx,Wmodel. fold P F in Wctx,Wmodel. rewrite <- size in Wctx,Wmodel. fold W sw F in Wctx,Wmodel.
  assert (Wshape : Sg d (entries W) = W) by (unfold W,P; reflexivity).
  assert (Wfragment : operation_entries (entries W)) by now apply operation_entries_weaken.
  destruct (operation_morphism_contraction_formation Sigma (F++Gamma) d (entries W) sw
    checked Wfragment Wctx Wmodel) as [contract [open_frame _]].
  rewrite Wshape in contract,open_frame. fold Fw in open_frame.
  destruct (operation_morphism_frame_weaken Sigma Gamma d es s k checked fragment source_ctx model)
    as [weakened_F weakened_point].
  cbv zeta in weakened_F,weakened_point. fold P W sw Fw F in weakened_F,weakened_point.
  pose proof (weaken_relative_context Sigma Gamma F (C::F) checked frame
    (ContractionReflexivityTyping.reflexivity_context_extend _ _ _ Ct)) as open_motive.
  cbn [sub_ctx length] in open_motive. fold k in open_motive.
  rewrite <- weakened_F in open_motive.
  set (Cw := sub_ty (up_sub k (shift_variables k)) C).
  fold Cw in open_motive.
  pose proof (TypedRenaming.context_head _ _ _ open_motive) as Cwt.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame seed_t) as weak_seed.
  fold k in weak_seed.
  assert (seed_w : derivable Sigma (j_tm (F++Gamma) (wk k seed) (Cw[^morphism_point W sw]))).
  { unfold Cw. rewrite weakened_point.
    pose proof (ConeSubstitution.subst_instantiated_type (shift_variables k) (morphism_point P s) C) as action.
    assert (psize : length (morphism_point P s) = k).
    { unfold morphism_point. rewrite length_app,one_mor_length.
      pose proof (arguments_length _ _ _ _ model) as width. rewrite sg_ctx_length in width.
      change (k = total entry_size es + total mor_size es) in size.
      change (total mor_size es + length s = k). lia. }
    rewrite psize in action. unfold wks. rewrite <- MorphismTelescopeFormation.shift_arguments_as_weaken.
    rewrite <- action. unfold wk_ty in weak_seed. rewrite ren_ty_as_sub in weak_seed. exact weak_seed. }
  fold k W Cw in natural.
  destruct (ordinary_morphism_contraction_rules Sigma (F++Gamma) W sw Cw (wk k seed)
    contract Cwt natural seed_w) as [_ apply_motive].
  pose proof (variables_of_weakened_telescope Sigma Gamma F [] frame) as variables.
  cbn [app length Nat.add] in variables. fold k in variables. rewrite <- weakened_F in variables.
  specialize (apply_motive _ variables). unfold Cw in apply_motive. rewrite weaken_open_type_generic in apply_motive.
  exact apply_motive.
Qed.

Theorem ordinary_open_fixed_cell_return_typed Sigma Gamma d es s g B x M seed :
  definitions_ok Sigma -> operation_entries es -> of_maps B ->
  derivable Sigma (j_ctx (sg_ctx es ++ Gamma)) ->
  derivable Sigma (j_args Gamma s (sg_ctx es)) ->
  let P := Sg d es in let F := morphism_frame P s in
  let C := ordinary_fixed_cell_return_motive P s g B x M in
  derivable Sigma (j_ty (F++Gamma) C) ->
  derivable Sigma (j_tm Gamma seed (C[^ morphism_point P s])) ->
  derivable Sigma (j_tm (F++Gamma) (ordinary_open_morphism_section P s C seed) C).
Proof.
  intros checked fragment based source_ctx model P F C Ct seed_t.
  apply (ordinary_open_morphism_section_typed Sigma Gamma d es s C seed
    checked fragment source_ctx model Ct); [|exact seed_t].
  set (k := length F).
  set (W := wk_sg k P).
  set (sw := wks k s).
  destruct (operation_morphism_frame_weaken Sigma Gamma d es s k checked fragment source_ctx model)
    as [weakened_F _].
  cbv zeta in weakened_F. fold P F W sw in weakened_F.
  assert (wlen : length (morphism_frame W sw) = k).
  { rewrite weakened_F, Substitution.sub_ctx_length. reflexivity. }
  pose proof (generic_cell_motive P s k g B x M wlen) as shape.
  cbv zeta in shape. fold W sw C F k in shape.
  change (displayed_natural W (sub_ty (up_sub k (shift_variables k)) C) no_families).
  rewrite shape.
  apply OrdinaryFixedCellReturn.ordinary_fixed_cell_return_natural.
  exact (Logic.proj1 (OrdinaryFixedCellReturn.based_renaming (Nat.add k) B based)).
Qed.

Definition ordinary_open_mover_return P s g d B x args c seed :=
  ordinary_open_morphism_section P s
    (ordinary_fixed_cell_return_motive P s g B x (DirectedIdentityMover.mover_apply g d args c)) seed.

Theorem ordinary_open_mover_return_typed Sigma Gamma d es s g rank B x args c seed :
  definitions_ok Sigma -> g <= 1 -> operation_entries es -> of_maps B ->
  derivable Sigma (j_ctx (sg_ctx es ++ Gamma)) ->
  derivable Sigma (j_args Gamma s (sg_ctx es)) ->
  let P := Sg d es in let F := morphism_frame P s in let point := morphism_point P s in
  derivable Sigma (j_ty Gamma B) -> side_holds (s_gap Eq g B) ->
  derivable Sigma (j_tm Gamma x B) ->
  let G := directed_mover g rank in
  derivable Sigma (j_sub (F++Gamma) args (mover_context G)) ->
  (mover_target G)[^args] = wk_ty (length F) B ->
  derivable Sigma (j_tm (F++Gamma) c ((mover_source G)[^args])) ->
  let M := DirectedIdentityMover.mover_apply g rank args c in
  let R := cell Eq g B (M[!point]) x in
  derivable Sigma (j_tm Gamma seed R) ->
  let r := ordinary_open_mover_return P s g rank B x args c seed in
  derivable Sigma (j_tm (F++Gamma) r (cell Eq g (wk_ty (length F) B) M (wk (length F) x))) /\
  derivable Sigma (j_tm Gamma (ordinary_mover_return_beta P s g rank B x args c seed)
    (eqT R (r[!point]) seed)).
Proof.
  intros checked gap fragment based source_ctx model P F point Bt bgap xt G st shape ct M R seed_t r.
  destruct (operation_morphism_contraction_formation Sigma Gamma d es s checked fragment source_ctx model)
    as [contract [frame _]]. fold P F in contract,frame.
  pose proof (directed_mover_instance_apply_typed Sigma (F++Gamma) g rank args c checked gap st ct) as open_M.
  cbv zeta in open_M. fold G M in open_M. rewrite shape in open_M.
  set (C := ordinary_fixed_cell_return_motive P s g B x M).
  assert (Ct : derivable Sigma (j_ty (F++Gamma) C)).
  { unfold C,ordinary_fixed_cell_return_motive. fold F. apply reflexivity_cell_formation.
    - exact (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma F B checked frame Bt).
    - exact open_M.
    - exact (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame xt).
    - unfold wk_ty. now apply RenamingInduction.rename_gap. }
  assert (point_width : length point = length F).
  { unfold point,F,morphism_point. rewrite morphism_frame_width,length_app,one_mor_length.
    pose proof (arguments_length _ _ _ _ model) as width. rewrite sg_ctx_length in width.
    unfold sg_size,sg_mor,P. cbn [entries dir_of]. lia. }
  assert (center : derivable Sigma (j_tm Gamma seed (C[^point]))).
  { unfold C. now rewrite OrdinaryFixedCellReturn.ordinary_fixed_cell_return_instance. }
  pose proof (ordinary_open_fixed_cell_return_typed Sigma Gamma d es s g B x M seed
    checked fragment based source_ctx model Ct center) as open_r.
  cbv zeta in open_r. fold P F C in open_r. split; [exact open_r|].
  unfold r,ordinary_open_mover_return. fold M C.
  rewrite ordinary_open_morphism_section_instance by exact point_width.
  destruct (ordinary_morphism_contraction_rules Sigma Gamma P s C seed contract Ct
    (OrdinaryFixedCellReturn.ordinary_fixed_cell_return_natural P s g B x M based) center) as [beta _].
  unfold C in beta. rewrite OrdinaryFixedCellReturn.ordinary_fixed_cell_return_instance in beta by exact point_width.
  exact beta.
Qed.
