(* The two repeated native fields of the positive absolute diagonal. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsolutePositiveDelta CarrierSourceFormation CompleteSubstitution ConeSubstitution ContractionReflexivity
  EqualityTelescopeFormation LiftRenaming MorphismSourceWeakening MorphismTelescopeFormation NamedScope
  OrdinaryLastLiftFormation OrdinaryMorphismFormation PartSourceArity PasteSubstitution ProductProjectionTyping RecordedSignatureFormation
  RecordedSignatureSyntax ReflexivityEquality RenamingSound ResidualFormation ResultTypeFormation
  RuleWidths SimultaneousWhiskArguments SimultaneousWhiskTyping SourceSubstitution StructuredSource
  StructureSourceSubstitution TermFormation TypedRenaming WhiskSubstitution.
Import ListNotations.

Definition diagonal_comparison_observation g k W X endpoints a b h :=
  let H := view (level_ty g k W X endpoints) in
  let left := pre (fst h) (snd h) (Cel H a) in
  let right := pre (fst h) (snd h) (Cel H b) in
  eqT (ty_of (hom_of left)) (term left) (term right).

Local Lemma absolute_native_pre_substitution f W u z :
  base_of (hom_of z) <> None ->
  sub_cel f (pre W u z) = pre (sub f W) (sub f u) (sub_cel f z).
Proof.
  destruct z. unfold pre. apply whisk_no_post_substitution.
Qed.

Local Lemma level_has_unary_base g k W X endpoints :
  base_of (view (level_ty g k W X endpoints)) = Some ([W],X).
Proof.
  rewrite AbsolutePositiveDelta.directed_level_hom.
  rewrite view_ty_of_base; reflexivity.
Qed.

Lemma diagonal_comparison_observation_substitution rho g k W X endpoints a b Y h :
  sub_ty rho (diagonal_comparison_observation g k W X endpoints a b (Y,h)) =
  diagonal_comparison_observation g k (sub rho W) (sub rho X)
    (fun j => (sub rho (fst (endpoints j)), sub rho (snd (endpoints j))))
    (sub rho a) (sub rho b) (sub rho Y,sub rho h).
Proof.
  unfold diagonal_comparison_observation at 1.
  set (H := view (level_ty g k W X endpoints)).
  set (L := pre Y h (Cel H a)).
  set (R := pre Y h (Cel H b)).
  rewrite subst_eqT, <- ty_of_substitution.
  change (eqT (ty_of (hom_of (sub_cel rho L))) (term (sub_cel rho L)) (term (sub_cel rho R)) =
    diagonal_comparison_observation g k (sub rho W) (sub rho X)
      (fun j => (sub rho (fst (endpoints j)), sub rho (snd (endpoints j))))
      (sub rho a) (sub rho b) (sub rho Y,sub rho h)).
  unfold L,R. rewrite !absolute_native_pre_substitution by (cbn [hom_of]; unfold H; rewrite level_has_unary_base; discriminate).
  assert (hom_action : sub_hom rho H =
    view (level_ty g k (sub rho W) (sub rho X)
      (fun j => (sub rho (fst (endpoints j)), sub rho (snd (endpoints j)))))).
  { unfold H. now rewrite <- view_substitution, AbsoluteParallelSyntax.level_type_substitution. }
  assert (cell_action : forall z, sub_cel rho (Cel H z) =
    Cel (view (level_ty g k (sub rho W) (sub rho X)
      (fun j => (sub rho (fst (endpoints j)), sub rho (snd (endpoints j)))))) (sub rho z)).
  { intro z. unfold sub_cel. cbn [hom_of term]. now rewrite hom_action. }
  rewrite !cell_action. reflexivity.
Qed.

Local Lemma level_view_unary g k W X endpoints :
  exists gap fs, gap <= g /\
    view (level_ty g k W X endpoints) = Hom (Some ([W],X)) gap fs /\
    level_ty g k W X endpoints = ty_of (Hom (Some ([W],X)) gap fs).
Proof.
  destruct k as [|k].
  - exists 0,[]. repeat split. lia.
  - set (fs := map (fun j => (To,fst (endpoints j),snd (endpoints j))) (seq 0 (S k))).
    exists g,fs. split; [lia|].
    rewrite AbsolutePositiveDelta.directed_level_hom. fold fs.
    split; [|reflexivity].
    apply positive_view_ty_of. unfold dim,fs. cbn [faces].
    rewrite length_map,length_seq. lia.
Qed.

Lemma diagonal_comparison_observation_formed Sigma Gamma g k W X endpoints a b Y h :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma Y star) ->
  derivable Sigma (j_tm Gamma h (maps [Y] W)) ->
  derivable Sigma (j_tm Gamma a (level_ty g k W X endpoints)) ->
  derivable Sigma (j_tm Gamma b (level_ty g k W X endpoints)) ->
  derivable Sigma (j_ty Gamma (diagonal_comparison_observation g k W X endpoints a b (Y,h))).
Proof.
  intros checked gap Yt ht atype bt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked atype)) as At.
  destruct (level_view_unary g k W X endpoints) as (g' & fs & bound & view_eq & shape).
  rewrite shape in At,atype,bt.
  assert (plugs : typed_input_plugs Sigma Gamma [W] [Some ([Y],h)]).
  { constructor; [now constructor|exact ht|constructor]. }
  assert (support : g' <= length [W]) by (cbn; lia).
  destruct (simultaneous_whisk_typed Sigma Gamma [W] X g' fs [Some ([Y],h)] a
    checked support plugs At atype) as [Al al].
  destruct (simultaneous_whisk_typed Sigma Gamma [W] X g' fs [Some ([Y],h)] b
    checked support plugs At bt) as [_ bl].
  cbv zeta in *.
  unfold diagonal_comparison_observation. rewrite view_eq.
  apply equality_type_formation_at_last_gap; try exact Al; try exact al.
  exact bl.
Qed.

Local Definition raw_diagonal_args g k C :=
  let x := match k with
    | 0 => Cel (Hom (Some ([C],C)) g []) (id_ob C)
    | S _ => ev g k C
    end in
  let prefix := match k with 0 => [C] | S _ => absolute_cell_prefix g k C end in
  [term (idc x);term (idc x);term x;term x] ++ prefix.

Local Lemma raw_diagonal_args_typed Sigma Gamma g k C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma (raw_diagonal_args g k C)
    (sg_ctx (entries (parallel_sg g (S (S k)) C)))).
Proof.
  exact (AbsolutePositiveDelta.raw_positive_delta_args Sigma Gamma g k C).
Qed.

Local Lemma raw_diagonal_args_last g k C :
  last (raw_diagonal_args g k C) (var 0) = cell_object g k C.
Proof.
  destruct k as [|k]; [reflexivity|].
  unfold raw_diagonal_args. cbn zeta.
  rewrite ConePartsSubstitution.last_app_nonempty.
  - pose proof (AbsolutePositiveDelta.gen_prefix_length g (S k) C) as width.
    replace (1+2*S k) with (S (2*S k)) in width by lia.
    rewrite <- (AbsolutePositiveDelta.nth_parallel_last _ _ width).
    transitivity (at_ (absolute_cell_prefix g (S k) C) (2*S k)).
    + unfold at_. apply nth_indep. lia.
    + rewrite AbsolutePositiveDelta.nth_cell_prefix by lia.
      now replace (2*S k-2*S k) with 0 by lia.
  - intro blank.
    pose proof (AbsolutePositiveDelta.gen_prefix_length g (S k) C) as width.
    rewrite blank in width. discriminate.
Qed.

Local Lemma raw_diagonal_action g k C :
  lft (parallel_sg g (S (S k)) C) (raw_diagonal_args g k C) 0 = delta g (S (S k)) C.
Proof.
  unfold delta. replace (S (S k)-2) with k by lia.
  destruct k as [|k]; [reflexivity|].
  unfold raw_diagonal_args. cbn zeta.
  rewrite AbsolutePositiveDelta.absolute_cell_prefix_ends.
  cbn [cell_object].
  cbn [rev]. rewrite rev_app_distr. cbn [rev app].
  repeat rewrite app_comm_cons. reflexivity.
Qed.

Local Lemma carrier_recorded_source later :
  operation_source (later ++ [carrier]) (var (total entry_size later)) (Some 1).
Proof.
  pose proof (recorded_carrier_operation_source later [] []) as source.
  cbv zeta in source. change (operation_source (later ++ [carrier]) (var (total entry_size later + 0)) (Some 1)) in source. now rewrite Nat.add_0_r in source.
Qed.

Local Lemma absolute_parallel_operation_entries g m C :
  operation_entries (entries (parallel_sg g m C)).
Proof.
  induction m as [|m IH]; [repeat constructor|].
  rewrite absolute_parallel_entries_step.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g m C) as (later & shape & width & fields).
  rewrite shape in IH |- *.
  destruct (absolute_parallel_first_base g m C) as [of_first base_first].
  destruct (absolute_parallel_second_base g m C) as [of_second base_second].
  set (first := field (absolute_parallel_first_ty g m C) [Some 1]).
  assert (before : operation_entries (first :: later ++ [carrier])).
  { unfold first. apply operation_field_at; try assumption.
    - rewrite base_first. change (operation_target (later ++ [carrier]) (wk (1+2*m) C)).
      replace (1+2*m) with (total entry_size (later ++ [carrier])).
      + apply operation_ambient_target.
      + rewrite CarrierSourceFormation.total_app. cbn [total entry_size]. lia.
    - rewrite base_first. constructor; [|constructor].
      replace (2*m) with (total entry_size later) by lia.
      apply carrier_recorded_source. }
  change (operation_entries (field (absolute_parallel_second_ty g m C) [Some 1] ::
    ((first :: later) ++ [carrier]))).
  apply operation_field_at; try assumption.
  - rewrite base_second. cbn [snd].
    replace (2+2*m) with (total entry_size ((first :: later) ++ [carrier])).
    + apply operation_ambient_target.
    + rewrite CarrierSourceFormation.total_app. cbn [first total entry_size]. lia.
  - rewrite base_second. constructor; [|constructor].
    replace (1+2*m) with (total entry_size (first :: later)) by (cbn [first total entry_size]; lia).
    apply carrier_recorded_source.
Qed.

Local Lemma diagonal_comparison_frame Sigma Gamma g n C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let P := parallel_sg g (S (S n)) C in let es := entries P in
  let σ := raw_diagonal_args g n C in
  let D := morphism_frame P σ in
  telescope_contracts Sigma Gamma (eMor P σ) D (morphism_point P σ) /\
  derivable Sigma (j_ctx (D ++ Gamma)) /\
  derivable Sigma (j_args Gamma (morphism_point P σ) D) /\
  derivable Sigma (j_args Gamma (lifts P σ (sg_mor P) ++ gens P) D).
Proof.
  intros checked gap Ct P es σ D.
  pose proof (raw_diagonal_args_typed Sigma Gamma g n C checked gap Ct) as source.
  pose proof (absolute_parallel_operation_entries g (S (S n)) C) as fragment.
  destruct (absolute_parallel_telescope_typed Sigma Gamma g (S (S n)) C checked gap Ct) as [formed _].
  pose proof (absolute_parallel_signature_formed Sigma Gamma g (S (S n)) C checked gap Ct) as signature.
  destruct (operation_morphism_contraction_formation Sigma Gamma Last es σ checked fragment formed source)
    as [contract [frame point]].
  destruct (lift_points_formation Sigma Gamma Last es σ checked signature source) as [target lift_t].
  destruct (operation_signature_scopes Sigma Gamma Last es checked fragment formed) as [place [scope ctx]].
  split; [exact contract|]. split; [exact frame|]. split; [exact point|].
  exact (morphism_frame_arguments Sigma Gamma Last es σ (gens P) (lifts P σ (sg_mor P))
    place scope ctx source target lift_t).
Qed.

Local Lemma absolute_parallel_mor_width g m C :
  sg_mor (parallel_sg g m C) = S (2*m).
Proof.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g m C) as (later & shape & width & fields).
  assert (same : total mor_size later = total entry_size later).
  { clear shape width. induction fields as [|e later tag fields IH]; [reflexivity|].
    destruct e; cbn in *; try contradiction; congruence. }
  unfold sg_mor. rewrite shape, CarrierSourceFormation.total_app, same, width.
  cbn [total mor_size]. lia.
Qed.

Local Lemma absolute_parallel_frame_carrier g m C σ :
  length σ = S (2*m) ->
  let P := parallel_sg g m C in
  let N := S (2*m) in
  nth_error (morphism_frame P σ) (2*m) =
    Some (maps [wk N (last σ (var 0))] (var (2*m))).
Proof.
  intros width P N.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g m C) as (later & shape & later_width & fields).
  unfold morphism_frame. fold P in shape.
  assert (size : sg_size P = N) by apply AbsoluteParallelTyping.parallel_size. rewrite size.
  assert (mor_width : sg_mor (wk_sg N P) = N).
  { change (total mor_size (entries (wk_sg N (Sg Last (entries P)))) = N).
    rewrite weakened_signature_mor_size.
    exact (absolute_parallel_mor_width g m C). }
  rewrite nth_error_app1 by (rewrite mor_ctx_length,mor_width; unfold N; lia).
  unfold mor_ctx. rewrite nth_error_map, mor_width.
  rewrite (CarrierSourceFormation.nth_error_reversed_sequence (2*m) _ 0) by (unfold N; lia).
  cbn [option_map].
  rewrite !StructuredSource.map_wk_zero, StructureSourceSubstitution.wk_sg_zero.
  assert (expanded : P = Sg Last (later ++ [carrier])) by exact (f_equal (Sg Last) shape).
  replace (entries (wk_sg N P)) with (entries (wk_sg N (Sg Last (later ++ [carrier])))) by now rewrite <- expanded.
  change (Some (mor_ty Last (entries (wk_sg N (Sg Last (later ++ [carrier])))) (total mor_size [])
    (wks N σ) (vs 0 N) (vs 0 0)
    (wks N (one_mor Last (entries P) σ))) =
    Some (maps [wk N (last σ (var 0))] (var (2*m)))).
  rewrite CarrierSourceFormation.weakened_carrier_type, later_width.
  unfold wks. rewrite (nth_indep _ _ (wk N (var 0))) by (rewrite length_map; lia).
  rewrite map_nth, (AbsolutePositiveDelta.nth_parallel_last _ _ width).
  unfold vs.
  rewrite map_nth, seq_nth by (unfold N; lia). reflexivity.
Qed.

Local Definition diagonal_prefix_action (prefix : option (tm * tm)) W U h :=
  match prefix with
  | None => (W,h)
  | Some (Y,s) => (Y,thenm Y W U s h)
  end.

Local Definition diagonal_prefix_sub rho (prefix : option (tm * tm)) :=
  option_map (fun p => (sub rho (fst p),sub rho (snd p))) prefix.

Local Definition diagonal_comparison_motive g m j C W prefix :=
  let N := S (2*m) in
  let endpoints i := let p := absolute_parallel_variables m i in (wk N (fst p),wk N (snd p)) in
  diagonal_comparison_observation g j (var (N+2*m)) (wk (N+N) C) endpoints
    (fst (endpoints j)) (snd (endpoints j))
    (diagonal_prefix_action (diagonal_prefix_sub (fun i => var ((N+N)+i)) prefix)
      (wk (N+N) W) (var (N+2*m)) (var (2*m))).

Local Lemma diagonal_comparison_motive_formed Sigma Gamma g m j C σ prefix :
  definitions_ok Sigma -> g <= 1 -> j < m -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma (last σ (var 0)) star) ->
  length σ = S (2*m) ->
  (match prefix with
   | None => True
   | Some (Y,s) => derivable Sigma (j_tm Gamma Y star) /\
     derivable Sigma (j_tm Gamma s (maps [Y] (last σ (var 0))))
   end) ->
  let P := parallel_sg g m C in
  let F := morphism_frame P σ ++ Gamma in
  derivable Sigma (j_ctx F) ->
  derivable Sigma (j_ty F (diagonal_comparison_motive g m j C (last σ (var 0)) prefix)).
Proof.
  intros checked gap inside Ct Wt width pre_t P F frame.
  set (N := S (2*m)).
  set (D := morphism_frame P σ).
  assert (mw : sg_mor (wk_sg (sg_size P) P) = N).
  { change (total mor_size (entries (wk_sg (sg_size P) (Sg Last (entries P)))) = N).
    rewrite weakened_signature_mor_size. apply absolute_parallel_mor_width. }
  assert (len : length D = N+N).
  { unfold D,morphism_frame. rewrite length_app,mor_ctx_length,sg_ctx_length.
    rewrite mw. f_equal. apply AbsoluteParallelTyping.parallel_size. }
  pose proof (weaken_typed_term_aligned Sigma Gamma D _ _ checked frame Wt) as movedW.
  rewrite len in movedW.
  assert (lookup : nth_error F (2*m) = Some (maps [wk N (last σ (var 0))] (var (2*m)))).
  { unfold F. rewrite nth_error_app1 by (fold D; rewrite len; unfold N; lia).
    exact (absolute_parallel_frame_carrier g m C σ width). }
  pose proof (variable_derivable Sigma F _ _ frame lookup) as h.
  change (derivable Sigma (j_tm F (var (2*m))
    (maps [wk N (wk N (last σ (var 0)))] (var (N+2*m))))) in h.
  rewrite wk_add in h.
  destruct (absolute_parallel_telescope_typed Sigma Gamma g m C checked gap Ct)
    as [_ [_ [_ at_level]]].
  destruct (at_level j inside) as [left right].
  set (E := mor_ctx (wk_sg (sg_size P) P) (wks (sg_size P) σ) (vs 0 (sg_size P))
    (wks (sg_size P) (one_mor Last (entries P) σ))).
  assert (lenE : length E = N).
  { unfold E. rewrite mor_ctx_length.
    exact mw. }
  assert (fr : derivable Sigma (j_ctx (E ++ (sg_ctx (entries P) ++ Gamma)))).
  { rewrite app_assoc. exact frame. }
  pose proof (weaken_typed_term_aligned Sigma _ E _ _ checked fr left) as left'.
  pose proof (weaken_typed_term_aligned Sigma _ E _ _ checked fr right) as right'.
  rewrite lenE in left',right'.
  unfold wk_ty in left',right'.
  rewrite !ren_ty_as_sub, !AbsoluteParallelSyntax.level_type_substitution in left',right'.
  change (1+2*m) with N in left',right'.
  rewrite <- !wk_as_sub in left',right'.
  rewrite !wk_add in left',right'.
  rewrite app_assoc in left',right'.
  unfold absolute_parallel_variables in left',right' |- *.
  unfold diagonal_comparison_motive. fold N. cbn zeta.
  destruct prefix as [[Y s]|]; cbn [diagonal_prefix_action diagonal_prefix_sub fst snd option_map].
  - destruct pre_t as [Yt st].
    pose proof (weaken_typed_term_aligned Sigma Gamma D _ _ checked frame Yt) as movedY.
    pose proof (weaken_typed_term_aligned Sigma Gamma D _ _ checked frame st) as moveds.
    rewrite len in movedY,moveds. unfold wk_ty in moveds.
    change (derivable Sigma (j_tm F (wk (N+N) s) (maps [wk (N+N) Y] (wk (N+N) (last σ (var 0)))))) in moveds.
    rewrite <- !wk_as_sub.
    eapply diagonal_comparison_observation_formed; try eassumption.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked h)) as Ht.
    apply maps_formation_iff in Ht as [_ [Ut _]].
    exact (thenm_typed _ _ _ _ _ _ _ movedY movedW Ut moveds h).
  - eapply diagonal_comparison_observation_formed; eassumption.
Qed.

Local Lemma diagonal_comparison_observation_boundary g j U C endpoints a b W h :
  let A := diagonal_comparison_observation g j U C endpoints a b (W,h) in
  of_maps A /\ base_type A = ([W],C).
Proof.
  cbv zeta. unfold diagonal_comparison_observation.
  destruct (level_view_unary g j U C endpoints) as (g' & fs & _ & -> & _).
  destruct (simultaneous_whisk_base [U] C g' fs [Some ([W],h)] a) as [maps_type base].
  cbn zeta in *.
  pose proof (eq_trans (map_type_base _ maps_type) (f_equal (@Some _) base)) as boundary. clear base. rename boundary into base.
  change (base_of (view (ty_of (hom_of (pre W h (Cel (Hom (Some ([U],C)) g' fs) a))))) =
    Some ([W],C)) in base.
  match goal with |- of_maps ?A /\ _ => set (B := A) end.
  assert (B_base : base_of (view B) = Some ([W],C)).
  { unfold B. rewrite eqT_base. exact base. }
  clear base. rename B_base into base.
  assert (based : of_maps B).
  { clearbody B. induction B; cbn [of_maps view base_of] in *; [discriminate|exact I|now apply IHB]. }
  split; [exact based|]. rewrite map_type_base in base by exact based.
  exact (f_equal (fun value => match value with Some pair => pair | None => ([],C) end) base).
Qed.

Local Lemma diagonal_comparison_motive_natural g m j C W prefix :
  displayed_natural (parallel_sg g m C) (diagonal_comparison_motive g m j C W prefix) no_families.
Proof.
  set (vis := dummies (sg_mor (parallel_sg g m C)) ++ entries (parallel_sg g m C)).
  assert (width : total entry_size vis = S (2*m)+S (2*m)).
  { unfold vis. rewrite CarrierSourceFormation.total_app,morphism_dummies_width,
      absolute_parallel_mor_width.
    change (S (2*m) + sg_size (parallel_sg g m C) = S (2*m)+S (2*m)).
    now rewrite AbsoluteParallelTyping.parallel_size. }
  destruct prefix as [[Y s]|]; unfold diagonal_comparison_motive;
    cbn [diagonal_prefix_action diagonal_prefix_sub fst snd option_map]; cbv zeta;
    lazymatch goal with
    | |- displayed_natural _ (diagonal_comparison_observation ?g ?j ?U ?C ?ep ?a ?b (?W,?h)) _ =>
      destruct (diagonal_comparison_observation_boundary g j U C ep a b W h) as [based base]
    end;
    apply displayed_maps; try exact based;
    rewrite base; cbn [fst snd]; fold vis.
  - rewrite width, <- wk_as_sub. constructor; [now exists Y|constructor].
  - apply cov_fixed,fixed_over. rewrite app_nil_r,width. now exists C.
  - rewrite width. constructor; [now exists W|constructor].
  - apply cov_fixed,fixed_over. rewrite app_nil_r,width. now exists C.
Qed.

Local Lemma at_shifted_suffix h τ i :
  at_ (h ++ τ) (length h+i) = at_ τ i.
Proof.
  unfold at_. rewrite length_app, app_nth2 by lia.
  replace (length h+i-length h) with i by lia.
  now replace (length h+i-(length h+length τ)) with (i-length τ) by lia.
Qed.

Local Lemma at_prefix_component h τ i :
  i < length h -> at_ (h ++ τ) i = nth i h (var 0).
Proof.
  intro inside. unfold at_. rewrite app_nth1 by exact inside.
  now apply nth_indep.
Qed.

Local Lemma diagonal_comparison_motive_instance g m j C W prefix h τ :
  length h = S (2*m) -> length τ = S (2*m) ->
  (diagonal_comparison_motive g m j C W prefix)[^ (h++τ)] =
  let endpoints i := (at_ τ (2*m-1-2*i),at_ τ (2*m-2-2*i)) in
  diagonal_comparison_observation g j (at_ τ (2*m)) C endpoints
    (fst (endpoints j)) (snd (endpoints j)) (diagonal_prefix_action prefix W (at_ τ (2*m)) (last h (var 0))).
Proof.
  intros width_h width_τ. cbv zeta.
  set (N := S (2*m)).
  assert (len : length (h++τ) = N+N) by now rewrite length_app,width_h,width_τ.
  assert (positions : forall i, sub (at_ (h++τ)) (wk N (var i)) = at_ τ i).
  { intro i. change (at_ (h++τ) (N+i) = at_ τ i).
    change (length h = N) in width_h.
    rewrite <- width_h. apply at_shifted_suffix. }
  assert (component : sub (at_ (h++τ)) (var (2*m)) = last h (var 0)).
  { change (at_ (h++τ) (2*m) = last h (var 0)).
    rewrite at_prefix_component by lia.
    apply AbsolutePositiveDelta.nth_parallel_last. exact width_h. }
  assert (levels :
    level_ty g j (at_ τ (2*m)) C
      (fun i => (sub (at_ (h++τ)) (wk N (var (2*m-1-2*i))),
                 sub (at_ (h++τ)) (wk N (var (2*m-2-2*i))))) =
    level_ty g j (at_ τ (2*m)) C
      (fun i => (at_ τ (2*m-1-2*i),at_ τ (2*m-2-2*i)))).
  { apply AbsoluteParallelSyntax.absolute_parallel_level_ext. intros i bound.
    now rewrite !positions. }
  unfold diagonal_comparison_motive. cbv zeta. fold N.
  destruct prefix as [[Y s]|]; cbn [diagonal_prefix_action diagonal_prefix_sub fst snd option_map];
    rewrite diagonal_comparison_observation_substitution.
  1: rewrite subst_thenm, <- (wk_as_sub (N+N) Y), <- (wk_as_sub (N+N) s).
  all: rewrite <- len, !SourceSubstitution.subst_args_cancel_wk.
  all: change (sub (at_ (h++τ)) (var (N+2*m))) with (sub (at_ (h++τ)) (wk N (var (2*m)))).
  all: unfold absolute_parallel_variables; cbn [fst snd].
  all: rewrite !positions,component; unfold diagonal_comparison_observation; now rewrite levels.
Qed.

Local Lemma raw_diagonal_width g n C :
  length (raw_diagonal_args g n C) = S (2*S (S n)).
Proof.
  destruct n as [|n]; [reflexivity|].
  unfold raw_diagonal_args. cbn beta iota zeta. rewrite length_app,AbsolutePositiveDelta.gen_prefix_length.
  cbn [length]. lia.
Qed.

Local Lemma raw_diagonal_repeat g n j C :
  j = n \/ j = S n ->
  let m := S (S n) in let σ := raw_diagonal_args g n C in
  at_ σ (2*m-1-2*j) = at_ σ (2*m-2-2*j).
Proof.
  intros [-> | ->]; cbv zeta;
    [replace (2*S (S n)-1-2*n) with 3 by lia;
     replace (2*S (S n)-2-2*n) with 2 by lia
    |replace (2*S (S n)-1-2*S n) with 1 by lia;
     replace (2*S (S n)-2-2*S n) with 0 by lia];
    destruct n; reflexivity.
Qed.

Local Definition diagonal_comparison_seed g n j C prefix :=
  let m := S (S n) in let P := parallel_sg g m C in let σ := raw_diagonal_args g n C in
  let W := cell_object g n C in
  let endpoints i := (at_ σ (2*m-1-2*i),at_ σ (2*m-2-2*i)) in
  let p := diagonal_prefix_action prefix W (at_ σ (2*m)) (last (one_mor Last (entries P) σ) (var 0)) in
  let R := pre (fst p) (snd p)
    (Cel (view (level_ty g j (at_ σ (2*m)) C endpoints)) (fst (endpoints j))) in
  reflT (ty_of (hom_of R)) (term R).

Definition absolute_positive_diagonal_with_prefix g n j C prefix :=
  let m := S (S n) in let P := parallel_sg g m C in let σ := raw_diagonal_args g n C in
  con (ordinary_motive (eMor P σ)) (diagonal_comparison_motive g m j C (cell_object g n C) prefix)
    (diagonal_comparison_seed g n j C prefix) (lifts P σ (sg_mor P) ++ gens P).

Definition absolute_positive_diagonal_with_prefix_type g n j C prefix :=
  let m := S (S n) in let W := cell_object g n C in
  diagonal_comparison_observation g j (absolute_parallel_apex g m C) C
    (fun i => (absolute_parallel_left g m C i,absolute_parallel_right g m C i))
    (absolute_parallel_left g m C j) (absolute_parallel_right g m C j)
    (diagonal_prefix_action prefix W (absolute_parallel_apex g m C) (delta g m C)).

Definition absolute_positive_diagonal_comparison g n j C :=
  absolute_positive_diagonal_with_prefix g n j C None.

Definition absolute_positive_diagonal_comparison_type g n j C :=
  absolute_positive_diagonal_with_prefix_type g n j C None.

Local Lemma diagonal_lifts_apex P σ :
  0 < sg_mor P ->
  last (lifts P σ (sg_mor P)) (var 0) = lft P σ 0.
Proof.
  intro positive. set (k := sg_mor P).
  assert (len : length (lifts P σ k) = S (k-1)).
  { rewrite LiftRenaming.lifts_length. lia. }
  rewrite <- (AbsolutePositiveDelta.nth_parallel_last _ _ len).
  unfold lifts. rewrite (nth_indep _ _ (lft P σ 0)) by (rewrite length_map,length_rev,length_seq; lia).
  rewrite map_nth,rev_nth by (rewrite length_seq; lia).
  rewrite length_seq,seq_nth by lia. f_equal; lia.
Qed.

Local Lemma reflexive_observation_from_type Sigma Gamma H x :
  derivable Sigma (j_ty Gamma (eq_ H x x)) ->
  derivable Sigma (j_tm Gamma (refl H x) (eq_ H x x)).
Proof.
  intro formed.
  assert (normal : refl_at (gap_of H) (ty_of H) x = refl H x).
  { destruct H as [[[Xs Z]|] g [|f fs]]; try reflexivity;
      unfold refl_at; rewrite positive_view_ty_of by (cbn [dim faces length]; lia); reflexivity. }
  rewrite <- normal.
  exact (refl_at_typed Sigma Gamma (gap_of H) (ty_of H) x x formed).
Qed.

Theorem absolute_positive_diagonal_with_prefix_typed Sigma Gamma g n j C prefix :
  definitions_ok Sigma -> g <= 1 -> (j = n \/ j = S n) ->
  derivable Sigma (j_tm Gamma C star) ->
  (match prefix with
   | None => True
   | Some (Y,s) => derivable Sigma (j_tm Gamma Y star) /\
     derivable Sigma (j_tm Gamma s (maps [Y] (cell_object g n C)))
   end) ->
  derivable Sigma (j_tm Gamma (absolute_positive_diagonal_with_prefix g n j C prefix)
    (absolute_positive_diagonal_with_prefix_type g n j C prefix)).
Proof.
  intros checked gap selected Ct pt.
  set (m := S (S n)).
  set (P := parallel_sg g m C).
  set (σ := raw_diagonal_args g n C).
  set (W := cell_object g n C).
  set (N := S (2*m)).
  set (B := diagonal_comparison_motive g m j C W prefix).
  assert (width : length σ = N) by apply raw_diagonal_width.
  assert (sgwidth : sg_size P = N) by apply AbsoluteParallelTyping.parallel_size.
  assert (mwidth : sg_mor P = N) by apply absolute_parallel_mor_width.
  assert (inside : j < m) by (unfold m; lia).
  destruct (diagonal_comparison_frame Sigma Gamma g n C checked gap Ct) as [contract [frame [point args]]].
  pose proof (absolute_positive_delta_typed Sigma Gamma g n C checked gap Ct) as dt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked dt)) as maps_t.
  apply maps_formation_iff in maps_t as [_ [_ sources]].
  pose proof (Forall_inv sources) as Wt.
  pose proof (raw_diagonal_args_last g n C) as source_apex.
  fold σ W in source_apex.
  pose proof (diagonal_comparison_motive_formed Sigma Gamma g m j C σ prefix
    checked gap inside Ct ltac:(rewrite source_apex; exact Wt) width
    ltac:(rewrite source_apex; exact pt) frame) as motive.
  rewrite source_apex in motive. fold P B in motive.
  pose proof (substitute_relative_type Sigma Gamma _ _ _ checked point motive) as at_point.
  assert (ones_width : length (one_mor Last (entries P) σ) = N).
  { rewrite one_mor_length. exact mwidth. }
  assert (point_type : B[^ morphism_point P σ] =
    let ep i := (at_ σ (2*m-1-2*i),at_ σ (2*m-2-2*i)) in
    diagonal_comparison_observation g j (at_ σ (2*m)) C ep (fst (ep j)) (fst (ep j))
      (diagonal_prefix_action prefix W (at_ σ (2*m)) (last (one_mor Last (entries P) σ) (var 0)))).
  { unfold B,morphism_point. change (dir_of P) with Last.
    rewrite diagonal_comparison_motive_instance by assumption.
    cbn [fst snd]. pose proof (raw_diagonal_repeat g n j C selected) as same. cbv zeta in same. fold m σ in same. now rewrite <- same. }
  change (derivable Sigma (j_ty Gamma (B[^ morphism_point P σ]))) in at_point.
  rewrite point_type in at_point.
  assert (seed : derivable Sigma (j_tm Gamma (diagonal_comparison_seed g n j C prefix) (B[^ morphism_point P σ]))).
  { rewrite point_type. unfold diagonal_comparison_seed, diagonal_comparison_observation in *.
    cbn beta iota zeta in *.
    unfold reflT, eqT in *. now apply reflexive_observation_from_type. }
  destruct (ordinary_morphism_contraction_rules Sigma Gamma P σ B _
    contract motive (diagonal_comparison_motive_natural g m j C W prefix) seed) as [_ typed].
  specialize (typed _ args).
  unfold absolute_positive_diagonal_with_prefix. fold m P σ W B.
  unfold absolute_positive_diagonal_with_prefix_type. fold m P W.
  assert (lifts_width : length (lifts P σ (sg_mor P)) = N).
  { now rewrite LiftRenaming.lifts_length. }
  assert (gens_width : length (gens P) = N).
  { unfold gens. now rewrite length_map,length_rev,length_seq. }
  unfold B in typed. rewrite diagonal_comparison_motive_instance in typed by assumption.
  fold m P σ in typed. rewrite (diagonal_lifts_apex P σ) in typed by (rewrite mwidth; unfold N; lia).
  assert (delta_eq : lft P σ 0 = delta g m C) by apply raw_diagonal_action. rewrite delta_eq in typed.
  assert (apex : at_ (gens P) (2*m) = absolute_parallel_apex g m C).
  { rewrite AbsoluteParallelTyping.nth_gens by lia. rewrite sgwidth.
    replace (N-1-2*m) with 0 by (unfold N; lia). reflexivity. }
  rewrite apex in typed.
  assert (left : forall i, i < m -> at_ (gens P) (2*m-1-2*i) = absolute_parallel_left g m C i).
  { intros i bound. rewrite AbsoluteParallelTyping.nth_gens by lia. rewrite sgwidth.
    replace (N-1-(2*m-1-2*i)) with (2*i+1) by (unfold N; lia). reflexivity. }
  assert (right : forall i, i < m -> at_ (gens P) (2*m-2-2*i) = absolute_parallel_right g m C i).
  { intros i bound. rewrite AbsoluteParallelTyping.nth_gens by lia. rewrite sgwidth.
    replace (N-1-(2*m-2-2*i)) with (2*i+2) by (unfold N; lia). reflexivity. }
  cbn [fst snd] in typed. rewrite left,right in typed by exact inside.
  unfold diagonal_comparison_observation in *.
  assert (levels : level_ty g j (absolute_parallel_apex g m C) C
    (fun i => (at_ (gens P) (2*m-1-2*i),at_ (gens P) (2*m-2-2*i))) =
    level_ty g j (absolute_parallel_apex g m C) C
    (fun i => (absolute_parallel_left g m C i,absolute_parallel_right g m C i))).
  { apply AbsoluteParallelSyntax.absolute_parallel_level_ext. intros i bound. now rewrite left,right by lia. }
  now rewrite levels in typed.
Qed.

Theorem absolute_positive_diagonal_comparison_typed Sigma Gamma g n j C :
  definitions_ok Sigma -> g <= 1 -> (j = n \/ j = S n) ->
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma (absolute_positive_diagonal_comparison g n j C)
    (absolute_positive_diagonal_comparison_type g n j C)).
Proof.
  intros checked gap selected Ct.
  exact (absolute_positive_diagonal_with_prefix_typed Sigma Gamma g n j C None
    checked gap selected Ct I).
Qed.
