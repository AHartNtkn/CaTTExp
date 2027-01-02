(* Read the universal vertical cell in the ordinary degeneracy morphism frame. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsolutePositiveSectionComparison AbsolutePositiveDiagonalComparison
  OrdinaryMorphismFormation OrdinaryOpenMorphism RecordedSignatureSyntax PlanarPostcompositionTyping
  Presupposition ProductProjectionTyping ResidualFormation RelativeTruncationProjectedFields
  MorphismTelescopeFormation ResultTypeFormation RenamingSound RuleWidths SimultaneousWhiskTyping
  SimultaneousWhiskDiskResultShape SimultaneousWhiskDiskSyntax NamedScope ReflexivityEquality
  ReflexivityTemplate SimultaneousWhiskArguments TypedRenaming AbsoluteParallelTyping AbsoluteParallelSyntax
  AbsolutePositiveDelta ConeSubstitution ContractionReflexivity ContractionReflexivityTyping DirectedLevelPost
  DirectedIdentityTyping DirectedCellModel DirectedInverseProofTransport GenericTemplateInstantiation
  ArrowReflexivityComparison EqualityPathTransport PrefixedDirectedIdentity GroupoidEvaluation LiftRenaming
  PlacesAmbientSyntax RenamingSyntax SourceSubstitution Substitution VerticalCellPullback
  VerticalGroupoidDatum WhiskSubstitution StructureSourceSubstitution.
Import ListNotations.

Definition cell_width n := S (1 + 2*n).

Local Definition open_cell_slot n j :=
  var (cell_width n + (cell_width n - 1 - j)).

Local Definition open_cell_ends n j :=
  (open_cell_slot n (2*j+1), open_cell_slot n (2*j+2)).

Local Definition open_cell_in_degeneracy_frame g n C :=
  let width := cell_width n in
  Cel (directed_level_hom g n (open_cell_slot n 0) (wk (width+width) C)
    (open_cell_ends n)) (open_cell_slot n (2*n+1)).

Lemma native_cell_width g n C :
  sg_size (cell_sg g n C) = cell_width n.
Proof.
  unfold cell_width,sg_size. rewrite absolute_cell_entries.
  change (S (sg_size (parallel_sg g n C)) = S (1+2*n)).
  apply f_equal. apply AbsoluteParallelTyping.parallel_size.
Qed.

Local Lemma open_cell_substitution g n C h args :
  length h = cell_width n -> length args = cell_width n ->
  let tau := at_ args in
  sub_cel (at_ (h ++ args)) (open_cell_in_degeneracy_frame g n C) =
  Cel (directed_level_hom g n (tau (cell_width n - 1)) C
    (fun j => (tau (cell_width n - 1 - (2*j+1)), tau (cell_width n - 1 - (2*j+2)))))
    (tau (cell_width n - 1 - (2*n+1))).
Proof.
  intros h_width args_width tau.
  assert (slot : forall j, sub (at_ (h ++ args)) (open_cell_slot n j) =
    tau (cell_width n - 1 - j)).
  { intro j. unfold open_cell_slot.
    change (at_ (h ++ args) (cell_width n + (cell_width n - 1 - j)) =
      tau (cell_width n - 1 - j)).
    rewrite <- h_width at 1. apply AbsolutePositiveDiagonalComparison.at_shifted_suffix. }
  assert (base : sub (at_ (h ++ args)) (wk (cell_width n + cell_width n) C) = C).
  { replace (cell_width n + cell_width n) with (length (h ++ args))
      by now rewrite length_app, h_width, args_width.
    apply SourceSubstitution.subst_args_cancel_wk. }
  unfold open_cell_in_degeneracy_frame, sub_cel. cbv zeta.
  cbn [hom_of term]. rewrite slot. apply (f_equal2 Cel); [|reflexivity].
  unfold directed_level_hom, sub_hom.
  cbn [base_of gap_of faces option_map sub_args map].
  rewrite slot, base, Nat.sub_0_r, map_map.
  f_equal. apply map_ext. intro j. unfold open_cell_ends. cbn [fst snd].
  now rewrite !slot.
Qed.

Local Lemma open_cell_lift_readout g n C args :
  0 < n ->
  let P := cell_sg g n C in
  sub_cel (at_ (lifts P args (sg_mor P) ++ gens P)) (open_cell_in_degeneracy_frame g n C) =
    ev g n C.
Proof.
  intros positive P.
  assert (width : sg_size P = cell_width n) by apply native_cell_width.
  rewrite open_cell_substitution.
  - assert (read : forall j, j < cell_width n ->
      at_ (gens P) (cell_width n - 1 - j) = gen P j).
    { intros j inside.
      rewrite AbsoluteParallelTyping.nth_gens by (rewrite width; unfold cell_width; lia).
      rewrite width. f_equal. lia. }
    rewrite read by (unfold cell_width; lia).
    pose proof (read 0 ltac:(unfold cell_width; lia)) as apex.
    rewrite Nat.sub_0_r in apex. rewrite apex.
    destruct n as [|n]; [lia|].
    destruct (ev g (S n) C) as [K z] eqn:raw.
    pose proof (VerticalGroupoidDatum.vertical_ev_shape g n C) as shape.
    rewrite raw in shape. cbn [hom_of] in shape.
    assert (top : z = gen P (2 * S n + 1)).
    { symmetry. exact (f_equal term raw). }
    rewrite top,shape. f_equal.
    unfold directed_level_hom.
    f_equal. apply map_ext_in. intros j inside.
    apply in_seq in inside. rewrite !read by (unfold cell_width; lia).
    reflexivity.
  - unfold P. rewrite LiftRenaming.lifts_length.
    apply AbsolutePositiveSectionComparison.absolute_cell_mor_width.
  - unfold gens. now rewrite length_map,length_rev,length_seq,width.
Qed.

Local Lemma positive_degeneracy_point_readout g k C h :
  length h = cell_width (S (S k)) ->
  let a := cell_degeneracy_args g (S k) C in
  sub_cel (at_ (h ++ a)) (open_cell_in_degeneracy_frame g (S (S k)) C) =
    idc (ev g (S k) C).
Proof.
  intros width a.
  set (x := ev g (S k) C).
  set (args := absolute_cell_prefix g (S k) C).
  set (prefix := [term (idc x);term x;term x]).
  assert (a_shape : a = prefix ++ args) by reflexivity.
  assert (slot : forall j, j < 1 + 2 * S k ->
    at_ a (cell_width (S (S k)) - 1 - j) = gen (cell_sg g (S k) C) j).
  { intros j bound. rewrite a_shape.
    replace (cell_width (S (S k)) - 1 - j) with (length prefix + (2*S k-j))
      by (unfold cell_width,prefix; cbn [length]; lia).
    rewrite AbsolutePositiveDiagonalComparison.at_shifted_suffix.
    unfold args.
    rewrite AbsolutePositiveDelta.nth_cell_prefix by lia.
    f_equal. lia. }
  rewrite open_cell_substitution by (exact width ||
    (rewrite a_shape,length_app; unfold args,prefix,cell_width;
     rewrite AbsolutePositiveDelta.gen_prefix_length; cbn [length]; lia)).
  pose proof (slot 0 ltac:(lia)) as apex.
  rewrite Nat.sub_0_r in apex. rewrite apex.
  unfold idc at 1. cbn [hom_of term].
  change (hom_of x) with (hom_of (ev g (S k) C)).
  rewrite VerticalGroupoidDatum.vertical_ev_shape.
  rewrite DirectedLevelPost.directed_level_hom_snoc.
  apply (f_equal2 Cel).
  - replace (cell_width (S (S k)) - 1 - (2*S k+1)) with 2 by (unfold cell_width; lia).
    replace (cell_width (S (S k)) - 1 - (2*S k+2)) with 1 by (unfold cell_width; lia).
    assert (left : at_ a 2 = term x) by reflexivity.
    assert (right : at_ a 1 = term x) by reflexivity.
    cbn [fst snd]. rewrite left,right. f_equal.
    unfold directed_level_hom. f_equal.
    apply map_ext_in. intros j inside. apply in_seq in inside.
    rewrite !slot by lia. reflexivity.
  - replace (cell_width (S (S k)) - 1 - (2*S (S k)+1)) with 0 by (unfold cell_width; lia).
    rewrite <- VerticalGroupoidDatum.vertical_ev_shape.
    reflexivity.
Qed.

Local Definition open_degeneracy_prefix g k C W q :=
  let n := S k in let m := cell_width n in
  thenm (wk (m+m) W) (wk (m+m) (cell_object g k C)) (open_cell_slot n 0)
    (wk (m+m) q) (var (m-1)).

Definition open_vertical_degeneracy_cell g k C W q :=
  let m := cell_width (S k) in
  pre (wk (m+m) W) (open_degeneracy_prefix g k C W q)
    (open_cell_in_degeneracy_frame g (S k) C).

Local Lemma open_vertical_degeneracy_substitution g k C W q h args :
  let m := cell_width (S k) in
  length h = m -> length args = m ->
  sub_cel (at_ (h ++ args)) (open_vertical_degeneracy_cell g k C W q) =
  pre W (thenm W (cell_object g k C) (at_ args (m-1)) q (last h (var 0)))
    (sub_cel (at_ (h ++ args)) (open_cell_in_degeneracy_frame g (S k) C)).
Proof.
  intros m h_width args_width.
  assert (drop : forall t, sub (at_ (h ++ args)) (wk (m+m) t) = t).
  { intro t. replace (m+m) with (length (h++args))
      by now rewrite length_app,h_width,args_width.
    apply SourceSubstitution.subst_args_cancel_wk. }
  assert (apex : sub (at_ (h ++ args)) (open_cell_slot (S k) 0) = at_ args (m-1)).
  { unfold open_cell_slot. fold m. rewrite Nat.sub_0_r.
    change (at_ (h ++ args) (m + (m - 1)) = at_ args (m-1)).
    rewrite <- h_width at 1. apply AbsolutePositiveDiagonalComparison.at_shifted_suffix. }
  assert (component : at_ (h ++ args) (m-1) = last h (var 0)).
  { assert (positive : 0 < m) by (unfold m,cell_width; lia).
    rewrite AbsolutePositiveDiagonalComparison.at_prefix_component by lia.
    now apply AbsolutePositiveDelta.nth_parallel_last; lia. }
  unfold open_vertical_degeneracy_cell at 1.
  cbv zeta. fold m. unfold pre.
  unfold open_cell_in_degeneracy_frame. cbv zeta.
  rewrite WhiskSubstitution.whisk_no_post_substitution by discriminate.
  unfold open_degeneracy_prefix. cbv zeta. fold m.
  cbn [sub_plugs map option_map sub_args].
  rewrite StructureSourceSubstitution.subst_thenm, !drop, apex.
  change (sub (at_ (h ++ args)) (var (m-1))) with (at_ (h ++ args) (m-1)).
  now rewrite component.
Qed.

Lemma degeneracy_args_width g k C :
  length (cell_degeneracy_args g k C) = cell_width (S k).
Proof.
  destruct k; [reflexivity|].
  unfold cell_degeneracy_args,cell_width. cbn [length].
  rewrite AbsolutePositiveDelta.gen_prefix_length. lia.
Qed.

Local Lemma degeneracy_lift_width g k C :
  let P := cell_sg g (S k) C in
  length (lifts P (cell_degeneracy_args g k C) (sg_mor P)) = cell_width (S k).
Proof.
  intro P. rewrite LiftRenaming.lifts_length.
  apply AbsolutePositiveSectionComparison.absolute_cell_mor_width.
Qed.

Lemma open_vertical_degeneracy_lift g k C W q :
  let P := cell_sg g (S k) C in let a := cell_degeneracy_args g k C in
  sub_cel (at_ (lifts P a (sg_mor P) ++ gens P)) (open_vertical_degeneracy_cell g k C W q) =
  restricted_evaluation g k C W
    (thenm W (cell_object g k C) (cell_object g (S k) C) q (cell_degeneracy_map g k C)).
Proof.
  intros P a.
  assert (width : sg_size P = cell_width (S k)) by apply native_cell_width.
  rewrite open_vertical_degeneracy_substitution by
    (apply degeneracy_lift_width || (unfold gens; now rewrite length_map,length_rev,length_seq,width)).
  pose proof (open_cell_lift_readout g (S k) C a ltac:(lia)) as value.
  cbv zeta in value. fold P in value. rewrite value.
  rewrite AbsoluteParallelTyping.nth_gens by (rewrite width; unfold cell_width; lia).
  rewrite width,Nat.sub_diag.
  assert (carrier : last (lifts P a (sg_mor P)) (var 0) = cell_degeneracy_map g k C).
  { pose proof (AbsolutePositiveSectionComparison.absolute_cell_mor_width g (S k) C) as mor.
    fold P in mor. rewrite mor. unfold lifts.
    change (last (map (lft P a) (rev (seq 1 (1+2*S k)) ++ [0])) (var 0) =
      cell_degeneracy_map g k C).
    rewrite map_app. change (last (map (lft P a) (rev (seq 1 (1+2*S k))) ++ [lft P a 0])
      (var 0) = cell_degeneracy_map g k C).
    rewrite last_last. reflexivity. }
  now rewrite carrier.
Qed.

Definition degeneracy_seed g k C :=
  match k with
  | 0 => Cel (Hom (Some ([C],C)) g []) (id_ob C)
  | S _ => ev g k C
  end.

Lemma open_vertical_degeneracy_point g k C W q :
  let P := cell_sg g (S k) C in let a := cell_degeneracy_args g k C in
  let U := cell_object g k C in
  sub_cel (at_ (morphism_point P a)) (open_vertical_degeneracy_cell g k C W q) =
  pre W (thenm W U U q (id_ob U)) (idc (degeneracy_seed g k C)).
Proof.
  intros P a U.
  set (h := one_mor Last (entries P) a).
  change (morphism_point P a) with (h ++ a).
  assert (width : length a = cell_width (S k)) by apply degeneracy_args_width.
  assert (h_width : length h = cell_width (S k)).
  { unfold h. rewrite one_mor_length.
    apply AbsolutePositiveSectionComparison.absolute_cell_mor_width. }
  rewrite open_vertical_degeneracy_substitution by assumption.
  assert (apex : at_ a (cell_width (S k)-1) = U).
  { unfold at_. rewrite (nth_indep _ _ (var 0)) by (rewrite width; unfold cell_width; lia).
    rewrite AbsolutePositiveDelta.nth_parallel_last by (rewrite width; unfold cell_width; lia).
    exact (cell_degeneracy_args_apex g k C). }
  rewrite apex.
  assert (component : last h (var 0) = id_ob U).
  { unfold h,P,a. rewrite AbsolutePositiveSectionComparison.absolute_cell_identity_carrier by exact width.
    now rewrite cell_degeneracy_args_apex. }
  rewrite component.
  assert (pointed : sub_cel (at_ (h ++ a)) (open_cell_in_degeneracy_frame g (S k) C) =
    idc (degeneracy_seed g k C)).
  { destruct k as [|k].
    - rewrite open_cell_substitution by assumption.
      reflexivity.
    - exact (positive_degeneracy_point_readout g k C h h_width). }
  now rewrite pointed.
Qed.

Local Lemma open_cell_level_type g n C :
  let m := cell_width n in
  ty_of (hom_of (open_cell_in_degeneracy_frame g n C)) =
  wk_ty (S m) (absolute_parallel_first_ty g n C).
Proof.
  intro m.
  change (ty_of (directed_level_hom g n (open_cell_slot n 0) (wk (m+m) C)
    (open_cell_ends n)) = wk_ty (S m) (absolute_parallel_first_ty g n C)).
  unfold directed_level_hom. rewrite <- AbsolutePositiveDelta.directed_level_hom.
  rewrite absolute_parallel_first_level.
  unfold wk_ty. rewrite ren_ty_as_sub, AbsoluteParallelSyntax.level_type_substitution.
  assert (apex : open_cell_slot n 0 = sub (fun j => var (S m + j)) (var (2*n))).
  { unfold open_cell_slot,m,cell_width. cbn [sub tr_tm]. f_equal. lia. }
  assert (base : wk (m+m) C = sub (fun j => var (S m+j)) (wk (1+2*n) C)).
  { rewrite <- (wk_as_sub (S m)), wk_add.
    unfold m,cell_width. f_equal. lia. }
  rewrite apex,base. clear apex base.
  generalize (sub (fun j => var (S m + j)) (var (2*n))) as U.
  generalize (sub (fun j => var (S m + j)) (wk (1+2*n) C)) as X.
  intros X U.
  assert (coordinate : forall j, j < n ->
    open_cell_ends n j =
    (sub (fun i => var (S m+i)) (fst (absolute_parallel_variables n j)),
     sub (fun i => var (S m+i)) (snd (absolute_parallel_variables n j)))).
  { intros j inside. unfold open_cell_ends,open_cell_slot,absolute_parallel_variables,m,cell_width.
    cbn [fst snd sub tr_tm]. f_equal; f_equal; lia. }
  rewrite !AbsolutePositiveDelta.directed_level_hom.
  unfold directed_level_hom. f_equal. f_equal.
  apply map_ext_in. intros j inside. apply in_seq in inside.
  now rewrite coordinate by lia.
Qed.

Lemma open_vertical_degeneracy_typed Sigma Gamma g k C W q :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma q (maps [W] (cell_object g k C))) ->
  let n := S k in let m := cell_width n in
  let P := cell_sg g n C in let a := cell_degeneracy_args g k C in
  let F := morphism_frame P a in let D := F++Gamma in
  derivable Sigma (j_ctx D) ->
  let c := open_vertical_degeneracy_cell g k C W q in
  derivable Sigma (j_tm D (term c) (ty_of (hom_of c))).
Proof.
  intros checked gap Ct Wt qt n m P a F D context c.
  set (U := open_cell_slot n 0).
  set (W' := wk (m+m) W). set (C' := wk (m+m) C).
  assert (P_width : sg_size P = m) by apply native_cell_width.
  assert (mor_width : sg_mor P = m) by apply AbsolutePositiveSectionComparison.absolute_cell_mor_width.
  assert (F_width : length F = m+m).
  { unfold F. now rewrite morphism_frame_width,P_width,mor_width. }
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked context Wt) as Wt'.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked context qt) as qt'.
  rewrite F_width in Wt',qt'. fold D W' in Wt',qt'.
  set (Q := maps [wk m (cell_object g k C)] (var (m-1))).
  assert (lookup_q : nth_error D (m-1) = Some Q).
  { unfold D. rewrite nth_error_app1 by (rewrite F_width; unfold m,cell_width; lia).
    pose proof (AbsolutePositiveSectionComparison.cell_tail_frame_lookup g n C a
      (degeneracy_args_width g k C)) as lookup.
    cbv zeta in lookup. fold P F in lookup. unfold a in lookup.
    rewrite cell_degeneracy_args_apex in lookup.
    replace (m-1) with (1+2*n) by (unfold m,cell_width; lia).
    exact lookup. }
  pose proof (variable_derivable Sigma D _ Q context lookup_q) as ht.
  assert (add : S (m-1) = m) by (unfold m,cell_width; lia).
  rewrite add in ht.
  change (derivable Sigma (j_tm D (var (m-1))
    (maps [wk m (wk m (cell_object g k C))] (var (m+(m-1)))))) in ht.
  rewrite wk_add in ht.
  assert (apex : var (m+(m-1)) = U).
  { unfold U,open_cell_slot. fold m. now rewrite Nat.sub_0_r. }
  rewrite apex in ht.
  pose proof (Logic.proj2 (term_presupposition Sigma D _ _ checked ht)) as h_type.
  apply maps_formation_iff in h_type as [_ [Ut domain]].
  assert (prefix : derivable Sigma
    (j_tm D (open_degeneracy_prefix g k C W q) (maps [W'] U))).
  { unfold open_degeneracy_prefix. cbv zeta. fold n m W' U.
    exact (planar_postcomposition_typed Sigma D [W'] (wk (m+m) (cell_object g k C)) U
      (wk (m+m) q) (var (m-1)) checked (Forall_cons _ Wt' (Forall_nil _))
      (Forall_inv domain) Ut qt' ht). }
  assert (lookup_top : nth_error D m = Some (absolute_parallel_first_ty g n C)).
  { unfold D. rewrite nth_error_app1 by (rewrite F_width; unfold m,cell_width; lia).
    unfold F,morphism_frame. cbv zeta.
    set (before := mor_ctx _ _ _ _).
    assert (before_width : length before = m).
    { unfold F,morphism_frame in F_width. cbv zeta in F_width. fold before P in F_width.
      rewrite length_app,sg_ctx_length in F_width.
      change (length before + sg_size P = m+m) in F_width.
      rewrite P_width in F_width. lia. }
    rewrite nth_error_app2 by lia. rewrite before_width,Nat.sub_diag.
    unfold P. rewrite absolute_cell_entries. reflexivity. }
  pose proof (variable_derivable Sigma D m _ context lookup_top) as top.
  pose proof (open_cell_level_type g n C) as top_shape.
  cbv zeta in top_shape. fold m in top_shape. rewrite <- top_shape in top.
  assert (slot : open_cell_slot n (2*n+1) = var m).
  { unfold open_cell_slot,m,cell_width. f_equal. lia. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked top)) as H_type.
  set (fs := faces (hom_of (open_cell_in_degeneracy_frame g n C))).
  assert (H : hom_of (open_cell_in_degeneracy_frame g n C) = Hom (Some ([U],C')) g fs)
    by reflexivity.
  rewrite H in top,H_type.
  assert (plug : typed_input_plugs Sigma D [U] [Some ([W'],open_degeneracy_prefix g k C W q)])
    by (constructor; [now constructor|exact prefix|constructor]).
  unfold c,open_vertical_degeneracy_cell,pre. cbv zeta. fold n m W'.
  change (open_cell_in_degeneracy_frame g n C) with
    (Cel (hom_of (open_cell_in_degeneracy_frame g n C)) (open_cell_slot n (2*n+1))).
  rewrite H,slot.
  exact (Logic.proj2 (simultaneous_whisk_typed Sigma D [U] C' g fs _ (var m)
    checked gap plug H_type top)).
Qed.

Lemma unary_pre_directed_snoc W U C q g fs l r z :
  g <= 1 ->
  let H := Hom (Some ([U],C)) g fs in
  let ps := [Some ([W],q)] in
  let A := ty_of (whisk_result_hom ps H) in
  let x := term (pre W q (Cel H l)) in
  let y := term (pre W q (Cel H r)) in
  let c := pre W q (Cel (with_face H To l r) z) in
  A <> star /\
  hom_of c = view (cell To g A x y) /\
  ty_of (hom_of c) = cell To g A x y.
Proof.
  intros gap H ps A x y c.
  assert (result : hom_of c = whisk_result_hom ps (with_face H To l r)).
  { unfold c,pre. fold ps. unfold H,with_face. cbn [base_of gap_of faces].
    now rewrite whisk_disk_exact. }
  assert (typed : ty_of (hom_of c) = cell To g A x y).
  { unfold A,x,y,pre. fold ps. rewrite result,whisk_result_type_snoc.
    unfold H,ps. destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
  assert (positive : 0 < dim (hom_of c)).
  { rewrite result,SimultaneousWhiskDiskResultShape.whisk_result_hom_dimension.
    unfold dim,with_face. cbn [faces]. rewrite length_app. cbn [length]. lia. }
  assert (based : base_of (whisk_result_hom ps H) = Some ([W],C)) by reflexivity.
  split.
  - intro empty. apply (f_equal (fun A => base_of (view A))) in empty.
    unfold A in empty. rewrite NamedScope.view_ty_of_base,based in empty. discriminate.
  - split; [rewrite <- typed; symmetry; now apply positive_view_ty_of|exact typed].
Qed.

Lemma open_vertical_degeneracy_shape g k C W q :
  g <= 1 ->
  let n := S k in let m := cell_width n in
  let H := directed_level_hom g k (open_cell_slot n 0) (wk (m+m) C) (open_cell_ends n) in
  let p := open_degeneracy_prefix g k C W q in let W' := wk (m+m) W in
  let A := ty_of (whisk_result_hom [Some ([W'],p)] H) in
  let l := term (pre W' p (Cel H (fst (open_cell_ends n k)))) in
  let r := term (pre W' p (Cel H (snd (open_cell_ends n k)))) in
  let c := open_vertical_degeneracy_cell g k C W q in
  A <> star /\ c = Cel (view (cell To g A l r)) (term c) /\
  ty_of (hom_of c) = cell To g A l r.
Proof.
  intros gap n m H p W' A l r c.
  assert (input : open_cell_in_degeneracy_frame g n C =
    Cel (with_face H To (fst (open_cell_ends n k)) (snd (open_cell_ends n k)))
      (open_cell_slot n (2*n+1))).
  { unfold open_cell_in_degeneracy_frame,n. cbv zeta. fold m. rewrite DirectedLevelPost.directed_level_hom_snoc.
    reflexivity. }
  pose proof (unary_pre_directed_snoc W' (open_cell_slot n 0) (wk (m+m) C)
    p g (faces H) (fst (open_cell_ends n k)) (snd (open_cell_ends n k))
    (open_cell_slot n (2*n+1)) gap) as shape.
  cbv zeta in shape. fold H A l r in shape.
  assert (same : c = pre W' p (Cel (with_face H To (fst (open_cell_ends n k))
    (snd (open_cell_ends n k))) (open_cell_slot n (2*n+1)))).
  { unfold c,open_vertical_degeneracy_cell. cbv zeta. fold n m W' p. now rewrite input. }
  set (K := pre W' p (Cel (with_face H To (fst (open_cell_ends n k))
    (snd (open_cell_ends n k))) (open_cell_slot n (2*n+1)))).
  change (A <> star /\ hom_of K = view (cell To g A l r) /\
    ty_of (hom_of K) = cell To g A l r) in shape.
  fold K in same.
  rewrite <- same in shape.
  destruct shape as [nonstar [hom type]]. split; [exact nonstar|]. split; [|exact type].
  destruct c as [J t]. cbn [hom_of term] in hom |- *. now rewrite hom at 1.
Qed.

Lemma fixed_source_degeneracy_natural g k C W A :
  let m := cell_width (S k) in
  of_maps A -> base_type A = ([wk (m+m) W],wk (m+m) C) ->
  displayed_natural (cell_sg g (S k) C) A no_families.
Proof.
  intros m maps source.
  set (P := cell_sg g (S k) C).
  assert (pw : sg_size P = m) by apply native_cell_width.
  assert (mw : sg_mor P = m) by apply AbsolutePositiveSectionComparison.absolute_cell_mor_width.
  assert (width : total entry_size (dummies (sg_mor P) ++ entries P) = m+m).
  { rewrite total_entry_size_app, morphism_dummies_width.
    change (sg_mor P + sg_size P = m+m). now rewrite pw,mw. }
  apply displayed_maps; [exact maps| |].
  - rewrite source,width. change (Forall (over_ctx (m+m)) [wk (m+m) W]).
    constructor; [now exists W|constructor].
  - rewrite source. cbn [snd]. apply cov_fixed,fixed_over. rewrite app_nil_r,width.
    change (over_ctx (m+m) (wk (m+m) C)). now exists C.
Qed.

Lemma open_vertical_inverse_actions g k C W q rho e :
  g <= 1 ->
  let c := open_vertical_degeneracy_cell g k C W q in
  sub_ty rho (inverse1 g c) = inverse1 g (sub_cel rho c) /\
  sub_ty rho (inverse2 g c e) = inverse2 g (sub_cel rho c) (sub rho e).
Proof.
  intros gap c.
  pose proof (open_vertical_degeneracy_shape g k C W q gap) as shape.
  cbv zeta in shape. fold c in shape.
  destruct shape as [_ [raw _]].
  rewrite raw. apply directed_inverse_pair_substitution.
Qed.

Lemma open_vertical_inverse_bases g k C W q e :
  g <= 1 ->
  let m := cell_width (S k) in let c := open_vertical_degeneracy_cell g k C W q in
  (of_maps (inverse1 g c) /\ base_type (inverse1 g c) = ([wk (m+m) W],wk (m+m) C)) /\
  (of_maps (inverse2 g c e) /\ base_type (inverse2 g c e) = ([wk (m+m) W],wk (m+m) C)).
Proof.
  intros gap m c.
  pose proof (open_vertical_degeneracy_shape g k C W q gap) as shape.
  cbv zeta in shape. fold m c in shape.
  destruct shape as [_ [raw _]].
  set (H := directed_level_hom g k (open_cell_slot (S k) 0) (wk (m+m) C) (open_cell_ends (S k))).
  set (R := whisk_result_hom [Some ([wk (m+m) W],open_degeneracy_prefix g k C W q)] H).
  fold H R in raw. rewrite raw.
  match goal with |- context [inverse1 g (Cel (view (cell To g ?A ?l ?r)) ?t)] =>
    let shapes := fresh "inverse_types" in
    pose proof (directed_cell_inverse_shape g A l r t) as shapes;
    cbv zeta in shapes;
    destruct shapes as [first second];
    rewrite first,second
  end.
  assert (normal : ty_of (set_gap g (view (ty_of R))) = ty_of R).
  { destruct k as [|k]; [reflexivity|].
    assert (gap_R : gap_of R = g).
    { unfold R,H,directed_level_hom. destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
    rewrite <- gap_R at 1. now rewrite template_view_hom. }
  unfold eq_. rewrite reflexivity_type_add_face, normal.
  assert (based : R = Hom (Some ([wk (m+m) W],wk (m+m) C)) (gap_of R) (faces R))
    by reflexivity.
  pose proof (RelativeTruncationProjectedFields.unary_field_base
    (wk (m+m) W) (wk (m+m) C) (gap_of R) (faces R)) as fields.
  cbv zeta in fields. rewrite <- based in fields. exact (conj fields fields).
Qed.

Lemma open_source_degeneracy_natural g k C W A :
  let m := cell_width (S k) in let n := m+m in
  of_maps A -> base_type A = ([wk n W],wk n C) ->
  displayed_natural (wk_sg n (cell_sg g (S k) C))
    (sub_ty (up_sub n (shift_variables n)) A) no_families.
Proof.
  intros m n maps source.
  set (P := cell_sg g (S k) C). set (S := wk_sg n P).
  assert (pw : sg_size P = m) by apply native_cell_width.
  assert (mw : sg_mor P = m) by apply AbsolutePositiveSectionComparison.absolute_cell_mor_width.
  assert (sw : sg_size S = m).
  { unfold S. rewrite <- pw. destruct P as [d es]. unfold sg_size,wk_sg. apply total_tr, entry_size_tr. }
  assert (width : total entry_size (dummies (sg_mor S) ++ entries S) = n).
  { rewrite total_entry_size_app, morphism_dummies_width.
    change (sg_mor S + sg_size S = n).
    unfold S at 1. now rewrite RuleWidths.wk_signature_mor_length,mw,sw. }
  assert (lifted : forall t, sub (up_sub n (shift_variables n)) (wk n t) = wk n (wk n t)).
  { intro t. rewrite sub_wk_ambient. unfold shift_variables. now rewrite <- wk_as_sub. }
  apply displayed_maps; [now apply of_maps_substitution| |].
  - rewrite base_type_substitution,source by exact maps. cbn [fst map].
    unfold sub_args. cbn [map]. rewrite lifted,width. constructor; [now exists (wk n W)|constructor].
  - rewrite base_type_substitution,source by exact maps. cbn [snd].
    apply cov_fixed,fixed_over. rewrite app_nil_r,lifted,width. now exists (wk n C).
Qed.
