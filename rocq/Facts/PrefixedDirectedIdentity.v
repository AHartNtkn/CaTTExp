(* The unary whisk template at a reflexive directed boundary. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import CellChecks ConeSubstitution ContractionIdentity ContractionReflexivityTyping
  ContractionValueExistence ArrowTensorTemplateFree DirectedIdentityTyping DirectedMoverCoherence
  PlanarImageFunctor SimultaneousWhiskDiskDirectedCell DirectedUniqueValueComparison
  GenericTemplateInstantiation NamedScope ReflexivityEquality ReflexivityTemplate RenamingSyntax
  SimultaneousWhiskArguments SimultaneousWhiskDisk SimultaneousWhiskDiskSyntax SimultaneousWhiskDiskTyping
  ReflexivityDirected SimultaneousWhiskDiskEndpointValue SimultaneousWhiskDiskInstance SimultaneousWhiskTyping
  ResultTypeFormation Presupposition TypedRenaming SimultaneousWhiskDiskResultShape SimultaneousWhiskTemplate
  SourceSubstitution Substitution SubstitutionJudgment WhiskSubstitution NamedTermSubstitution
  InverseResidualSubstitution WhiskScope ArrowEndpointTyping AbsolutePositiveDiagonalComparison.
Import ListNotations.

Local Definition unary_plug (W q : tm) : plugs := [Some ([W],q)].

Local Definition identity_whisk_input ps H :=
  let n := length (whisk_disk_levels ps H) in
  sub_hom (fun j => var (n-j)) (whisk_disk_hom ps H).

Local Lemma identity_whisk_input_type ps U C g fs :
  let H := Hom (Some ([U],C)) g fs in
  ty_of (identity_whisk_input ps H) = wk_ty 1 (whisk_disk_type ps H).
Proof.
  intro H. unfold identity_whisk_input,whisk_disk_type.
  rewrite ty_of_substitution, <- reflexivity_lower_ambient by (exact (whisk_disk_type_scope [U] C g fs ps)).
  unfold lower_ty. rewrite ren_ty_as_sub. apply sub_ty_ext. intro j. f_equal. lia.
Qed.

Local Lemma identity_whisk_input_arguments Sigma Gamma W U C q g fs t :
  let ps := unary_plug W q in let H := Hom (Some ([U],C)) g fs in
  let s := t :: whisk_disk_arguments ps H in
  derivable Sigma (j_ty Gamma (ty_of H)) -> derivable Sigma (j_tm Gamma t (ty_of H)) ->
  typed_input_plugs Sigma Gamma [U] ps ->
  derivable Sigma (j_args Gamma s (whisk_disk_context ps H)) /\
  sub_hom (at_ s) (identity_whisk_input ps H) = H.
Proof.
  intros ps H s formed typed plugs.
  destruct (whisk_disk_arguments_typed Sigma Gamma [U] C g fs ps t formed typed plugs)
    as [args input].
  cbv zeta in args,input. fold H in args,input.
  split.
  - unfold s,whisk_disk_context. apply arguments_ext_iff. split; [exact args|].
    now rewrite input.
  - set (K := sub_hom (at_ s) (identity_whisk_input ps H)).
    assert (same : ty_of K = ty_of H).
    { unfold K. rewrite ty_of_substitution.
      pose proof (identity_whisk_input_type ps U C g fs) as readout.
      cbv zeta in readout. fold H in readout. rewrite readout.
      change ((wk_ty (length [t]) (whisk_disk_type ps H))[^ [t] ++ whisk_disk_arguments ps H] = ty_of H).
      now rewrite reflexivity_substitute_outer. }
    assert (gap : gap_of K = gap_of H) by reflexivity.
    rewrite <- (template_view_hom K). now rewrite same,gap,template_view_hom.
Qed.

Local Lemma identity_whisk_width W U C q g fs :
  length (whisk_disk_levels (unary_plug W q) (Hom (Some ([U],C)) g fs)) =
  4 + 2 * length fs.
Proof.
  unfold whisk_disk_levels. rewrite length_app, numbered_types_length.
  change (length (whisk_map_prefix 1 (unary_plug W q)) + 2 * length fs = 4 + 2 * length fs).
  reflexivity.
Qed.

Local Lemma identity_whisk_plug_slots W U C q g fs :
  let ps := unary_plug W q in let H := Hom (Some ([U],C)) g fs in
  let n := length (whisk_disk_levels ps H) in let D := whisk_disk_context ps H in
  nth_error D (n-2) = Some star /\
  nth_error D (n-3) = Some (maps [var 0] (var 2)).
Proof.
  induction fs as [|[[k x] y] fs IH] using rev_ind; [split; reflexivity|].
  cbv zeta in IH |- *. rewrite !identity_whisk_width in IH |- *.
  assert (width : 4 + 2 * length (fs ++ [(k,x,y)]) = 2 + (4 + 2 * length fs)).
  { rewrite length_app. cbn [length]. lia. }
  rewrite width. clear width.
  change (Hom (Some ([U],C)) g (fs ++ [(k,x,y)]))
    with (with_face (Hom (Some ([U],C)) g fs) k x y).
  rewrite whisk_disk_context_snoc.
  replace (2 + (4 + 2 * length fs) - 2) with (2 + (4 + 2 * length fs - 2)) by lia.
  replace (2 + (4 + 2 * length fs) - 3) with (2 + (4 + 2 * length fs - 3)) by lia.
  exact IH.
Qed.

Local Lemma identity_whisk_plug_arguments W U C q g fs t :
  let ps := unary_plug W q in let H := Hom (Some ([U],C)) g fs in
  let n := length (whisk_disk_levels ps H) in let s := t :: whisk_disk_arguments ps H in
  at_ s (n-2) = W /\ at_ s (n-3) = q.
Proof.
  intros ps H n s.
  assert (width : n = 4 + 2 * length fs) by apply identity_whisk_width.
  set (prefix := t :: rev (face_args H)).
  assert (layout : s = prefix ++ [q;W;C;U]).
  { unfold s,prefix,whisk_disk_arguments,ps,unary_plug.
    change (t :: rev ([U;C;W;q] ++ face_args H) = (t :: rev (face_args H)) ++ [q;W;C;U]).
    rewrite rev_app_distr. reflexivity. }
  assert (prefix_width : length prefix = 1 + 2 * length fs).
  { unfold prefix. cbn [length]. rewrite length_rev,ArrowEndpointTyping.endpoint_face_args_length.
    reflexivity. }
  rewrite layout.
  replace (n-2) with (length prefix+1) by lia.
  replace (n-3) with (length prefix+0) by lia.
  rewrite !AbsolutePositiveDiagonalComparison.at_shifted_suffix. now split.
Qed.

Local Lemma identity_whisk_generic_value W U C q g fs :
  let ps := unary_plug W q in let H := Hom (Some ([U],C)) g fs in
  let n := length (whisk_disk_levels ps H) in let D := whisk_disk_context ps H in
  let K := identity_whisk_input ps H in
  term (pre (var (n-2)) (var (n-3)) (Cel K (var 0))) =
  coh D (whisk_disk_result ps H) (vs 0 (S n)).
Proof.
  intros ps H n D K.
  set (qs := whisk_disk_generic_plugs ps H).
  set (G := whisk_disk_hom ps H).
  set (rho := fun j => var (n-j)).
  assert (G_shape : Hom (Some (inputs G,output G)) (gap_of G) (faces G) = G)
    by reflexivity.
  assert (w : term (pre (var (n-2)) (var (n-3)) (Cel K (var 0))) =
    sub rho (term (whisk qs None (Cel G (var n))))).
  { change (pre (var (n-2)) (var (n-3)) (Cel K (var 0))) with
      (whisk [Some ([var (n-2)],var (n-3))] None (Cel K (var 0))).
    change (sub rho (term (whisk qs None (Cel G (var n))))) with
      (term (sub_cel rho (whisk qs None (Cel G (var n))))).
    rewrite whisk_no_post_substitution by discriminate.
    assert (maps : sub_plugs rho qs = [Some ([var (n-2)], var (n-3))]) by reflexivity.
    rewrite maps. unfold K,identity_whisk_input. fold rho G n.
    change (sub rho (var n)) with (var (n-n)). now rewrite Nat.sub_diag. }
  rewrite w.
  pose proof (whisk_disk_exact (inputs G) (output G) (gap_of G) (faces G) qs (var n)
    ltac:(reflexivity)) as result.
  cbv zeta in result. rewrite G_shape in result. rewrite result.
  cbn [term].
  destruct (whisk_disk_generic_template [U] C g fs ps) as [ctx type].
  cbv zeta in ctx,type. fold G qs.
  change (whisk_disk_context qs G = D) in ctx.
  change (whisk_disk_result qs G = whisk_disk_result ps H) in type.
  rewrite ctx,type.
  pose proof (whisk_disk_generic_arguments [U] C g fs ps) as arguments.
  cbv zeta in arguments.
  change (whisk_disk_arguments qs G = rev (vs 0 n)) in arguments. rewrite arguments.
  assert (reversed : var n :: rev (vs 0 n) = rev (vs 0 (S n))).
  { unfold vs. rewrite seq_S,map_app,rev_app_distr. reflexivity. }
  change (coh D (whisk_disk_result ps H) (map (sub rho) (var n :: rev (vs 0 n))) =
    coh D (whisk_disk_result ps H) (vs 0 (S n))).
  rewrite reversed.
  {
    apply (f_equal (coh D (whisk_disk_result ps H))).
    unfold vs at 1 2. rewrite <- map_rev, !map_map.
    apply nth_ext with (d := var 0) (d' := var 0).
    - rewrite !length_map,length_rev,!length_seq. reflexivity.
    - intro j. rewrite length_map,length_rev,length_seq. intro inside.
      rewrite (nth_indep _ _ (rho 0)) by (rewrite length_map,length_rev,length_seq; lia).
      change (nth j (map rho (rev (seq 0 (S n)))) (rho 0) =
        nth j (map var (seq 0 (S n))) (var 0)).
      rewrite !map_nth, rev_nth by (rewrite length_seq; lia).
      rewrite length_seq, !seq_nth by lia. unfold rho. cbn [Nat.add]. f_equal. lia. }
Qed.

Local Lemma identity_whisk_value W U C q g fs :
  g <= 1 -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let ps := unary_plug W q in let H := Hom (Some ([U],C)) g fs in
  let n := length (whisk_disk_levels ps H) in let D := whisk_disk_context ps H in
  let v := term (pre (var (n-2)) (var (n-3)) (Cel (identity_whisk_input ps H) (var 0))) in
  exists G, value_of (tyat D) (seq 0 (length D)) v [G].
Proof.
  intros gap directed ps H n D v.
  set (N := seq 0 (length D)).
  pose proof (directed_whisk_disk_cell [U] C g fs ps (Nat.le_refl 1) gap directed eq_refl)
    as generated. cbv zeta in generated. fold H D N in generated.
  destruct generated as (Gs & _ & piece & cell).
  set (G := GN 0 Gs). fold G in piece,cell. exists G.
  pose proof (directed_whisk_disk_contraction [U] C g fs ps (Nat.le_refl 1) gap directed) as contract.
  cbv zeta in contract. fold H D N in contract.
  assert (past : pasting (tyat D) N).
  { eapply ContractionIdentity.pasting_lookup; [|exact (Logic.proj2 contract)].
    intro j. apply ContractionIdentity.initial_lookup. }
  unfold v.
  pose proof (identity_whisk_generic_value W U C q g fs) as v_eq.
  cbv zeta in v_eq. fold ps H n D in v_eq. rewrite v_eq.
  set (id := planar_identity_assignment (tyat D)).
  assert (same : image id G = [G]).
  { exact (Logic.proj1 (identity_image_piece _ _ id
      (planar_identity_on_declarations (tyat D) N)) _ _ _ piece). }
  replace [G] with (flat_map (image id) [G]) by (cbn [flat_map]; now rewrite same).
  eapply value_coh with (st := State var N) (z := [G]); [exact contract| |].
  - now apply SimultaneousWhiskDiskDirectedCell.whisk_disk_the_cell_at_initial_state.
  - intros j found. change (In j N) in found.
    assert (inside : j < S n).
    { apply in_seq in found. unfold D,whisk_disk_context,whisk_disk_argument_context in found.
      cbn [length] in found. rewrite tel_ctx_length in found. exact (Logic.proj2 found). }
    unfold vs.
    rewrite ReflexivityEquality.reflexivity_argument_at by exact inside.
    apply DirectedMoverCoherence.mover_identity_assignment_value; assumption.
Qed.

Local Lemma identity_whisk_cert W U C q g fs :
  g <= 1 -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let ps := unary_plug W q in let H := Hom (Some ([U],C)) g fs in
  let n := length (whisk_disk_levels ps H) in let D := whisk_disk_context ps H in
  let a := pre (var (n-2)) (var (n-3)) (Cel (identity_whisk_input ps H) (var 0)) in
  SC (tyat D) (seq 0 (length D)) (cell To g (ty_of (hom_of a)) (term a) (term a)).
Proof.
  intros gap directed ps H n D a.
  set (N := seq 0 (length D)).
  pose proof (identity_whisk_value W U C q g fs gap directed) as readout.
  cbv zeta in readout. fold ps H n D N a in readout.
  destruct readout as [G value].
  pose proof (directed_whisk_disk_contraction [U] C g fs ps (Nat.le_refl 1) gap directed) as contract.
  cbv zeta in contract. fold H D N in contract.
  assert (past : pasting (tyat D) N).
  { eapply ContractionIdentity.pasting_lookup; [|exact (Logic.proj2 contract)].
    intro j. apply ContractionIdentity.initial_lookup. }
  assert (width : length D = S n).
  { unfold D,whisk_disk_context,whisk_disk_argument_context.
    cbn [length]. now rewrite tel_ctx_length. }
  assert (enough : 4 <= n).
  { unfold n,H,ps. rewrite identity_whisk_width. lia. }
  assert (profile : base_of (view (ty_of (hom_of a))) = Some ([var (n-2)],var (n-1))).
  { rewrite view_ty_of_base. unfold a,pre.
    set (K := identity_whisk_input ps H).
    assert (K_shape : K = Hom (Some ([var (n-0)],var (n-1))) g (faces K)) by reflexivity.
    rewrite K_shape. rewrite whisk_disk_exact by reflexivity.
    reflexivity. }
  exists [].
  eapply one_cell with (Xs := [n-2]) (Z := n-1); [exact profile|exact value|exact value|].
  split.
  - repeat split.
    + constructor; [apply in_seq; unfold N; lia|constructor].
    + apply in_seq. unfold N. lia.
    + constructor.
    + apply Permutation_refl.
  - intros z' (_ & _ & allowed & balanced).
    apply Permutation_app_inv_r in balanced.
    assert (distinct : NoDup N) by (unfold N; apply seq_NoDup).
    rewrite (positive_chain_zero_boundary _ _ _ _ _ _ _ distinct past allowed balanced).
    constructor.
Qed.

Local Lemma identity_input_face_arguments_free ps H :
  Forall operation_free (face_args (identity_whisk_input ps H)).
Proof.
  apply Forall_forall. intros u inside.
  unfold identity_whisk_input,whisk_disk_hom,numbered_hom,sub_hom,face_args in inside.
  unfold generic in inside. destruct H as [base g fs].
  cbn [base_of faces gap_of] in inside.
  apply in_flat_map in inside as ([[k v] w] & before & member).
  apply in_map_iff in before as ([[kind a] b] & shape & before).
  apply in_map_iff in before as ([i [[flavor l] r]] & shape2 & _).
  inversion shape2; subst. inversion shape; subst. cbn [sub tr_tm] in member.
  cbn in member. destruct member as [<-|[<-|[]]]; constructor.
Qed.

Local Lemma unary_pre_arguments_free W U C q g fs t :
  operation_free W -> operation_free U -> operation_free C -> operation_free q -> operation_free t ->
  Forall operation_free (face_args (Hom (Some ([U],C)) g fs)) ->
  Forall operation_free (t :: whisk_disk_arguments (unary_plug W q) (Hom (Some ([U],C)) g fs)).
Proof.
  intros Wf Uf Cf qf tf ff. constructor; [exact tf|].
  unfold whisk_disk_arguments,unary_plug.
  change (Forall operation_free (rev ([U;C;W;q] ++ face_args (Hom (Some ([U],C)) g fs)))).
  apply Forall_rev, Forall_app. split; [now repeat constructor|exact ff].
Qed.

Local Lemma unary_pre_syntax_free W U C q g fs t :
  operation_free W -> operation_free U -> operation_free C ->
  operation_free q -> operation_free t ->
  Forall operation_free (face_args (Hom (Some ([U],C)) g fs)) ->
  operation_free (term (pre W q (Cel (Hom (Some ([U],C)) g fs) t))).
Proof.
  intros Wf Uf Cf qf tf ff.
  unfold pre. rewrite whisk_disk_exact by reflexivity.
  apply free_coh.
  - apply whisk_disk_context_free.
  - apply whisk_disk_result_free; [apply Nat.le_refl|reflexivity].
  - now apply unary_pre_arguments_free.
Qed.

Local Lemma identity_free_template H v :
  operation_free v -> Forall operation_free (rev (shape_args H)) ->
  operation_free (idt H v).
Proof.
  intros vf args.
  rewrite DirectedIdentityTyping.directed_identity_template.
  destruct (ReflexivityDirected.reflexivity_shape_free H) as [free_H typ].
  apply free_coh.
  - pose proof (typ 0) as base. unfold wk_ty in base. rewrite ren_ty_id in base.
    now constructor.
  - constructor; [apply (typ 1)|constructor|constructor].
  - now constructor.
Qed.

Local Lemma identity_whisk_input_kinds ps U C g fs :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To)
    (faces (identity_whisk_input ps (Hom (Some ([U],C)) g fs))).
Proof.
  intro directed. apply Forall_forall. intros [[k x] y] inside.
  unfold identity_whisk_input,whisk_disk_hom,numbered_hom,sub_hom,generic in inside.
  cbn [base_of faces gap_of] in inside.
  apply in_map_iff in inside as ([[kind a] b] & shape & before).
  apply in_map_iff in before as ([i [[flavor l] r]] & shape2 & before).
  apply in_combine_r in before. inversion shape2; subst. inversion shape; subst.
  exact (Logic.proj1 (Forall_forall _ _) directed _ before).
Qed.

Local Definition identity_whisk_comparison_type W U C q g fs t :=
  let H := Hom (Some ([U],C)) g fs in
  let a := pre W q (Cel H t) in
  let A := ty_of (hom_of a) in let u := term a in
  cell Eq g (cell To g A u u) (term (pre W q (idc (Cel H t))))
    (idt (set_gap g (hom_of a)) u).

Local Definition identity_whisk_template ps H :=
  let n := length (whisk_disk_levels ps H) in
  let K := identity_whisk_input ps H in
  identity_whisk_comparison_type (var (n-2)) (var n) (var (n-1)) (var (n-3))
    (gap_of H) (faces K) (var 0).

Definition unary_prefixed_directed_identity_comparison W U C q g fs t :=
  let ps := unary_plug W q in let H := Hom (Some ([U],C)) g fs in
  coh (whisk_disk_context ps H) (identity_whisk_template ps H)
    (t :: whisk_disk_arguments ps H).

Local Lemma based_direction A :
  base_of (view A) <> None -> Rules.directed A -> all_to A.
Proof.
  induction A as [|Xs Z|k g A IH u v]; cbn [all_to Rules.directed view base_of set_gap with_face].
  - contradiction.
  - intros _ _. exact I.
  - intros base [kind directed]. split; [exact kind|now apply IH].
Qed.

Local Lemma identity_whisk_template_formed Sigma Gamma W U C q g fs :
  g <= 1 -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma (ty_of (Hom (Some ([U],C)) g fs))) ->
  let ps := unary_plug W q in let H := Hom (Some ([U],C)) g fs in
  let D := whisk_disk_context ps H in
  derivable Sigma (j_ty D (identity_whisk_template ps H)) /\
  coherent D (identity_whisk_template ps H).
Proof.
  intros gap directed checked formed ps H D.
  set (n := length (whisk_disk_levels ps H)).
  set (K := identity_whisk_input ps H).
  set (W0 := var (n-2)). set (U0 := var n). set (C0 := var (n-1)). set (q0 := var (n-3)).
  set (ps0 := unary_plug W0 q0).
  set (a := pre W0 q0 (Cel K (var 0))).
  set (A := ty_of (hom_of a)). set (u := term a).
  set (L := term (pre W0 q0 (idc (Cel K (var 0))))).
  set (J := set_gap g (hom_of a)).
  set (R := idt J u).
  pose proof (directed_whisk_disk_result_formed Sigma Gamma [U] C g fs ps checked
    (Nat.le_refl 1) gap directed eq_refl formed) as frame.
  cbv zeta in frame. fold H D in frame.
  pose proof (type_context _ _ _ frame) as context.
  assert (enough : 4 <= n) by (unfold n,ps,H; rewrite identity_whisk_width; lia).
  pose proof (identity_whisk_plug_slots W U C q g fs) as lookup.
  cbv zeta in lookup. fold ps H n D in lookup. destruct lookup as [W_at q_at].
  pose proof (variable_derivable Sigma D _ _ context W_at) as Wt.
  change (derivable Sigma (j_tm D W0 star)) in Wt.
  pose proof (variable_derivable Sigma D _ _ context q_at) as qt.
  change (derivable Sigma (j_tm D q0 (maps [var (S (n-3)+0)] (var (S (n-3)+2))))) in qt.
  replace (S (n-3)+0) with (n-2) in qt by lia.
  replace (S (n-3)+2) with n in qt by lia.
  fold W0 U0 in qt.
  pose proof (variable_derivable Sigma D 0 (whisk_disk_type ps H) context eq_refl) as top.
  pose proof (identity_whisk_input_type ps U C g fs) as typeK.
  cbv zeta in typeK. fold H K in typeK. rewrite <- typeK in top.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked top)) as Kt.
  assert (source : K = Hom (Some ([U0],C0)) g (faces K)).
  { assert (rawK : K = Hom (Some ([var (n-0)],var (n-1))) g (faces K)) by reflexivity.
    rewrite Nat.sub_0_r in rawK. exact rawK. }
  pose proof (identity_whisk_input_kinds ps U C g fs directed) as kinds.
  fold H K in kinds.
  assert (Kdir : all_to (ty_of K)).
  { rewrite source at 1.
    pose proof (SimultaneousWhiskTyping.directed_whisk_faces [U0] C0 g (faces K) kinds) as direction.
    set (M0 := Hom (Some ([U0],C0)) g (faces K)).
    apply based_direction; [rewrite view_ty_of_base; discriminate|exact direction]. }
  rewrite source in Kt,top.
  assert (plug : typed_input_plugs Sigma D [U0] ps0)
    by (constructor; [now constructor|exact qt|constructor]).
  pose proof (simultaneous_directed_whisk_typed Sigma D [U0] C0 g (faces K) ps0 (var 0)
    checked gap kinds plug Kt top) as lower.
  cbv zeta in lower. rewrite <- source in lower. fold a A u in lower.
  change (derivable Sigma (j_ty D A) /\ derivable Sigma (j_tm D u A)) in lower.
  destruct lower as [At ut].
  pose proof (unary_directed_identity_typed Sigma D U0 C0 g (faces K) (var 0)
    Kdir gap Kt top) as identity.
  cbv zeta in identity. rewrite <- source in identity.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked identity)) as identity_t.
  pose proof (reflexivity_type_add_face K To (var 0) (var 0)) as shape.
  change (ty_of (with_face K To (var 0) (var 0)) = cell To g (ty_of K) (var 0) (var 0)) in shape.
  rewrite <- shape in identity,identity_t.
  set (F := Hom (Some ([U0],C0)) g (faces K ++ [(To,var 0,var 0)])).
  assert (F_shape : with_face K To (var 0) (var 0) = F) by reflexivity.
  rewrite F_shape in identity,identity_t.
  assert (F_dir : Forall (fun f : kind * tm * tm => fst (fst f) = To) (faces K ++ [(To,var 0,var 0)])).
  { apply Forall_app. split; [exact kinds|now repeat constructor]. }
  pose proof (simultaneous_directed_whisk_typed Sigma D [U0] C0 g (faces K ++ [(To,var 0,var 0)])
    ps0 (idt K (var 0)) checked gap F_dir plug identity_t identity) as left.
  cbv zeta in left. fold F in left. rewrite <- F_shape in left.
  assert (left_shape : ty_of (hom_of (pre W0 q0 (Cel (with_face K To (var 0) (var 0)) (idt K (var 0))))) =
    cell To g A u u).
  { unfold pre. fold ps0. rewrite source at 1.
    unfold with_face at 1. cbn [base_of gap_of faces].
    rewrite whisk_disk_exact by reflexivity. cbn [hom_of].
    change (ty_of (whisk_result_hom ps0 (with_face (Hom (Some ([U0],C0)) g (faces K)) To (var 0) (var 0))) =
      cell To g A u u).
    rewrite <- source,whisk_result_type_snoc.
    assert (result_gap : whisk_result_gap ps0 K = g).
    { rewrite source. destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
    rewrite result_gap.
    assert (lower_hom : hom_of a = whisk_result_hom ps0 K).
    { unfold a,pre. fold ps0. rewrite source at 1. rewrite whisk_disk_exact by reflexivity.
      cbn [hom_of]. now rewrite <- source. }
    unfold A,u. rewrite lower_hom. reflexivity. }
  change (derivable Sigma (j_ty D (ty_of (hom_of (pre W0 q0 (idc (Cel K (var 0))))))) /\
    derivable Sigma (j_tm D L (ty_of (hom_of (pre W0 q0 (idc (Cel K (var 0)))))))) in left.
  change (ty_of (hom_of (pre W0 q0 (idc (Cel K (var 0))))) = cell To g A u u) in left_shape.
  rewrite left_shape in left. destruct left as [left_t Lt].
  assert (J_type : ty_of J = A).
  { unfold J,A,a,pre. fold ps0. rewrite source.
    rewrite whisk_disk_exact by reflexivity. cbn [hom_of].
    pose proof (SimultaneousWhiskDiskSyntax.whisk_result_set_gap ps0 (Hom (Some ([U0],C0)) g (faces K))) as same.
    destruct g as [|[|g]]; [exact same|exact same|lia]. }
  assert (J_base : base_of J = Some ([W0],C0)).
  { unfold J,a,pre. fold ps0. rewrite source,whisk_disk_exact by reflexivity.
    reflexivity. }
  assert (Adir : all_to A).
  { destruct (reflexivity_cell_premises _ _ _ _ _ _ _ left_t) as [_ [_ [_ [dir _]]]].
    specialize (dir eq_refl).
    apply based_direction; [|exact dir].
    unfold A. rewrite view_ty_of_base.
    change (base_of J <> None).
    rewrite J_base. discriminate. }
  assert (Rt : derivable Sigma (j_tm D R (cell To g A u u))).
  { unfold R. rewrite <- J_type in ut,At,Adir |- *.
    assert (selected : gap_of J = g) by reflexivity.
    destruct J as [base g' fs']. cbn [base_of gap_of] in J_base,selected. subst base g'.
    now apply unary_directed_identity_typed. }
  assert (K_free : Forall operation_free (face_args K)).
  { unfold K. apply identity_input_face_arguments_free. }
  assert (uf : operation_free u).
  { unfold u,a. rewrite source at 1. apply unary_pre_syntax_free; try constructor. now rewrite <- source. }
  assert (Lf : operation_free L).
  { unfold L,idc. cbn [hom_of term].
    rewrite F_shape. unfold F. apply unary_pre_syntax_free; [constructor|constructor|constructor|constructor| |].
    - apply identity_free_template; [constructor|].
      apply Forall_rev. unfold shape_args. rewrite source.
      change (Forall operation_free ([U0;C0] ++ face_args (Hom (Some ([U0],C0)) g (faces K)))).
      apply Forall_app. split; [now repeat constructor|now rewrite <- source].
    - unfold face_args. cbn [faces]. rewrite flat_map_app.
      apply Forall_app. split; [exact K_free|now repeat constructor]. }
  assert (Af : operation_free_ty A).
  { pose proof (whisk_disk_application_inputs Sigma D [U0] C0 g (faces K) ps0 (var 0)
      checked Kt top plug eq_refl) as [_ [_ instance]].
    cbv zeta in instance. rewrite <- source in instance.
    change ((whisk_disk_result ps0 K)[^ var 0 :: whisk_disk_arguments ps0 K] = A) in instance.
    rewrite <- instance. apply ContractionValueExistence.operation_free_type_substitution.
    - set (args := var 0 :: whisk_disk_arguments ps0 K).
      assert (arg_free : Forall operation_free args).
      { unfold args,ps0. rewrite source at 1.
        apply unary_pre_arguments_free; try constructor. now rewrite <- source. }
      intro j. unfold at_.
      destruct (Nat.lt_ge_cases j (length args)) as [inside|outside].
      + exact (Logic.proj1 (Forall_nth _ _) arg_free j (var (j-length args)) inside).
      + rewrite nth_overflow by exact outside. constructor.
    - apply whisk_disk_result_free; [apply Nat.le_refl|reflexivity]. }
  assert (Rf : operation_free R).
  { apply identity_free_template; [exact uf|].
    apply Forall_rev, ArrowTensorTemplateFree.free_tensor_shape_args. now rewrite J_type. }
  assert (layout : identity_whisk_template ps H = cell Eq g (cell To g A u u) L R).
  { unfold identity_whisk_template,identity_whisk_comparison_type. cbv zeta.
    fold n K W0 U0 C0 q0. change (gap_of H) with g. now rewrite <- source. }
  rewrite layout. split.
  - apply reflexivity_cell_formation; try assumption. split; [discriminate|reflexivity].
  - pose proof (directed_whisk_disk_contraction [U] C g fs ps (Nat.le_refl 1) gap directed) as contract.
    cbv zeta in contract. fold H D in contract.
    assert (past : pasting (tyat D) (seq 0 (length D))).
    { eapply ContractionIdentity.pasting_lookup; [|exact (Logic.proj2 contract)].
      intro j. apply ContractionIdentity.initial_lookup. }
    eapply directed_unique_value_comparison; try eassumption.
    + apply whisk_disk_context_free.
    + now constructor.
    + exact (identity_whisk_cert W U C q g fs gap directed).
Qed.

Local Lemma unary_pre_cell_substitution rho W q H t :
  base_of H <> None ->
  sub_cel rho (pre W q (Cel H t)) =
  pre (sub rho W) (sub rho q) (Cel (sub_hom rho H) (sub rho t)).
Proof.
  intro base. unfold pre. now rewrite whisk_no_post_substitution by exact base.
Qed.

Local Lemma identity_whisk_type_substitution rho W U C q g fs t :
  let H := Hom (Some ([U],C)) g fs in
  let J := sub_hom rho H in
  sub_ty rho (identity_whisk_comparison_type W U C q g fs t) =
    identity_whisk_comparison_type (sub rho W) (sub rho U) (sub rho C)
      (sub rho q) g (faces J) (sub rho t).
Proof.
  intros H J.
  set (a := pre W q (Cel H t)).
  set (d := pre W q (idc (Cel H t))).
  set (a' := pre (sub rho W) (sub rho q) (Cel J (sub rho t))).
  set (d' := pre (sub rho W) (sub rho q) (idc (Cel J (sub rho t)))).
  assert (a_sub : sub_cel rho a = a') by (apply unary_pre_cell_substitution; discriminate).
  assert (d_sub : sub_cel rho d = d').
  { unfold d,d',idc. cbn [hom_of term].
    rewrite unary_pre_cell_substitution by discriminate.
    now rewrite NamedTermSubstitution.subst_hom_with_face, NamedTermSubstitution.subst_idt. }
  unfold identity_whisk_comparison_type; cbv zeta. fold H a d.
  assert (J_shape : Hom (Some ([sub rho U],sub rho C)) g (faces J) = J) by reflexivity.
  rewrite J_shape. fold a' d'.
  rewrite !InverseResidualSubstitution.subst_cell, <- ty_of_substitution, NamedTermSubstitution.subst_idt.
  change (cell Eq g
    (cell To g (ty_of (hom_of (sub_cel rho a))) (term (sub_cel rho a)) (term (sub_cel rho a)))
    (term (sub_cel rho d)) (idt (set_gap g (hom_of (sub_cel rho a))) (term (sub_cel rho a))) =
      cell Eq g (cell To g (ty_of (hom_of a')) (term a') (term a')) (term d')
        (idt (set_gap g (hom_of a')) (term a'))).
  now rewrite a_sub,d_sub.
Qed.

Theorem unary_prefixed_directed_identity_comparison_typed Sigma Gamma W U C q g fs t :
  definitions_ok Sigma -> g <= 1 ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma q (maps [W] U)) ->
  let H := Hom (Some ([U],C)) g fs in
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  derivable Sigma (j_tm Gamma t (ty_of H)) ->
  derivable Sigma (j_tm Gamma (unary_prefixed_directed_identity_comparison W U C q g fs t)
    (identity_whisk_comparison_type W U C q g fs t)).
Proof.
  intros checked gap directed Wt qt H formed typed.
  set (ps := unary_plug W q). set (n := length (whisk_disk_levels ps H)).
  set (K := identity_whisk_input ps H).
  set (s := t :: whisk_disk_arguments ps H).
  set (rho := at_ s).
  set (D := whisk_disk_context ps H). set (T := identity_whisk_template ps H).
  assert (plug : typed_input_plugs Sigma Gamma [U] ps)
    by (constructor; [now constructor|exact qt|constructor]).
  destruct (identity_whisk_input_arguments Sigma Gamma W U C q g fs t formed typed plug)
    as [args K_sub].
  cbv zeta in args,K_sub. fold ps H s D rho K in args,K_sub.
  destruct (identity_whisk_template_formed Sigma Gamma W U C q g fs gap directed checked formed)
    as [formed_T coherent_T].
  cbv zeta in formed_T,coherent_T. fold H ps D T in formed_T,coherent_T.
  assert (K_shape : K = Hom (Some ([var n],var (n-1))) g (faces K)).
  { assert (raw : K = Hom (Some ([var (n-0)],var (n-1))) g (faces K)) by reflexivity.
    now rewrite Nat.sub_0_r in raw. }
  assert (instance : T[^s] = identity_whisk_comparison_type W U C q g fs t).
  { change (sub_ty rho T = identity_whisk_comparison_type W U C q g fs t).
    unfold T,identity_whisk_template. cbv zeta. fold n K.
    change (gap_of H) with g.
    rewrite identity_whisk_type_substitution.
    fold rho n K. rewrite <- K_shape,K_sub.
    pose proof (f_equal inputs K_sub) as input_slot.
    pose proof (f_equal output K_sub) as output_slot.
    rewrite K_shape in input_slot at 1. rewrite K_shape in output_slot at 1.
    change ([rho n] = [U]) in input_slot.
    change (rho (n-1) = C) in output_slot.
    injection input_slot as input_slot.
    destruct (identity_whisk_plug_arguments W U C q g fs t) as [apex_slot map_slot].
    cbv zeta in apex_slot,map_slot. fold H ps n s rho in apex_slot,map_slot.
    change (sub rho (var (n-2))) with (rho (n-2)).
    change (sub rho (var n)) with (rho n).
    change (sub rho (var (n-1))) with (rho (n-1)).
    change (sub rho (var (n-3))) with (rho (n-3)).
    now rewrite apex_slot,input_slot,output_slot,map_slot. }
  unfold unary_prefixed_directed_identity_comparison. cbv zeta. fold H ps D T s.
  rewrite <- instance. apply reflexivity_apply_coherence; try assumption.
  apply substitution_iff. split; [exact (type_context _ _ _ formed_T)|exact args].
Qed.
