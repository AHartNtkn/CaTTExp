(* Type and transport the inverse pair at the degeneracy point. *)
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
From CaTTExp.Facts Require Import VerticalDegeneracyFrame.
Import ListNotations.

Local Definition prefixed_reflexive_field g W U C q fs t :=
  let v := pre W q (Cel (Hom (Some ([U],C)) g fs) t) in
  refl_at g (ty_of (hom_of v)) (term v).

Local Lemma prefixed_reflexive_field_typed Sigma Gamma g W U C q fs t :
  g <= 1 ->
  let H := Hom (Some ([U],C)) g fs in
  let c := pre W q (idc (Cel H t)) in
  derivable Sigma (j_ty Gamma (ty_of (hom_of c))) ->
  derivable Sigma (j_tm Gamma (prefixed_reflexive_field g W U C q fs t) (inverse1 g c)).
Proof.
  intros gap H c formed.
  pose proof (unary_pre_directed_snoc W U C q g fs t t (idt H t) gap) as shape.
  cbv zeta in shape. fold H c in shape.
  set (A := ty_of (whisk_result_hom [Some ([W],q)] H)).
  set (v := pre W q (Cel H t)).
  set (x := term v).
  change (A <> star /\ hom_of c = view (cell To g A x x) /\
    ty_of (hom_of c) = cell To g A x x) in shape.
  destruct shape as [nonstar [hom type]].
  rewrite type in formed.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed)
    as (base & value & _ & gap_side).
  assert (v_type : ty_of (hom_of v) = A).
  { unfold v,pre,A. unfold H. now rewrite whisk_disk_exact. }
  unfold prefixed_reflexive_field. cbv zeta. fold H v x. rewrite v_type.
  assert (raw : c = Cel (view (cell To g A x x)) (term c)).
  { destruct c as [K z]. cbn [hom_of term] in hom |- *. now rewrite hom at 1. }
  rewrite raw at 1.
  rewrite (Logic.proj1 (directed_cell_inverse_shape g A x x (term c))).
  assert (eqformed : derivable Sigma (j_ty Gamma (cell Eq g A x x))).
  { apply reflexivity_cell_formation; try assumption.
    destruct gap_side as [_ same]. split; [discriminate|].
    destruct A; [contradiction|exact same|exact same]. }
  unfold eq_. rewrite (reflexivity_view_at_formed _ _ _ _ _ _ _ eqformed).
  exact (refl_at_typed Sigma Gamma g A x x eqformed).
Qed.

Definition degeneracy_seed_prefix g k C W q :=
  let U := cell_object g k C in thenm W U U q (id_ob U).

Definition degeneracy_first_seed g k C W q :=
  let s := degeneracy_seed g k C in
  prefixed_reflexive_field g W (cell_object g k C) C (degeneracy_seed_prefix g k C W q)
    (faces (hom_of s)) (term s).

Local Lemma degeneracy_seed_arguments Sigma Gamma g k C W q :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma q (maps [W] (cell_object g k C))) ->
  let U := cell_object g k C in
  let s := degeneracy_seed g k C in
  let H := directed_level_hom g k U C (ends g k C) in
  hom_of s = H /\
  derivable Sigma (j_tm Gamma (degeneracy_seed_prefix g k C W q) (maps [W] U)) /\
  derivable Sigma (j_ty Gamma (ty_of H)) /\
  derivable Sigma (j_tm Gamma (term s) (ty_of H)) /\
  Forall (fun f : kind * tm * tm => fst (fst f) = To) (faces H).
Proof.
  intros checked gap Ct Wt qt U s H.
  set (p := degeneracy_seed_prefix g k C W q).
  assert (Ut : derivable Sigma (j_tm Gamma U star)).
  { destruct k as [|k]; [exact Ct|].
    exact (Logic.proj1 (universal_directed_face_types Sigma Gamma g k C checked gap Ct)). }
  assert (seed_shape : hom_of s = H).
  { destruct k as [|k]; [reflexivity|]. exact (VerticalGroupoidDatum.vertical_ev_shape g k C). }
  assert (value : derivable Sigma (j_tm Gamma (term s) (ty_of H))).
  { destruct k as [|k]; [now apply object_identity_typed|].
    unfold H,directed_level_hom. rewrite <- AbsolutePositiveDelta.directed_level_hom.
    exact (groupoid_evaluation_typed Sigma Gamma g k C checked gap Ct). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked value)) as formed.
  assert (pt : derivable Sigma (j_tm Gamma p (maps [W] U))).
  { unfold p,degeneracy_seed_prefix. fold U.
    exact (planar_postcomposition_typed Sigma Gamma [W] U U q (id_ob U)
      checked (Forall_cons _ Wt (Forall_nil _)) Ut Ut qt
      (object_identity_typed Sigma Gamma U Ut)). }
  repeat split; try assumption.
  unfold H,directed_level_hom. cbn [faces].
  apply Forall_map,Forall_forall. intros j _. reflexivity.
Qed.

Lemma degeneracy_first_seed_typed Sigma Gamma g k C W q :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma q (maps [W] (cell_object g k C))) ->
  let c := pre W (degeneracy_seed_prefix g k C W q) (idc (degeneracy_seed g k C)) in
  derivable Sigma (j_tm Gamma (degeneracy_first_seed g k C W q) (inverse1 g c)).
Proof.
  intros checked gap Ct Wt qt c.
  set (U := cell_object g k C).
  set (s := degeneracy_seed g k C).
  set (H := directed_level_hom g k U C (ends g k C)).
  set (p := degeneracy_seed_prefix g k C W q).
  destruct (degeneracy_seed_arguments Sigma Gamma g k C W q checked gap Ct Wt qt)
    as (seed_shape & pt & formed & value & _).
  cbv zeta in seed_shape,pt,formed,value. fold U s H p in seed_shape,pt,formed,value.
  assert (directed : all_to (ty_of H)).
  { unfold H,directed_level_hom. rewrite <- AbsolutePositiveDelta.directed_level_hom.
    apply AbsolutePositiveDelta.directed_level_all_to. }
  set (fs := faces H).
  assert (Hshape : H = Hom (Some ([U],C)) g fs) by reflexivity.
  pose proof (unary_directed_identity_typed Sigma Gamma U C g fs (term s)
    directed gap formed value) as identity.
  cbv zeta in identity. rewrite <- Hshape in identity.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked identity)) as identity_type.
  pose proof (reflexivity_type_add_face H To (term s) (term s)) as ext.
  pose proof (typed_plugs_insert Sigma Gamma U [] [W] p [] (Forall_cons _ Wt (Forall_nil _))
    pt (typed_plugs_done Sigma Gamma [])) as plugs.
  change (ty_of (with_face H To (term s) (term s)) = cell To g (ty_of H) (term s) (term s)) in ext.
  rewrite <- ext in identity,identity_type.
  assert (extended : with_face H To (term s) (term s) =
    Hom (Some ([U],C)) g (fs ++ [(To,term s,term s)])) by reflexivity.
  rewrite extended in identity,identity_type.
  pose proof (simultaneous_whisk_typed Sigma Gamma [U] C g (fs ++ [(To,term s,term s)])
    [Some ([W],p)] (idt H (term s)) checked gap plugs identity_type identity) as output.
  cbv zeta in output. rewrite <- extended in output.
  unfold degeneracy_first_seed. cbv zeta. fold s p U. rewrite seed_shape. fold fs.
  assert (raw : s = Cel (Hom (Some ([U],C)) g fs) (term s)).
  { destruct s as [K t]. cbn [hom_of term] in seed_shape |- *. now rewrite seed_shape,Hshape at 1. }
  unfold c. fold s p. rewrite raw at 2.
  apply (prefixed_reflexive_field_typed Sigma Gamma g W U C p fs (term s) gap).
  exact (Logic.proj1 output).
Qed.

Local Definition prefixed_identity_comparison g W U C q fs t :=
  let H := Hom (Some ([U],C)) g fs in
  let a := pre W q (Cel H t) in let J := set_gap g (hom_of a) in
  let u := term a in let A := ty_of (hom_of a) in
  let z := term (pre W q (idc (Cel H t))) in
  equality_path_rebase false g (cell To g A u u)
    (arrow_of J u u (refl J u)) (idt J u) z
    (arrow_reflexivity_comparison J u)
    (unary_prefixed_directed_identity_comparison W U C q g fs t).

Local Lemma prefixed_identity_comparison_typed Sigma Gamma g W U C q fs t :
  definitions_ok Sigma -> g <= 1 ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma q (maps [W] U)) ->
  let H := Hom (Some ([U],C)) g fs in
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  derivable Sigma (j_tm Gamma t (ty_of H)) ->
  let c := pre W q (idc (Cel H t)) in
  derivable Sigma (j_tm Gamma (term c) (ty_of (hom_of c))) /\
  derivable Sigma (j_tm Gamma (prefixed_identity_comparison g W U C q fs t)
    (inverse2 g c (prefixed_reflexive_field g W U C q fs t))).
Proof.
  intros checked gap directed Wt qt H formed typed c.
  set (a := pre W q (Cel H t)). set (J := set_gap g (hom_of a)).
  set (u := term a). set (A := ty_of (hom_of a)). set (z := term c).
  set (T := cell To g A u u).
  set (f := prefixed_reflexive_field g W U C q fs t).
  set (path := unary_prefixed_directed_identity_comparison W U C q g fs t).
  pose proof (unary_prefixed_directed_identity_comparison_typed Sigma Gamma W U C q g fs t
    checked gap directed Wt qt formed typed) as moved.
  cbv zeta in moved.
  change (derivable Sigma (j_tm Gamma path (cell Eq g T z (idt J u)))) in moved.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked moved)) as path_type.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ path_type) as (T_type & zt & idt_t & side).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ T_type) as (A_type & ut & _ & selected).
  assert (same : set_gap g (view A) = J).
  { pose proof (f_equal (set_gap g) (template_view_hom (hom_of a))) as shape.
    unfold A,J. destruct (hom_of a). exact shape. }
  assert (J_type : ty_of J = A).
  { rewrite <- same. exact (reflexivity_view_at_formed _ _ _ _ _ _ _ T_type). }
  assert (J_base : base_of J = Some ([W],C)).
  { unfold J,a,pre. unfold H. rewrite whisk_disk_exact by reflexivity. reflexivity. }
  assert (J_dir : all_to (ty_of J)).
  { rewrite J_type. apply PrefixedDirectedIdentity.based_direction.
    - unfold A. rewrite view_ty_of_base. change (base_of J <> None). now rewrite J_base.
    - exact ((Logic.proj1 selected) eq_refl). }
  assert (arrow_t : derivable Sigma (j_tm Gamma (arrow_reflexivity_comparison J u)
    (cell Eq g T (arrow_of J u u (refl J u)) (idt J u)))).
  { unfold T. rewrite <- J_type in A_type,ut |- *.
    assert (frame : J = Hom (Some ([W],C)) g (faces J)).
    { assert (J_gap : gap_of J = g) by reflexivity.
      destruct J as [base j faces]. cbn [base_of gap_of] in J_base,J_gap. now subst. }
    rewrite frame in A_type,ut,J_dir |- *.
    now apply arrow_reflexivity_comparison_typed. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked arrow_t)) as arr_type.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ arr_type) as [_ [lt _]].
  pose proof (equality_path_rebase_typed Sigma Gamma false g T (arrow_of J u u (refl J u)) (idt J u) z
    _ _ checked T_type ltac:(eapply derive; [apply r_side|constructor]; exact side)
    lt idt_t zt arrow_t moved) as result.
  pose proof (unary_pre_directed_snoc W U C q g fs t t (idt H t) gap) as shape.
  cbv zeta in shape.
  assert (low : hom_of a = whisk_result_hom [Some ([W],q)] H).
  { unfold a,pre,H. now rewrite whisk_disk_exact. }
  fold H in shape. rewrite <- low in shape.
  change (A <> star /\ hom_of c = view (cell To g A u u) /\ ty_of (hom_of c) = T) in shape.
  destruct shape as [_ [hom cell_type]].
  split; [now rewrite cell_type|].
  assert (raw : c = Cel (view (cell To g A u u)) z).
  { unfold z. destruct c as [K v]. cbn [hom_of term] in hom |- *. now rewrite hom at 1. }
  rewrite raw at 1.
  rewrite (Logic.proj2 (directed_cell_inverse_shape g A u u z)).
  unfold eq_. rewrite reflexivity_type_add_face,same,J_type.
  assert (seed : f = refl J u).
  { unfold f,prefixed_reflexive_field. cbv zeta. fold H a A u. unfold refl_at.
    destruct fs as [|[[kind l] r] fs].
    - assert (none : faces (view A) = []) by reflexivity. now rewrite none,same.
    - assert (positive : 0 < dim (hom_of a)).
      { rewrite low,SimultaneousWhiskDiskResultShape.whisk_result_hom_dimension. cbn [dim H faces length]. lia. }
      assert (V : view A = hom_of a) by now apply positive_view_ty_of.
      assert (J0 : hom_of a = J).
      { unfold J. rewrite low. unfold H.
        destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
      rewrite V.
      destruct (faces (hom_of a)) eqn:faces0.
      + unfold dim in positive. rewrite faces0 in positive. simpl in positive. lia.
      + now rewrite J0. }
  fold f. rewrite seed.
  unfold prefixed_identity_comparison. cbv zeta. fold H a J u A z T path.
  exact result.
Qed.

Local Definition degeneracy_second_seed_base g k C W q :=
  let s := degeneracy_seed g k C in
  prefixed_identity_comparison g W (cell_object g k C) C (degeneracy_seed_prefix g k C W q)
    (faces (hom_of s)) (term s).

Local Lemma degeneracy_second_seed_base_typed Sigma Gamma g k C W q :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma q (maps [W] (cell_object g k C))) ->
  let c := pre W (degeneracy_seed_prefix g k C W q) (idc (degeneracy_seed g k C)) in
  derivable Sigma (j_tm Gamma (term c) (ty_of (hom_of c))) /\
  derivable Sigma (j_tm Gamma (degeneracy_second_seed_base g k C W q)
    (inverse2 g c (degeneracy_first_seed g k C W q))).
Proof.
  intros checked gap Ct Wt qt c.
  set (U := cell_object g k C).
  set (s := degeneracy_seed g k C).
  set (H := directed_level_hom g k U C (ends g k C)).
  set (p := degeneracy_seed_prefix g k C W q).
  destruct (degeneracy_seed_arguments Sigma Gamma g k C W q checked gap Ct Wt qt)
    as (source & pt & Ht & value & directed).
  cbv zeta in *. fold U s H p in source,pt,Ht,value,directed.
  set (fs := faces H).
  assert (Hshape : H = Hom (Some ([U],C)) g fs) by reflexivity.
  assert (raw : s = Cel (Hom (Some ([U],C)) g fs) (term s)).
  { destruct s as [K t]. cbn [hom_of term] in source |- *. now rewrite source,Hshape at 1. }
  unfold degeneracy_second_seed_base,degeneracy_first_seed,c. cbv zeta. fold U s p.
  rewrite source. fold fs. rewrite raw.
  exact (prefixed_identity_comparison_typed Sigma Gamma g W U C p fs (term s)
    checked gap directed Wt pt Ht value).
Qed.

Definition carried_degeneracy_second_seed g k C W q v path :=
  let p := degeneracy_seed_prefix g k C W q in
  let s := degeneracy_seed g k C in
  let lower := pre W p s in let u := term lower in
  let z := term (pre W p (idc s)) in
  directed_inverse_proof_transport false g (ty_of (hom_of lower)) u u z
    (degeneracy_first_seed g k C W q) v path (degeneracy_second_seed_base g k C W q).

Local Lemma equality_over_cell_type Sigma Gamma k g A x y u v :
  derivable Sigma (j_ty Gamma (cell k g A x y)) ->
  eqT (cell k g A x y) u v = cell Eq g (cell k g A x y) u v.
Proof.
  intro formed. unfold eqT,last_gap.
  assert (positive : faces (view (cell k g A x y)) <> []).
  { change (faces (view A) ++ [(k,x,y)] <> []). now destruct (faces (view A)). }
  destruct (faces (view (cell k g A x y))) eqn:faces0; [contradiction|].
  unfold eq_.
  change (cell Eq g (ty_of (view (cell k g A x y))) u v = cell Eq g (cell k g A x y) u v).
  now rewrite (SimultaneousWhiskTyping.formed_type_view _ _ _ formed).
Qed.

Lemma carried_degeneracy_second_seed_typed Sigma Gamma g k C W q v path :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma q (maps [W] (cell_object g k C))) ->
  let c := pre W (degeneracy_seed_prefix g k C W q) (idc (degeneracy_seed g k C)) in
  let E := inverse1 g c in let e := degeneracy_first_seed g k C W q in
  derivable Sigma (j_tm Gamma v E) ->
  derivable Sigma (j_tm Gamma path (eqT E v e)) ->
  derivable Sigma (j_tm Gamma (carried_degeneracy_second_seed g k C W q v path) (inverse2 g c v)).
Proof.
  intros checked gap Ct Wt qt c E e vt path_t.
  set (U := cell_object g k C). set (s := degeneracy_seed g k C).
  set (p := degeneracy_seed_prefix g k C W q).
  set (H := directed_level_hom g k U C (ends g k C)).
  set (fs := faces H).
  set (lower := pre W p s). set (A := ty_of (hom_of lower)).
  set (u := term lower). set (z := term c).
  destruct (degeneracy_seed_arguments Sigma Gamma g k C W q checked gap Ct Wt qt)
    as (source & pt & Ht & value & directed).
  cbv zeta in source. fold s U H in source.
  assert (Hshape : H = Hom (Some ([U],C)) g fs) by reflexivity.
  assert (seed : s = Cel H (term s)).
  { destruct s as [K t]. cbn [hom_of term] in source |- *. now rewrite source at 1. }
  pose proof (unary_pre_directed_snoc W U C p g fs (term s) (term s) (idt H (term s)) gap) as shape.
  cbv zeta in shape. rewrite <- Hshape in shape.
  assert (low : hom_of lower = whisk_result_hom [Some ([W],p)] H).
  { unfold lower,pre. rewrite seed at 1. rewrite Hshape at 1.
    rewrite whisk_disk_exact by reflexivity. reflexivity. }
  rewrite <- low in shape.
  assert (center : pre W p (Cel H (term s)) = lower) by (unfold lower; now rewrite seed at 2).
  assert (cell_eq : pre W p (Cel (with_face H To (term s) (term s)) (idt H (term s))) = c).
  { symmetry. exact (f_equal (fun t => pre W p (idc t)) seed). }
  rewrite center,cell_eq in shape. fold A u in shape.
  destruct shape as [A_nonstar [hom type]].
  assert (raw : c = DirectedInverseProofTransport.inv_cell g A u u z).
  { unfold z,DirectedInverseProofTransport.inv_cell.
    destruct c as [K t]. cbn [hom_of term] in hom |- *. now rewrite hom at 1. }
  destruct (degeneracy_second_seed_base_typed Sigma Gamma g k C W q checked gap Ct Wt qt) as [zt rt].
  cbv zeta in zt,rt. fold c z e in zt,rt. rewrite type in zt.
  pose proof (degeneracy_first_seed_typed Sigma Gamma g k C W q checked gap Ct Wt qt) as et.
  cbv zeta in et. fold c e in et.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked zt)) as T_type.
  assert (E_shape : E = cell Eq g A u u).
  { unfold E. rewrite raw at 1.
    unfold DirectedInverseProofTransport.inv_cell.
    rewrite (Logic.proj1 (directed_cell_inverse_shape g A u u z)).
    unfold eq_. now rewrite (reflexivity_view_at_formed _ _ _ _ _ _ _ T_type). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked vt)) as E_type.
  rewrite E_shape in path_t,E_type.
  rewrite (equality_over_cell_type _ _ _ _ _ _ _ v e E_type) in path_t.
  rewrite <- E_shape in path_t.
  unfold E in vt,path_t. rewrite raw in et,vt,path_t,rt.
  pose proof (directed_inverse_proof_transport_typed Sigma Gamma false g A u u z e v path
    (degeneracy_second_seed_base g k C W q) checked A_nonstar zt et vt path_t rt) as result.
  cbv zeta in result. rewrite <- raw in result.
  exact result.
Qed.
