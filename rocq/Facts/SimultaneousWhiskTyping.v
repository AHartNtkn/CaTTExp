(* Arbitrary simultaneous input whisking on a well-formed multimap type. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowMoveScope CompleteSubstitution ContractionReflexivityTyping GenericTemplateInstantiation PartSourceArity ReflexivityDirected ReflexivityTemplate ResidualFormation
  SimultaneousWhiskArguments SimultaneousWhiskDirectedTyping SimultaneousWhiskDisk
  SimultaneousWhiskDiskInstance SimultaneousWhiskDiskResultTyping SimultaneousWhiskDiskSyntax SimultaneousWhiskEquality SimultaneousWhiskFormation.
Import ListNotations.

Local Lemma formed_multimap_faces Σ Γ Xs Z g faces :
  derivable Σ (j_ty Γ (ty_of (Hom (Some (Xs,Z)) g faces))) ->
  exists fs eqs, faces = fs ++ eqs /\
    Forall (fun face : kind * tm * tm => fst (fst face) = To) fs /\
    Forall (fun face : kind * tm * tm => fst (fst face) = Eq) eqs.
Proof.
  induction faces as [|[[k x] y] faces IH] using rev_ind.
  - intros _. exists [], []. repeat constructor.
  - change (Hom (Some (Xs,Z)) g (faces ++ [(k,x,y)])) with (with_face (Hom (Some (Xs,Z)) g faces) k x y).
    rewrite reflexivity_type_add_face. intro formed.
    apply reflexivity_cell_premises in formed as (lower & _ & _ & dir & _).
    destruct k.
    + exists (faces ++ [(To,x,y)]), []. rewrite app_nil_r. split; [reflexivity|]. split; [|constructor].
      apply Forall_app. split; [|repeat constructor].
      pose proof (SimultaneousWhiskDirectedTyping.directed_view_faces _ (dir eq_refl)) as kinds.
      pose proof (f_equal Kernel.Named.faces (template_view_hom (Hom (Some (Xs,Z)) g faces))) as same.
      change (Kernel.Named.faces (view (ty_of (Hom (Some (Xs,Z)) g faces))) = faces) in same.
      now rewrite same in kinds.
    + destruct (IH lower) as (fs & eqs & -> & directed & equalities).
      exists fs, (eqs ++ [(Eq,x,y)]). rewrite app_assoc. split; [reflexivity|].
      split; [exact directed|]. apply Forall_app. split; [exact equalities|repeat constructor].
Qed.

Local Lemma whisk_disk_result_formed Σ Γ Xs Z g fs eqs ps :
  definitions_ok Σ -> length ps <= length Xs -> g <= length Xs -> trivial ps None = false ->
  Forall (fun face : kind * tm * tm => fst (fst face) = To) fs ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) eqs ->
  let H := Hom (Some (Xs,Z)) g (fs ++ eqs) in
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ty (whisk_disk_context ps H) (whisk_disk_result ps H)).
Proof.
  intros checked fit gap active directed equalities.
  induction eqs as [|[[k x] y] eqs IH] using rev_ind.
  - cbn zeta. rewrite app_nil_r. now apply directed_whisk_disk_result_formed.
  - apply Forall_app in equalities as [inner sole].
    pose proof (Forall_inv sole) as kind. cbn in kind. subst k.
    cbn zeta. rewrite app_assoc.
    set (H := Hom (Some (Xs,Z)) g (fs ++ eqs)).
    set (K := with_face H Eq x y).
    change (Hom (Some (Xs,Z)) g ((fs ++ eqs) ++ [(Eq,x,y)])) with K.
    intros formed.
    assert (lower : derivable Σ (j_ty Γ (ty_of H))).
    { unfold K in formed. rewrite reflexivity_type_add_face in formed.
      exact (Logic.proj1 (reflexivity_cell_premises _ _ _ _ _ _ _ formed)). }
    apply (whisk_disk_result_step_formed Σ Γ Xs Z g (fs ++ eqs) ps Eq x y checked fit active).
    + exact formed.
    + exact (IH inner lower).
    + exact (equality_whisk_disk_coherent Xs Z g fs eqs ps fit gap directed inner active).
    + apply whisk_disk_result_domain_equality_gap.
Qed.

Local Lemma trivial_input_whisk ps H t :
  trivial ps None = true -> whisk ps None (Cel H t) = Cel H t.
Proof.
  intro triviality. change (whisk_ (S (S (dim H))) ps None (Cel H t) = Cel H t).
  generalize (S (dim H)) as fuel. intro fuel. cbn [whisk_]. now rewrite triviality.
Qed.

Theorem simultaneous_whisk_typed Σ Γ Xs Z g fs ps t :
  definitions_ok Σ -> g <= length Xs -> typed_input_plugs Σ Γ Xs ps ->
  let H := Hom (Some (Xs,Z)) g fs in
  derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_tm Γ t (ty_of H)) ->
  let R := whisk ps None (Cel H t) in
  derivable Σ (j_ty Γ (ty_of (hom_of R))) /\ derivable Σ (j_tm Γ (term R) (ty_of (hom_of R))).
Proof.
  intros checked gap plugs H formed typed R.
  destruct (trivial ps None) eqn:active.
  - unfold R. rewrite trivial_input_whisk by exact active. now split.
  - pose proof (typed_plugs_fit _ _ _ _ plugs) as fit.
    destruct (whisk_disk_application_inputs Σ Γ Xs Z g fs ps t checked formed typed plugs active)
      as (term_eq & subst & instance).
    fold H R in term_eq, instance. fold H in subst.
    destruct (formed_multimap_faces Σ Γ Xs Z g fs formed) as (directed & equalities & same & tos & eqs).
    subst fs.
    pose proof (whisk_disk_result_formed Σ Γ Xs Z g directed equalities ps checked fit gap active tos eqs formed) as generic.
    fold H in generic. split.
    + rewrite <- instance. exact (substitute_complete_type Σ checked _ Γ _ _ subst generic).
    + rewrite term_eq, <- instance. apply reflexivity_apply_coherence; try assumption.
      exact (equality_whisk_disk_coherent Xs Z g directed equalities ps fit gap tos eqs active).
Qed.

Theorem ordinary_along_formation Σ Γ self d es a σ τ h ones t :
  definitions_ok Σ ->
  let A := sub_ty (at_ τ) (atom_ty a) in
  of_maps A ->
  derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ t A) ->
  typed_input_plugs Σ Γ (inputs (view A)) (map (source_map self d es σ τ h ones) (sources a)) ->
  let R := along self d es a σ τ h ones t in
  derivable Σ (j_ty Γ (ty_of (hom_of R))) /\ derivable Σ (j_tm Γ (term R) (ty_of (hom_of R))).
Proof.
  intros checked A based formed typed plugs R.
  unfold R, along. fold A.
  pose proof (SimultaneousWhiskDirectedTyping.formed_type_view Σ Γ A formed) as type_eq.
  pose proof (SimultaneousWhiskDirectedTyping.formed_view_gap Σ Γ A formed) as gap.
  destruct (SimultaneousWhiskDirectedTyping.map_view_base A based) as (Xs & Z & base).
  destruct (view A) as [base' g fs] eqn:shape.
  cbn [base_of] in base. subst base'.
  rewrite <- type_eq in formed, typed.
  exact (simultaneous_whisk_typed Σ Γ Xs Z g fs _ t checked gap plugs formed typed).
Qed.

(* A field motive has a type over its frame before the frame supplies a term
   of the field. The two boundaries suffice to type a positive-dimensional
   whisk result. *)
Local Lemma flattened_inputs_typed Σ Γ Xs ps :
  typed_input_plugs Σ Γ Xs ps ->
  Forall (fun X => derivable Σ (j_tm Γ X star)) Xs ->
  Forall (fun X => derivable Σ (j_tm Γ X star)) (flat_ins Xs ps).
Proof.
  induction 1; intro typed; cbn [flat_ins].
  - destruct Xs; exact typed.
  - inversion typed; subst. constructor; auto.
  - inversion typed; subst. apply Forall_app. auto.
Qed.

Lemma simultaneous_whisk_type_formed Σ Γ Xs Z g fs ps t :
  definitions_ok Σ -> g <= length Xs -> typed_input_plugs Σ Γ Xs ps ->
  let H := Hom (Some (Xs,Z)) g fs in
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ty Γ (ty_of (hom_of (whisk ps None (Cel H t))))).
Proof.
  intros checked gap plugs H formed.
  destruct (trivial ps None) eqn:active.
  - now rewrite trivial_input_whisk by exact active.
  - unfold H. rewrite whisk_disk_exact by exact active. cbn [hom_of].
    unfold H in formed. clear H. destruct fs as [|[[k x] y] fs] using rev_ind.
    + apply maps_formation_iff in formed as (ctx & output_typed & input_types).
      change (derivable Σ (j_ty Γ (maps (flat_ins Xs ps) Z))).
      apply maps_formation_iff. repeat split; try assumption. now apply flattened_inputs_typed.
    + set (H := Hom (Some (Xs,Z)) g fs).
      set (K := with_face H k x y).
      change (Hom (Some (Xs,Z)) g (fs ++ [(k,x,y)])) with K in formed |- *.
      unfold K in formed |- *. rewrite reflexivity_type_add_face in formed.
      destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (lower & left & right & allowed & _).
      destruct (simultaneous_whisk_typed Σ Γ Xs Z g fs ps x checked gap plugs lower left) as (domain & left').
      destruct (simultaneous_whisk_typed Σ Γ Xs Z g fs ps y checked gap plugs lower right) as (_ & right').
      assert (result_type : forall u, ty_of (hom_of (whisk ps None (Cel H u))) = ty_of (whisk_result_hom ps H)).
      { intro u. unfold H. now rewrite whisk_disk_exact by exact active. }
      fold H in domain, left', right'.
      rewrite (result_type x) in domain, left'. rewrite (result_type y) in right'.
      rewrite whisk_result_type_snoc. apply reflexivity_cell_formation; [exact domain|exact left'|exact right'|].
      apply whisk_result_gap_shape; [discriminate|exact allowed].
Qed.

Theorem ordinary_along_type_formation Σ Γ self d es a σ τ h ones t :
  definitions_ok Σ ->
  let A := sub_ty (at_ τ) (atom_ty a) in
  of_maps A -> derivable Σ (j_ty Γ A) ->
  typed_input_plugs Σ Γ (inputs (view A)) (map (source_map self d es σ τ h ones) (sources a)) ->
  derivable Σ (j_ty Γ (ty_of (hom_of (along self d es a σ τ h ones t)))).
Proof.
  intros checked A based formed plugs. unfold along. fold A.
  pose proof (SimultaneousWhiskDirectedTyping.formed_type_view Σ Γ A formed) as type_eq.
  pose proof (SimultaneousWhiskDirectedTyping.formed_view_gap Σ Γ A formed) as gap.
  destruct (SimultaneousWhiskDirectedTyping.map_view_base A based) as (Xs & Z & base).
  destruct (view A) as [base' g fs]. cbn [base_of] in base. subst base'.
  rewrite <- type_eq in formed.
  exact (simultaneous_whisk_type_formed Σ Γ Xs Z g fs _ t checked gap plugs formed).
Qed.

(* The recorded source actions determine the flattened input boundary. The
   positive-dimensional faces change neither the input list nor the target. *)
Lemma simultaneous_whisk_base Xs Z g fs ps t :
  let R := ty_of (hom_of (whisk ps None (Cel (Hom (Some (Xs,Z)) g fs) t))) in
  of_maps R /\ base_type R = (flat_ins Xs ps, Z).
Proof.
  cbn zeta.
  assert (base : base_of (view (ty_of (hom_of (whisk ps None (Cel (Hom (Some (Xs,Z)) g fs) t))))) =
    Some (flat_ins Xs ps, Z)).
  { rewrite view_ty_of_base. destruct (trivial ps None) eqn:active.
    - rewrite trivial_input_whisk by exact active. cbn [hom_of base_of].
      now rewrite SimultaneousWhiskFormation.flat_inputs_without_plugs by exact active.
    - rewrite whisk_disk_exact by exact active. reflexivity. }
  set (A := ty_of (hom_of (whisk ps None (Cel (Hom (Some (Xs,Z)) g fs) t)))) in base |- *.
  assert (based : of_maps A).
  { clearbody A. induction A; cbn [of_maps view base_of] in *; [discriminate|exact I|now apply IHA]. }
  split; [exact based|]. rewrite map_type_base in base by exact based. now injection base.
Qed.

Lemma ordinary_along_base self d es a σ τ h ones t :
  let A := sub_ty (at_ τ) (atom_ty a) in
  of_maps A ->
  let R := ty_of (hom_of (along self d es a σ τ h ones t)) in
  of_maps R /\ base_type R =
    (flat_ins (fst (base_type A)) (map (source_map self d es σ τ h ones) (sources a)), snd (base_type A)).
Proof.
  intros A based R. unfold R, along. fold A.
  pose proof (map_type_base A based) as base.
  destruct (base_type A) as [Xs Z]. destruct (view A) as [base' g fs].
  cbn [base_of] in base. subst base'.
  exact (simultaneous_whisk_base Xs Z g fs _ t).
Qed.
