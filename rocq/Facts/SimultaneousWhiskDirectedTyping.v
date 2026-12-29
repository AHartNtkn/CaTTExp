(* Typing the actual simultaneous whisk on a directed multimap disk. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionReflexivityTyping ReflexivityDirected ReflexivityTemplate
  SimultaneousWhiskArguments SimultaneousWhiskDisk SimultaneousWhiskDiskDirectedCell
  SimultaneousWhiskDiskInstance SimultaneousWhiskDiskResultShape SimultaneousWhiskDiskResultTyping
  SimultaneousWhiskDiskSyntax SimultaneousWhiskDiskTyping SimultaneousWhiskTemplate.
Import ListNotations.

Local Lemma directed_whisk_faces Xs Z g fs :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  directed (ty_of (Hom (Some (Xs,Z)) g fs)).
Proof.
  induction fs as [|[[k x] y] fs IH] using rev_ind; [exact (fun _ => I)|].
  intro typed. apply Forall_app in typed as [lower sole].
  pose proof (Forall_inv sole) as kind. cbn in kind. subst k.
  change (Hom (Some (Xs,Z)) g (fs ++ [(To,x,y)])) with (with_face (Hom (Some (Xs,Z)) g fs) To x y).
  rewrite reflexivity_type_add_face. split; [reflexivity|now apply IH].
Qed.

Lemma directed_whisk_disk_result_formed Σ Γ Xs Z g fs ps :
  definitions_ok Σ -> length ps <= length Xs -> g <= length Xs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs -> trivial ps None = false ->
  let H := Hom (Some (Xs,Z)) g fs in
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ty (whisk_disk_context ps H) (whisk_disk_result ps H)).
Proof.
  intros checked fit gap kinds active. induction fs as [|[[k x] y] fs IH] using rev_ind.
  - cbn zeta. intros _. rewrite whisk_disk_result_base, whisk_disk_context_base.
    now apply whisk_map_result_formed.
  - apply Forall_app in kinds as [directed top]. pose proof (Forall_inv top) as kind.
    cbn in kind. subst k. cbn zeta.
    set (H := Hom (Some (Xs,Z)) g fs).
    set (K := with_face H To x y).
    change (Hom (Some (Xs,Z)) g (fs ++ [(To,x,y)])) with K.
    intros formed.
    assert (lower : derivable Σ (j_ty Γ (ty_of H))).
    { unfold K in formed. rewrite reflexivity_type_add_face in formed.
      exact (Logic.proj1 (reflexivity_cell_premises _ _ _ _ _ _ _ formed)). }
    pose proof (IH directed lower) as smaller. fold H in smaller.
    set (C := whisk_disk_context ps H).
    set (C' := whisk_disk_context ps K).
    assert (ctx : derivable Σ (j_ctx C')).
    { apply reflexivity_context_extend.
      pose proof (whisk_disk_type_formed Σ Γ Xs Z g (fs ++ [(To,x,y)]) ps checked fit) as formation.
      exact (formation formed). }
    pose proof (whisk_disk_result_snoc Xs Z g fs ps To x y active) as step.
    cbn zeta in step. fold H K in step. rewrite step.
    assert (endpoints : forall last : bool,
      derivable Σ (j_tm C'
        (coh C (whisk_disk_result ps H)
          (var (if last then 1 else 2) :: vs 3 (length (whisk_disk_levels ps H))))
        (whisk_disk_result_domain ps H))).
    { intro last.
      pose proof (whisk_disk_result_at_endpoint Xs Z g fs ps last fit) as instance.
      cbn zeta in instance. fold H in instance. rewrite <- instance.
      apply reflexivity_apply_coherence.
      - exact smaller.
      - exact (directed_whisk_disk_coherent Xs Z g fs ps fit gap directed active).
      - exact (whisk_disk_endpoint_substitution Σ Xs Z g fs ps To x y last checked ctx). }
    apply reflexivity_cell_formation.
    + pose proof (whisk_disk_domain_weaken Xs Z g fs ps fit) as weaken.
      cbn zeta in weaken. fold H in weaken. rewrite weaken.
      assert (context_shape : C' = [whisk_disk_type ps K; wk_ty 1 (whisk_disk_type ps H)] ++ C).
      { unfold C'. unfold whisk_disk_context at 1.
        pose proof (whisk_disk_argument_context_snoc Xs Z g fs ps To x y) as tail.
        cbn zeta in tail. fold H K in tail. now rewrite tail. }
      fold C'. rewrite context_shape in ctx |- *.
      exact (SimultaneousWhiskDiskTyping.weaken_type_checked Σ C
        [whisk_disk_type ps K; wk_ty 1 (whisk_disk_type ps H)] _ checked ctx smaller).
    + exact (endpoints false).
    + exact (endpoints true).
    + apply whisk_disk_result_domain_gap, directed_whisk_faces. exact directed.
Qed.

Theorem simultaneous_directed_whisk_typed Σ Γ Xs Z g fs ps t :
  definitions_ok Σ -> g <= length Xs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  typed_input_plugs Σ Γ Xs ps ->
  let H := Hom (Some (Xs,Z)) g fs in
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ t (ty_of H)) ->
  let R := whisk ps None (Cel H t) in
  derivable Σ (j_ty Γ (ty_of (hom_of R))) /\ derivable Σ (j_tm Γ (term R) (ty_of (hom_of R))).
Proof.
  intros checked gap directed plugs H formed typed R.
  destruct (trivial ps None) eqn:active.
  - assert (same : R = Cel H t).
    { unfold R. change (whisk ps None (Cel H t)) with (whisk_ (S (S (dim H))) ps None (Cel H t)).
      generalize (S (dim H)) as fuel. intro fuel. cbn [whisk_]. now rewrite active. }
    rewrite same. now split.
  - pose proof (typed_plugs_fit _ _ _ _ plugs) as fit.
    destruct (whisk_disk_application_inputs Σ Γ Xs Z g fs ps t checked formed typed plugs active)
      as (term_eq & subst & instance).
    fold H R in term_eq, instance. fold H in subst.
    pose proof (directed_whisk_disk_result_formed Σ Γ Xs Z g fs ps checked fit gap directed active formed) as generic.
    fold H in generic. split.
    + rewrite <- instance. exact (substitute_complete_type Σ checked _ Γ _ _ subst generic).
    + rewrite term_eq, <- instance. apply reflexivity_apply_coherence; try assumption.
      exact (directed_whisk_disk_coherent Xs Z g fs ps fit gap directed active).
Qed.

Local Lemma formed_type_view Σ Γ A :
  derivable Σ (j_ty Γ A) -> ty_of (view A) = A.
Proof.
  destruct A as [|Xs Z|k g A t u]; [reflexivity|reflexivity|].
  intro formed.
  change (ty_of (with_face (set_gap g (view A)) k t u) = cell k g A t u).
  now rewrite reflexivity_type_add_face, (reflexivity_view_at_formed _ _ _ _ _ _ _ formed).
Qed.

Local Lemma directed_view_faces A :
  directed A -> Forall (fun f : kind * tm * tm => fst (fst f) = To) (faces (view A)).
Proof.
  induction A as [|Xs Z|k g A IH t u]; cbn [directed view faces]; intro typed; try constructor.
  apply Forall_app. destruct typed as [kind lower]. split; [now apply IH|].
  constructor; [exact kind|constructor].
Qed.

Local Lemma formed_view_gap Σ Γ A :
  derivable Σ (j_ty Γ A) -> gap_of (view A) <= length (inputs (view A)).
Proof.
  destruct A as [|Xs Z|k g A t u]; intros formed; try apply Nat.le_0_l.
  exact (reflexivity_view_gap_bound Σ Γ k g A t u formed).
Qed.

Local Lemma map_view_base A :
  of_maps A -> exists Xs Z, base_of (view A) = Some (Xs,Z).
Proof. induction A as [|Xs Z|k g A IH t u]; cbn [of_maps view base_of]; [tauto|now exists Xs,Z|exact IH]. Qed.

Theorem ordinary_directed_along_formation Σ Γ self d es a σ τ h ones t :
  definitions_ok Σ ->
  let A := sub_ty (at_ τ) (atom_ty a) in
  of_maps A -> directed A ->
  derivable Σ (j_ty Γ A) ->
  derivable Σ (j_tm Γ t A) ->
  typed_input_plugs Σ Γ (inputs (view A)) (map (source_map self d es σ τ h ones) (sources a)) ->
  let R := along self d es a σ τ h ones t in
  derivable Σ (j_ty Γ (ty_of (hom_of R))) /\ derivable Σ (j_tm Γ (term R) (ty_of (hom_of R))).
Proof.
  intros checked A based direct formed typed plugs R.
  unfold R, along. fold A.
  pose proof (formed_type_view Σ Γ A formed) as type_eq.
  pose proof (directed_view_faces A direct) as kinds.
  pose proof (formed_view_gap Σ Γ A formed) as gap.
  destruct (map_view_base A based) as (Xs & Z & base).
  destruct (view A) as [base' g fs] eqn:shape.
  cbn [base_of] in base. subst base'.
  rewrite <- type_eq in formed, typed.
  exact (simultaneous_directed_whisk_typed Σ Γ Xs Z g fs _ t checked gap kinds plugs formed typed).
Qed.
