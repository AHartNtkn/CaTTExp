(* A carrier projected in an ordinary first signature has no El declaration. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import SourceMap SignaturePlacedContextSubstitution.
Import ListNotations.

Lemma ordinary_projected_carrier_no_el_in_entries es i p B m :
  all_entries m [] [] None es ->
  proj_of es i = Some (p,B) ->
  el_of es i = None.
Proof.
  intros entries_ok found.
  unfold proj_of, el_of, locate in *.
  destruct (locate_ [] es i) as [[[[later inner] earlier] part]|] eqn:position;
    [|discriminate].
  destruct later as [|newer later]; [discriminate|].
  destruct newer as [|target| | | | | | | | |], inner; try discriminate.
  destruct later as [|next remaining]; [reflexivity|].
  destruct next as [| |variance timing| | | | | | | |]; try reflexivity.
  destruct (locate_decomposition _ _ _ _ _ _ _ position) as (layout & _ & _).
  cbn [rev app] in layout. rewrite <- !app_assoc in layout. cbn [app] in layout.
  assert (suffix : all_entries m [] [] None (el variance timing :: proj target :: carrier :: earlier)).
  { eapply (SignaturePlacedContextSubstitution.all_entries_suffix _ _ _ _ (rev remaining)).
    now rewrite layout. }
  inversion suffix as [|? ? ? ? ? ? _ entry_valid]; subst.
  inversion entry_valid; subst. contradiction.
Qed.

Theorem ordinary_projected_carrier_no_el es i p B :
  placed FirstOnly [] [] None (Sg First es) ->
  proj_of es i = Some (p,B) ->
  el_of es i = None.
Proof.
  intros placed_es found.
  inversion placed_es; subst.
  eapply ordinary_projected_carrier_no_el_in_entries; eassumption.
Qed.

From CaTTExp.Facts Require Import CarrierProjectionStep ProjectionSubstitution
  ResidualFormation ResultTypeFormation TypedRenaming.

Local Lemma projected_carrier_lookup es i p B :
  proj_of es i = Some (p,B) ->
  exists j A, p = var j /\ nth_error (sg_ctx es) j = Some A /\
    wk_ty (S j) A = mapT (var i) B.
Proof.
  intro projection.
  destruct (ProjectionSubstitution.projection_decomposition _ _ _ _ projection)
    as (before & target & earlier & -> & -> & -> & ->).
  set (j := total entry_size before).
  exists j, (maps [var 0] target).
  replace (j+1-1) with j by lia. split; [reflexivity|]. split.
  - unfold j at 1. rewrite <- Nat.add_0_r at 1.
    rewrite CarrierProjectionStep.signature_lookup_after_prefix. reflexivity.
  - replace (j+1) with (S j) by lia.
    change (mapT (var (S j + 0)) (wk (S j) target) = mapT (var (S j)) (wk (S j) target)).
    now rewrite Nat.add_0_r.
Qed.

Local Lemma projected_carrier_types_from_arrow Sigma Gamma X B p :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma X star) /\ derivable Sigma (j_tm Gamma B star).
Proof.
  intros checked p_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked p_type)) as type.
  apply maps_formation_iff in type as [_ [B_type X_types]].
  exact (conj (Forall_inv X_types) B_type).
Qed.

Theorem ordinary_projected_carrier_typed Sigma Gamma es i p B :
  definitions_ok Sigma -> first_signature_over Sigma Gamma es ->
  proj_of es i = Some (p,B) ->
  let F := sg_ctx es ++ Gamma in
  derivable Sigma (j_tm F (var i) star) /\
  derivable Sigma (j_tm F B star) /\
  derivable Sigma (j_tm F p (mapT (var i) B)).
Proof.
  intros checked formed projection F.
  destruct (projected_carrier_lookup es i p B projection) as (j & A & -> & lookup & type).
  assert (context : derivable Sigma (j_ctx F)).
  { unfold F. inversion formed as [entries dir premises]; subst.
    exact (Forall_inv premises). }
  assert (full_lookup : nth_error F j = Some A).
  { unfold F. rewrite nth_error_app1; [exact lookup|].
    apply nth_error_Some. now rewrite lookup. }
  pose proof (variable_derivable Sigma F j A context full_lookup) as typed.
  rewrite type in typed.
  destruct (projected_carrier_types_from_arrow _ _ _ _ _ checked typed) as [X_type B_type].
  exact (conj X_type (conj B_type typed)).
Qed.

From CaTTExp.Facts Require Import SubstitutionInduction.

Theorem ordinary_projected_carrier_argument_images Sigma Gamma es i p B args :
  definitions_ok Sigma ->
  proj_of es i = Some (p,B) ->
  derivable Sigma (j_args Gamma args (sg_ctx es)) ->
  let X' := sub (at_ args) (var i) in
  let B' := sub (at_ args) B in let p' := sub (at_ args) p in
  derivable Sigma (j_tm Gamma X' star) /\
  derivable Sigma (j_tm Gamma B' star) /\
  derivable Sigma (j_tm Gamma p' (mapT X' B')).
Proof.
  intros checked projection model X' B' p'.
  destruct (projected_carrier_lookup es i p B projection) as (j & A & -> & lookup & type).
  pose proof (typed_argument_images Sigma Gamma (sg_ctx es) args model j A lookup) as typed.
  rewrite type in typed.
  change (derivable Sigma (j_tm Gamma p' (mapT X' B'))) in typed.
  destruct (projected_carrier_types_from_arrow _ _ _ _ _ checked typed) as [X_type B_type].
  exact (conj X_type (conj B_type typed)).
Qed.
