(* Substitution in the generated point and telescope of lift and morphism contractions. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import SignaturePlacedContextSubstitution SignatureSourceSubstitution
  MorphismContextSubstitution LiftRenaming LiftSignatureSubstitution
  PlacesAmbientPlacement PlacesAmbientSyntax ConeSubstitution RuleWidths
  SignatureContextSubstitution SourceSubstitution StructureSourceSubstitution.
Import ListNotations.

Lemma lift_mor_context_placed_substitution f m d es σ τ {bz} :
  all_entries m [] [] bz es ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  sub_ctx f (mor_ctx (Sg d es) σ τ (one_mor d es σ)) =
  mor_ctx (sub_sg f (Sg d es)) (sub_args f σ) (sub_args f τ)
    (one_mor d (substitute_entries f es) (sub_args f σ)).
Proof.
  intros placed widthσ widthτ.
  rewrite (mor_ctx_placed_substitution f m d es σ τ (one_mor d es σ) (bz := bz)) by (try assumption; apply one_mor_length).
  rewrite (one_mor_placed_substitution f m d es σ (bz := bz)) by
    (try assumption; exact (placed_signature_cut_atoms_substitution f d m [] [] bz es placed)).
  reflexivity.
Qed.

Local Lemma lift_mor_context_substitution n f m d es σ τ {bz} :
  all_entries m [] [] bz es -> scoped_sg n (Sg d es) -> scoped_ctx n (sg_ctx es) ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  sub_ctx f (mor_ctx (Sg d es) σ τ (one_mor d es σ)) =
  mor_ctx (sub_sg f (Sg d es)) (sub_args f σ) (sub_args f τ)
    (one_mor d (substitute_entries f es) (sub_args f σ)).
Proof. intros. eapply lift_mor_context_placed_substitution; eassumption. Qed.

Lemma lift_contraction_data_substitution n f m d es s {bz} :
  all_entries m [] [] bz es -> scoped_sg n (Sg d es) -> scoped_ctx n (sg_ctx es) ->
  length s = total entry_size es ->
  let P := Sg d es in
  let Q := sub_sg f P in
  let t := sub_args f s in
  let '(σ, τ) := match d with First => (gens P, s) | Last => (s, gens P) end in
  let '(σ', τ') := match d with First => (gens Q, t) | Last => (t, gens Q) end in
  sub_ctx f (mor_ctx P σ τ (one_mor d es σ)) =
  mor_ctx Q σ' τ' (one_mor d (entries Q) σ') /\
  sub_args f (lifts P s (sg_mor P)) = lifts Q t (sg_mor Q).
Proof.
  intros placed scope display width. cbv zeta.
  pose proof (LiftRenaming.gens_length (Sg d es)) as width_generators.
  destruct d; cbn [dir_of entries]; split.
  - rewrite <- LiftRenaming.gens_substitution.
    eapply lift_mor_context_substitution; eassumption.
  - rewrite substituted_signature_mor_size. apply LiftRenaming.lifts_substitution.
  - rewrite <- LiftRenaming.gens_substitution.
    eapply lift_mor_context_substitution; eassumption.
  - rewrite substituted_signature_mor_size. apply LiftRenaming.lifts_substitution.
Qed.

Lemma morphism_contraction_data_substitution n f m d es s {bz} :
  all_entries m [] [] bz es -> scoped_sg n (Sg d es) -> scoped_ctx n (sg_ctx es) ->
  length s = total entry_size es ->
  let P := Sg d es in let Q := sub_sg f P in
  let k := sg_size P in let k' := sg_size Q in
  let t := sub_args f s in
  let ones := one_mor d es s in let ones' := one_mor d (entries Q) t in
  sub_ctx f (mor_ctx (wk_sg k P) (wks k s) (vs 0 k) (wks k ones) ++ sg_ctx es) =
    mor_ctx (wk_sg k' Q) (wks k' t) (vs 0 k') (wks k' ones') ++ sg_ctx (entries Q) /\
  sub_args f (ones ++ s) = ones' ++ t.
Proof.
  intros placed scope display width P Q k k' t ones ones'.
  pose proof (one_mor_checked_substitution n f m d es s placed scope display
    (placed_signature_cut_atoms_substitution f d m [] [] bz es placed) width) as identity.
  fold t ones in identity.
  change (sub_args f ones = ones') in identity.
  assert (same_width : k' = k) by apply substituted_signature_entry_size.
  rewrite same_width. split.
  - pose proof (placed_signature_context_action f d m [] [] bz es placed [] es eq_refl) as displayed.
    fold P Q in displayed.
    rewrite sub_ctx_app, sg_ctx_length, <- displayed.
    change (total entry_size es) with k. f_equal.
    set (W := wk_sg k P).
    assert (rebuild : Sg d (entries W) = W) by reflexivity.
    destruct (morphism_signature_weakening n k d es m placed scope display)
      as (placedW & scopeW & displayW).
    cbv zeta in placedW, scopeW, displayW. fold P W in placedW, scopeW, displayW.
    assert (widthW : total entry_size (entries W) = k).
    { change (sg_size W = k). unfold W. rewrite ConeSubstitution.wk_sg_as_sub, substituted_signature_entry_size. reflexivity. }
    assert (morW : total mor_size (entries W) = sg_mor P).
    { exact (RuleWidths.wk_signature_mor_length k P). }
    pose proof (mor_ctx_checked_substitution (k + n) (up_sub k f) m d (entries W)
      (wks k s) (vs 0 k) (wks k ones) placedW) as moved.
    rewrite rebuild in moved.
    rewrite moved; [|exact scopeW|exact displayW| | |].
    + unfold W. rewrite subst_weakened_signature. unfold wks. rewrite !subst_wk_args, subst_vs_local by lia.
      now rewrite identity.
    + unfold wks. rewrite length_map, widthW. exact width.
    + unfold vs. now rewrite length_map, length_seq, widthW.
    + unfold wks. rewrite length_map, morW. apply one_mor_length.
  - unfold sub_args at 1. rewrite map_app. fold (sub_args f ones) t. now rewrite identity.
Qed.

Lemma sub_lift_tel f P s :
  sub_tel f (eLift P s) = eLift (sub_sg f P) (sub_args f s).
Proof. reflexivity. Qed.

Lemma sub_morphism_tel f P s :
  sub_tel f (eMor P s) = eMor (sub_sg f P) (sub_args f s).
Proof. reflexivity. Qed.

Lemma checked_lift_contraction_image Σ Ω target f d es s ps qs K :
  let P := Sg d es in let Q := sub_sg f P in
  first_or_last P -> scoped_sg (length Ω) P -> scoped_ctx (length Ω) (sg_ctx es) ->
  contracts_to Ω (eLift P s) = Some K -> subst_ok Ω s (sg_ctx es) = Some ps ->
  subst_ok target (sub_args f s) (sg_ctx (entries Q)) = Some qs ->
  Forall (derivable Σ) (sg_ok target Q) -> Forall (derivable Σ) qs ->
  exists K',
    contracts_to target (sub_tel f (eLift P s)) = Some K' /\
    telescope K' = sub_ctx f (telescope K) /\ point_ K' = sub_args f (point_ K) /\
    Forall (derivable Σ) (premises K').
Proof.
  intros P Q placed scope context row args args_image signature_ok typed_args.
  destruct (first_or_last_entries _ placed) as [bz entries_ok].
  pose proof (subst_ok_length _ _ _ _ args) as width. rewrite sg_ctx_length in width.
  pose proof (lift_contraction_data_substitution (length Ω) f _ d es s
    entries_ok scope context width) as data.
  rewrite sub_lift_tel. fold Q.
  unfold P in row. destruct d;
    cbn [contracts_to dir_of entries] in row; rewrite args in row; injection row as <-.
  all: unfold contracts_to; cbv beta iota zeta; rewrite args_image; cbn [option_map].
  all: eexists; split; [reflexivity|].
  all: cbv beta iota zeta in data; destruct data as [telescope_image point_image].
  all: split; [symmetry; exact telescope_image|]; split; [symmetry; exact point_image|].
  all: cbn [premises]; constructor.
  all: try solve [apply Forall_app; now split].
  all: eapply derive; [apply r_side; now apply first_or_last_ambient_substitution|constructor].
Qed.

Lemma checked_morphism_contraction_image Σ Ω target f d es s ps qs K :
  let P := Sg d es in let Q := sub_sg f P in
  any_signature P -> scoped_sg (length Ω) P -> scoped_ctx (length Ω) (sg_ctx es) ->
  contracts_to Ω (eMor P s) = Some K -> subst_ok Ω s (sg_ctx es) = Some ps ->
  subst_ok target (sub_args f s) (sg_ctx (entries Q)) = Some qs ->
  Forall (derivable Σ) (sg_ok target Q) -> Forall (derivable Σ) qs ->
  exists K',
    contracts_to target (sub_tel f (eMor P s)) = Some K' /\
    telescope K' = sub_ctx f (telescope K) /\ point_ K' = sub_args f (point_ K) /\
    Forall (derivable Σ) (premises K').
Proof.
  intros P Q placed scope context row args args_image signature_ok typed_args.
  destruct (any_signature_entries _ placed) as [bz entries_ok].
  pose proof (subst_ok_length _ _ _ _ args) as width. rewrite sg_ctx_length in width.
  pose proof (morphism_contraction_data_substitution (length Ω) f AnySignature d es s
    entries_ok scope context width) as data.
  assert (args_P : subst_ok Ω s (sg_ctx (entries P)) = Some ps) by exact args.
  unfold contracts_to in row. cbv beta iota zeta in row.
  rewrite args_P in row. injection row as <-.
  rewrite sub_morphism_tel. fold Q.
  unfold contracts_to. cbv beta iota zeta. rewrite args_image. cbn [option_map].
  eexists. split; [reflexivity|].
  cbv zeta in data. destruct data as [telescope_image point_image].
  split; [symmetry; exact telescope_image|]. split; [symmetry; exact point_image|].
  cbn [premises]. constructor.
  - eapply derive; [apply r_side; now apply any_signature_ambient_substitution|constructor].
  - apply Forall_app. now split.
Qed.
