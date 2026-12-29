(* The standalone naturality side judgment and the protected prefix in (mor). *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Renaming.
From CaTTExp.Facts Require Import PlacesAmbientNaturality PlacesAmbientPlacement RenamingSyntax
  Substitution TypedRenaming.
Import ListNotations.

Local Definition two_objects := [star; star].
Local Definition carrier_signature := Sg First [carrier].
Local Definition interchange_objects (i : nat) : nat :=
  match i with 0 => 1 | 1 => 0 | _ => i end.
Local Definition carrier_motive := maps [] (var 1).

Local Lemma two_objects_formed Σ : derivable Σ (j_ctx two_objects).
Proof.
  unfold two_objects.
  apply (derive _ _ [j_ty [star] star]); [constructor|].
  constructor; [|constructor].
  apply (derive _ _ [j_ctx [star]]); [constructor|].
  constructor; [|constructor].
  apply (derive _ _ [j_ty [] star]); [constructor|].
  constructor; [|constructor].
  apply (derive _ _ [j_ctx []]); [constructor|].
  constructor; [|constructor]. apply (derive _ _ []); constructor.
Qed.

Lemma interchange_objects_typed Σ :
  typed_renaming Σ two_objects two_objects interchange_objects.
Proof.
  split; [apply two_objects_formed|]. split; [apply two_objects_formed|].
  intros [|[|i]] A found; try (destruct i; discriminate).
  all: injection found as <-; now exists star.
Qed.

Local Lemma two_objects_variable Σ i :
  i < 2 -> derivable Σ (j_tm two_objects (var i) star).
Proof.
  intros bound.
  apply (derive _ _ [j_ctx two_objects]).
  - apply r_tm. destruct i as [|[|i]]; try reflexivity; lia.
  - constructor; [apply two_objects_formed|constructor].
Qed.

Local Lemma nullary_motive_formed Σ i :
  i < 2 -> derivable Σ (j_ty two_objects (maps [] (var i))).
Proof.
  intros inside.
  apply (derive _ _ [j_ctx two_objects; j_tm two_objects (var i) star]).
  - apply r_maps.
  - constructor; [apply two_objects_formed|].
    constructor; [now apply two_objects_variable|constructor].
Qed.

Lemma interchange_motives_formed Σ :
  derivable Σ (j_ty two_objects carrier_motive) /\
  derivable Σ (j_ty two_objects (ren_ty interchange_objects carrier_motive)).
Proof.
  split.
  - change (derivable Σ (j_ty two_objects (maps [] (var 1)))).
    apply nullary_motive_formed. lia.
  - change (derivable Σ (j_ty two_objects (maps [] (var 0)))).
    apply nullary_motive_formed. lia.
Qed.

Local Lemma dummy_not_covariant :
  ~ cov (dummies (sg_mor carrier_signature) ++ entries carrier_signature) [] None (var 0).
Proof.
  intro covariance. inversion covariance; subst.
  - match goal with fixed_target : fixed _ _ _ (var 0) |- _ =>
      inversion fixed_target; subst
    end.
    + match goal with weakened : over_ctx _ (var 0) |- _ => destruct weakened as [t same] end.
      destruct t; cbn [wk ren tr_tm] in same; try discriminate.
    + contradiction.
  - match goal with place : is_place _ _ |- _ => apply place; reflexivity end.
Qed.

Lemma standalone_natural_before_interchange Σ :
  derivable Σ (j_natural two_objects carrier_signature carrier_motive no_families).
Proof.
  apply (derive _ _ []).
  - apply r_natural. apply displayed_maps.
    + exact I.
    + constructor.
    + apply cov_carrier. discriminate.
  - constructor.
Qed.

(* Renaming the whole raw motive sends its carrier target to the dummy
   for the morphism component. The scope and type of the motive still hold. *)
Lemma standalone_natural_after_interchange_refused Σ :
  ~ derivable Σ (j_natural two_objects carrier_signature (ren_ty interchange_objects carrier_motive) no_families).
Proof.
  change (~ derivable Σ (j_natural two_objects carrier_signature (maps [] (var 0)) no_families)).
  intros derived. inversion derived as [J ps row premises]; subst.
  inversion row; subst.
  match goal with present : displayed_natural _ _ _ |- _ =>
    inversion present; subst; try discriminate
  end.
  now apply dummy_not_covariant.
Qed.

(* In the actual (mor) premise, the ambient swap moves the source
   from slot 2 to slot 3 and leaves the carrier at slot 1. The domain
   of the morphism changes with the contracted structure. *)
Local Definition morphism_telescope i := [maps [var (S i)] (var 0); star].
Local Definition morphism_motive := maps [var 2] (var 1).

Local Lemma unary_map_formed Σ Γ i j :
  derivable Σ (j_ctx Γ) ->
  nth_error Γ i = Some star -> nth_error Γ j = Some star ->
  derivable Σ (j_ty Γ (maps [var i] (var j))).
Proof.
  intros formed source target.
  apply (derive _ _ [j_ctx Γ; j_tm Γ (var j) star; j_tm Γ (var i) star]);
    [apply r_maps|].
  constructor; [exact formed|].
  constructor; [now apply (variable_derivable Σ Γ j star)|].
  constructor; [now apply (variable_derivable Σ Γ i star)|constructor].
Qed.

Local Lemma morphism_context_formed Σ i : i < 2 ->
  derivable Σ (j_ctx (morphism_telescope i ++ two_objects)).
Proof.
  intros inside.
  change (derivable Σ (j_ctx (maps [var (S i)] (var 0) :: star :: two_objects))).
  apply (derive _ _ [j_ty (star :: two_objects) (maps [var (S i)] (var 0))]);
    [apply r_ext|constructor; [|constructor]].
  apply unary_map_formed.
  - apply (derive _ _ [j_ty two_objects star]); [apply r_ext|constructor; [|constructor]].
    apply (derive _ _ [j_ctx two_objects]); [apply r_star|].
    constructor; [apply two_objects_formed|constructor].
  - destruct i as [|[|i]]; try reflexivity; lia.
  - reflexivity.
Qed.

Local Lemma morphism_motive_sources :
  Forall (over_ctx (sg_mor carrier_signature + sg_size carrier_signature))
    (fst (base_type morphism_motive)).
Proof. constructor; [now exists (var 0)|constructor]. Qed.

Local Lemma morphism_motive_place :
  is_place (dummies (sg_mor carrier_signature) ++ entries carrier_signature) 1.
Proof. discriminate. Qed.

Local Lemma displayed_morphism_motive :
  displayed_natural carrier_signature morphism_motive no_families.
Proof.
  apply displayed_maps; [exact I|apply morphism_motive_sources|].
  now apply cov_carrier, morphism_motive_place.
Qed.

Local Lemma displayed_morphism_motive_image :
  displayed_natural carrier_signature (maps [var 3] (var 1)) no_families.
Proof.
  destruct covariance_and_star_terms_ambient as [covariance values].
  exact (displayed_natural_ambient_substitution values covariance
    (fun i => var (interchange_objects i)) carrier_signature morphism_motive
    no_families displayed_morphism_motive).
Qed.

Local Definition carrier_morphism_row i :=
  Contraction
    (j_side (s_any carrier_signature) :: sg_ok two_objects carrier_signature ++
      [j_tm two_objects (var i) star; j_ctx two_objects])
    (morphism_telescope i)
    (one_mor First [carrier] [var i] ++ [var i])
    (fun C => j_natural (morphism_telescope i ++ two_objects) carrier_signature C no_families).

Local Lemma carrier_morphism_row_computed i :
  contracts_to two_objects (eMor carrier_signature [var i]) = Some (carrier_morphism_row i).
Proof. reflexivity. Qed.

Local Lemma checked_original_motive Σ :
  derivable Σ (j_ty (morphism_telescope 0 ++ two_objects) morphism_motive).
Proof. apply unary_map_formed; [apply morphism_context_formed; lia|reflexivity|reflexivity]. Qed.

Local Lemma checked_renamed_motive Σ :
  derivable Σ (j_ty (morphism_telescope 1 ++ two_objects) (maps [var 3] (var 1))).
Proof. apply unary_map_formed; [apply morphism_context_formed; lia|reflexivity|reflexivity]. Qed.

Local Lemma checked_original_guard Σ :
  derivable Σ (j_natural (morphism_telescope 0 ++ two_objects) carrier_signature morphism_motive no_families).
Proof.
  apply (derive _ _ []); [apply r_natural, displayed_morphism_motive|constructor].
Qed.

Local Lemma checked_renamed_guard Σ :
  derivable Σ (j_natural (morphism_telescope 1 ++ two_objects) carrier_signature
    (maps [var 3] (var 1)) no_families).
Proof.
  apply (derive _ _ []); [apply r_natural, displayed_morphism_motive_image|constructor].
Qed.

Lemma natural_interchange_under_morphism_prefix Σ :
  let moved_motive := ren_ty
    (up_ren (sg_mor carrier_signature + sg_size carrier_signature) interchange_objects)
    morphism_motive in
  exists K K',
    contracts_to two_objects (eMor carrier_signature [var 0]) = Some K /\
    contracts_to two_objects
      (sub_tel (fun i => var (interchange_objects i)) (eMor carrier_signature [var 0])) = Some K' /\
    telescope K' = ren_prefix interchange_objects (telescope K) /\
    derivable Σ (j_ty (telescope K ++ two_objects) morphism_motive) /\
    derivable Σ (condition K morphism_motive) /\
    derivable Σ (j_ty (telescope K' ++ two_objects) moved_motive) /\
    derivable Σ (condition K' moved_motive).
Proof.
  intros moved_motive. exists (carrier_morphism_row 0), (carrier_morphism_row 1).
  split; [apply carrier_morphism_row_computed|].
  split; [apply carrier_morphism_row_computed|].
  split; [reflexivity|].
  split; [exact (checked_original_motive Σ)|].
  split; [exact (checked_original_guard Σ)|].
  split; [exact (checked_renamed_motive Σ)|exact (checked_renamed_guard Σ)].
Qed.
