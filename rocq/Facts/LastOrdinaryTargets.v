(* Nested ordinary comma and pullback targets in Last signatures. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientOperationFormation LastCommaCovariance
  PlacesAmbientSyntax SliceProjectionSteps SourceMap SourceSubstitution Substitution.
Import ListNotations.

(* The maps in the comma are checked by the signature context. Placement only
   examines its two legs and their common target. *)
Inductive ordinary_comma_target (es : list entry) : tm -> Prop :=
| ordinary_target_ambient X : ordinary_comma_target es (wk (total entry_size es) X)
| ordinary_target_carrier i : carrier_at es i -> ordinary_comma_target es (var i)
| ordinary_target_comma flip g N X C n x :
    ordinary_comma_target es N -> ordinary_comma_target es X -> ordinary_comma_target es C ->
    ordinary_comma_target es (gen (comma_ob_sg flip g N X C n x) 0)
| ordinary_target_pullback E S C p q :
    ordinary_comma_target es E -> ordinary_comma_target es S -> ordinary_comma_target es C ->
    ordinary_comma_target es (pull E S C p q).

Local Lemma shifted_pullback k E S C p q :
  wk k (pull E S C p q) = pull (wk k E) (wk k S) (wk k C) (wk k p) (wk k q).
Proof.
  unfold pull. rewrite wk_as_sub at 1. rewrite subst_pull_part. now rewrite <- !wk_as_sub.
Qed.

Local Lemma covariance_after_two_prefixes inner outer es Z :
  (forall prefix, cov (prefix ++ es) [] None (wk (total entry_size prefix) Z)) ->
  cov (inner ++ (outer ++ es)) [] None (wk (total entry_size inner) (wk (total entry_size outer) Z)).
Proof.
  intros preserving. rewrite wk_add, <- total_entry_size_app, app_assoc.
  apply preserving.
Qed.

Theorem ordinary_comma_target_after_prefix es Z :
  ordinary_comma_target es Z -> forall prefix,
  cov (prefix ++ es) [] None (wk (total entry_size prefix) Z).
Proof.
  induction 1 as [X|i carrier_found|flip g N X C n x N_shape N_IH X_shape X_IH C_shape C_IH
    |E S C p q E_shape E_IH S_shape S_IH C_shape C_IH]; intros prefix.
  - apply covariance_of_fixed_after_prefix. now exists X.
  - now apply covariance_of_carrier_after_prefix.
  - rewrite wk_as_sub, comma_gen_substitution, <- !wk_as_sub.
    set (k := total entry_size prefix).
    destruct flip; apply covariance_of_ordinary_comma.
    + exact (covariance_after_two_prefixes [carrier] prefix es X X_IH).
    + exact (covariance_after_two_prefixes [canonical_first (wk k X); carrier] prefix es N N_IH).
    + exact (covariance_after_two_prefixes
        [canonical_second (wk k N); canonical_first (wk k X); carrier] prefix es C C_IH).
    + exact (covariance_after_two_prefixes [carrier] prefix es N N_IH).
    + exact (covariance_after_two_prefixes [canonical_first (wk k N); carrier] prefix es X X_IH).
    + exact (covariance_after_two_prefixes
        [canonical_second (wk k X); canonical_first (wk k N); carrier] prefix es C C_IH).
  - rewrite shifted_pullback. set (k := total entry_size prefix).
    apply covariance_of_pull.
    + exact (covariance_after_two_prefixes [carrier] prefix es E E_IH).
    + exact (covariance_after_two_prefixes [canonical_first (wk k E); carrier] prefix es S S_IH).
    + exact (covariance_after_two_prefixes
        [canonical_second (wk k S); canonical_first (wk k E); carrier] prefix es C C_IH).
Qed.

Lemma ordinary_comma_target_covariant es Z :
  ordinary_comma_target es Z -> cov es [] None Z.
Proof.
  intro shape. pose proof (ordinary_comma_target_after_prefix es Z shape []) as placed.
  cbn [app total] in placed. now rewrite wk_zero in placed.
Qed.

Lemma ordinary_comma_target_not_total es Z :
  ordinary_comma_target es Z -> not_total es Z.
Proof.
  destruct 1 as [X|i carrier_found| | ].
  - destruct X; try exact I.
    change (not_total es (var (total entry_size es + n))).
    intros place. exfalso. apply place, comp_index_outside. lia.
  - intros _. exact carrier_found.
  - exact I.
  - exact I.
Qed.

Lemma ordinary_comma_target_substitution f es Z :
  ordinary_comma_target es Z ->
  ordinary_comma_target (substitute_entries f es) (sub (up_sub (total entry_size es) f) Z).
Proof.
  induction 1.
  - rewrite sub_wk_ambient, <- (substitute_entries_size f es). constructor.
  - change (ordinary_comma_target (substitute_entries f es) (up_sub (total entry_size es) f i)).
    rewrite up_sub_keeps by now apply carrier_at_inside.
    apply ordinary_target_carrier. now apply carrier_at_substituted_entries.
  - rewrite comma_gen_substitution. now apply ordinary_target_comma.
  - unfold pull at 1. rewrite subst_pull_part. now apply ordinary_target_pullback.
Qed.
