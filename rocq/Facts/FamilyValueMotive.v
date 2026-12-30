(* The boundary of a family-valued atom's generic motive. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyValueSourceActions MorphismSourceWeakening OrdinaryFieldFormation
  RecordedOperationFormation RecordedSignatureSyntax RuleWidths SourceSubstitution.
Import ListNotations.

Lemma recorded_value_source_domain d es σ τ h ones w r :
  recorded es (val_total w) (Some r) -> length σ = total entry_size es ->
  exists f, source_map self_pull d es σ τ h ones (of_value w (Some r)) =
    Some ([sub (at_ σ) (val_total w)], f).
Proof.
  intros recorded width.
  destruct w as [X t N F|N F|Z P].
  - rewrite value_object_source_map by exact I. now apply object_source_domain_at_record.
  - rewrite value_object_source_map by exact I. now apply object_source_domain_at_record.
  - destruct recorded as [_ [lowered image]].
    set (a := total entry_size (source_later es r)).
    assert (bound : a <= length σ).
    { rewrite width. unfold a, source_later. pose proof (total_split entry_size (length es-r) es). lia. }
    assert (source : sub (at_ (skipn a σ)) (unwk a (gen P 0)) = sub (at_ σ) (gen P 0)).
    {
      change (wk a lowered = gen P 0) in image. rewrite <- image, unwk_wk.
      now rewrite instantiate_weakened_prefix_source.
    }
    cbn [source_map]. eexists. f_equal. f_equal. exact (f_equal (fun t => [t]) source).
Qed.

Lemma family_value_motive_base_as_object d es A w r σ ones :
  of_maps A -> length σ = total entry_size es ->
  recorded es (val_total w) r ->
  (r <> None -> Forall (fun F => length (data F) = fib_size) (value_families w)) ->
  let C := gen_C self_pull d es (family_value_atom A w r) σ ones in
  let B := gen_C self_pull d es (family_object_atom A w r) σ ones in
  of_maps C /\ base_type C = base_type B.
Proof.
  intros based width record widths C B.
  pose proof (ordinary_field_motive_base d es (family_value_atom A w r) σ ones based) as [formed left].
  pose proof (ordinary_field_motive_base d es (family_object_atom A w r) σ ones based) as [_ right].
  split; [exact formed|]. unfold C, B. rewrite left, right.
  cbv beta iota zeta. cbn [atom_ty].
  set (n := total entry_size es). set (m := total mor_size es). set (k := n+m).
  set (W := entries (wk_sg k (Sg d es))).
  set (w' := tr_value (nat -> nat) (fun f i => var (f i)) up_ren (wk_in n k) w).
  set (σ' := map (wk k) σ). set (τ' := vs m n). set (h' := vs 0 m).
  set (one' := map (wk k) ones).
  cbn [wk_atom sources map family_value_atom family_object_atom].
  fold n m k W w' σ' τ' h' one'.
  destruct r as [r|]; [|reflexivity].
  assert (same : val_total w' = ren (wk_in n k) (val_total w))
    by (unfold w'; apply value_total_renaming, widths; discriminate).
  assert (recordW : recorded W (val_total w') (Some r)).
  { rewrite same. exact (recorded_object_weakening d es r k (val_total w) record). }
  assert (widthW : length σ' = total entry_size W).
  { unfold σ', W. now rewrite length_map, width, weakened_signature_size. }
  destruct (recorded_value_source_domain d W σ' τ' h' one' w' r recordW widthW) as [f image].
  set (X := ren (wk_in n k) (val_total w)).
  assert (object_record : recorded W X (Some r)) by exact
    (recorded_object_weakening d es r k (val_total w) record).
  destruct (object_source_domain_at_record W σ' τ' h' one' X r d object_record widthW)
    as [g observed].
  set (Xs := fst (base_type (wk_ty m A))).
  set (Z := snd (base_type (wk_ty m A))).
  set (domain := fun p => (flat_ins Xs [p], Z)).
  change (domain (source_map self_pull d W σ' τ' h' one' (of_value w' (Some r))) =
    domain (source_map self_pull d W σ' τ' h' one' (of_ty X (Some r)))).
  transitivity (domain (Some ([sub (at_ σ') (val_total w')], f))).
  - exact (f_equal domain image).
  - transitivity (domain (Some ([sub (at_ σ') X], g))).
    + destruct Xs as [|V Xs]; [reflexivity|].
      exact (f_equal (fun U => (sub (at_ σ') U :: flat_ins Xs [], Z)) same).
    + exact (eq_sym (f_equal domain observed)).
Qed.

Theorem family_value_motive_natural d es A w r σ ones :
  of_maps A -> length σ = total entry_size es ->
  recorded es (val_total w) r ->
  (r <> None -> Forall (fun F => length (data F) = fib_size) (value_families w)) ->
  displayed_natural (Sg d es) (gen_C self_pull d es (family_object_atom A w r) σ ones) no_families ->
  displayed_natural (Sg d es) (gen_C self_pull d es (family_value_atom A w r) σ ones) no_families.
Proof.
  intros based width record widths natural.
  destruct (family_value_motive_base_as_object d es A w r σ ones based width record widths)
    as [formed same].
  inversion natural; subst. apply displayed_maps; [exact formed| |]; now rewrite same.
Qed.
