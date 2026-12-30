(* Ambient substitution of the data at one checked morphism component. *)
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import LiftAtomSubstitution RecordedMorphismSources PartSourceArity MorphismComponentScope
  SignaturePrefixes PlacesAmbientSyntax SourceSubstitution StructureSourceSubstitution
  Substitution ConeSubstitution StructurePairSubstitution PullConeSubstitution
  PasteSubstitution SelfPullSubstitution SelfPullDataSubstitution IdentityComponentScope.
From Stdlib Require Import Lia.

Lemma sub_entry_size f e : entry_size (sub_entry f e) = entry_size e.
Proof. apply entry_size_tr. Qed.

Lemma sub_entry_mor_size f e : mor_size (sub_entry f e) = mor_size e.
Proof. apply mor_size_tr. Qed.

Local Definition sub_faces f (bs : list (tm * tm)) :=
  map (fun b => (sub f (fst b), sub f (snd b))) bs.

Local Lemma first_star_faces_substitution f bs :
  first_star_faces (sub_faces f bs) = sub_faces f (first_star_faces bs).
Proof.
  revert bs. fix IH 1. intros [|[a c] [|[b d] bs]]; try reflexivity.
  cbn [sub_faces map first_star_faces]. f_equal. exact (IH bs).
Qed.

Local Lemma sub_first_part f e : sub_entry f (first_part e) = first_part (sub_entry f e).
Proof.
  destruct e; try reflexivity.
  change (star_cell_first (sub_value f F) (sub_value f G) r (sub_faces f (first_star_faces bs)) =
    star_cell_first (sub_value f F) (sub_value f G) r (first_star_faces (sub_faces f bs))).
  now rewrite first_star_faces_substitution.
Qed.

Lemma sub_cut f e es j :
  substitute_entries f (cut e j es) =
  cut (sub_entry (up_sub (total entry_size es) f) e) j (substitute_entries f es).
Proof.
  destruct j as [|[|j]]; try reflexivity.
  cbn [cut]. rewrite substitute_entries_cons, sub_first_part. reflexivity.
Qed.

Definition cut_atom es e j := Atom (part_ty es e j) (part_sources es e j).

Definition cut_atom_substitution f es e j : Prop :=
  cut_atom (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) e) j =
  substitute_atom f (total entry_size (cut e j es)) (cut_atom es e j).

Lemma cut_atom_substitution_from_parts f es e j :
  mor_size e <= 2 -> j < mor_size e ->
  part_ty (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) e) j =
    sub_ty (up_sub (j + total entry_size es) f) (part_ty es e j) ->
  part_sources (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) e) j =
    map (substitute_source (up_sub (j + total entry_size es) f)) (part_sources es e j) ->
  cut_atom_substitution f es e j.
Proof.
  intros ordinary valid part sources_eq.
  unfold cut_atom_substitution, cut_atom, substitute_atom.
  cbn [atom_ty sources]. rewrite (Logic.proj1 (cut_width es e j ordinary valid)), part, sources_eq.
  reflexivity.
Qed.

Lemma component_entry_index e j : j < mor_size e -> j < entry_size e.
Proof. destruct e; try (destruct k, bs); cbn [mor_size entry_size]; unfold fib_size; lia. Qed.

Local Lemma noncarrier_substituted f e : e <> carrier -> sub_entry f e <> carrier.
Proof. destruct e; auto; discriminate. Qed.

Local Lemma ordinary_comp_type d es e j σ τ h ones :
  e <> carrier -> mor_size e <= 2 ->
  comp_ty d es e j σ τ h ones =
  let k := entry_size e - j in
  comp_at self_pull d (cut e j es) (cut_atom es e j) (skipn k σ) (skipn k τ)
    h ones (nth (k - 1) σ (var 0)) (nth (k - 1) τ (var 0)).
Proof. destruct e; cbn [mor_size]; intros; try contradiction; try lia; reflexivity. Qed.

Local Lemma ordinary_one_component d es e j σ ones :
  e <> carrier -> mor_size e <= 2 ->
  one_comp d es e j σ ones =
  let k := entry_size e - j in
  one_at self_pull d (cut e j es) (cut_atom es e j) (skipn k σ) ones (nth (k - 1) σ (var 0)).
Proof. destruct e; cbn [mor_size]; intros; try contradiction; try lia; reflexivity. Qed.

Lemma placed_ordinary_component_substitution f m d es e j σ τ h ones {bz} :
  e <> carrier -> mor_size e <= 2 -> j < mor_size e ->
  all_entries m [] [] bz (e :: es) ->
  cut_atom_substitution f es e j ->
  length σ = total entry_size (e :: es) -> length τ = total entry_size (e :: es) ->
  length h = total mor_size es + j -> length ones = total mor_size es + j ->
  sub_ty f (comp_ty d es e j σ τ h ones) =
  comp_ty d (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) e) j
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones).
Proof.
  intros noncarrier ordinary index placed atom_image σ_width τ_width h_width ones_width.
  pose proof (ordinary_component_sources_placed m es e j noncarrier ordinary index placed) as records.
  assert (ordinary_entry : match e with carrier | el _ _ => False | _ => True end).
  { destruct e; cbn [mor_size] in ordinary; try exact I; [contradiction|lia]. }
  destruct (part_sources_base _ _ _ _ placed index ordinary_entry) as (Xs & Z & base & _).
  destruct (cut_width es e j ordinary index) as [cut_types cut_morphisms].
  pose proof (component_entry_index e j index) as part_index.
  cbn [total] in σ_width, τ_width.
  set (k := entry_size e - j).
  assert (σ_tail : length (skipn k σ) = total entry_size (cut e j es)).
  { rewrite length_skipn, σ_width, cut_types. unfold k. lia. }
  assert (τ_tail : length (skipn k τ) = total entry_size (cut e j es)).
  { rewrite length_skipn, τ_width, cut_types. unfold k. lia. }
  rewrite (ordinary_comp_type d es e j σ τ h ones noncarrier ordinary).
  rewrite ordinary_comp_type by (first [now apply noncarrier_substituted | now rewrite sub_entry_mor_size]).
  rewrite sub_entry_size. fold k. cbn zeta.
  rewrite <- sub_cut, atom_image, !skipn_sub_args, <- !sub_nth_inside by (unfold k; lia).
  change (substitute_entries f (cut e j es)) with (entries (sub_sg f (Sg d (cut e j es)))).
  apply comp_at_placed_substitution; try assumption.
  - cbn [cut_atom atom_ty]. now rewrite base.
  - lia.
  - lia.
Qed.

Lemma placed_ordinary_one_component_substitution f m d es e j σ ones {bz} :
  e <> carrier -> mor_size e <= 2 -> j < mor_size e ->
  all_entries m [] [] bz (e :: es) ->
  cut_atom_substitution f es e j ->
  length σ = total entry_size (e :: es) -> length ones = total mor_size es + j ->
  sub f (one_comp d es e j σ ones) =
  one_comp d (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) e) j
    (sub_args f σ) (sub_args f ones).
Proof.
  intros noncarrier ordinary index placed atom_image σ_width ones_width.
  pose proof (ordinary_component_sources_placed m es e j noncarrier ordinary index placed) as records.
  assert (ordinary_entry : match e with carrier | el _ _ => False | _ => True end).
  { destruct e; cbn [mor_size] in ordinary; try exact I; [contradiction|lia]. }
  destruct (part_sources_base _ _ _ _ placed index ordinary_entry) as (Xs & Z & base & _).
  destruct (cut_width es e j ordinary index) as [cut_types cut_morphisms].
  pose proof (component_entry_index e j index) as part_index.
  cbn [total] in σ_width.
  set (k := entry_size e - j).
  assert (σ_tail : length (skipn k σ) = total entry_size (cut e j es)).
  { rewrite length_skipn, σ_width, cut_types. unfold k. lia. }
  rewrite (ordinary_one_component d es e j σ ones noncarrier ordinary).
  rewrite ordinary_one_component by (first [now apply noncarrier_substituted | now rewrite sub_entry_mor_size]).
  rewrite sub_entry_size. fold k. cbn zeta.
  rewrite <- sub_cut, atom_image, !skipn_sub_args, <- !sub_nth_inside by (unfold k; lia).
  change (substitute_entries f (cut e j es)) with (entries (sub_sg f (Sg d (cut e j es)))).
  apply one_at_placed_substitution; try assumption.
  - cbn [cut_atom atom_ty]. now rewrite base.
  - lia.
Qed.

Lemma carrier_component_substitution f d es j σ τ h ones :
  length σ = total entry_size (carrier :: es) -> length τ = total entry_size (carrier :: es) ->
  sub_ty f (comp_ty d es carrier j σ τ h ones) =
  comp_ty d (substitute_entries f es) carrier j
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones).
Proof.
  intros σ_width τ_width. cbn [comp_ty sub_ty tr_ty map]. fold sub.
  now rewrite !sub_nth_inside by (cbn [total entry_size] in *; lia).
Qed.

Lemma carrier_one_component_substitution f d es j σ ones :
  length σ = total entry_size (carrier :: es) ->
  sub f (one_comp d es carrier j σ ones) =
  one_comp d (substitute_entries f es) carrier j (sub_args f σ) (sub_args f ones).
Proof.
  intros σ_width. cbn [one_comp].
  rewrite subst_identity, sub_nth_inside by (cbn [total entry_size] in σ_width; lia).
  reflexivity.
Qed.

Lemma checked_el_component_substitution f m d es v s j σ τ h ones {bz} :
  j < mor_size (el v s) -> all_entries m [] [] bz (el v s :: es) ->
  length σ = total entry_size (el v s :: es) -> length τ = total entry_size (el v s :: es) ->
  length h = total mor_size es + j ->
  sub_ty f (comp_ty d es (el v s) j σ τ h ones) =
  comp_ty d (substitute_entries f es) (el v s) j
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones).
Proof.
  intros index checked σ_width τ_width h_width.
  destruct (top_el_carrier _ _ _ _ checked) as [[rest ->]|[B [rest ->]]].
  all: rewrite substitute_entries_cons; cbn [sub_entry tr_entry].
  all: cbn [total entry_size mor_size] in σ_width, τ_width, h_width, index; unfold fib_size in σ_width, τ_width.
  all: destruct j as [|[|[|[|j]]]]; try lia.
  all: cbn [comp_ty el_at fib_size Nat.add Nat.sub].
  all: rewrite ?subst_eqT, ?inv1_substitution, ?inv2_substitution, ?subst_thenm, ?subst_into_pull.
  all: unfold pull; rewrite ?subst_pull_part.
  all: cbn [sub_ty tr_ty map]; fold sub.
  all: now rewrite <- !sub_nth_inside by lia.
Qed.

Local Lemma subst_self_pull_second f E X p :
  sub f (snd (self_pull E X p)) = snd (self_pull (sub f E) (sub f X) (sub f p)).
Proof. exact (f_equal snd (self_pull_pair_substitution f E X p)). Qed.

Lemma checked_el_one_component_substitution f m d es v s j σ ones {bz} :
  j < mor_size (el v s) -> all_entries m [] [] bz (el v s :: es) ->
  length σ = total entry_size (el v s :: es) ->
  sub f (one_comp d es (el v s) j σ ones) =
  one_comp d (substitute_entries f es) (el v s) j (sub_args f σ) (sub_args f ones).
Proof.
  intros index checked σ_width.
  destruct (top_el_carrier _ _ _ _ checked) as [[rest ->]|[B [rest ->]]].
  all: rewrite substitute_entries_cons; cbn [sub_entry tr_entry].
  all: cbn [total entry_size mor_size] in σ_width, index; unfold fib_size in σ_width.
  all: destruct j as [|[|[|[|j]]]]; try lia.
  all: cbn [one_comp el_at fib_size Nat.add Nat.sub].
  all: rewrite ?subst_identity, ?subst_swap_one, ?self_pull_substitution, ?subst_self_pull_second.
  all: now rewrite <- !sub_nth_inside by lia.
Qed.

Lemma placed_component_substitution f m d es e j σ τ h ones {bz} :
  j < mor_size e -> all_entries m [] [] bz (e :: es) ->
  (e <> carrier -> mor_size e <= 2 -> cut_atom_substitution f es e j) ->
  length σ = total entry_size (e :: es) -> length τ = total entry_size (e :: es) ->
  length h = total mor_size es + j -> length ones = total mor_size es + j ->
  sub_ty f (comp_ty d es e j σ τ h ones) =
  comp_ty d (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) e) j
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones).
Proof.
  intros index checked atom σ_width τ_width h_width ones_width.
  destruct e.
  all: first [
    exact (carrier_component_substitution f d es j σ τ h ones σ_width τ_width)
    | eapply checked_el_component_substitution; eassumption
    | eapply (placed_ordinary_component_substitution f m d);
      try eassumption; try discriminate; try solve [cbn [mor_size]; lia];
      apply atom; [discriminate|cbn [mor_size]; lia]].
Qed.

Lemma placed_one_component_substitution f m d es e j σ ones {bz} :
  j < mor_size e -> all_entries m [] [] bz (e :: es) ->
  (e <> carrier -> mor_size e <= 2 -> cut_atom_substitution f es e j) ->
  length σ = total entry_size (e :: es) -> length ones = total mor_size es + j ->
  sub f (one_comp d es e j σ ones) =
  one_comp d (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) e) j
    (sub_args f σ) (sub_args f ones).
Proof.
  intros index checked atom σ_width ones_width.
  destruct e.
  all: first [
    exact (carrier_one_component_substitution f d es j σ ones σ_width)
    | eapply checked_el_one_component_substitution; eassumption
    | eapply (placed_ordinary_one_component_substitution f m d);
      try eassumption; try discriminate; try solve [cbn [mor_size]; lia];
      apply atom; [discriminate|cbn [mor_size]; lia]].
Qed.
