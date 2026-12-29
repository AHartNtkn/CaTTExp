(* Composition of head bounds along the recorded source maps of an atom. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  PrimitiveBuilderHeadBounds PrimitiveCoreHeadBounds ValueHeadBuilders MorphismAtomHeadBounds WhiskHeadBounds.

Definition bounded_identity_pull n (self : tm -> tm -> tm -> tm * tm) :=
  forall E X p, term_head_bound E <= n -> term_head_bound X <= n -> term_head_bound p <= n ->
    term_head_bound (fst (self E X p)) <= n /\ term_head_bound (snd (self E X p)) <= n.

Definition source_map_head_bounds :=
  forall n self d es σ τ h ones s,
    bounded_identity_pull n self -> bounded_entries n es -> bounded_terms n σ ->
    bounded_terms n τ -> bounded_terms n h -> bounded_terms n ones -> source_head_bound s <= n ->
    bounded_plug n (source_map self d es σ τ h ones s).

Lemma bounded_construction n M A p s :
  motive_head_bound M <= n -> type_head_bound A <= n -> term_head_bound p <= n ->
  bounded_terms n s -> term_head_bound (con M A p s) <= n.
Proof.
  intros motive type point args.
  change (Nat.max (motive_head_bound M)
    (Nat.max (type_head_bound A) (Nat.max (term_head_bound p) (args_head_bound s))) <= n).
  rewrite !Nat.max_lub_iff. split; [exact motive|].
  split; [exact type|]. split; [exact point|now apply list_head_bound_iff].
Qed.

Lemma bounded_beta_constructor n M A p :
  motive_head_bound M <= n -> type_head_bound A <= n -> term_head_bound p <= n ->
  term_head_bound (conb M A p) <= n.
Proof.
  intros motive type point.
  change (Nat.max (motive_head_bound M) (Nat.max (type_head_bound A) (term_head_bound p)) <= n).
  now rewrite !Nat.max_lub_iff.
Qed.

Local Lemma bounded_morphism_motive n d es σ :
  bounded_entries n es -> bounded_terms n σ ->
  motive_head_bound (ordinary_motive (eMor (Sg d es) σ)) <= n.
Proof.
  intros entries args.
  change (Nat.max (list_head_bound entry_head_bound es) (args_head_bound σ) <= n).
  apply Nat.max_lub_iff. split; now apply list_head_bound_iff.
Qed.

Lemma bounded_weakened_atom n k m a :
  bounded_atom n a -> bounded_atom n (wk_atom k m a).
Proof.
  destruct a as [A recorded_sources]. intros [type recorded]. split.
  - change (type_head_bound (ren_ty (wk_in k m) A) <= n). now apply rename_type_head_bound.
  - cbn [wk_atom sources]. apply Forall_map.
    eapply Forall_impl; [|exact recorded]. intros [t record|w record] local.
    + change (term_head_bound (ren (wk_in k m) t) <= n). now apply rename_term_head_bound.
    + change (value_head_bound (tr_value _ (fun f i => var (f i)) up_ren (wk_in k m) w) <= n).
      now apply bounded_renamed_value.
Qed.

Lemma bounded_object_source_map n d es σ τ h t :
  bounded_entries n es -> bounded_terms n σ -> bounded_terms n τ -> bounded_terms n h ->
  term_head_bound t <= n ->
  bounded_plug n (Some (object_source_map d es σ τ h t)).
Proof.
  intros entries σ_bound τ_bound h_bound t_bound.
  assert (tσ_bound : term_head_bound (sub (at_ σ) t) <= n).
  { apply substitute_term_head_bound; [|exact t_bound].
    intro j. apply argument_at_head_bound, list_head_bound_iff, σ_bound. }
  unfold object_source_map. split; [now constructor|].
  destruct (source_comp_index es t).
  - now apply bounded_nth_term.
  - apply bounded_construction.
    + now apply bounded_morphism_motive.
    + apply bounded_maps. split.
      * constructor; [|constructor]. unfold wk. now apply rename_term_head_bound.
      * apply substitute_term_head_bound; [|exact t_bound].
        intro j. destruct (_ <? _); apply bounded_var.
    + now apply bounded_id_ob.
    + now apply Forall_app.
Qed.

Lemma bounded_along n self d es a σ τ h ones x :
  source_map_head_bounds -> bounded_identity_pull n self ->
  bounded_entries n es -> bounded_atom n a ->
  bounded_terms n σ -> bounded_terms n τ -> bounded_terms n h -> bounded_terms n ones ->
  term_head_bound x <= n -> bounded_cel n (along self d es a σ τ h ones x).
Proof.
  intros maps self_bound entries [type recorded] σ_bound τ_bound h_bound ones_bound x_bound.
  unfold along. apply bounded_whisk.
  - apply Forall_map. eapply Forall_impl; [|exact recorded].
    intros s known. now apply maps.
  - exact I.
  - split; [|exact x_bound]. apply bounded_view, substitute_type_head_bound; [|exact type].
    intro j. apply argument_at_head_bound, list_head_bound_iff, τ_bound.
Qed.

Lemma bounded_gen_C n self d es a σ ones :
  source_map_head_bounds -> bounded_identity_pull n self ->
  bounded_entries n es -> bounded_atom n a -> bounded_terms n σ -> bounded_terms n ones ->
  type_head_bound (gen_C self d es a σ ones) <= n.
Proof.
  intros maps self_bound entries atom_bound σ_bound ones_bound.
  unfold gen_C. apply bounded_ty_of.
  match goal with |- bounded_hom _ (hom_of (along _ _ ?es ?a ?sigma ?tau ?h ?ids ?x)) =>
    refine (Logic.proj1 (bounded_along n self d es a sigma tau h ids x maps self_bound _ _ _ _ _ _ _))
  end.
  - apply list_head_bound_iff.
    pose proof (bounded_weakened_signature n (total entry_size es + total mor_size es) (Sg d es)) as weakening.
    apply weakening, list_head_bound_iff, entries.
  - now apply bounded_weakened_atom.
  - now apply bounded_weakened_terms.
  - apply bounded_vs.
  - apply bounded_vs.
  - now apply bounded_weakened_terms.
  - apply bounded_var.
Qed.

Lemma bounded_point_of n self d es a σ ones x :
  source_map_head_bounds -> bounded_identity_pull n self ->
  bounded_entries n es -> bounded_atom n a -> bounded_terms n σ -> bounded_terms n ones ->
  term_head_bound x <= n -> term_head_bound (point_of self d es a σ ones x) <= n.
Proof.
  intros maps self_bound entries atom_bound σ_bound ones_bound x_bound.
  exact (Logic.proj2 (bounded_along n self d es a σ σ ones ones x
    maps self_bound entries atom_bound σ_bound σ_bound ones_bound ones_bound x_bound)).
Qed.

Lemma bounded_comp_at n self d es a σ τ h ones x y :
  source_map_head_bounds -> bounded_identity_pull n self ->
  bounded_entries n es -> bounded_atom n a ->
  bounded_terms n σ -> bounded_terms n τ -> bounded_terms n h -> bounded_terms n ones ->
  term_head_bound x <= n -> term_head_bound y <= n ->
  type_head_bound (comp_at self d es a σ τ h ones x y) <= n.
Proof.
  intros maps self_bound entries atom_bound σ_bound τ_bound h_bound ones_bound x_bound y_bound.
  destruct (bounded_along n self d es a σ τ h ones y
    maps self_bound entries atom_bound σ_bound τ_bound h_bound ones_bound y_bound)
    as [shape result].
  unfold comp_at. apply bounded_eqT; [now apply bounded_ty_of| |exact result].
  unfold carried. apply bounded_construction.
  - now apply bounded_morphism_motive.
  - now apply bounded_gen_C.
  - now apply bounded_point_of.
  - now apply Forall_app.
Qed.

Lemma bounded_one_at n self d es a σ ones x :
  source_map_head_bounds -> bounded_identity_pull n self ->
  bounded_entries n es -> bounded_atom n a -> bounded_terms n σ -> bounded_terms n ones ->
  term_head_bound x <= n -> term_head_bound (one_at self d es a σ ones x) <= n.
Proof.
  intros maps self_bound entries atom_bound σ_bound ones_bound x_bound.
  unfold one_at. apply bounded_beta_constructor.
  - now apply bounded_morphism_motive.
  - now apply bounded_gen_C.
  - now apply bounded_point_of.
Qed.
