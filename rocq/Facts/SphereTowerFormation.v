(* Formation of the sphere tower and its generated projection to the naturals. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping EqualityTelescopeFormation
  NaturalNumberFormation PasteSubstitution ProductProjectionTyping RenamingInduction RenamingSyntax
  ResidualFormation RunSound SphereBridgeTyping Substitution SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Abbreviation v := var.
Local Definition sphere_projection := maps [v 0] N_.
Local Definition sphere_north := maps [N_] (v 1).
Local Definition sphere_north_over := eqT (maps [N_] N_) (thenm N_ (v 2) N_ (v 0) (v 1)) suc.
Local Definition sphere_south := maps [N_] (v 3).
Local Definition sphere_south_over := eqT (maps [N_] N_) (thenm N_ (v 4) N_ (v 0) (v 3)) suc.
Local Definition sphere_span := eqT (maps [v 5] (v 5))
  (thenm (v 5) N_ (v 5) (v 4) (v 3)) (thenm (v 5) N_ (v 5) (v 4) (v 1)).
Local Definition sphere_span_over :=
  let X := v 6 in let p := v 5 in let n := v 4 in let s := v 2 in
  let left := thenm X N_ X p n in let right := thenm X N_ X p s in
  eqT (eqT (maps [X] N_) (sphere_boundary X N_ p n) (sphere_boundary X N_ p s))
    (term (postc (sphere_map_equation X X left right (v 0)) N_ p))
    (sphere_bridge X N_ p n s suc (v 3) (v 1)).

Local Definition sphere_entries :=
  [over (sphere_bridge (v 6) N_ (v 5) (v 4) (v 2) suc (v 3) (v 1));
   field sphere_span [Some 1]; over suc; field sphere_south [None]; over suc;
   field sphere_north [None]; proj N_; carrier].

Local Definition sphere_signature_template e :=
  sig First 0 [carrier; proj N_; op_ (maps [N_] (v 0)); over suc; op_ (maps [N_] (v 0)); over suc;
    op_ (eqT (maps [v 0] (v 0)) (thenm (v 0) N_ (v 0) (v 1) (v 2)) (thenm (v 0) N_ (v 0) (v 1) (v 4)));
    over e] [].

Local Lemma sphere_signature_as_template :
  S_sg = sphere_signature_template (sphere_bridge (v 0) N_ (v 1) (v 2) (v 4) suc (v 3) (v 5)).
Proof. unfold S_sg, sphere_signature_template, sphere_bridge, sphere_boundary. reflexivity. Qed.

Local Lemma sphere_signature_empty_substitution P : sub_sg (at_ []) P = P.
Proof.
  assert (identity : forall i, at_ [] i = var i).
  { intros [|i]; unfold at_; cbn [nth length]; now rewrite ?Nat.sub_0_r. }
  pose proof (sub_tm_identity (gen P 0) (at_ []) identity) as same.
  change (gen (sub_sg (at_ []) P) 0 = gen P 0) in same. now injection same.
Qed.

Local Lemma sphere_signature_template_entries e :
  entries (sphere_signature_template e) = over (lower 7 e) ::
    [field sphere_span [Some 1]; over suc; field sphere_south [None]; over suc;
     field sphere_north [None]; proj N_; carrier].
Proof. unfold sphere_signature_template, sig, sig_with. rewrite sphere_signature_empty_substitution. reflexivity. Qed.

Local Lemma sphere_assoc_substitution f W X Y Z t u v' :
  sub f (assoc W X Y Z t u v') = assoc (sub f W) (sub f X) (sub f Y) (sub f Z) (sub f t) (sub f u) (sub f v').
Proof. reflexivity. Qed.

Local Lemma sphere_whisk_eq_substitution f W X Y t u w e :
  sub f (whisk_eq W X Y t u w e) = whisk_eq (sub f W) (sub f X) (sub f Y) (sub f t) (sub f u) (sub f w) (sub f e).
Proof. reflexivity. Qed.

Local Lemma sphere_bridge_substitution f X N p n s u on os :
  sub f (sphere_bridge X N p n s u on os) = sphere_bridge (sub f X) (sub f N) (sub f p)
    (sub f n) (sub f s) (sub f u) (sub f on) (sub f os).
Proof.
  unfold sphere_bridge, sphere_boundary. cbn zeta.
  rewrite subst_glue. cbn [sub_args map app].
  rewrite !sphere_assoc_substitution, !sphere_whisk_eq_substitution, !subst_thenm. reflexivity.
Qed.

Local Lemma sphere_tower_entries : entries S_sg = sphere_entries.
Proof.
  rewrite sphere_signature_as_template, sphere_signature_template_entries.
  unfold sphere_entries, lower. rewrite ren_tm_as_sub, sphere_bridge_substitution. reflexivity.
Qed.

Local Lemma sphere_tower_context :
  sg_ctx (entries S_sg) = [sphere_span_over; sphere_span; sphere_south_over; sphere_south;
    sphere_north_over; sphere_north; sphere_projection; star].
Proof.
  rewrite sphere_tower_entries. unfold sphere_entries, sphere_span_over, sphere_map_equation.
  reflexivity.
Qed.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

(* Only the entry placement is reflected. The successive types and the
   comparison at the top of the signature are assembled below. *)
Local Lemma sphere_tower_placed Σ : derivable Σ (j_side (s_signature S_sg)).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 10 [] _ empty_context). vm_compute. reflexivity.
Qed.

Section Tower.
Context (Σ : list opaque) (Γ : list ty).
Context (checked : definitions_ok Σ) (formed : derivable Σ (j_ctx Γ)).
Local Abbreviation holds := (derivable Σ).
Local Definition D0 := star :: Γ.
Local Definition D1 := sphere_projection :: D0.
Local Definition D2 := sphere_north :: D1.
Local Definition D3 := sphere_north_over :: D2.
Local Definition D4 := sphere_south :: D3.
Local Definition D5 := sphere_south_over :: D4.
Local Definition D6 := sphere_span :: D5.

Local Lemma unary_maps_formed D X Y :
  holds (j_ctx D) -> holds (j_tm D X star) -> holds (j_tm D Y star) ->
  holds (j_ty D (maps [X] Y)).
Proof.
  intros context source target. apply maps_formation_iff.
  split; [exact context|]. split; [exact target|now constructor].
Qed.

Local Lemma sphere_endpoint_over_formed D X r p :
  holds (j_ctx D) -> holds (j_tm D X star) ->
  holds (j_tm D r (maps [N_] X)) -> holds (j_tm D p (maps [X] N_)) ->
  holds (j_ty D (eqT (maps [N_] N_) (thenm N_ X N_ r p) suc)).
Proof.
  intros context X_typed r_typed p_typed. pose proof (N_typed Σ D checked context) as natural.
  apply equality_type_formation_at_last_gap.
  - now apply unary_maps_formed.
  - now apply ProductProjectionTyping.thenm_typed.
  - exact (suc_typed Σ D checked context).
Qed.

Local Lemma formed_carrier : holds (j_ctx D0).
Proof. apply reflexivity_context_extend. eapply derive; [apply r_star|now constructor]. Qed.

Local Lemma formed_projection : holds (j_ctx D1).
Proof.
  apply reflexivity_context_extend, unary_maps_formed.
  - exact formed_carrier.
  - exact (variable_derivable Σ D0 0 star formed_carrier eq_refl).
  - exact (N_typed Σ D0 checked formed_carrier).
Qed.

Local Lemma formed_north : holds (j_ctx D2).
Proof.
  apply reflexivity_context_extend, unary_maps_formed.
  - exact formed_projection.
  - exact (N_typed Σ D1 checked formed_projection).
  - exact (variable_derivable Σ D1 1 star formed_projection eq_refl).
Qed.

Local Lemma formed_north_over : holds (j_ctx D3).
Proof.
  apply reflexivity_context_extend, sphere_endpoint_over_formed.
  - exact formed_north.
  - exact (variable_derivable Σ D2 2 star formed_north eq_refl).
  - exact (variable_derivable Σ D2 0 sphere_north formed_north eq_refl).
  - exact (variable_derivable Σ D2 1 sphere_projection formed_north eq_refl).
Qed.

Local Lemma formed_south : holds (j_ctx D4).
Proof.
  apply reflexivity_context_extend, unary_maps_formed.
  - exact formed_north_over.
  - exact (N_typed Σ D3 checked formed_north_over).
  - exact (variable_derivable Σ D3 3 star formed_north_over eq_refl).
Qed.

Local Lemma formed_south_over : holds (j_ctx D5).
Proof.
  apply reflexivity_context_extend, sphere_endpoint_over_formed.
  - exact formed_south.
  - exact (variable_derivable Σ D4 4 star formed_south eq_refl).
  - exact (variable_derivable Σ D4 0 sphere_south formed_south eq_refl).
  - exact (variable_derivable Σ D4 3 sphere_projection formed_south eq_refl).
Qed.

Local Lemma formed_span : holds (j_ctx D6).
Proof.
  pose proof (variable_derivable Σ D5 5 star formed_south_over eq_refl) as X_typed.
  pose proof (N_typed Σ D5 checked formed_south_over) as natural.
  pose proof (variable_derivable Σ D5 4 sphere_projection formed_south_over eq_refl) as p_typed.
  apply reflexivity_context_extend. unfold sphere_span. apply equality_type_formation_at_last_gap.
  - exact (unary_maps_formed D5 _ _ formed_south_over X_typed X_typed).
  - apply ProductProjectionTyping.thenm_typed; try assumption.
    exact (variable_derivable Σ D5 3 sphere_north formed_south_over eq_refl).
  - apply ProductProjectionTyping.thenm_typed; try assumption.
    exact (variable_derivable Σ D5 1 sphere_south formed_south_over eq_refl).
Qed.

Local Lemma formed_span_over : holds (j_ctx (sphere_span_over :: D6)).
Proof.
  pose proof (variable_derivable Σ D6 6 star formed_span eq_refl) as X_typed.
  pose proof (N_typed Σ D6 checked formed_span) as natural.
  pose proof (variable_derivable Σ D6 5 sphere_projection formed_span eq_refl) as p_typed.
  pose proof (variable_derivable Σ D6 4 sphere_north formed_span eq_refl) as n_typed.
  pose proof (variable_derivable Σ D6 2 sphere_south formed_span eq_refl) as s_typed.
  pose proof (variable_derivable Σ D6 3 sphere_north_over formed_span eq_refl) as on_typed.
  pose proof (variable_derivable Σ D6 1 sphere_south_over formed_span eq_refl) as os_typed.
  pose proof (variable_derivable Σ D6 0 sphere_span formed_span eq_refl) as span_typed.
  pose proof (ProductProjectionTyping.thenm_typed Σ D6 (v 6) N_ (v 6) (v 5) (v 4)
    X_typed natural X_typed p_typed n_typed) as left_typed.
  pose proof (ProductProjectionTyping.thenm_typed Σ D6 (v 6) N_ (v 6) (v 5) (v 2)
    X_typed natural X_typed p_typed s_typed) as right_typed.
  apply reflexivity_context_extend. unfold sphere_span_over. cbn zeta.
  apply equality_type_formation_at_last_gap.
  - apply equality_type_formation_at_last_gap; [exact (unary_maps_formed D6 _ _ formed_span X_typed natural)| |].
    + unfold sphere_boundary. now apply ProductProjectionTyping.thenm_typed.
    + unfold sphere_boundary. now apply ProductProjectionTyping.thenm_typed.
  - unfold sphere_boundary. now apply sphere_post_equation_typed.
  - apply sphere_bridge_typed; try assumption. exact (suc_typed Σ D6 checked formed_span).
Qed.

Theorem sphere_tower_signature_formed : first_signature_over Σ Γ (entries S_sg).
Proof.
  constructor.
  - pose proof (sphere_tower_placed Σ) as placed. now apply derivable_side_holds in placed.
  - change (Forall holds (sg_ok Γ S_sg)).
    unfold sg_ok. rewrite sphere_tower_context, sphere_tower_entries.
    constructor; [exact formed_span_over|constructor].
Qed.

Theorem sphere_tower_generators_typed : holds (j_args Γ (gens S_sg) (sg_ctx (entries S_sg))).
Proof. exact (generated_structure_typed Σ Γ First _ sphere_tower_signature_formed). Qed.

Theorem sphere_tower_object_and_projection_typed :
  holds (j_tm Γ (gen S_sg 0) star) /\
  holds (j_tm Γ (gen S_sg 1) (maps [gen S_sg 0] N_)).
Proof.
  pose proof sphere_tower_generators_typed as typed.
  rewrite sphere_tower_context in typed.
  change (gens S_sg) with [gen S_sg 7; gen S_sg 6; gen S_sg 5; gen S_sg 4;
    gen S_sg 3; gen S_sg 2; gen S_sg 1; gen S_sg 0] in typed.
  do 6 (apply arguments_ext_iff in typed as [typed _]).
  apply arguments_ext_iff in typed as [typed projection].
  apply arguments_ext_iff in typed as [_ object].
  exact (conj object projection).
Qed.

Lemma sphere_tower_object_typed : holds (j_tm Γ (gen S_sg 0) star).
Proof. exact (Logic.proj1 sphere_tower_object_and_projection_typed). Qed.

Lemma sphere_tower_projection_typed : holds (j_tm Γ (gen S_sg 1) (maps [gen S_sg 0] N_)).
Proof. exact (Logic.proj2 sphere_tower_object_and_projection_typed). Qed.
End Tower.
