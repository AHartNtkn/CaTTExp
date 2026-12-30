(* The base object names, gap and degree of a surviving declaration's
   argument are those displayed by the contracted template. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionJoining ContractionTypedSupport OperationFreeTyping PlanarMapSubstitution
  SubstitutionJudgment TypedObjectEqualities TypedOperationFreeValues TypedPlanarMapValues.
Import ListNotations.

Local Lemma substituted_lookup_base f B :
  base_of (view (sub_ty f B)) =
  option_map (fun '(inputs, output) => (map (sub f) inputs, sub f output)) (base_of (view B)).
Proof. exact (OperationFreeTyping.traverse_map_base _ _ _ f B). Qed.

Local Lemma declaration_base_objects Σ D c Xs Z :
  derivable Σ (j_ctx D) -> Forall operation_free_ty D ->
  base_of (view (tyat D c)) = Some (Xs, Z) ->
  exists xs z, Xs = map var xs /\ Z = var z /\
    Forall (TypedPlanarMapValues.declared_object D) (z :: xs).
Proof.
  intros formed free declaration. unfold tyat, wk_ty, ren_ty in declaration.
  destruct (nth_error D c) as [B|] eqn:found; [|discriminate].
  rewrite OperationFreeTyping.traverse_map_base in declaration.
  destruct (base_of (view B)) as [[inputs output]|] eqn:original; [|discriminate].
  injection declaration as <- <-.
  pose proof (typed_declaration_suffix Σ D c B formed found) as typed.
  assert (free_B : operation_free_ty B).
  { apply (Logic.proj1 (Forall_forall _ _) free). eapply nth_error_In; exact found. }
  destruct (operation_free_base_variables Σ _ B inputs output typed free_B original)
    as (xs & z & -> & -> & declared).
  exists (map (Nat.add (S c)) xs), (S c + z). split; [now rewrite !map_map|].
  split; [reflexivity|].
  change (Forall (TypedPlanarMapValues.declared_object D) (map (Nat.add (S c)) (z :: xs))).
  apply Forall_map. eapply Forall_impl; [|exact declared].
  intros x [bound type]. unfold TypedPlanarMapValues.declared_object.
  split; [rewrite length_skipn in bound; lia|now rewrite type_at_suffix, type].
Qed.

Theorem contracted_argument_base Σ Γ Θ s st c ins out :
  derivable Σ (j_ctx Θ) -> Forall operation_free_ty Θ ->
  derivable Σ (j_sub Γ s Θ) -> Forall operation_free s ->
  steps Θ (State var (seq 0 (length Θ))) st ->
  solves_object_equalities Θ (at_ s) ->
  base_of (view (now Θ st c)) = Some (map var ins, var out) ->
  base_of (view (sub_ty (at_ s) (tyat Θ c))) =
    Some (map var (map (coherence_object_images s) ins), var (coherence_object_images s out)).
Proof.
  intros formed free_context substitution free run solves base.
  unfold now in base. rewrite substituted_lookup_base in base |- *.
  destruct (base_of (view (tyat Θ c))) as [[inputs output]|] eqn:original; [|discriminate].
  destruct (declaration_base_objects Σ Θ c inputs output formed free_context original)
    as (xs & z & -> & -> & known).
  destruct (TypedPlanarMapValues.contracted_map_arguments Σ Γ Θ s st xs z
    formed free_context substitution free run solves known)
    as (ys & w & contracted_map & actual_map).
  change (maps (map (sub (kappa st)) (map var xs)) (sub (kappa st) (var z)) =
    maps (map var ys) (var w)) in contracted_map.
  injection contracted_map as inputs_image output_image.
  cbn [option_map] in base. rewrite inputs_image, output_image in base.
  injection base as ins_eq <-. apply PlanarMapSubstitution.map_var_names_injective in ins_eq.
  subst ins.
  change (maps (map (sub (at_ s)) (map var xs)) (sub (at_ s) (var z)) =
    maps (map var (map (coherence_object_images s) ys)) (var (coherence_object_images s w)))
    in actual_map.
  injection actual_map as actual_inputs actual_output.
  cbn [option_map]. now rewrite actual_inputs, actual_output.
Qed.

Local Lemma substituted_levels_gap f B :
  levels (sub_ty f B) = levels B /\ gap_of (view (sub_ty f B)) = gap_of (view B).
Proof.
  induction B as [|Xs Z|k g A IH t u]; [now split|now split|].
  cbn [sub_ty tr_ty levels view gap_of]. split; [now rewrite (Logic.proj1 IH)|reflexivity].
Qed.

Theorem contracted_argument_degree_gap Θ s st c :
  levels (sub_ty (at_ s) (tyat Θ c)) = levels (now Θ st c) /\
  gap_of (view (sub_ty (at_ s) (tyat Θ c))) = gap_of (view (now Θ st c)).
Proof.
  unfold now.
  destruct (substituted_levels_gap (at_ s) (tyat Θ c)) as [arg_levels arg_gap].
  destruct (substituted_levels_gap (kappa st) (tyat Θ c)) as [ct_levels ct_gap].
  now rewrite arg_levels, arg_gap, ct_levels, ct_gap.
Qed.

Theorem contracted_argument_cell Θ s st c k g A l r :
  now Θ st c = cell k g A l r ->
  exists B t u,
    tyat Θ c = cell k g B t u /\
    sub_ty (kappa st) B = A /\ sub (kappa st) t = l /\ sub (kappa st) u = r /\
    sub_ty (at_ s) (tyat Θ c) =
      cell k g (sub_ty (at_ s) B) (sub (at_ s) t) (sub (at_ s) u).
Proof.
  unfold now. destruct (tyat Θ c) as [|Xs Z|k' g' B t u]; try discriminate.
  intro shape. injection shape as -> -> <- <- <-.
  exists B, t, u. repeat split.
Qed.

Theorem contracted_type_base Σ Γ Θ s st B ins out :
  derivable Σ (j_ctx Θ) -> Forall operation_free_ty Θ ->
  derivable Σ (j_ty Θ B) -> operation_free_ty B ->
  derivable Σ (j_sub Γ s Θ) -> Forall operation_free s ->
  steps Θ (State var (seq 0 (length Θ))) st ->
  solves_object_equalities Θ (at_ s) ->
  base_of (view (sub_ty (kappa st) B)) = Some (map var ins, var out) ->
  Forall (fun X => now Θ st X = star) ins /\ now Θ st out = star /\
  base_of (view (sub_ty (at_ s) B)) =
    Some (map var (map (coherence_object_images s) ins), var (coherence_object_images s out)).
Proof.
  intros formed free_context typed free_type typed_args free_args run solves base.
  rewrite substituted_lookup_base in base |- *.
  destruct (base_of (view B)) as [[inputs output]|] eqn:original; [|discriminate].
  destruct (operation_free_base_variables Σ Θ B inputs output typed free_type original)
    as (xs & z & -> & -> & declared).
  assert (each : forall X, In X (z :: xs) -> exists Y,
    kappa st X = var Y /\ at_ s X = var (coherence_object_images s Y) /\ now Θ st Y = star).
  { intros X member.
    pose proof (Logic.proj1 (Forall_forall _ _) declared X member) as known.
    destruct (TypedPlanarMapValues.contracted_object_argument Σ Γ Θ s st X
      formed free_context typed_args free_args run solves known) as (Y & image & actual).
    destruct (contraction_preserves_object_images Σ Θ st (at_ s) formed free_context
      run solves X (Logic.proj2 known)) as (Z & image' & typed_Z & _).
    assert (Z = Y) by congruence. subst Z. exists Y.
    split; [exact image|]. split; [exact actual|].
    unfold now. now rewrite typed_Z. }
  destruct (choose_on_names 0 _ _ each) as (name & images).
  pose proof (images z (or_introl eq_refl)) as (out_form & out_actual & out_star).
  assert (base_inputs : map (sub (kappa st)) (map var xs) = map var (map name xs)).
  { rewrite !map_map. apply map_ext_in. intros X inside.
    exact (Logic.proj1 (images X (or_intror inside))). }
  change (Some (map (sub (kappa st)) (map var xs), kappa st z) =
    Some (map var ins, var out)) in base.
  rewrite base_inputs, out_form in base.
  injection base as ins_eq <-. apply PlanarMapSubstitution.map_var_names_injective in ins_eq.
  subst ins. split.
  - apply Forall_map, Forall_forall. intros X present.
    exact (Logic.proj2 (Logic.proj2 (images X (or_intror present)))).
  - split; [exact out_star|].
    change (Some (map (sub (at_ s)) (map var xs), at_ s z) =
      Some (map var (map (coherence_object_images s) (map name xs)), var (coherence_object_images s (name z)))).
    rewrite out_actual. f_equal. f_equal. rewrite !map_map.
    apply map_ext_in. intros X inside.
    exact (Logic.proj1 (Logic.proj2 (images X (or_intror inside)))).
Qed.
