(* Instantiating a coherent graph of equalities at typed vertices and edges. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping GenericTemplateInstantiation
  NamedScope ReflexivityTemplate SubstitutionJudgment.
Import ListNotations.

Definition glue_domain H xs cs := match glue H xs cs 0 0 with coh D _ _ => D | _ => [] end.
Definition glue_codomain H xs cs i j := match glue H xs cs i j with coh _ A _ => A | _ => star end.

Definition typed_glue_edge Σ Γ H xs (c : nat * nat * tm) : Prop :=
  let '((i, j), e) := c in
  exists a b, nth_error xs i = Some a /\ nth_error xs j = Some b /\
    derivable Σ (j_tm Γ e (eq_ H a b)).

Local Lemma level_arguments_append_one Σ Γ D s A t :
  length D = length s ->
  derivable Σ (j_args Γ (rev s) (tel_ctx D)) ->
  derivable Σ (j_tm Γ t (sub_ty (template_level_instance s) A)) ->
  derivable Σ (j_args Γ (rev (s ++ [t])) (tel_ctx (D ++ [A]))).
Proof.
  intros width arguments last_typed.
  rewrite rev_app_distr, tel_ctx_app. cbn [rev tel_ctx_from app].
  apply arguments_ext_iff. rewrite width, template_lower_instance. now split.
Qed.

Local Definition vertex_context H (xs : list tm) := generic_ctx 0 H ++ repeat (ty_of (generic 0 H)) (length xs).

Local Lemma vertex_arguments Σ Γ H xs :
  derivable Σ (j_ty Γ (ty_of H)) ->
  Forall (fun x => derivable Σ (j_tm Γ x (ty_of H))) xs ->
  derivable Σ (j_args Γ (rev (shape_args H ++ xs)) (tel_ctx (vertex_context H xs))).
Proof.
  intro H_formed. induction xs as [|x xs IH] using rev_ind.
  - intros _. unfold vertex_context. cbn [length repeat]. rewrite !app_nil_r.
    exact (Logic.proj1 (reflexivity_shape_arguments _ _ _ H_formed)).
  - intros vertices. apply Forall_app in vertices as [prefix one].
    unfold vertex_context at 1. rewrite length_app, repeat_app, !app_assoc.
    change (derivable Σ (j_args Γ (rev ((shape_args H ++ xs) ++ [x]))
      (tel_ctx (vertex_context H xs ++ [ty_of (generic 0 H)])))).
    apply level_arguments_append_one.
    + unfold vertex_context. rewrite !length_app, repeat_length, generic_ctx_length, template_shape_args_length.
      reflexivity.
    + now apply IH.
    + rewrite <- ty_of_substitution, (template_generic_instance Σ Γ H xs H_formed).
      exact (Forall_inv one).
Qed.

Local Definition edge_type H (c : nat * nat * tm) :=
  eq_ (generic 0 H) (var (shape_size H + fst (fst c))) (var (shape_size H + snd (fst c))).

Local Lemma edge_arguments Σ Γ H xs cs :
  derivable Σ (j_ty Γ (ty_of H)) ->
  Forall (fun x => derivable Σ (j_tm Γ x (ty_of H))) xs ->
  Forall (typed_glue_edge Σ Γ H xs) cs ->
  derivable Σ (j_args Γ (rev (shape_args H ++ xs ++ map snd cs))
    (tel_ctx (vertex_context H xs ++ map (edge_type H) cs))).
Proof.
  intros H_formed vertices. induction cs as [|[[i j] e] cs IH] using rev_ind.
  - intros _. cbn [map]. rewrite !app_nil_r. now apply vertex_arguments.
  - intros edges. apply Forall_app in edges as [prefix one].
    destruct (Forall_inv one) as (a & b & at_i & at_j & e_typed).
    rewrite !map_app, !app_assoc. cbn [map].
    apply level_arguments_append_one.
    + unfold vertex_context. rewrite !length_app, !length_map, repeat_length, generic_ctx_length, template_shape_args_length.
      reflexivity.
    + rewrite <- app_assoc. now apply IH.
    + unfold edge_type. cbn [fst snd]. rewrite subst_eq_. rewrite <- app_assoc.
      rewrite (template_generic_instance Σ Γ H _ H_formed).
      change (derivable Σ (j_tm Γ e (eq_ H (template_level_instance (shape_args H ++ xs ++ map snd cs) (shape_size H + i))
        (template_level_instance (shape_args H ++ xs ++ map snd cs) (shape_size H + j))))).
      rewrite <- template_shape_args_length.
      assert (at_i' : nth_error (xs ++ map snd cs) i = Some a) by (rewrite nth_error_app1; [exact at_i|apply nth_error_Some; congruence]).
      assert (at_j' : nth_error (xs ++ map snd cs) j = Some b) by (rewrite nth_error_app1; [exact at_j|apply nth_error_Some; congruence]).
      now rewrite (template_level_extension _ _ _ _ at_i'), (template_level_extension _ _ _ _ at_j').
Qed.

Theorem glue_typed_from_coherent_template Σ Γ H xs cs i j a b :
  derivable Σ (j_ty Γ (ty_of H)) ->
  Forall (fun x => derivable Σ (j_tm Γ x (ty_of H))) xs ->
  Forall (typed_glue_edge Σ Γ H xs) cs ->
  nth_error xs i = Some a -> nth_error xs j = Some b ->
  derivable Σ (j_ty (glue_domain H xs cs) (glue_codomain H xs cs i j)) ->
  coherent (glue_domain H xs cs) (glue_codomain H xs cs i j) ->
  derivable Σ (j_tm Γ (glue H xs cs i j) (eq_ H a b)).
Proof.
  intros H_formed vertices edges at_i at_j template_type template_coherent.
  set (args := shape_args H ++ xs ++ map snd cs).
  change (glue H xs cs i j) with (coh (glue_domain H xs cs) (glue_codomain H xs cs i j) (rev args)).
  assert (result : (glue_codomain H xs cs i j)[^ rev args] = eq_ H a b).
  { change ((lower_ty (length (generic_ctx 0 H ++ repeat (ty_of (generic 0 H)) (length xs) ++ map (edge_type H) cs))
      (eq_ (generic 0 H) (var (shape_size H + i)) (var (shape_size H + j))))[^ rev args] = eq_ H a b).
    assert (width : length (generic_ctx 0 H ++ repeat (ty_of (generic 0 H)) (length xs) ++ map (edge_type H) cs) = length args).
    { unfold args. rewrite !length_app, !length_map, repeat_length, generic_ctx_length,
        template_shape_args_length. lia. }
    rewrite width, template_lower_instance, subst_eq_.
    unfold args. rewrite (template_generic_instance Σ Γ H _ H_formed).
    change (eq_ H (template_level_instance (shape_args H ++ xs ++ map snd cs) (shape_size H + i))
      (template_level_instance (shape_args H ++ xs ++ map snd cs) (shape_size H + j)) = eq_ H a b).
    rewrite <- template_shape_args_length.
    assert (at_i' : nth_error (xs ++ map snd cs) i = Some a) by (rewrite nth_error_app1; [exact at_i|apply nth_error_Some; congruence]).
    assert (at_j' : nth_error (xs ++ map snd cs) j = Some b) by (rewrite nth_error_app1; [exact at_j|apply nth_error_Some; congruence]).
    now rewrite (template_level_extension _ _ _ _ at_i'), (template_level_extension _ _ _ _ at_j'). }
  rewrite <- result. apply reflexivity_apply_coherence; try assumption.
  apply substitution_iff. split.
  - exact (Presupposition.type_context _ _ _ template_type).
  - change (derivable Σ (j_args Γ (rev args) (tel_ctx
      (generic_ctx 0 H ++ repeat (ty_of (generic 0 H)) (length xs) ++ map (edge_type H) cs)))).
    rewrite app_assoc. now apply edge_arguments.
Qed.
