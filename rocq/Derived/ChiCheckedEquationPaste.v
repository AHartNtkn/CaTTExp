(* Read the supplied boundary paths of a checked equality paste. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution GenericTemplateInstantiation GlueTyping NamedScope SimultaneousWhiskTyping
  ReflexivityTemplate SignatureProjectionTyping SubstitutionJudgment.
Import ListNotations.

Local Definition represented_edge H (c : nat * nat * tm) :=
  eq_ (generic 0 H) (var (shape_size H + fst (fst c))) (var (shape_size H + snd (fst c))).
Local Definition vertex_context H (xs : list tm) := generic_ctx 0 H ++ repeat (ty_of (generic 0 H)) (length xs).

Local Definition bounded_edge (xs : list tm) (c : nat * nat * tm) :=
  let '((i, j), _) := c in exists a b, nth_error xs i = Some a /\ nth_error xs j = Some b.

Local Lemma checked_edge_arguments Sigma Gamma H xs cs :
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  Forall (bounded_edge xs) cs ->
  derivable Sigma (j_args Gamma (rev (shape_args H ++ xs ++ map snd cs))
    (tel_ctx (vertex_context H xs ++ map (represented_edge H) cs))) ->
  Forall (typed_glue_edge Sigma Gamma H xs) cs.
Proof.
  intros H_formed. induction cs as [|[[i j] e] cs IH] using rev_ind.
  - intros. constructor.
  - intros bounded arguments.
    apply Forall_app in bounded as (prefix & last).
    destruct (Forall_inv last) as (a & b & at_i & at_j).
    rewrite !map_app, !app_assoc in arguments. cbn [map] in arguments.
    rewrite rev_app_distr, tel_ctx_app in arguments. cbn [rev tel_ctx_from app] in arguments.
    apply arguments_ext_iff in arguments as [tail head].
    apply Forall_app. split.
    + apply IH; [exact prefix|now rewrite <- app_assoc in tail].
    + constructor; [|constructor].
      exists a, b. split; [exact at_i|]. split; [exact at_j|].
      assert (width : length (vertex_context H xs ++ map (represented_edge H) cs) =
        length (shape_args H ++ xs ++ map snd cs)).
      { unfold vertex_context. rewrite !length_app, !length_map, repeat_length,
          generic_ctx_length, template_shape_args_length. lia. }
      rewrite width in head.
      rewrite <- app_assoc in head.
      rewrite template_lower_instance in head.
      unfold represented_edge in head. cbn [fst snd] in head. rewrite subst_eq_ in head.
      rewrite (template_generic_instance Sigma Gamma H (xs ++ map snd cs) H_formed) in head.
      change (derivable Sigma (j_tm Gamma e
        (eq_ H (template_level_instance (shape_args H ++ xs ++ map snd cs) (shape_size H + i))
          (template_level_instance (shape_args H ++ xs ++ map snd cs) (shape_size H + j))))) in head.
      rewrite <- template_shape_args_length in head.
      assert (at_i' : nth_error (xs ++ map snd cs) i = Some a)
        by (rewrite nth_error_app1; [exact at_i|apply nth_error_Some; congruence]).
      assert (at_j' : nth_error (xs ++ map snd cs) j = Some b)
        by (rewrite nth_error_app1; [exact at_j|apply nth_error_Some; congruence]).
      now rewrite (template_level_extension _ _ _ _ at_i'), (template_level_extension _ _ _ _ at_j') in head.
Qed.

Theorem checked_glue_edges Sigma Gamma H xs cs i j C :
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  Forall (bounded_edge xs) cs ->
  derivable Sigma (j_tm Gamma (glue H xs cs i j) C) ->
  Forall (typed_glue_edge Sigma Gamma H xs) cs.
Proof.
  intros H_formed bounded checked.
  apply checked_edge_arguments; [exact H_formed|exact bounded|].
  unfold glue, gencoh in checked. cbv zeta in checked.
  unfold vertex_context, represented_edge. rewrite <- app_assoc.
  exact (SignatureProjectionTyping.typed_coherence_arguments _ _ _ _ _ _ checked).
Qed.

Lemma checked_glue_four Sigma Gamma H x0 x1 x2 x3 x4 e0 e1 e2 e3 C :
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  derivable Sigma (j_tm Gamma
    (glue H [x0; x1; x2; x3; x4] [(0,1,e0);(1,2,e1);(2,3,e2);(3,4,e3)] 0 4) C) ->
  derivable Sigma (j_tm Gamma e0 (eq_ H x0 x1)) /\
  derivable Sigma (j_tm Gamma e1 (eq_ H x1 x2)) /\
  derivable Sigma (j_tm Gamma e2 (eq_ H x2 x3)) /\
  derivable Sigma (j_tm Gamma e3 (eq_ H x3 x4)).
Proof.
  intros H_type checked.
  assert (indices : Forall (bounded_edge [x0; x1; x2; x3; x4]) [(0,1,e0);(1,2,e1);(2,3,e2);(3,4,e3)]).
  { repeat constructor; cbn [bounded_edge fst snd]; do 2 eexists; split; reflexivity. }
  pose proof (checked_glue_edges Sigma Gamma H _ _ _ _ C H_type indices checked) as edges.
  pose proof (Forall_inv edges) as h0.
  pose proof (Forall_inv (Forall_inv_tail edges)) as h1.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail edges))) as h2.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail edges)))) as h3.
  cbn [typed_glue_edge nth_error] in h0,h1,h2,h3.
  destruct h0 as (a & b & [= <-] & [= <-] & h0).
  destruct h1 as (a & b & [= <-] & [= <-] & h1).
  destruct h2 as (a & b & [= <-] & [= <-] & h2).
  destruct h3 as (a & b & [= <-] & [= <-] & h3).
  exact (conj h0 (conj h1 (conj h2 h3))).
Qed.
