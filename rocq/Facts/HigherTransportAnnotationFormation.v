(* Extend a context by an equality and its comparison over El. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FamilyPairEqualityTransportSyntax
  FullStarChosenArrowVariables FullStarClassifierFormation FullStarHigherTransport Presupposition
  RenamingSound RenamingSyntax ResidualFormation ResultTypeFormation SourceSubstitution StructurePairSubstitution Substitution TermFormation TypedRenaming.
Import ListNotations.

Local Lemma raised_first_comparison n P Q :
  wk_ty n (eq_fst P Q) = eq_fst (wk_pair n P) (wk_pair n Q).
Proof.
  unfold wk_ty. now rewrite ren_ty_as_sub, eq_fst_substitution, <- !FullStarChosenArrowVariables.weaken_pair_as_sub.
Qed.

Local Lemma raised_second_comparison n P Q :
  ren_ty (wk_in 1 n) (eq_snd_over P Q) = eq_snd_over (wk_pair n P) (wk_pair n Q).
Proof.
  unfold wk_in. rewrite ren_ty_as_sub.
  rewrite (sub_ty_ext _ (fun i => var (up_ren 1 (Nat.add n) i)) (up_sub 1 (fun i => var (n+i)))).
  - now rewrite eq_snd_over_substitution, <- !FullStarChosenArrowVariables.weaken_pair_as_sub.
  - intro i. symmetry. apply up_sub_ren_as_sub.
Qed.

Theorem higher_transport_annotation_context_formed Σ Γ v s G W X l r a b f c :
  definitions_ok Σ -> length G = fib_size ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  let F := Fam v s G in
  let A := cell To (gap_at s) (mapT W X) l r in
  let B := cell Eq (gap_at s) A a b in
  derivable Σ (j_ty Γ B) ->
  let T := transport 2 F (view B) (var 0) in
  derivable Σ (j_tm Γ f (pT T)) -> derivable Σ (j_tm Γ c (ty_at (pS T) f)) ->
  let T' := transport 2 (wk_fam 1 F) (view (wk_ty 1 B)) (var 0) in
  let V := Pair (pT T') (pS T') (wk 1 f) (wk 1 c) in
  derivable Σ (j_ctx (eq_snd_over T' V :: eq_fst T' V :: B :: Γ)).
Proof.
  intros checked width family F A B B_type T f_type c_type T' V.
  pose proof (reflexivity_context_extend Σ Γ B B_type) as context.
  set (Δ := B :: Γ).
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ B_type) as [a_type b_type].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked a_type)) as A_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ A_type) as [l_type r_type].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as map_type.
  apply maps_formation_iff in map_type as (_ & X_type & sources).
  pose proof (Forall_inv sources) as W_type.
  pose proof (fun t S_ typed => weaken_typed_term_aligned Σ Γ [B] t S_ checked context typed) as shift.
  pose proof (full_star_family_weakening Σ Γ [B] X v s G checked width context family) as shifted_family.
  pose proof (shift _ _ W_type) as W_type'.
  pose proof (shift _ _ X_type) as X_type'.
  pose proof (shift _ _ l_type) as l_type'.
  pose proof (shift _ _ r_type) as r_type'.
  pose proof (shift _ _ a_type) as a_type'.
  pose proof (shift _ _ b_type) as b_type'.
  pose proof (shift _ _ f_type) as f_type'.
  pose proof (shift _ _ c_type) as c_type'.
  pose proof (variable_derivable Σ Δ 0 B context eq_refl) as h_type.
  set (P := transport 1 F (view A) a).
  set (Q := transport 1 F (view A) b).
  set (P' := transport 1 (wk_fam 1 F) (view (wk_ty 1 A)) (wk 1 a)).
  set (Q' := transport 1 (wk_fam 1 F) (view (wk_ty 1 A)) (wk 1 b)).
  change (pT T) with (eq_fst P Q) in f_type'.
  change (pS T) with (eq_snd_over P Q) in c_type'.
  change (derivable Σ (j_tm Δ (wk 1 f) (wk_ty 1 (eq_fst P Q)))) in f_type'.
  change (derivable Σ (j_tm Δ (wk 1 c) (wk_ty 1 (ty_at (eq_snd_over P Q) f)))) in c_type'.
  rewrite raised_first_comparison in f_type'.
  rewrite FamilyPairEqualityTransportSyntax.raised_pair_fiber, raised_second_comparison in c_type'.
  assert (P_action : wk_pair 1 P = P') by (unfold P, P', F, A; now apply FullStarHigherTransport.unary_transport_weaken).
  assert (Q_action : wk_pair 1 Q = Q') by (unfold Q, Q', F, A; now apply FullStarHigherTransport.unary_transport_weaken).
  rewrite P_action, Q_action in f_type', c_type'.
  assert (width' : length (map (wk 1) G) = fib_size) by now rewrite length_map.
  exact (full_star_higher_annotation_context Σ Δ v s (map (wk 1) G) (wk 1 W) (wk 1 X)
    (wk 1 l) (wk 1 r) (wk 1 a) (wk 1 b) (var 0) (wk 1 f) (wk 1 c)
    checked width' shifted_family W_type' X_type' l_type' r_type' a_type' b_type' h_type f_type' c_type').
Qed.
