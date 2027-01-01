(* Extend a context by an equality and its comparison over El. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping StructurePairComparisonActions
  FullStarClassifierFormation FullStarHigherTransport Presupposition
  RenamingSound RenamingSyntax ResidualFormation ResultTypeFormation SourceSubstitution StructurePairSubstitution Substitution TermFormation TypedRenaming.
Import ListNotations.

Local Lemma raised_second_comparison n P Q :
  ren_ty (wk_in 1 n) (eq_snd_over P Q) = eq_snd_over (wk_pair n P) (wk_pair n Q).
Proof.
  unfold wk_in. rewrite ren_ty_as_sub.
  rewrite (sub_ty_ext _ (fun i => var (up_ren 1 (Nat.add n) i)) (up_sub 1 (fun i => var (n+i)))).
  - now rewrite eq_snd_over_substitution, <- !StructurePairComparisonActions.weaken_pair_as_sub.
  - intro i. symmetry. apply up_sub_ren_as_sub.
Qed.

Theorem higher_transport_annotation_after_prefix Σ Γ D v s G W X l r a b f c h :
  definitions_ok Σ -> length G = fib_size ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  let F := Fam v s G in
  let A := cell To (gap_at s) (mapT W X) l r in
  let B := cell Eq (gap_at s) A a b in
  derivable Σ (j_ty Γ B) ->
  let n := length D in let Δ := D ++ Γ in
  derivable Σ (j_tm Δ h (wk_ty n B)) ->
  let T := transport 2 F (view B) (var 0) in
  derivable Σ (j_tm Γ f (pT T)) -> derivable Σ (j_tm Γ c (ty_at (pS T) f)) ->
  let T' := transport 2 (wk_fam n F) (view (wk_ty n B)) h in
  let V := Pair (pT T') (pS T') (wk n f) (wk n c) in
  derivable Σ (j_ctx (eq_snd_over T' V :: eq_fst T' V :: Δ)).
Proof.
  intros checked width family F A B B_type n Δ h_type T f_type c_type T' V.
  pose proof (term_context _ _ _ _ h_type) as context.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ B_type) as [a_type b_type].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked a_type)) as A_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ A_type) as [l_type r_type].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as map_type.
  apply maps_formation_iff in map_type as (_ & X_type & sources).
  pose proof (Forall_inv sources) as W_type.
  pose proof (fun t S_ typed => weaken_typed_term_aligned Σ Γ D t S_ checked context typed) as shift.
  pose proof (full_star_family_weakening Σ Γ D X v s G checked width context family) as shifted_family.
  pose proof (shift _ _ W_type) as W_type'.
  pose proof (shift _ _ X_type) as X_type'.
  pose proof (shift _ _ l_type) as l_type'.
  pose proof (shift _ _ r_type) as r_type'.
  pose proof (shift _ _ a_type) as a_type'.
  pose proof (shift _ _ b_type) as b_type'.
  pose proof (shift _ _ f_type) as f_type'.
  pose proof (shift _ _ c_type) as c_type'.
  set (P := transport 1 F (view A) a).
  set (Q := transport 1 F (view A) b).
  set (P' := transport 1 (wk_fam n F) (view (wk_ty n A)) (wk n a)).
  set (Q' := transport 1 (wk_fam n F) (view (wk_ty n A)) (wk n b)).
  change (pT T) with (eq_fst P Q) in f_type'.
  change (pS T) with (eq_snd_over P Q) in c_type'.
  change (derivable Σ (j_tm Δ (wk n f) (wk_ty n (eq_fst P Q)))) in f_type'.
  change (derivable Σ (j_tm Δ (wk n c) (wk_ty n (ty_at (eq_snd_over P Q) f)))) in c_type'.
  rewrite raised_first_comparison in f_type'.
  rewrite raised_pair_fiber, raised_second_comparison in c_type'.
  assert (P_action : wk_pair n P = P') by (unfold P, P', F, A; now apply FullStarHigherTransport.unary_transport_weaken).
  assert (Q_action : wk_pair n Q = Q') by (unfold Q, Q', F, A; now apply FullStarHigherTransport.unary_transport_weaken).
  rewrite P_action, Q_action in f_type', c_type'.
  assert (width' : length (map (wk n) G) = fib_size) by now rewrite length_map.
  exact (full_star_higher_annotation_context Σ Δ v s (map (wk n) G) (wk n W) (wk n X)
    (wk n l) (wk n r) (wk n a) (wk n b) h (wk n f) (wk n c)
    checked width' shifted_family W_type' X_type' l_type' r_type' a_type' b_type' h_type f_type' c_type').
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
  pose proof (variable_derivable Σ (B :: Γ) 0 B context eq_refl) as h_type.
  exact (higher_transport_annotation_after_prefix Σ Γ [B] v s G W X l r a b f c (var 0)
    checked width family B_type h_type f_type c_type).
Qed.
