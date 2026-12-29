(* Congruence on an equality between unary maps. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution ContractionReflexivity
  ContractionReflexivityTyping EqualityTelescopeFormation JudgmentPresentations Presupposition
  RenamingSound RenamingSyntax ResidualFormation SimultaneousWhiskDiskTyping SourceSubstitution SubstitutionJudgment
  TypingScope.
Import ListNotations.

Local Lemma append_identity_term n s t :
  scoped_tm (length s + n) t -> t[! s ++ ids n] = t[! s].
Proof.
  intro scope.
  pose proof (substitution_append_identity_type n s (maps [] t) (conj I scope)) as image.
  now injection image.
Qed.

Local Lemma relative_term_substitution Σ Γ Δ s t A :
  definitions_ok Σ -> derivable Σ (j_args Γ s Δ) -> derivable Σ (j_tm (Δ ++ Γ) t A) ->
  derivable Σ (j_tm Γ (t[! s]) (A[^ s])).
Proof.
  intros registry args typed.
  destruct (checked_arguments_scope Σ registry Γ s Δ args) as (base & _ & telescope & width).
  destruct (checked_term_scope Σ registry _ _ _ typed) as (_ & term_scope & type_scope).
  rewrite length_app, <- width in term_scope, type_scope.
  rewrite <- (append_identity_term _ _ _ term_scope), <- (substitution_append_identity_type _ _ _ type_scope).
  apply (substitute_complete_term Σ registry (Δ ++ Γ) Γ _ _ _); [|exact typed].
  apply (substitution_telescope_iff Σ Γ s Δ base telescope (term_context Σ _ _ _ typed)). exact args.
Qed.

Local Lemma substitute_empty_type A : A[^ []] = A.
Proof.
  apply sub_ty_identity. intro n. unfold at_. rewrite nth_overflow by (cbn [length]; lia).
  now rewrite Nat.sub_0_r.
Qed.

Local Lemma cancel_type_weakening A s : (wk_ty (length s) A)[^ s] = A.
Proof.
  pose proof (reflexivity_substitute_outer A s []) as cancel.
  rewrite app_nil_r, substitute_empty_type in cancel. exact cancel.
Qed.

Local Lemma substitute_under_one F c y : (wk 1 F)[! [c; y]] = F[! [y]].
Proof.
  pose proof (reflexivity_substitute_outer (maps [] F) [c] [y]) as cancel.
  now injection cancel.
Qed.

Local Lemma congruence_motive_instance B F u c y :
  (eqT (wk_ty 2 B) (wk 2 (F[! [u]])) (wk 1 F))[^ [c; y]] = eqT B (F[! [u]]) (F[! [y]]).
Proof.
  rewrite subst_eqT.
  change (eqT ((wk_ty (length [c; y]) B)[^ [c; y]])
    ((wk (length [c; y]) (F[! [u]]))[! [c; y]]) ((wk 1 F)[! [c; y]]) = eqT B (F[! [u]]) (F[! [y]])).
  now rewrite cancel_type_weakening, substitute_under_one, SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem equality_cong_typed Σ Γ W X f g V Z a b F (flip : bool) u y c :
  definitions_ok Σ ->
  let T := eqm W X f g in let B := eqm V Z a b in
  derivable Σ (j_ty Γ T) -> derivable Σ (j_ty Γ B) ->
  derivable Σ (j_tm (T :: Γ) F (wk_ty 1 B)) ->
  derivable Σ (j_tm Γ u T) -> derivable Σ (j_tm Γ y T) ->
  derivable Σ (j_tm Γ c (if flip then eqT T y u else eqT T u y)) ->
  derivable Σ (j_tm Γ (cong (Hm V Z a b) F flip T u y c) (eqT B (F[! [u]]) (F[! [y]]))).
Proof.
  intros registry T B T_formed B_formed F_typed u_typed y_typed c_typed.
  set (tl := if flip then path_to T u else path_from T u).
  set (A := if flip then cell Eq 1 (wk_ty 1 T) (var 0) (wk 1 u)
            else cell Eq 1 (wk_ty 1 T) (wk 1 u) (var 0)).
  set (p := reflT T u). set (D := [A; T]).
  assert (gap : derivable Σ (j_side (s_gap Eq 1 T))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  assert (contraction : telescope_contracts Σ Γ tl D [p; u]).
  { set (K := Contraction [j_ty Γ T; j_tm Γ u T; j_side (s_gap Eq 1 T)] D [p; u]
      (fun C => j_side (s_cells C))).
    apply (telescope_contraction Σ Γ tl K).
    - unfold tl, D, A, K. destruct flip; reflexivity.
    - now repeat constructor. }
  destruct (equality_telescope_formation Σ Γ (negb flip) 1 T u D [p; u] registry) as [frame _].
  { destruct flip; exact contraction. }
  assert (arguments : derivable Σ (j_args Γ [c; y] D)).
  { unfold D. apply arguments_ext_iff. split.
    - apply arguments_ext_iff. split.
      + apply arguments_empty_iff. exact (term_context Σ Γ u T u_typed).
      + now rewrite substitute_empty_type.
    - unfold A. destruct flip.
      + change (derivable Σ (j_tm Γ c (cell Eq 1 ((wk_ty (length [y]) T)[^ [y]]) y ((wk 1 u)[! [y]])))).
        rewrite (cancel_type_weakening T [y]), ResidualFormation.drop_object_weaken. exact c_typed.
      + change (derivable Σ (j_tm Γ c (cell Eq 1 ((wk_ty (length [y]) T)[^ [y]]) ((wk 1 u)[! [y]]) y))).
        rewrite (cancel_type_weakening T [y]), ResidualFormation.drop_object_weaken. exact c_typed. }
  set (Fu := F[! [u]]).
  assert (Fu_typed : derivable Σ (j_tm Γ Fu B)).
  { assert (actual : derivable Σ (j_args Γ [u] [T])).
    { apply arguments_ext_iff. split.
      - apply arguments_empty_iff. exact (term_context Σ Γ u T u_typed).
      - now rewrite substitute_empty_type. }
    pose proof (relative_term_substitution Σ Γ [T] [u] F (wk_ty 1 B) registry actual F_typed) as image.
    change (derivable Σ (j_tm Γ Fu ((wk_ty (length [u]) B)[^ [u]]))) in image.
    now rewrite (cancel_type_weakening B [u]) in image. }
  set (C := eqT (wk_ty 2 B) (wk 2 Fu) (wk 1 F)).
  assert (motive : derivable Σ (j_ty (D ++ Γ) C)).
  { unfold C. apply equality_type_formation_at_last_gap.
    - exact (SimultaneousWhiskDiskTyping.weaken_type_checked Σ Γ D B registry frame B_formed).
    - exact (weaken_typed_term_aligned Σ Γ D Fu B registry frame Fu_typed).
    - change (derivable Σ (j_tm ([A] ++ (T :: Γ)) (wk (length [A]) F) (wk_ty (1 + 1) B))).
      rewrite <- wk_ty_plus. now apply weaken_typed_term_aligned. }
  assert (point_typed : derivable Σ (j_tm Γ (reflT B Fu) (C[^ [p; u]]))).
  { unfold C, Fu. rewrite congruence_motive_instance.
    change (derivable Σ (j_tm Γ (refl_at 1 B Fu) (cell Eq 1 B Fu Fu))).
    apply (refl_at_typed Σ Γ 1 B Fu Fu).
    exact (equality_type_formation_at_last_gap Σ Γ B Fu Fu B_formed Fu_typed Fu_typed). }
  assert (term_shape : cong (Hm V Z a b) F flip T u y c = con (ordinary_motive tl) C (reflT B Fu) [c; y]).
  { unfold cong, tl, C.
    assert (image : ren (fun n => match n with 0 => 1 | S n => n + 2 end) F = wk 1 F).
    { unfold wk. apply ren_tm_ext. intros [|n]; cbn [Nat.add]; lia. }
    now rewrite image. }
  rewrite term_shape. replace (eqT B Fu (F[! [y]])) with (C[^ [c; y]]) by (unfold C, Fu; apply congruence_motive_instance).
  apply telescope_contracts_iff in contraction as (K & row & telescope_eq & point_eq & checked).
  assert (guard : condition K C = j_side (s_cells C)).
  { unfold tl, path_from, path_to in row. destruct flip; cbn [contracts_to] in row;
      injection row as <-; reflexivity. }
  eapply derive; [apply r_tm; cbn [rule_tm motive_tel]; rewrite row; reflexivity|].
  apply Forall_app. split; [exact checked|].
  change (Forall (derivable Σ) [j_ty (telescope K ++ Γ) C; condition K C;
    j_tm Γ (reflT B Fu) (C[^ point_ K]); j_args Γ [c; y] (telescope K)]).
  rewrite <- telescope_eq, <- point_eq, guard.
  constructor; [exact motive|]. constructor.
  - eapply derive; [apply r_side; discriminate|constructor].
  - now repeat constructor.
Qed.
