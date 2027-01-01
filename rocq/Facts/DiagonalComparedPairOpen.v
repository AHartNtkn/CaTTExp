(* The comparison reflected from a level-one pair can be chosen in its
   open telescope, before substituting the compared square and fields. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EqualityCongruenceTyping ContractionReflexivityTyping DiagonalComparedCubes DiagonalComparedFields
  ConstantResultComposition EqualityTelescopeFormation Presupposition DiagonalComparedPairReflection DiagonalCubeProjectedComparison DiagonalPathSubstitution DiagonalProjectedComparison DiagonalProjectedRetraction
  DiagonalRetractionPasting EqualityPathTransport PasteSubstitution PostUnaryEqComparison PostcompositionSubstitution PullbackFormation RelativeOnePairSubstitution
  RelativeOnePairTransport RelativeZeroFieldTransport RelativeZeroOverTransport RenamingSound RenamingSyntax
  ResultTypeFormation SourceSubstitution TypedRenaming UnaryPostCongruence.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Open.
Context (W X B p a b h k e0 r0 : tm).
Local Definition A := DiagonalComparedCubes.A W X B p a b h k.
Local Definition H := diagonal_compared_seeded_hom (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
  (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0) (wk 1 e0) (wk 1 r0).
Local Definition base := diagonal_compared_seeded_base (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
  (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0) (wk 1 e0) (wk 1 r0).
Definition diagonal_compared_pair_open_first := ty_of H.
Local Definition C := diagonal_compared_pair_open_first.
Local Definition shift n i := var (n+i).
Definition diagonal_compared_pair_open_over := diagonal_compared_over (wk 2 B) (wk 2 p)
  (sub_hom (shift 1) H) (wk 1 base) (var 0).
Local Definition R := diagonal_compared_pair_open_over.
Local Definition frame := [R;C;A].
Local Definition center := RelativeOnePairTransport.open_center W X B p a.
Definition diagonal_compared_pair_native_body :=
  term (post_unary_eq_comparison (wk 1 W) (wk 1 X)
    (pull (wk 1 X) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 p))
    (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k)
    (diagonal_projected_comparison true (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
      (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0))
    (diagonal (wk 1 X) (wk 1 B) (wk 1 p))).
Local Definition M := diagonal_compared_pair_native_body.
Definition diagonal_compared_pair_output_at_point :=
  eqT (wk_ty 1 A) (var 0) M.
Definition diagonal_compared_pair_open_output :=
  wk_ty 2 diagonal_compared_pair_output_at_point.

Local Lemma shifted_A n :
  wk_ty n A = DiagonalComparedCubes.A (wk n W) (wk n X) (wk n B) (wk n p)
    (wk n a) (wk n b) (wk n h) (wk n k).
Proof.
  unfold wk_ty,A, DiagonalComparedCubes.A, DiagonalComparedCubes.D, DiagonalComparedCubes.d, DiagonalRetractionPasting.post.
  rewrite ren_ty_as_sub, subst_eqq, !subst_thenm, !DiagonalPathSubstitution.post_equation_substitution,
    !pull_substitution, !diagonal_substitution. now rewrite <- !wk_as_sub.
Qed.

Local Lemma shifted_center n :
  sub (shift n) center = RelativeOnePairTransport.open_center (wk n W) (wk n X) (wk n B) (wk n p) (wk n a).
Proof.
  unfold center, RelativeOnePairTransport.open_center, DiagonalRetractionPasting.post.
  rewrite DiagonalPathSubstitution.post_equation_substitution, diagonal_substitution, pull_substitution, subst_reflT.
  change (sub_ty (shift n) (mapT W X)) with (mapT (sub (shift n) W) (sub (shift n) X)).
  unfold shift. now rewrite <- !wk_as_sub.
Qed.

Theorem diagonal_compared_pair_native_body_composition :
  M = compose_open_terms (DiagonalCubeProjectedComparison.F W X B p a b h k)
    (DiagonalCubeProjectedComparison.recover_open true W X B p a b h k).
Proof.
  unfold M, diagonal_compared_pair_native_body, compose_open_terms,
    DiagonalCubeProjectedComparison.F, UnaryPostCongruence.F, UnaryPostCongruence.H,
    DiagonalCubeProjectedComparison.faces, sub_hom.
  cbn [Named.faces faces base_of gap_of map sub_args option_map].
  rewrite <- !wk_as_sub.
  change (sub (head_update ?recover) (term ?posted)) with (term (sub_cel (head_update recover) posted)).
  rewrite postc_substitution by discriminate.
  cbn [sub_cel hom_of term]. unfold sub_hom. cbn [base_of gap_of Named.faces option_map sub_args map].
  rewrite !head_update_keeps_weakening.
  unfold DiagonalCubeProjectedComparison.D, DiagonalCubeProjectedComparison.d.
  rewrite (wk_as_sub 1 (pull X X B p p)), (wk_as_sub 1 (diagonal X B p)), pull_substitution, diagonal_substitution.
  now rewrite <- !wk_as_sub.
Qed.

Lemma diagonal_compared_pair_first_at x :
  C[^ [x]] = ty_of (diagonal_compared_seeded_hom W X B p a b h k x e0 r0).
Proof.
  unfold C, diagonal_compared_pair_open_first, H.
  rewrite <- ty_of_substitution, diagonal_compared_seeded_hom_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [x]).
Qed.

Lemma diagonal_compared_pair_over_at x e :
  R[^ [e;x]] = diagonal_compared_over B p
    (diagonal_compared_seeded_hom W X B p a b h k x e0 r0)
    (diagonal_compared_seeded_base W X B p a b h k x e0 r0) e.
Proof.
  unfold R, diagonal_compared_pair_open_over.
  rewrite diagonal_compared_over_substitution by discriminate.
  rewrite !(SourceSubstitution.subst_args_cancel_wk [e;x]).
  rewrite (RelativeOnePairSubstitution.sub_hom_comp _ _ _ (at_ [x])).
  - unfold base,H. rewrite diagonal_compared_seeded_hom_substitution.
    assert (drop : forall t, (wk 1 t)[! [e;x]] = t[! [x]]).
    { intro t. exact (EqualityCongruenceTyping.substitute_under_one t e x). }
    rewrite drop, diagonal_compared_seeded_base_substitution.
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [x]).
  - intro i. symmetry. exact (EqualityCongruenceTyping.substitute_under_one (var i) e x).
Qed.

Lemma diagonal_compared_pair_open_first_lift :
  wk_ty 1 C = RelativeOnePairTransport.T W X B p a b h k e0 r0.
Proof.
  unfold wk_ty, C, diagonal_compared_pair_open_first, H, RelativeOnePairTransport.T, RelativeOnePairTransport.M.
  rewrite ren_ty_as_sub, <- ty_of_substitution, diagonal_compared_seeded_hom_substitution,
    <- !wk_as_sub, !wk_add.
  reflexivity.
Qed.

Lemma diagonal_compared_pair_open_over_lift :
  sub_ty (up_sub 1 (shift 1)) R = RelativeOnePairTransport.R W X B p a b h k e0 r0.
Proof.
  unfold R, diagonal_compared_pair_open_over, RelativeOnePairTransport.R.
  rewrite diagonal_compared_over_substitution by discriminate.
  assert (H_shift : sub_hom (shift 1) H = RelativeOnePairTransport.M W X B p a b h k e0 r0).
  { unfold H, RelativeOnePairTransport.M, shift. rewrite diagonal_compared_seeded_hom_substitution,
      <- !wk_as_sub, !wk_add. reflexivity. }
  assert (sub_hom_shape : sub_hom (up_sub 1 (shift 1)) (sub_hom (shift 1) H) =
    sub_hom (shift 1) (sub_hom (shift 1) H)).
  { transitivity (sub_hom (shift 2) H).
    - apply RelativeOnePairSubstitution.sub_hom_comp. intro i.
      change (up_sub 1 (shift 1) (S i) = shift 2 i). now rewrite up_sub_shift.
    - symmetry. apply RelativeOnePairSubstitution.sub_hom_comp. intro i. reflexivity. }
  rewrite sub_hom_shape, H_shift.
  replace (wk 2 B) with (wk 1 (wk 1 B)) by now rewrite wk_add.
  replace (wk 2 p) with (wk 1 (wk 1 p)) by now rewrite wk_add.
  rewrite !sub_wk_ambient.
  unfold base, RelativeOnePairTransport.P, shift.
  rewrite diagonal_compared_seeded_base_substitution, <- !wk_as_sub, !wk_add.
  reflexivity.
Qed.

Section Typing.
Context (Sigma : list opaque) (Gamma : list ty).
Hypothesis checked : definitions_ok Sigma.
Hypothesis Wt : derivable Sigma (j_tm Gamma W star).
Hypothesis Xt : derivable Sigma (j_tm Gamma X star).
Hypothesis Bt : derivable Sigma (j_tm Gamma B star).
Hypothesis pt : derivable Sigma (j_tm Gamma p (mapT X B)).
Hypothesis at' : derivable Sigma (j_tm Gamma a (mapT W X)).
Hypothesis bt : derivable Sigma (j_tm Gamma b (mapT W X)).
Hypothesis ht : derivable Sigma (j_tm Gamma h (eqm W X a b)).
Hypothesis kt : derivable Sigma (j_tm Gamma k (eqm W X a b)).
Hypothesis At : derivable Sigma (j_ty Gamma A).
Hypothesis e0t : derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)).
Hypothesis r0t : derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)).

Local Lemma shifted_parameters E n :
  length E = n ->
  derivable Sigma (j_ctx (E ++ Gamma)) ->
  derivable Sigma (j_tm (E ++ Gamma) (wk n W) star) /\
  derivable Sigma (j_tm (E ++ Gamma) (wk n X) star) /\
  derivable Sigma (j_tm (E ++ Gamma) (wk n B) star) /\
  derivable Sigma (j_tm (E ++ Gamma) (wk n p) (mapT (wk n X) (wk n B))) /\
  derivable Sigma (j_tm (E ++ Gamma) (wk n a) (mapT (wk n W) (wk n X))) /\
  derivable Sigma (j_tm (E ++ Gamma) (wk n b) (mapT (wk n W) (wk n X))) /\
  derivable Sigma (j_tm (E ++ Gamma) (wk n h) (eqm (wk n W) (wk n X) (wk n a) (wk n b))) /\
  derivable Sigma (j_tm (E ++ Gamma) (wk n k) (eqm (wk n W) (wk n X) (wk n a) (wk n b))) /\
  derivable Sigma (j_tm (E ++ Gamma) (wk n e0) (relative_zero_field_type
    (wk n W) (wk n X) (wk n B) (wk n p) (wk n a) (wk n a)
    (RelativeOnePairTransport.open_center (wk n W) (wk n X) (wk n B) (wk n p) (wk n a)))) /\
  derivable Sigma (j_tm (E ++ Gamma) (wk n r0) (relative_zero_over_type
    (wk n W) (wk n X) (wk n B) (wk n p) (wk n a) (wk n a)
    (RelativeOnePairTransport.open_center (wk n W) (wk n X) (wk n B) (wk n p) (wk n a)) (wk n e0))).
Proof.
  intros size formed.
  pose proof (fun t U typed => weaken_typed_term_aligned Sigma Gamma E t U checked formed typed) as weaken.
  pose proof (weaken _ _ Wt) as W'. pose proof (weaken _ _ Xt) as X'. pose proof (weaken _ _ Bt) as B'.
  pose proof (weaken _ _ pt) as p'. pose proof (weaken _ _ at') as a'. pose proof (weaken _ _ bt) as b'.
  pose proof (weaken _ _ ht) as h'. pose proof (weaken _ _ kt) as k'.
  pose proof (weaken _ _ e0t) as e0'. pose proof (weaken _ _ r0t) as r0'.
  rewrite size in W', X', B', p', a', b', h', k', e0', r0'.
  unfold wk_ty in p',a',b',h',k',e0',r0'. rewrite !ren_ty_as_sub in p',a',b',h',k',e0',r0'.
  rewrite !subst_eqm, <- !wk_as_sub in h',k'.
  rewrite relative_zero_field_type_substitution in e0'.
  rewrite relative_zero_over_type_substitution in r0'.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk n e0)
    (relative_zero_field_type (sub (shift n) W) (sub (shift n) X) (sub (shift n) B)
      (sub (shift n) p) (sub (shift n) a) (sub (shift n) a) (sub (shift n) center)))) in e0'.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk n r0)
    (relative_zero_over_type (sub (shift n) W) (sub (shift n) X) (sub (shift n) B)
      (sub (shift n) p) (sub (shift n) a) (sub (shift n) a) (sub (shift n) center) (sub (shift n) e0)))) in r0'.
  rewrite shifted_center in e0',r0'.
  unfold shift in e0',r0'. rewrite <- !wk_as_sub in e0',r0'.
  rewrite <- (wk_as_sub n e0) in r0'.
  assert (map_shift : forall x y, sub_ty (shift n) (mapT x y) = mapT (wk n x) (wk n y)).
  { intros. change (mapT (sub (shift n) x) (sub (shift n) y) = mapT (wk n x) (wk n y)).
    unfold shift. now rewrite <- !wk_as_sub. }
  fold shift in p',a',b'. rewrite map_shift in p',a',b'.
  repeat split; assumption.
Qed.

Theorem diagonal_compared_pair_native_components_typed :
  derivable Sigma (j_tm (eqq W X a b h k :: Gamma)
    (DiagonalCubeProjectedComparison.F W X B p a b h k) (wk_ty 1 A)) /\
  derivable Sigma (j_tm (A :: Gamma) (DiagonalCubeProjectedComparison.recover_open true W X B p a b h k)
    (wk_ty 1 (eqq W X a b h k))).
Proof.
  pose proof (reflexivity_context_extend _ _ _ At) as E.
  destruct (shifted_parameters [A] 1 eq_refl E)
    as (W' & X' & B' & p' & a'0 & b' & h' & k' & _).
  pose proof (variable_derivable Sigma (A :: Gamma) 0 A E eq_refl) as x'.
  rewrite shifted_A in x'.
  pose proof (diagonal_projected_comparison_typed true (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) Sigma (A :: Gamma) (var 0)
    checked W' X' B' p' a'0 b' h' k' x') as chosen.
  assert (S_shift : wk_ty 1 (eqq W X a b h k) = eqq (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k)).
  { unfold wk_ty. now rewrite ren_ty_as_sub, subst_eqq, <- !wk_as_sub. }
  split; [|rewrite S_shift; exact chosen].
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as D_t.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as d_t.
  assert (S_t : derivable Sigma (j_ty Gamma (eqq W X a b h k))).
  { pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ht)) as H_t.
    change (derivable Sigma (j_ty Gamma (eqT (eqm W X a b) h k))).
    exact (EqualityTelescopeFormation.equality_type_formation_at_last_gap _ _ _ _ _ H_t ht kt). }
  exact (unary_post_body_typed W X (pull X X B p p) (diagonal X B p) [(Eq,a,b);(Eq,h,k)]
    Sigma Gamma checked ltac:(repeat constructor) ltac:(discriminate) Wt Xt D_t d_t S_t).
Qed.

Theorem diagonal_compared_pair_native_body_typed :
  derivable Sigma (j_tm (A :: Gamma) M (wk_ty 1 A)).
Proof.
  destruct diagonal_compared_pair_native_components_typed as [F_t G_t].
  rewrite diagonal_compared_pair_native_body_composition.
  exact (compose_open_terms_typed Sigma Gamma A (eqq W X a b h k) A _ _ checked F_t G_t).
Qed.

Theorem diagonal_compared_pair_open_formed :
  derivable Sigma (j_ty (A :: Gamma) C) /\
  derivable Sigma (j_ty (C :: A :: Gamma) R).
Proof.
  pose proof (reflexivity_context_extend _ _ _ At) as E.
  destruct (shifted_parameters [A] 1 eq_refl E)
    as (W' & X' & B' & p' & a'0 & b' & h' & k' & e0' & r0').
  pose proof (variable_derivable Sigma (A :: Gamma) 0 A E eq_refl) as x'.
  rewrite shifted_A in x'.
  destruct (diagonal_compared_seeded_fields_typed (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0) (wk 1 e0) (wk 1 r0) Sigma (A :: Gamma)
    checked W' X' B' p' a'0 b' h' k' x' e0' r0') as [Ct base_t].
  split; [exact Ct|].
  unfold R, diagonal_compared_pair_open_over.
  assert (body : diagonal_compared_over (wk 2 B) (wk 2 p) (sub_hom (shift 1) H) (wk 1 base) (var 0) =
    diagonal_compared_over (wk 1 (wk 1 B)) (wk 1 (wk 1 p)) (sub_hom (shift 1) H) (wk 1 base) (var 0)).
  { now rewrite !wk_add. }
  rewrite body.
  apply (diagonal_compared_over_formed Sigma (A :: Gamma) (wk 1 W) (wk 1 X)
    (wk 1 B) (wk 1 p) (faces H) base checked); try assumption.
  - repeat constructor.
  - discriminate.
Qed.

Theorem diagonal_compared_pair_open_inhabited :
  exists eta, derivable Sigma (j_tm (frame ++ Gamma) eta diagonal_compared_pair_open_output).
Proof.
  destruct diagonal_compared_pair_open_formed as [Ct Rt].
  pose proof (reflexivity_context_extend _ _ _ Rt) as formed.
  change (derivable Sigma (j_ctx (frame ++ Gamma))) in formed.
  destruct (shifted_parameters frame 3 eq_refl formed)
    as (W' & X' & B' & p' & a'0 & b' & h' & k' & e0' & r0').
  pose proof (variable_derivable Sigma (frame ++ Gamma) 2 A formed eq_refl) as lambda'.
  pose proof (variable_derivable Sigma (frame ++ Gamma) 1 C formed eq_refl) as e'.
  pose proof (variable_derivable Sigma (frame ++ Gamma) 0 R formed eq_refl) as r'.
  rewrite shifted_A in lambda'.
  unfold C, diagonal_compared_pair_open_first, H, wk_ty in e'.
  rewrite !ren_ty_as_sub, <- ty_of_substitution, diagonal_compared_seeded_hom_substitution, <- !wk_as_sub in e'.
  rewrite !wk_add in e'.
  unfold R, diagonal_compared_pair_open_over, wk_ty in r'.
  rewrite ren_ty_as_sub, diagonal_compared_over_substitution in r' by discriminate.
  fold shift in r'.
  assert (shift_hom : sub_hom (fun i => var (1+i)) (sub_hom (shift 1) H) = sub_hom (shift 2) H).
  { apply RelativeOnePairSubstitution.sub_hom_comp. intros i. reflexivity. }
  rewrite shift_hom in r'.
  unfold H, base in r'.
  rewrite diagonal_compared_seeded_hom_substitution in r'.
  assert (base_shift : sub (fun i => var (1+i)) (wk 1 base) = sub (shift 2) base).
  { unfold shift. rewrite <- wk_as_sub, wk_add, wk_as_sub. reflexivity. }
  fold base in r'. rewrite base_shift in r'. unfold base in r'. rewrite diagonal_compared_seeded_base_substitution in r'.
  unfold shift in r'. rewrite <- !wk_as_sub, !wk_add in r'.
  assert (M_at : sub (shift 2) M = DiagonalComparedPairReflection.native
    (wk 3 W) (wk 3 X) (wk 3 B) (wk 3 p) (wk 3 a) (wk 3 b) (wk 3 h) (wk 3 k) (var 2)).
  { unfold M, diagonal_compared_pair_native_body.
    change (sub (shift 2) (term ?post)) with (term (sub_cel (shift 2) post)).
    rewrite post_unary_eq_comparison_substitution.
    rewrite diagonal_projected_comparison_substitution, pull_substitution, diagonal_substitution.
    unfold shift. rewrite <- !wk_as_sub, !wk_add. reflexivity. }
  destruct (diagonal_compared_pair_reflects (wk 3 W) (wk 3 X) (wk 3 B) (wk 3 p) (wk 3 a) (wk 3 b)
    (wk 3 h) (wk 3 k) (var 2) (wk 3 e0) (wk 3 r0) (var 1) (var 0) Sigma (frame ++ Gamma)
    checked W' X' B' p' a'0 b' h' k' lambda' e0' r0' e' r') as [eta eta_t].
  exists eta. unfold diagonal_compared_pair_open_output, diagonal_compared_pair_output_at_point.
  unfold wk_ty at 1. rewrite ren_ty_as_sub, subst_eqT.
  change (derivable Sigma (j_tm (frame ++ Gamma) eta
    (eqT (sub_ty (shift 2) (wk_ty 1 A)) (var 2) (sub (shift 2) M)))).
  replace (sub_ty (shift 2) (wk_ty 1 A)) with (wk_ty 3 A).
  - now rewrite M_at, shifted_A.
  - unfold shift at 1. rewrite <- (ren_ty_as_sub (Nat.add 2)).
    change (wk_ty 3 A = wk_ty 2 (wk_ty 1 A)).
    now rewrite wk_ty_plus.
Qed.
End Typing.
End Open.
