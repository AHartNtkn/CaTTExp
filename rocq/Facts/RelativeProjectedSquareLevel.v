(* Initial equality-spine level given by the exact diagonal square fields. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DiagonalComparedCubes DiagonalComparedFields
  DiagonalComparedPairOpen DisplaySignatureFields Presupposition RelativeOnePairTransport RelativeProjectedTowerJudgments RelativeProjectedTowerSyntax
  RelativeZeroFieldTransport RelativeZeroInnerTransport RelativeZeroOverTransport PostUnaryEqComparison PasteSubstitution PullbackFormation RenamingSound RenamingSyntax SourceSubstitution Substitution TypedRenaming UnaryPostCongruence UnaryPostWhiskSyntax UnaryPostWhiskTemplate RelativeOnePairSubstitution ResultTypeFormation.
Import ListNotations.

Section Square.
Context (W X B p a b h k e0 r0 : tm).
Local Definition W' := wk 1 W.
Local Definition X' := wk 1 X.
Local Definition B' := wk 1 B.
Local Definition p' := wk 1 p.
Local Definition a' := wk 1 a.
Local Definition b' := wk 1 b.
Local Definition h' := wk 1 h.
Local Definition k' := wk 1 k.
Local Definition e0' := wk 1 e0.
Local Definition r0' := wk 1 r0.
Local Definition lower_l := DiagonalComparedFields.l W' X' B' p' a' b' k'.
Local Definition lower_r := DiagonalComparedFields.r W' X' B' p' a' b' k'.
Local Definition source := DiagonalComparedFields.e W' X' B' p' a' b' h' k' (var 0) e0' r0'.
Local Definition target := DiagonalComparedFields.f W' X' B' p' a' b' k' e0' r0'.
Local Definition base := diagonal_compared_seeded_base W' X' B' p' a' b' h' k' (var 0) e0' r0'.
Local Definition native_pair := relative_one_posted_square_fields W' X' B' p' a' b' h' k' (var 0) e0' r0'.

Definition relative_projected_square_level :=
  {| relative_raw_hom := Hom (Some ([W],X)) 1 [(Eq,a,b);(Eq,h,k)];
     relative_open_faces := [(Eq,a',b');(Eq,lower_l,lower_r)];
     relative_open_source := source;
     relative_open_target := target;
     relative_open_base := base;
     relative_posted_first := fst native_pair;
     relative_posted_over := snd native_pair |}.

Lemma relative_projected_square_open_shape :
  relative_open_hom W X relative_projected_square_level = DiagonalComparedPairOpen.H W X B p a b h k e0 r0 /\
  relative_open_base relative_projected_square_level = DiagonalComparedPairOpen.base W X B p a b h k e0 r0.
Proof. split; reflexivity. Qed.
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition level := relative_projected_square_level.
Local Definition Raw := ty_of (relative_raw_hom level).
Local Definition A := RelativeProjectedTowerSyntax.A D d level.

Local Lemma square_posted_shape : A = DiagonalComparedCubes.A W X B p a b h k.
Proof. reflexivity. Qed.

Local Lemma native_open_shape :
  RelativeProjectedTowerJudgments.open_native D d level =
  term (post_unary_eq_comparison W' X'
    (pull X' X' B' p' p') a' b' h' k' (var 0) (diagonal X' B' p')).
Proof.
  cbv beta delta [RelativeProjectedTowerJudgments.open_native RelativeProjectedTowerSyntax.native level
    relative_projected_level_substitution RelativeProjectedTowerSyntax.H relative_projected_square_level].
  cbn [relative_raw_hom]. unfold sub_hom,RelativeProjectedTowerJudgments.raw_shift.
  cbn [base_of gap_of faces option_map sub_args map].
  rewrite <- !wk_as_sub.
  unfold D,d, W',X',B',p',a',b',h',k'.
  rewrite (wk_as_sub 1 (pull X X B p p)),(wk_as_sub 1 (diagonal X B p)).
  rewrite pull_substitution,diagonal_substitution, <- !wk_as_sub.
  reflexivity.
Qed.

Theorem relative_projected_square_level_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a
    (RelativeOnePairTransport.open_center W X B p a))) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a
    (RelativeOnePairTransport.open_center W X B p a) e0)) ->
  derivable Sigma (j_ty Gamma Raw) ->
  relative_projected_level_typed Sigma Gamma W X B p D d level.
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt e0t r0t raw_t.
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  pose proof (unary_post_body_typed W X D d [(Eq,a,b);(Eq,h,k)] Sigma Gamma checked
    ltac:(repeat constructor) ltac:(discriminate) Wt Xt Dt dt raw_t) as Ft.
  assert (At : derivable Sigma (j_ty Gamma A)).
  { exact (DisplaySignatureFields.strengthen_type_head Sigma Gamma Raw A checked
      (Logic.proj2 (term_presupposition _ _ _ _ checked Ft))). }
  pose proof At as posted_t. rewrite square_posted_shape in posted_t.
  destruct (diagonal_compared_pair_open_formed W X B p a b h k e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt posted_t e0t r0t) as [Ct Rt].
  pose proof (reflexivity_context_extend _ _ _ raw_t) as raw_frame.
  destruct (DiagonalComparedPairOpen.shifted_parameters W X B p a b h k e0 r0 Sigma Gamma checked
    Wt Xt Bt pt at' bt ht kt e0t r0t [Raw] 1 eq_refl raw_frame)
    as (Wt' & Xt' & Bt' & pt' & ta' & tb' & ht' & kt' & et' & rt').
  pose proof (variable_derivable Sigma (Raw :: Gamma) 0 Raw raw_frame eq_refl) as variable.
  change (derivable Sigma (j_tm (Raw :: Gamma) (var 0) (wk_ty 1 (eqq W X a b h k)))) in variable.
  unfold wk_ty in variable. rewrite ren_ty_as_sub,subst_eqq, <- !wk_as_sub in variable.
  pose proof (relative_one_posted_square_fields_typed W' X' B' p' a' b' h' k' (var 0) e0' r0'
    Sigma (Raw :: Gamma) checked Wt' Xt' Bt' pt' ta' tb' ht' kt' variable et' rt') as native_t.
  pose proof (variable_derivable Sigma (A :: Gamma) 0 A
    (reflexivity_context_extend _ _ _ At) eq_refl) as native_var.
  destruct (DiagonalComparedPairOpen.shifted_parameters W X B p a b h k e0 r0 Sigma Gamma checked
    Wt Xt Bt pt at' bt ht kt e0t r0t [A] 1 eq_refl (reflexivity_context_extend _ _ _ At))
    as (oW & oX & oB & op & oa & ob & oh & ok & oe & or0).
  change (derivable Sigma (j_tm (A :: Gamma) (var 0) (wk_ty 1 A))) in native_var.
  rewrite square_posted_shape, DiagonalComparedPairOpen.shifted_A in native_var.
  destruct (diagonal_compared_seeded_fields_typed W' X' B' p' a' b' h' k' (var 0) e0' r0'
    Sigma (A :: Gamma) checked oW oX oB op oa ob oh ok native_var oe or0) as [_ base_t].
  assert (open_H : relative_open_hom W X level = DiagonalComparedPairOpen.H W X B p a b h k e0 r0).
  { exact (Logic.proj1 relative_projected_square_open_shape). }
  assert (open_b : relative_open_base level = DiagonalComparedPairOpen.base W X B p a b h k e0 r0).
  { exact (Logic.proj2 relative_projected_square_open_shape). }
  constructor.
  - reflexivity.
  - repeat constructor.
  - discriminate.
  - exact raw_t.
  - exact At.
  - repeat constructor.
  - change (derivable Sigma (j_ty (A :: Gamma) (diagonal_compared_pair_open_first W X B p a b h k e0 r0))).
    now rewrite square_posted_shape.
  - exact base_t.
  - change (derivable Sigma (j_ty (diagonal_compared_pair_open_first W X B p a b h k e0 r0 :: A :: Gamma)
      (diagonal_compared_pair_open_over W X B p a b h k e0 r0))).
    now rewrite square_posted_shape.
  - set (z := RelativeProjectedTowerJudgments.open_native D d level).
    set (rho1 := fun i => match i with 0 => z | S j => var (1+j) end).
    change (derivable Sigma (j_tm (Raw :: Gamma) (fst native_pair)
      (sub_ty rho1 (ty_of (relative_open_hom W X level))))).
    rewrite open_H.
    unfold DiagonalComparedPairOpen.H.
    rewrite <- ty_of_substitution, diagonal_compared_seeded_hom_substitution.
    assert (keep : forall t, sub rho1 (wk 1 t) = wk 1 t).
    { intros t. rewrite wk_as_sub. apply sub_tm_comp. intro i. reflexivity. }
    rewrite !keep.
    change (derivable Sigma (j_tm (Raw :: Gamma) (fst native_pair)
      (ty_of (diagonal_compared_seeded_hom W' X' B' p' a' b' h' k' z e0' r0')))).
    unfold z. rewrite native_open_shape.
    unfold RelativeOnePairTransport.moved_hom in native_t.
    fold native_pair in native_t. destruct native_pair. exact (Logic.proj1 native_t).
  - set (z := RelativeProjectedTowerJudgments.open_native D d level).
    set (rho1 := fun i => match i with 0 => z | S j => var (1+j) end).
    set (rho2 := fun i => match i with 0 => fst native_pair | 1 => z | S (S j) => var (1+j) end).
    change (derivable Sigma (j_tm (Raw :: Gamma) (snd native_pair)
      (sub_ty rho2 (RelativeProjectedTowerSyntax.R W X B p level)))).
    unfold RelativeProjectedTowerSyntax.R.
    rewrite open_H,open_b.
    rewrite diagonal_compared_over_substitution by
      (unfold DiagonalComparedPairOpen.H,diagonal_compared_seeded_hom; discriminate).
    assert (drop : forall t, sub rho2 (wk 1 t) = sub rho1 t).
    { intro t. rewrite (wk_as_sub 1 t). apply sub_tm_comp. intros [|i]; reflexivity. }
    assert (keep : forall t, sub rho1 (wk 1 t) = wk 1 t).
    { intros t. rewrite wk_as_sub. apply sub_tm_comp. intro i. reflexivity. }
    replace (wk 2 B) with (wk 1 (wk 1 B)) by exact (wk_add 1 1 B).
    replace (wk 2 p) with (wk 1 (wk 1 p)) by exact (wk_add 1 1 p).
    rewrite !drop,!keep.
    rewrite (RelativeOnePairSubstitution.sub_hom_comp _ _ _ rho1).
    2: intros [|i]; reflexivity.
    unfold DiagonalComparedPairOpen.H,DiagonalComparedPairOpen.base.
    rewrite diagonal_compared_seeded_hom_substitution,diagonal_compared_seeded_base_substitution, !keep.
    change (derivable Sigma (j_tm (Raw :: Gamma) (snd native_pair)
      (diagonal_compared_over B' p' (diagonal_compared_seeded_hom W' X' B' p' a' b' h' k' z e0' r0')
        (diagonal_compared_seeded_base W' X' B' p' a' b' h' k' z e0' r0') (fst native_pair)))).
    unfold z. rewrite native_open_shape.
    unfold RelativeOnePairTransport.moved_over,RelativeOnePairTransport.moved_hom in native_t.
    fold native_pair in native_t. destruct native_pair. exact (Logic.proj2 native_t).
Qed.
End Square.
