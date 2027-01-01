(* The normalized lift as an open term on the next equality level. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition ContractionReflexivityTyping ConstantResultRetractionPaths
  ConstantResultRetractionUnit EqualityPointElimination Presupposition RenamingInduction RenamingSound RenamingSubstitution RenamingSyntax ResultTypeFormation SignatureContextSubstitution SourceSubstitution TypedRenaming.
Import ListNotations.

Section Open.
Context (g : nat) (A0 B0 : ty) (a a' b b' F G eta x y : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition shift i := var (1+i).
Definition retract_comparison_open :=
  retract_comparison_lift g (wk_ty 1 A0) (wk_ty 1 B0) (wk 1 a) (wk 1 a') (wk 1 b) (wk 1 b')
    (sub (up_sub 1 shift) F) (sub (up_sub 1 shift) G) (sub (up_sub 1 shift) eta)
    (wk 1 x) (wk 1 y) (var 0).

Lemma retract_comparison_open_at q :
  retract_comparison_open[! [q]] = retract_comparison_lift g A0 B0 a a' b b' F G eta x y q.
Proof.
  unfold retract_comparison_open. rewrite retract_comparison_lift_substitution,
    !EqualityPointElimination.substitute_at_one_weakening, !(SourceSubstitution.subst_args_cancel_wk [q]).
  assert (drop : forall t, sub (up_sub 1 (at_ [q])) (sub (up_sub 1 shift) t) = t).
  { intro t. transitivity (sub (up_sub 1 var) t).
    - apply sub_tm_comp, up_sub_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [q] (var i)).
    - apply sub_tm_identity, up_sub_identity. intro i; reflexivity. }
  now rewrite !drop.
Qed.

End Open.

Lemma retract_comparison_open_substitution rho g A0 B0 a a' b b' F G eta x y :
  sub (up_sub 1 rho) (retract_comparison_open g A0 B0 a a' b b' F G eta x y) =
  retract_comparison_open g (sub_ty rho A0) (sub_ty rho B0) (sub rho a) (sub rho a') (sub rho b) (sub rho b')
    (sub (up_sub 1 rho) F) (sub (up_sub 1 rho) G) (sub (up_sub 1 rho) eta) (sub rho x) (sub rho y).
Proof.
  unfold retract_comparison_open.
  rewrite retract_comparison_lift_substitution, !subst_wk_ty, !sub_wk_ambient.
  assert (commute : forall t, sub (up_sub 1 (up_sub 1 rho)) (sub (up_sub 1 shift) t) =
    sub (up_sub 1 shift) (sub (up_sub 1 rho) t)).
  { intro t. transitivity (sub (fun i => sub (up_sub 1 shift) (up_sub 1 rho i)) t).
    - apply sub_tm_comp. intros [|i]; [reflexivity|].
      change (sub (up_sub 1 (up_sub 1 rho)) (up_sub 1 shift (1+i)) =
        sub (up_sub 1 shift) (up_sub 1 rho (1+i))).
      rewrite !up_sub_shift. unfold shift.
      change (up_sub 1 (up_sub 1 rho) (1+(1+i)) = sub (up_sub 1 (fun j => var (1+j))) (wk 1 (rho i))).
      rewrite !up_sub_shift, sub_wk_ambient, <- wk_as_sub. reflexivity.
    - symmetry. apply sub_tm_comp. reflexivity. }
  now rewrite !commute.
Qed.

Section Typing.
Context (g : nat) (A0 B0 : ty) (a a' b b' F G eta x y : tm).
Local Definition source := cell Eq g A0 a a'.
Local Definition target := cell Eq g B0 b b'.
Local Definition image t := F[! [t]].
Local Definition raw_path := cell Eq g source x y.
Local Definition posted_path := cell Eq g target (image x) (image y).
Local Definition rho i := var (1+i).
Local Definition body t := sub (up_sub 1 rho) t.

Theorem retract_comparison_open_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma source) ->
  derivable Sigma (j_ty Gamma target) ->
  derivable Sigma (j_tm (source :: Gamma) F (wk_ty 1 target)) ->
  derivable Sigma (j_tm (target :: Gamma) G (wk_ty 1 source)) ->
  derivable Sigma (j_tm (source :: Gamma) eta (eqT (wk_ty 1 source) (compose_open_terms G F) (var 0))) ->
  derivable Sigma (j_tm Gamma x source) ->
  derivable Sigma (j_tm Gamma y source) ->
  derivable Sigma (j_tm (posted_path :: Gamma) (retract_comparison_open g A0 B0 a a' b b' F G eta x y)
    (wk_ty 1 raw_path)).
Proof.
  intros checked At Bt Ft Gt et xt yt.
  pose proof (constant_body_instance Sigma Gamma source target F x checked Ft xt) as itx.
  pose proof (constant_body_instance Sigma Gamma source target F y checked Ft yt) as ity.
  assert (Qt : derivable Sigma (j_ty Gamma posted_path)).
  { unfold posted_path. apply reflexivity_cell_formation; try assumption.
    split; [discriminate|reflexivity]. }
  pose proof (reflexivity_context_extend _ _ _ Qt) as frame.
  pose proof (typed_renaming_weaken Sigma Gamma [posted_path] frame) as ambient_renaming.
  pose proof (fun t T derivable_t => weaken_typed_term_aligned Sigma Gamma [posted_path]
    t T checked frame derivable_t) as weak.
  pose proof (weak _ _ xt) as xt'. pose proof (weak _ _ yt) as yt'.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt')) as At'.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (weak _ _ itx))) as Bt'.
  pose proof (derivable_renaming_aligned Sigma checked _ Ft Gamma (posted_path :: Gamma) [source]
    (Nat.add 1) eq_refl ambient_renaming) as Ft'.
  pose proof (derivable_renaming_aligned Sigma checked _ Gt Gamma (posted_path :: Gamma) [target]
    (Nat.add 1) eq_refl ambient_renaming) as Gt'.
  pose proof (derivable_renaming_aligned Sigma checked _ et Gamma (posted_path :: Gamma) [source]
    (Nat.add 1) eq_refl ambient_renaming) as et'.
  unfold ren_prefix in Ft',Gt',et'. cbn [sub_ctx length app] in Ft',Gt',et'.
  assert (body_rename : forall t, ren (up_ren 1 (Nat.add 1)) t = body t).
  { intro t. unfold body,rho. rewrite ren_tm_as_sub.
    apply SourceSubstitution.sub_agree. intro i. symmetry. apply up_sub_ren_as_sub. }
  rewrite body_rename, !ren_ty_as_sub in Ft',Gt',et'.
  rewrite <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 1 (Nat.add 1))) in Ft'.
  rewrite <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 1 (Nat.add 1))) in Gt'.
  rewrite <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 1 (Nat.add 1))) in et'.
  rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)) in Ft'.
  rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)) in Gt'.
  rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)) in et'.
  rewrite subst_wk_ty in Ft'. rewrite subst_wk_ty in Gt'.
  rewrite subst_eqT,subst_wk_ty,compose_open_terms_substitution in et'.
  assert (widen : forall T, sub_ty rho T = wk_ty 1 T)
    by (intro T; unfold wk_ty,rho; now rewrite ren_ty_as_sub).
  fold rho body in Ft',Gt',et'. rewrite !widen in Ft',Gt',et'.
  pose proof (variable_derivable Sigma (posted_path :: Gamma) 0 posted_path frame eq_refl) as qt.
  change (derivable Sigma (j_tm (posted_path :: Gamma) (var 0) (wk_ty 1 posted_path))) in qt.
  assert (body_at : forall F t, (sub (up_sub 1 rho) F)[! [wk 1 t]] = wk 1 (F[! [t]])).
  { intros F0 t. rewrite (wk_as_sub 1 (F0[! [t]])). rewrite subst_instantiated_source. cbn [length sub_args map]. fold rho. unfold rho. now rewrite <- wk_as_sub. }
  assert (source_shape : wk_ty 1 source = cell Eq g (wk_ty 1 A0) (wk 1 a) (wk 1 a')).
  { unfold source,wk_ty. now rewrite !ren_ty_as_sub,!wk_as_sub. }
  assert (target_shape : wk_ty 1 target = cell Eq g (wk_ty 1 B0) (wk 1 b) (wk 1 b')).
  { unfold target,wk_ty. now rewrite !ren_ty_as_sub,!wk_as_sub. }
  assert (posted_shape : wk_ty 1 posted_path =
    cell Eq g (wk_ty 1 target) ((body F)[! [wk 1 x]]) ((body F)[! [wk 1 y]])).
  { unfold posted_path,body,image. rewrite !body_at. unfold wk_ty. now rewrite !ren_ty_as_sub,!wk_as_sub. }
  rewrite posted_shape in qt.
  change (derivable Sigma (j_ty (posted_path :: Gamma) (wk_ty 1 source))) in At'.
  change (derivable Sigma (j_ty (posted_path :: Gamma) (wk_ty 1 target))) in Bt'.
  change (derivable Sigma (j_tm (posted_path :: Gamma) (wk 1 x) (wk_ty 1 source))) in xt'.
  change (derivable Sigma (j_tm (posted_path :: Gamma) (wk 1 y) (wk_ty 1 source))) in yt'.
  repeat rewrite widen in Ft'. repeat rewrite widen in Gt'. repeat rewrite widen in et'.
  rewrite source_shape in At'.
  rewrite source_shape in Ft'.
  rewrite source_shape in Gt'.
  rewrite source_shape in et'.
  rewrite source_shape in xt'.
  rewrite source_shape in yt'.
  rewrite target_shape in Bt'.
  rewrite target_shape in Ft'.
  rewrite target_shape in Gt'.
  rewrite target_shape in qt.
  destruct (retract_comparison_lift_typed g (wk_ty 1 A0) (wk_ty 1 B0) (wk 1 a) (wk 1 a') (wk 1 b) (wk 1 b')
    (body F) (body G) (body eta) (wk 1 x) (wk 1 y) (var 0) Sigma (posted_path :: Gamma)
    checked At' Bt' Ft' Gt' et' xt' yt' qt) as [lift _].
  fold rho body in lift.
  unfold raw_path,wk_ty. rewrite !ren_ty_as_sub.
  change (derivable Sigma (j_tm (posted_path :: Gamma)
    (retract_comparison_open g A0 B0 a a' b b' F G eta x y)
    (cell Eq g (sub_ty rho source) (sub rho x) (sub rho y)))).
  rewrite widen,source_shape. unfold rho. rewrite <- !wk_as_sub.
  exact lift.
Qed.
End Typing.
