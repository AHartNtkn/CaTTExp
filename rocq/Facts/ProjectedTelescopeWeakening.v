(* Weaken the dependent projected telescope along an ambient extension. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import RenamingInduction RenamingSound RenamingSubstitution RenamingSyntax
  SignatureContextSubstitution SourceSubstitution TypedRenaming.
Import ListNotations.

Section Rename.
Context (Sigma : list opaque) (Gamma frame : list ty).
Local Definition n := length frame.
Local Definition shift i := var (n+i).
Local Definition weakTy k T := sub_ty (up_sub k shift) T.
Local Definition weakTm k t := sub (up_sub k shift) t.
Context (checked : definitions_ok Sigma) (formed : derivable Sigma (j_ctx (frame ++ Gamma))).

Lemma weaken_projected_point A :
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty (frame ++ Gamma) (sub_ty shift A)).
Proof.
  intro At.
  pose proof (derivable_renaming_aligned Sigma checked _ At Gamma (frame ++ Gamma) [] (Nat.add n)
    eq_refl (typed_renaming_weaken Sigma Gamma frame formed)) as typed.
  unfold ren_prefix in typed. cbn [sub_ctx length app] in typed.
  rewrite ren_ty_as_sub in typed.
  rewrite <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 0 (Nat.add n))) in typed.
  now rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)) in typed.
Qed.

Lemma weaken_projected_first A C :
  derivable Sigma (j_ty (A :: Gamma) C) ->
  derivable Sigma (j_ty (sub_ty shift A :: frame ++ Gamma) (weakTy 1 C)).
Proof.
  intro Ct.
  pose proof (derivable_renaming_aligned Sigma checked _ Ct Gamma (frame ++ Gamma) [A] (Nat.add n)
    eq_refl (typed_renaming_weaken Sigma Gamma frame formed)) as typed.
  unfold ren_prefix in typed. cbn [sub_ctx length app] in typed.
  rewrite ren_ty_as_sub in typed.
  rewrite <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 1 (Nat.add n))) in typed.
  now rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)) in typed.
Qed.

Lemma weaken_projected_over A C R :
  derivable Sigma (j_ty (C :: A :: Gamma) R) ->
  derivable Sigma (j_ty (weakTy 1 C :: sub_ty shift A :: frame ++ Gamma) (weakTy 2 R)).
Proof.
  intro Rt.
  pose proof (derivable_renaming_aligned Sigma checked _ Rt Gamma (frame ++ Gamma) [C;A] (Nat.add n)
    eq_refl (typed_renaming_weaken Sigma Gamma frame formed)) as typed.
  unfold ren_prefix in typed. cbn [sub_ctx length app] in typed.
  rewrite ren_ty_as_sub in typed.
  rewrite <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 2 (Nat.add n))) in typed.
  now rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)) in typed.
Qed.

Lemma weaken_projected_body A t T :
  derivable Sigma (j_tm (A :: Gamma) t T) ->
  derivable Sigma (j_tm (sub_ty shift A :: frame ++ Gamma) (weakTm 1 t) (weakTy 1 T)).
Proof.
  intro typed0.
  pose proof (derivable_renaming_aligned Sigma checked _ typed0 Gamma (frame ++ Gamma) [A] (Nat.add n)
    eq_refl (typed_renaming_weaken Sigma Gamma frame formed)) as typed.
  unfold ren_prefix in typed. cbn [sub_ctx length app] in typed.
  assert (body_rename : forall t, ren (up_ren 1 (Nat.add n)) t = weakTm 1 t).
  { intro t'. unfold weakTm,shift. rewrite ren_tm_as_sub.
    apply SourceSubstitution.sub_agree. intro i. symmetry. apply up_sub_ren_as_sub. }
  rewrite body_rename, ren_ty_as_sub in typed.
  rewrite <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 1 (Nat.add n))) in typed.
  now rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)) in typed.
Qed.
Lemma weaken_projected_pair_body A C R t T :
  derivable Sigma (j_tm (R :: C :: A :: Gamma) t T) ->
  derivable Sigma (j_tm (weakTy 2 R :: weakTy 1 C :: sub_ty shift A :: frame ++ Gamma)
    (weakTm 3 t) (weakTy 3 T)).
Proof.
  intro typed0.
  pose proof (derivable_renaming_aligned Sigma checked _ typed0 Gamma (frame ++ Gamma)
    [R;C;A] (Nat.add n) eq_refl (typed_renaming_weaken Sigma Gamma frame formed)) as typed.
  unfold ren_prefix in typed. cbn [sub_ctx length app] in typed.
  assert (body_rename : forall t, ren (up_ren 3 (Nat.add n)) t = weakTm 3 t).
  { intro t'. unfold weakTm,shift. rewrite ren_tm_as_sub.
    apply SourceSubstitution.sub_agree. intro i. symmetry. apply up_sub_ren_as_sub. }
  rewrite body_rename, !ren_ty_as_sub in typed.
  rewrite <- !(sub_ty_ext _ _ _ (up_sub_ren_as_sub _ (Nat.add n))) in typed.
  now rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)) in typed.
Qed.
End Rename.
