(* A well-typed equality ladder over a well-typed bottom declaration. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping EqualityLadderContraction
  Presupposition RenamingInduction RenamingSyntax ResultTypeFormation TypedRenaming.
Import ListNotations.
Local Ltac extend := eapply derive; [apply r_ext|constructor; [eassumption|constructor]].

Theorem equality_ladder_formed Sigma Gamma n g A prefix :
  definitions_ok Sigma ->
  derivable Sigma (j_ty (prefix ++ Gamma) A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_ctx (equality_ladder_context n g A prefix ++ Gamma)).
Proof.
  intros checked base_type base_gap.
  induction n as [|n IH].
  - change (derivable Sigma (j_ctx (A :: prefix ++ Gamma))). extend.
  - destruct (equality_ladder_context_head n g A prefix) as [tail shape].
    rewrite shape in IH. cbn [app] in IH.
    set (T := equality_ladder_type n g A) in *.
    set (old := tail ++ Gamma).
    pose proof (variable_derivable Sigma (T :: old) 0 T IH eq_refl) as top.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked top)) as T_one.
    assert (pair : derivable Sigma (j_ctx (wk_ty 1 T :: T :: old))) by extend.
    pose proof (variable_derivable Sigma (wk_ty 1 T :: T :: old) 1 T pair eq_refl) as u_type.
    pose proof (variable_derivable Sigma (wk_ty 1 T :: T :: old) 0 (wk_ty 1 T) pair eq_refl) as v_type.
    rewrite wk_ty_plus in v_type.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked u_type)) as T_two.
    assert (gap : side_holds (s_gap Eq g (wk_ty 2 T))).
    { unfold wk_ty. apply rename_gap. unfold T.
      destruct n; [now apply derivable_side_holds in base_gap|].
      split; [discriminate|reflexivity]. }
    pose proof (reflexivity_cell_formation _ _ Eq g _ _ _ T_two u_type v_type gap) as front.
    cbn [equality_ladder_context]. rewrite shape. cbn [app]. fold T old.
    extend.
Qed.
