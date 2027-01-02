(* Type native postcomposition on a unary directed disk. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DirectedUnaryPostCoherence
  RenamingInduction RenamingSyntax SubstitutionJudgment ResultTypeFormation ReflexivityTemplate TermFormation RunSound TypedRenaming
  UnaryPostWhiskSyntax UnaryPostWhiskTyping.
Import ListNotations.

Local Lemma unary_post_directed_generic_type W X g fs :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  directed (unary_post_generic_type (Hom (Some ([W],X)) g fs)).
Proof.
  assert (weakened : forall A n, directed A -> directed (wk_ty n A)).
  { induction A; cbn [directed wk_ty ren_ty tr_ty]; intuition. }
  induction fs as [|[[k x] y] fs IH] using rev_ind; [exact (fun _ => I)|].
  intros all. apply Forall_app in all as [lower sole].
  pose proof (Forall_inv sole) as kind. cbn in kind. subst k.
  change (Hom (Some ([W],X)) g (fs ++ [(To,x,y)])) with
    (with_face (Hom (Some ([W],X)) g fs) To x y).
  rewrite unary_post_generic_type_snoc. split; [reflexivity|now apply weakened,IH].
Qed.

Local Lemma directed_unary_post_context_typed Sigma W X g fs :
  definitions_ok Sigma -> g <= 1 ->
  Forall (fun face : kind * tm * tm => fst (fst face) = To) fs ->
  derivable Sigma (j_ctx (unary_post_generic_context (Hom (Some ([W],X)) g fs))).
Proof.
  intros checked gap. induction fs as [|[[k x] y] fs IH] using rev_ind.
  - intros _. change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
    apply (run_sound [] 12 [] _ empty). vm_compute. reflexivity.
  - intros all. apply Forall_app in all as [lower sole].
    pose proof (Forall_inv sole) as kind. cbn in kind. subst k.
    set (H := Hom (Some ([W],X)) g fs).
    set (B := unary_post_generic_type H).
    set (D := tel_ctx (unary_post_generic_levels H)).
    pose proof (IH lower) as formed. clear IH.
    unfold unary_post_generic_context in formed. rewrite tel_ctx_app in formed.
    change (derivable Sigma (j_ctx (B :: D))) in formed.
    pose proof (variable_derivable Sigma (B :: D) 0 B formed eq_refl) as top.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked top)) as one.
    assert (pair : derivable Sigma (j_ctx (wk_ty 1 B :: B :: D))).
    { eapply derive; [apply r_ext|now constructor]. }
    pose proof (variable_derivable Sigma (wk_ty 1 B :: B :: D) 1 B pair eq_refl) as left.
    pose proof (variable_derivable Sigma (wk_ty 1 B :: B :: D) 0 (wk_ty 1 B) pair eq_refl) as right.
    rewrite wk_ty_plus in right.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked left)) as two.
    assert (side : side_holds (s_gap To g (wk_ty 2 B))).
    { unfold wk_ty. apply rename_gap. unfold B,H.
      split; [intros _; now apply unary_post_directed_generic_type|].
      destruct fs as [|[[flavor a] b] fs] using rev_ind.
      - exact gap.
      - change (Hom (Some ([W],X)) g (fs ++ [(flavor,a,b)])) with
          (with_face (Hom (Some ([W],X)) g fs) flavor a b).
        now rewrite unary_post_generic_type_snoc. }
    pose proof (reflexivity_cell_formation _ _ To g _ _ _ two left right side) as extension.
    change (Hom (Some ([W],X)) g (fs ++ [(To,x,y)])) with (with_face H To x y).
    pose proof (unary_post_generic_context_snoc W X g fs To x y) as layout.
    cbv zeta in layout. fold H B in layout. rewrite layout.
    unfold unary_post_generic_context. rewrite tel_ctx_app. fold B D.
    eapply derive; [apply r_ext|constructor; [exact extension|constructor]].
Qed.

Theorem directed_unary_postcomposition_typed Sigma Gamma W X B g fs p t :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = To) fs ->
  fs <> [] ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  let H := Hom (Some ([W],X)) g fs in
  derivable Sigma (j_tm Gamma t (ty_of H)) ->
  let c := postc (Cel H t) B p in
  derivable Sigma (j_tm Gamma (term c) (ty_of (hom_of c))).
Proof.
  intros checked kinds.
  apply (unary_postcomposition_typed_with Sigma Gamma To W X B g fs p t checked kinds).
  - intros F gap all. now apply directed_unary_post_context_typed.
  - intros F gap all positive. now apply directed_unary_post_coherent.
Qed.
