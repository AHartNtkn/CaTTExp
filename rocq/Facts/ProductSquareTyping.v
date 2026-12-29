(* Typing of the product square at the two free arrows. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowEndpointRules ArrowFormation ArrowFuel ArrowMapShape
  ArrowIntervalFormation Presupposition ProductSquareFormation ResidualFormation.
Import ListNotations.

Local Lemma product_square_first_reindex R S X m :
  at_arrow (the_I 1) (map_cel [R; I_; I_; S] X m) =
  at_arrow (the_I 1) (Cel (arr_hom [R] [I_; S] X []) m).
Proof. reflexivity. Qed.

Local Lemma product_square_first_hom R S X m :
  let c := Cel (arr_hom [R] [I_; S] X []) m in
  hom_of (at_arrow (the_I 1) c) =
  arr_hom [R] [S] X [(term (at_end (the_I 1) false c), term (at_end (the_I 1) true c))].
Proof.
  cbn zeta. rewrite at_arrow_hom.
  set (p := term (at_end (the_I 1) false _)).
  set (q := term (at_end (the_I 1) true _)).
  change (with_face (set_gap 1 (end_hom (the_I 1) false (arr_hom [R] [I_; S] X []))) To p q =
    arr_hom [R] [S] X [(p, q)]).
  pose proof (arrow_endpoint_map_shape [R] [I_; S] X false) as end_shape.
  change (end_hom (the_I 1) false (arr_hom [R] [I_; S] X []) = Hom (Some ([R; I_; S], X)) 0 []) in end_shape.
  now rewrite end_shape.
Qed.

Local Lemma product_arrow_formed_and_typed Σ Γ Xs Ys X bs m :
  definitions_ok Σ -> derivable Σ (j_ty Γ (ty_of (arr_hom Xs Ys X bs))) ->
  derivable Σ (j_tm Γ m (ty_of (arr_hom Xs Ys X bs))) ->
  let c := at_arrow (the_I (length Xs)) (Cel (arr_hom Xs Ys X bs) m) in
  derivable Σ (j_ty Γ (ty_of (hom_of c))) /\ derivable Σ (j_tm Γ (term c) (ty_of (hom_of c))).
Proof.
  intros checked formed typed. cbn zeta. split.
  - rewrite at_arrow_hom.
    apply arrow_tensor_formation; [exact checked|exact formed| |].
    + exact (Logic.proj2 (arrow_at_end_typed Σ Γ Xs Ys X bs m false checked formed typed)).
    + exact (Logic.proj2 (arrow_at_end_typed Σ Γ Xs Ys X bs m true checked formed typed)).
  - now apply arrow_at_arrow_typed.
Qed.

Theorem product_square_formed_and_typed Σ Γ A B X m :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps [A; B] X)) ->
  let q := square A B X m in
  derivable Σ (j_ty Γ (ty_of (hom_of q))) /\ derivable Σ (j_tm Γ (term q) (ty_of (hom_of q))).
Proof.
  intros checked A_typed B_typed X_typed m_typed. cbn zeta.
  pose proof (product_square_multimap_typed Σ Γ A B X m checked A_typed B_typed X_typed m_typed) as mm_typed.
  cbn zeta in mm_typed.
  unfold square.
  set (R := resid false I_ A) in *.
  set (S := resid true I_ B) in *.
  set (mm := whisk [Some ([R; I_], gen (res_sg false I_ A) 1);
    Some ([I_; S], gen (res_sg true I_ B) 1)] None (map_cel [A; B] X m)) in *.
  assert (formed : derivable Σ (j_ty Γ (ty_of (arr_hom [R] [I_; S] X [])))).
  { apply maps_formation_iff.
    pose proof (term_context Σ Γ A star A_typed) as ctx.
    destruct (ArrowIntervalFormation.free_arrow_typed Σ Γ ctx) as (I_typed & _).
    split; [exact ctx|]. split; [exact X_typed|].
    unfold R, S. repeat constructor; try exact I_typed; now apply residual_object_typed. }
  change mm with (map_cel [R; I_; I_; S] X (term mm)) at 1 2 3.
  rewrite product_square_first_reindex.
  destruct (product_arrow_formed_and_typed Σ Γ [R] [I_; S] X [] (term mm)
    checked formed mm_typed) as (first_formed & first_typed).
  cbn zeta in first_formed, first_typed.
  set (first := at_arrow (the_I 1) (Cel (arr_hom [R] [I_; S] X []) (term mm))) in *.
  change (derivable Σ (j_ty Γ (ty_of (hom_of first)))) in first_formed.
  change (derivable Σ (j_tm Γ (term first) (ty_of (hom_of first)))) in first_typed.
  pose proof (product_square_first_hom R S X (term mm)) as shape. cbn zeta in shape.
  fold first in shape.
  destruct first as [H t]. cbn [hom_of term] in shape. subst H.
  apply product_arrow_formed_and_typed.
  - exact checked.
  - exact first_formed.
  - exact first_typed.
Qed.
