(* The inverse and comparison entries of the mixed product signature. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompositionSubstitution ConeSubstitution ContractionReflexivityTyping
  HigherArrowTyping NamedTermSubstitution ProductMixGeometry ProductSquareTyping RenamingSyntax.
Import ListNotations.

Definition product_mix_inverse_type A B X m :=
  let H := hom_of (square A B X m) in eq_ (upto 1 H) (src H 1) (tgt H 1).

Definition product_mix_comparison_type A B X m e :=
  let q := square A B X m in let H := hom_of q in
  eq_ H (arrow_of (upto 1 H) (src H 1) (tgt H 1) e) (term q).

Lemma product_mix_inverse_substitution f A B X m :
  sub_ty f (product_mix_inverse_type A B X m) =
  product_mix_inverse_type (sub f A) (sub f B) (sub f X) (sub f m).
Proof.
  unfold product_mix_inverse_type. cbn zeta.
  rewrite subst_eq_, subst_hom_upto.
  pose proof (f_equal hom_of (product_square_substitution f A B X m)) as same.
  change (sub_hom f (hom_of (square A B X m)) = hom_of (square (sub f A) (sub f B) (sub f X) (sub f m))) in same.
  rewrite <- same.
  destruct (product_square_hom_shape A B X m) as (a & b & s & t & shape).
  now rewrite shape.
Qed.

Lemma product_mix_comparison_substitution f A B X m e :
  sub_ty f (product_mix_comparison_type A B X m e) =
  product_mix_comparison_type (sub f A) (sub f B) (sub f X) (sub f m) (sub f e).
Proof.
  unfold product_mix_comparison_type. cbn zeta.
  rewrite subst_eq_, subst_arrow_of, subst_hom_upto.
  pose proof (f_equal hom_of (product_square_substitution f A B X m)) as same_hom.
  pose proof (f_equal term (product_square_substitution f A B X m)) as same_term.
  change (sub_hom f (hom_of (square A B X m)) = hom_of (square (sub f A) (sub f B) (sub f X) (sub f m))) in same_hom.
  change (sub f (term (square A B X m)) = term (square (sub f A) (sub f B) (sub f X) (sub f m))) in same_term.
  rewrite <- same_hom, <- same_term.
  destruct (product_square_hom_shape A B X m) as (a & b & s & t & shape).
  now rewrite shape.
Qed.

Lemma product_mix_inverse_formed Σ Γ A B X m :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps [A; B] X)) ->
  derivable Σ (j_ty Γ (product_mix_inverse_type A B X m)).
Proof.
  intros checked A_typed B_typed X_typed m_typed.
  destruct (product_square_formed_and_typed Σ Γ A B X m checked A_typed B_typed X_typed m_typed)
    as (formed & _).
  unfold product_mix_inverse_type. cbn zeta.
  destruct (product_square_hom_shape A B X m) as (a & b & s & t & shape).
  rewrite shape in formed |- *.
  set (T := cell To 1 (maps [resid false I_ A; resid true I_ B] X) a b).
  change (derivable Σ (j_ty Γ (cell To 1 T s t))) in formed.
  change (derivable Σ (j_ty Γ (cell Eq 1 T s t))).
  destruct (reflexivity_cell_premises Σ Γ To 1 T s t formed) as (base & src_typed & tgt_typed & _).
  apply reflexivity_cell_formation; try assumption. split; [discriminate|reflexivity].
Qed.

Lemma product_mix_comparison_formed Σ Γ A B X m e :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps [A; B] X)) ->
  derivable Σ (j_tm Γ e (product_mix_inverse_type A B X m)) ->
  derivable Σ (j_ty Γ (product_mix_comparison_type A B X m e)).
Proof.
  intros checked A_typed B_typed X_typed m_typed e_typed.
  destruct (product_square_formed_and_typed Σ Γ A B X m checked A_typed B_typed X_typed m_typed)
    as (formed & typed).
  unfold product_mix_inverse_type in e_typed. unfold product_mix_comparison_type. cbn zeta in *.
  destruct (product_square_hom_shape A B X m) as (a & b & s & t & shape).
  rewrite shape in formed, typed, e_typed |- *.
  set (T := cell To 1 (maps [resid false I_ A; resid true I_ B] X) a b).
  change (derivable Σ (j_ty Γ (cell To 1 T s t))) in formed.
  change (derivable Σ (j_tm Γ (term (square A B X m)) (cell To 1 T s t))) in typed.
  change (derivable Σ (j_tm Γ e (cell Eq 1 T s t))) in e_typed.
  change (derivable Σ (j_ty Γ
    (cell Eq 1 (cell To 1 T s t) (arrow_of (inverse_hom 1 T) s t e) (term (square A B X m))))).
  apply reflexivity_cell_formation; [exact formed| |exact typed|].
  - apply higher_arrow_typed; [discriminate|exact formed|exact e_typed].
  - split; [discriminate|reflexivity].
Qed.
