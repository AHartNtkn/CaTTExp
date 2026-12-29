(* Opaque unfolding in the object and higher-cell inverse rows. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingBuilders UnfoldingCell UnfoldingComposite UnfoldingHom.

Section Inverse.
Context (h : nat) (body : tm).
Local Abbreviation U := (unfold_tm h body).
Local Abbreviation T := (unfold_ty h body).
Local Abbreviation H' := (unfold_hom h body).
Local Abbreviation J' := (unfold_judgment h body).
Local Abbreviation Ctx := (unfold_ctx h body).

Local Definition inverse_triangle H x y t u :=
  eq_ (with_face H To x x)
    (term (seqc (Cel (with_face H To x y) t) (Cel (with_face H To y x) u)))
    (idt H x).

Local Lemma unfold_inverse_triangle H x y t u :
  T (inverse_triangle H x y t u) = inverse_triangle (H' H) (U x) (U y) (U t) (U u).
Proof.
  unfold inverse_triangle. rewrite unfold_eq, unfold_idt, unfold_with_face.
  pose proof (f_equal term (unfold_seqc h body (Cel (with_face H To x y) t)
    (Cel (with_face H To y x) u))) as composition.
  change (U (term (seqc (Cel (with_face H To x y) t) (Cel (with_face H To y x) u))) =
    term (seqc (Cel (H' (with_face H To x y)) (U t)) (Cel (H' (with_face H To y x)) (U u)))) in composition.
  rewrite !unfold_with_face in composition.
  now rewrite composition.
Qed.

Local Lemma unfold_higher_inverse_premises Γ g A x y t s s' l r :
  map J'
    [j_ty Γ (cell To g A x y); j_tm Γ t (cell To g A x y);
     j_tm Γ s (cell To g A y x); j_tm Γ s' (cell To g A y x);
     j_tm Γ l (inverse_triangle (inverse_hom g A) y x s t);
     j_tm Γ r (inverse_triangle (inverse_hom g A) x y t s')] =
    [j_ty (Ctx Γ) (cell To g (T A) (U x) (U y));
     j_tm (Ctx Γ) (U t) (cell To g (T A) (U x) (U y));
     j_tm (Ctx Γ) (U s) (cell To g (T A) (U y) (U x));
     j_tm (Ctx Γ) (U s') (cell To g (T A) (U y) (U x));
     j_tm (Ctx Γ) (U l) (inverse_triangle (inverse_hom g (T A)) (U y) (U x) (U s) (U t));
     j_tm (Ctx Γ) (U r) (inverse_triangle (inverse_hom g (T A)) (U x) (U y) (U t) (U s'))].
Proof. cbn [map unfold_judgment]. now rewrite !unfold_inverse_triangle, !unfold_inverse_hom. Qed.

Local Lemma unfold_higher_inverse_result g A x y t s s' l r :
  T (cell Eq g (cell To g A x y)
    (arrow_of (inverse_hom g A) x y (inv false g A x y t s s' l r)) t) =
  cell Eq g (cell To g (T A) (U x) (U y))
    (arrow_of (inverse_hom g (T A)) (U x) (U y)
      (inv false g (T A) (U x) (U y) (U t) (U s) (U s') (U l) (U r))) (U t).
Proof.
  change (cell Eq g (cell To g (T A) (U x) (U y))
    (U (arrow_of (inverse_hom g A) x y (inv false g A x y t s s' l r))) (U t) =
    cell Eq g (cell To g (T A) (U x) (U y))
      (arrow_of (inverse_hom g (T A)) (U x) (U y)
        (inv false g (T A) (U x) (U y) (U t) (U s) (U s') (U l) (U r))) (U t)).
  now rewrite unfold_arrow_of, unfold_inverse_hom.
Qed.

Local Definition higher_inverse_row Γ (b : bool) g A x y t s s' l r :=
  let H := inverse_hom g A in
  ([j_ty Γ (cell To g A x y); j_tm Γ t (cell To g A x y);
     j_tm Γ s (cell To g A y x); j_tm Γ s' (cell To g A y x);
     j_tm Γ l (inverse_triangle H y x s t); j_tm Γ r (inverse_triangle H x y t s')],
   if b then cell Eq g (cell To g A x y) (arrow_of H x y (inv false g A x y t s s' l r)) t
   else cell Eq g A x y).

Local Lemma inverse_row_is_higher Σ Γ b g A x y t s s' l r :
  A <> star -> rule_tm Σ Γ (inv b g A x y t s s' l r) =
    Some (higher_inverse_row Γ b g A x y t s s' l r).
Proof. destruct A; [contradiction|reflexivity|reflexivity]. Qed.

Local Lemma unfold_inverse_row_higher Σ Σ' Γ b g A x y t s s' l r B ps :
  A <> star -> rule_tm Σ Γ (inv b g A x y t s s' l r) = Some (ps, B) ->
  rule_tm Σ' (Ctx Γ) (U (inv b g A x y t s s' l r)) = Some (map J' ps, T B).
Proof.
  intros higher row. rewrite inverse_row_is_higher in row by exact higher.
  assert (translated : T A <> star) by (destruct A; [exact higher|discriminate|discriminate]).
  change (rule_tm Σ' (Ctx Γ) (inv b g (T A) (U x) (U y) (U t) (U s) (U s') (U l) (U r)) =
    Some (map J' ps, T B)).
  rewrite inverse_row_is_higher by exact translated.
  apply (f_equal (fun r => option_map (fun '(qs, C) => (map J' qs, T C)) r)) in row.
  cbn [option_map] in row. rewrite <- row. clear row translated higher. unfold higher_inverse_row.
  cbn [option_map]. apply (f_equal Some), (f_equal2 (@Datatypes.pair (list judgment) ty)).
  - symmetry. apply unfold_higher_inverse_premises.
  - destruct b; [symmetry; apply unfold_higher_inverse_result|reflexivity].
Qed.

Theorem unfold_inverse_row Σ Σ' Γ b g A x y t s s' l r B ps :
  rule_tm Σ Γ (inv b g A x y t s s' l r) = Some (ps, B) ->
  rule_tm Σ' (Ctx Γ) (U (inv b g A x y t s s' l r)) = Some (map J' ps, T B).
Proof.
  destruct A; try solve [apply (unfold_inverse_row_higher Σ Σ'); discriminate].
  intro row. change (rule_tm Σ' (Ctx Γ) (inv b g star (U x) (U y) (U t) (U s) (U s') (U l) (U r)) =
    Some (map J' ps, T B)).
  destruct b; cbn [rule_tm] in row |- *; injection row as <- <-.
  all: cbn [map unfold_judgment]; now rewrite !unfold_eqT, ?unfold_cong_T, !unfold_thenm, !unfold_id_ob.
Qed.
End Inverse.
