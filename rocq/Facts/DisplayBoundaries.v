(* The displayed objects and endpoints of types, arrows and residuals. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Kernel Require Import Displays Judgments.
From CaTTExp.Facts Require Import Presupposition.

Lemma typed_display Σ Γ t A :
  derivable Σ (j_tm Γ t A) -> display_derivable Σ (show_tm Γ t).
Proof. intro typed. now exists A. Qed.

Lemma map_displays Σ Γ Xs Z :
  derivable Σ (j_ty Γ (maps Xs Z)) ->
  Forall (display_derivable Σ) (map (show_tm Γ) (Z :: Xs)).
Proof.
  inversion 1 as [J ps row premises]; subst. inversion row; subst.
  apply Forall_map. pose proof (Forall_inv_tail premises) as objects.
  rewrite Forall_map in objects.
  eapply Forall_impl; [|exact objects]. intros t typed. now apply (typed_display Σ Γ t star).
Qed.

Lemma cell_displays Σ Γ k g A t u :
  derivable Σ (j_ty Γ (cell k g A t u)) ->
  Forall (display_derivable Σ) [show_ty Γ A; show_tm Γ t; show_tm Γ u].
Proof.
  inversion 1 as [J ps row premises]; subst. inversion row; subst.
  rewrite !Forall_cons_iff in premises |- *. destruct premises as (base & left & right & _).
  exact (conj base (conj (typed_display Σ Γ t A left) (conj (typed_display Σ Γ u A right) (Forall_nil _)))).
Qed.

Local Lemma arrow_faces Σ Γ g A bs :
  derivable Σ (j_ty Γ (fold_left (fun B ab => cell To g B (fst ab) (snd ab)) bs A)) ->
  derivable Σ (j_ty Γ A) /\
  Forall (display_derivable Σ) (map (show_tm Γ) (flat_map (fun ab => [fst ab; snd ab]) bs)).
Proof.
  revert A. induction bs as [|[t u] bs IH]; intros A formed; [now split|].
  cbn [fold_left fst snd] in formed. apply IH in formed as [head tail].
  pose proof (cell_displays _ _ _ _ _ _ _ head) as checked.
  split; [exact (Forall_inv checked)|].
  constructor; [exact (Forall_inv (Forall_inv_tail checked))|].
  constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail checked)))|exact tail].
Qed.

Local Lemma arrow_type_fold g bs A :
  fold_left (fun B '(k, t, u) => cell k g B t u)
    (map (fun ab => (To, fst ab, snd ab)) bs) A =
  fold_left (fun B ab => cell To g B (fst ab) (snd ab)) bs A.
Proof.
  revert A. induction bs as [|[t u] bs IH]; intros A; [reflexivity|exact (IH _)].
Qed.

Local Lemma arrow_type_displays Σ Γ Xs Ys Z bs :
  derivable Σ (j_ty Γ (ty_of (arr_hom Xs Ys Z bs))) ->
  Forall (display_derivable Σ) (map (show_tm Γ) (Xs ++ Ys)) /\
  display_derivable Σ (show_tm Γ Z) /\
  Forall (display_derivable Σ) (map (show_tm Γ) (flat_map (fun ab => [fst ab; snd ab]) bs)).
Proof.
  unfold ty_of, arr_hom. cbn [faces gap_of base_ty base_of].
  rewrite arrow_type_fold. intros formed.
  apply arrow_faces in formed as [base faces].
  apply map_displays in base. rewrite Forall_map in base.
  apply Forall_cons_iff in base as [target inputs].
  rewrite Forall_app, Forall_cons_iff in inputs.
  split; [rewrite Forall_map, Forall_app; tauto|now split].
Qed.

Lemma checked_arrow_displays Σ Γ Xs Ys Z bs p q r :
  let H := arr_hom Xs Ys Z bs in let n := length Xs in
  Forall (derivable Σ)
    [j_ty Γ (ty_of H); j_tm Γ p (ty_of (arr_end n H false));
     j_tm Γ q (ty_of (arr_end n H true)); j_tm Γ r (ty_of (tens (the_I n) H p q))] ->
  Forall (display_derivable Σ) (arrow_displays Γ Xs Ys Z bs p q r).
Proof.
  cbn zeta. rewrite !Forall_cons_iff. intros (base & p_ok & q_ok & r_ok & _).
  apply arrow_type_displays in base as [inputs [output faces]].
  unfold arrow_displays. rewrite app_assoc, map_app, Forall_app, !map_cons, !Forall_cons_iff.
  repeat split; try assumption; eapply typed_display; eassumption.
Qed.

Lemma checked_residual_displays Σ Γ (lf : bool) X Z Ws t :
  let T := maps (if lf then X :: Ws else Ws ++ [X]) Z in
  Forall (derivable Σ) [j_ty Γ T; j_tm Γ t T] ->
  Forall (display_derivable Σ) (residual_displays Γ X Z Ws t).
Proof.
  cbn zeta. rewrite !Forall_cons_iff. intros [base [body _]].
  apply map_displays in base. rewrite Forall_map, Forall_cons_iff in base.
  destruct base as [target inputs].
  assert (parts : display_derivable Σ (show_tm Γ X) /\ Forall (fun t => display_derivable Σ (show_tm Γ t)) Ws).
  { destruct lf; [now apply Forall_cons_iff in inputs|].
    rewrite Forall_app, Forall_cons_iff in inputs. tauto. }
  unfold residual_displays. rewrite !map_cons, !Forall_cons_iff, Forall_map.
  destruct parts as [source rest]. repeat split; try assumption. eapply typed_display; eassumption.
Qed.
