(* The absolute n = -2 datum and its terminal inverse equation. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity EqualityPathTransport EqualityTelescopeFormation NullaryProductFormation Presupposition ProductProjectionTyping TermFormation
  PasteSubstitution PullbackFormation RenamingSyntax SourceSubstitution TerminalArrows.
Import ListNotations.

Definition absolute_contraction_type C := fst (trunc 1 0 C).
Definition absolute_contraction_equation C s := snd (trunc 1 0 C) s.

Lemma absolute_contraction_type_substitution rho C :
  sub_ty rho (absolute_contraction_type C) =
  absolute_contraction_type (sub rho C).
Proof. unfold absolute_contraction_type; cbn [trunc fst cell_object Nat.sub].
  reflexivity. Qed.

Lemma absolute_contraction_equation_substitution rho C s :
  sub_ty rho (absolute_contraction_equation C s) =
  absolute_contraction_equation (sub rho C) (sub rho s).
Proof.
  unfold absolute_contraction_equation; cbn [trunc snd cell_object Nat.sub].
  now rewrite subst_eqT, subst_thenm, subst_identity.
Qed.

Theorem absolute_contraction_equation_formed Sigma Gamma C s :
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma s (absolute_contraction_type C)) ->
  derivable Sigma (j_ty Gamma (absolute_contraction_equation C s)).
Proof.
  intros Ct st.
  change (derivable Sigma (j_ty Gamma
    (eqT (maps [C] C) (thenm C top C (bang C) s) (id_ob C)))).
  pose proof (term_context _ _ _ _ Ct) as context.
  pose proof (top_typed Sigma Gamma context) as Tt.
  apply equality_type_formation_at_last_gap.
  - apply NullaryProductFormation.form_maps; try assumption. now constructor.
  - apply thenm_typed; try assumption. now apply bang_typed.
  - now apply object_identity_typed.
Qed.

Definition terminal_equation W f g :=
  let A := maps [W] top in
  let f_to_bang := equality_path_rebase false 1 A f f (bang W)
    (reflT A f) (to_bang W f) in
  equality_path_rebase true 1 A f (bang W) g f_to_bang (to_bang W g).

Local Lemma terminal_equation_typed Sigma Gamma W f g :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma f (maps [W] top)) ->
  derivable Sigma (j_tm Gamma g (maps [W] top)) ->
  derivable Sigma (j_tm Gamma (terminal_equation W f g) (eqT (maps [W] top) f g)).
Proof.
  intros checked Wt ft gt.
  assert (At : derivable Sigma (j_ty Gamma (maps [W] top))).
  { pose proof (term_context _ _ _ _ Wt) as context.
    apply NullaryProductFormation.form_maps; [assumption|now apply top_typed|now constructor]. }
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 (maps [W] top)))).
  { eapply derive; [apply r_side|constructor]. cbn; lia. }
  pose proof (bang_typed _ _ _ Wt) as bt.
  assert (fr : derivable Sigma (j_tm Gamma (reflT (maps [W] top) f)
    (eqT (maps [W] top) f f))).
  { unfold reflT. apply (refl_at_typed Sigma Gamma 1 (maps [W] top) f f).
    exact (equality_type_formation_at_last_gap Sigma Gamma (maps [W] top) f f At ft ft). }
  unfold terminal_equation.
  eapply equality_path_rebase_typed; try eassumption.
  - eapply equality_path_rebase_typed; try eassumption. now apply to_bang_typed.
  - now apply to_bang_typed.
Qed.

Theorem absolute_contraction_terminal_equation Sigma Gamma C s :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma s (absolute_contraction_type C)) ->
  derivable Sigma (j_tm Gamma (terminal_equation top (thenm top C top s (bang C)) (id_ob top))
    (eqT (maps [top] top) (thenm top C top s (bang C)) (id_ob top))).
Proof.
  intros checked Ct st.
  pose proof (top_typed Sigma Gamma (term_context _ _ _ _ Ct)) as Tt.
  apply terminal_equation_typed; try assumption.
  - exact (thenm_typed Sigma Gamma top C top s (bang C) Tt Ct Tt st (bang_typed _ _ _ Ct)).
  - now apply object_identity_typed.
Qed.
