(* Precomposition preserves the native directed identity on a map. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import CoherenceSound CompleteSubstitution ContractionReflexivityTyping
  GroupoidEvaluation NamedTermSubstitution PasteSubstitution PlanarPostcompositionTyping Presupposition
  RunSound SubstitutionJudgment TermFormation VerticalGroupoidDatum.
Import ListNotations.
Local Notation v := var.


Definition unary_prefixed_identity g W U X q f :=
  term (pre W q (idc (Cel (Hom (Some ([U],X)) g []) f))).

Definition unary_prefixed_identity_type g W U X q f :=
  let a := thenm W U X q f in
  let I := idt (Hom (Some ([W],X)) g []) a in
  cell Eq g (cell To g (maps [W] X) a a) (unary_prefixed_identity g W U X q f) I.

Local Definition identity_context :=
  [maps [v 2] (v 1); maps [v 2] (v 1); star;star;star].

Local Definition identity_template g := unary_prefixed_identity_type g (v 4) (v 3) (v 2) (v 1) (v 0).

Definition unary_prefixed_identity_comparison g W U X q f :=
  coh identity_context (identity_template g) [f;q;X;U;W].

Local Lemma identity_frame_empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma identity_template_formed g :
  g <= 1 -> derivable [] (j_ty identity_context (identity_template g)).
Proof.
  intros gap. apply (run_sound [] 32 [] _ identity_frame_empty).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Local Lemma identity_template_coherent g :
  g <= 1 -> coherent identity_context (identity_template g).
Proof.
  intros gap. apply (coherent_b_sound 40).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Theorem unary_prefixed_identity_comparison_typed Sigma Gamma g W U X q f :
  g <= 1 ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma q (maps [W] U)) ->
  derivable Sigma (j_tm Gamma f (maps [U] X)) ->
  derivable Sigma (j_tm Gamma (unary_prefixed_identity_comparison g W U X q f)
    (unary_prefixed_identity_type g W U X q f)).
Proof.
  intros gap Wt Ut Xt qt ft.
  set (args := [f;q;X;U;W]).
  assert (shape : (identity_template g)[^ args] = unary_prefixed_identity_type g W U X q f).
  { destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
  rewrite <- shape. unfold unary_prefixed_identity_comparison.
  apply reflexivity_apply_coherence.
  - change Sigma with ([]++Sigma). apply derivable_registry_extension.
    now apply identity_template_formed.
  - now apply identity_template_coherent.
  - apply substitution_iff. split.
    + change Sigma with ([]++Sigma). apply derivable_registry_extension.
      exact (SubstitutionJudgment.type_context _ _ _ (identity_template_formed g gap)).
    + repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
