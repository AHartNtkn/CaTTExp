(* The reverse map of an object equality. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping
  Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters := [star;star;Inv1 (v 0) (v 1)].
Local Definition inverse_type X Y := mapT Y X.
Local Definition template := inverse_type (v 2) (v 1).
Definition inverse_object_arrow X Y c := coh (tel_ctx parameters) template [c;Y;X].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem inverse_object_arrow_typed Σ Γ X Y c :
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ c (Inv1 X Y)) ->
  derivable Σ (j_tm Γ (inverse_object_arrow X Y c) (mapT Y X)).
Proof.
  intros Xt Yt ct.
  assert (formed : derivable Σ (j_ty (tel_ctx parameters) template)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 20 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (inverse_object_arrow X Y c) (template[^ [c;Y;X]]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 16). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Xt).
Qed.

Local Definition triangle_parameters :=
  parameters ++ [mapT (v 0) (v 1); Inv2 (v 0) (v 1) (v 3) (v 2)].

Definition inverse_object_arrow_triangle_type (first : bool) X Y c f :=
  let g := inverse_object_arrow X Y c in
  if first then eqm X X (thenm X Y X f g) (id_ob X)
  else eqm Y Y (thenm Y X Y g f) (id_ob Y).

Local Definition triangle_template first := inverse_object_arrow_triangle_type first (v 4) (v 3) (v 2) (v 1).

Definition inverse_object_arrow_triangle first X Y c f d :=
  coh (tel_ctx triangle_parameters) (triangle_template first) [d;f;c;Y;X].

Theorem inverse_object_arrow_triangle_typed Σ Γ first X Y c f d :
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ c (Inv1 X Y)) ->
  derivable Σ (j_tm Γ f (mapT X Y)) -> derivable Σ (j_tm Γ d (Inv2 X Y f c)) ->
  derivable Σ (j_tm Γ (inverse_object_arrow_triangle first X Y c f d)
    (inverse_object_arrow_triangle_type first X Y c f)).
Proof.
  intros Xt Yt ct ft dt.
  assert (formed : derivable Σ (j_ty (tel_ctx triangle_parameters) (triangle_template first))).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 25 [] _ empty_context). destruct first; vm_compute; reflexivity. }
  replace (inverse_object_arrow_triangle_type first X Y c f) with ((triangle_template first)[^ [d;f;c;Y;X]])
    by (destruct first; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 19). destruct first; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Xt).
Qed.
