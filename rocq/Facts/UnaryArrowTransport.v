(* Moving a directed unary cell along equalities of its two boundary maps. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Definition unary_arrow g W X a b := cell To g (maps [W] X) a b.
Definition unary_arrow_eq g W X a b r s := eqT (unary_arrow g W X a b) r s.

Local Definition move_parameters g :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 2); eqm (v 0) (v 1) (v 5) (v 3);
   unary_arrow g (v 0) (v 1) (v 2) (v 3)].

Definition move_unary_arrow g W X a b A B l r z :=
  gencoh (move_parameters g) (unary_arrow g (v 0) (v 1) (v 4) (v 5)) [W; X; a; b; A; B; l; r; z].

Lemma move_unary_arrow_substitution f g W X a b A B l r z :
  sub f (move_unary_arrow g W X a b A B l r z) =
  move_unary_arrow g (sub f W) (sub f X) (sub f a) (sub f b) (sub f A) (sub f B) (sub f l) (sub f r) (sub f z).
Proof. reflexivity. Qed.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Definition reverse_map_equality T X a b e :=
  gencoh [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3)]
    (eqm (v 0) (v 1) (v 3) (v 2)) [T; X; a; b; e].

Lemma reverse_map_equality_substitution f T X a b e :
  sub f (reverse_map_equality T X a b e) =
  reverse_map_equality (sub f T) (sub f X) (sub f a) (sub f b) (sub f e).
Proof. reflexivity. Qed.

Lemma reverse_map_equality_typed Σ Γ T X a b e :
  derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT T X)) -> derivable Σ (j_tm Γ b (mapT T X)) ->
  derivable Σ (j_tm Γ e (eqm T X a b)) ->
  derivable Σ (j_tm Γ (reverse_map_equality T X a b e) (eqm T X b a)).
Proof.
  intros T_typed X_typed a_typed b_typed e_typed.
  set (D := [eqm (v 3) (v 2) (v 1) (v 0); mapT (v 2) (v 1); mapT (v 1) (v 0); star; star]).
  set (C := eqm (v 4) (v 3) (v 1) (v 2)). set (s := [e; b; a; X; T]).
  change (derivable Σ (j_tm Γ (coh D C s) (C[^ s]))).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 15 [] _ empty_context). vm_compute. reflexivity. }
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 10). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ T_typed).
Qed.

Theorem move_unary_arrow_typed Σ Γ g W X a b A B l r z :
  g <= 1 -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ z (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ (move_unary_arrow g W X a b A B l r z) (unary_arrow g W X A B)).
Proof.
  intros gap W_typed X_typed a_typed b_typed A_typed B_typed l_typed r_typed z_typed.
  set (D := tel_ctx (move_parameters g)). set (C := unary_arrow g (v 8) (v 7) (v 4) (v 3)).
  set (s := [z; r; l; B; A; b; a; X; W]).
  change (derivable Σ (j_tm Γ (coh D C s) (C[^ s]))).
  assert (template : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 18 [] _ empty_context).
    destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia]. }
  apply reflexivity_apply_coherence; [exact template| |].
  - apply (coherent_b_sound 16). destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
  - apply substitution_iff. split; [exact (type_context _ _ _ template)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
Qed.
