(* Restrict the two pieces of invertibility data along a unary map. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping FibrationCommaTyping
  NamedTermSubstitution Presupposition ResidualFormation RunSound SimultaneousWhiskArguments
  SimultaneousWhiskTyping Substitution SubstitutionJudgment TermFormation WhiskSubstitution.
Import ListNotations.

Local Definition unary_hom g W X := Hom (Some ([W], X)) g [].
Local Definition under (kind : kind) g W V X k a b e :=
  term (pre W k (Cel (with_face (unary_hom g V X) kind a b) e)).
Local Definition unary_inverse_type g W X a b e phi :=
  cell Eq g (cell To g (maps [W] X) a b) (arrow_of (unary_hom g W X) a b e) phi.

Local Lemma pre_unary_typed Σ Γ kind g W V X k a b e :
  definitions_ok Σ -> g <= 1 ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ k (maps [W] V)) ->
  derivable Σ (j_tm Γ a (maps [V] X)) -> derivable Σ (j_tm Γ b (maps [V] X)) ->
  derivable Σ (j_tm Γ e (cell kind g (maps [V] X) a b)) ->
  derivable Σ (j_tm Γ (under kind g W V X k a b e)
    (cell kind g (maps [W] X) (thenm W V X k a) (thenm W V X k b))).
Proof.
  intros checked gap W_typed V_typed X_typed k_typed a_typed b_typed e_typed.
  assert (formed : derivable Σ (j_ty Γ (cell kind g (maps [V] X) a b))).
  { apply reflexivity_cell_formation; [|exact a_typed|exact b_typed|exact (conj (fun _ => I) gap)].
    apply maps_formation_iff. split; [exact (term_context _ _ _ _ V_typed)|].
    split; [exact X_typed|now constructor]. }
  assert (plugs : typed_input_plugs Σ Γ [V] [Some ([W], k)]).
  { apply typed_plugs_insert; [now constructor|exact k_typed|constructor]. }
  pose proof (Logic.proj2 (simultaneous_whisk_typed Σ Γ [V] X g [(kind, a, b)] [Some ([W], k)] e
    checked gap plugs formed e_typed)) as typed.
  destruct g as [|[|g]]; [exact typed|exact typed|lia].
Qed.

Local Lemma under_substitution f kind g W V X k a b e :
  sub f (under kind g W V X k a b e) =
  under kind g (sub f W) (sub f V) (sub f X) (sub f k) (sub f a) (sub f b) (sub f e).
Proof.
  unfold under, pre.
  change (term (sub_cel f (whisk [Some ([W], k)] None (Cel (with_face (unary_hom g V X) kind a b) e))) =
    term (whisk [Some ([sub f W], sub f k)] None
      (Cel (with_face (unary_hom g (sub f V) (sub f X)) kind (sub f a) (sub f b)) (sub f e)))).
  now rewrite whisk_no_post_substitution by discriminate.
Qed.

Local Definition restriction_type g W V X k a b e phi :=
  unary_inverse_type g W X (thenm W V X k a) (thenm W V X k b)
    (under Eq g W V X k a b e) (under To g W V X k a b phi).

Local Lemma restriction_type_substitution f g W V X k a b e phi :
  sub_ty f (restriction_type g W V X k a b e phi) =
  restriction_type g (sub f W) (sub f V) (sub f X) (sub f k) (sub f a) (sub f b) (sub f e) (sub f phi).
Proof.
  unfold restriction_type, unary_inverse_type. cbn [sub_ty tr_ty]. fold sub.
  rewrite subst_arrow_of, !PasteSubstitution.subst_thenm, !under_substitution. reflexivity.
Qed.

Local Abbreviation v := var.
Local Definition restriction_parameters g :=
  [star; star; star; maps [v 0] (v 1); maps [v 1] (v 2); maps [v 1] (v 2);
   cell Eq g (maps [v 1] (v 2)) (v 4) (v 5); cell To g (maps [v 1] (v 2)) (v 4) (v 5);
   unary_inverse_type g (v 1) (v 2) (v 4) (v 5) (v 6) (v 7)].

Definition restrict_unary_inverse g W V X k a b e phi comparison :=
  gencoh (restriction_parameters g) (restriction_type g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W; V; X; k; a; b; e; phi; comparison].

Local Definition restriction_domain g := tel_ctx (restriction_parameters g).
Local Definition restriction_codomain g := restriction_type g (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1).

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma restriction_template_formed Σ g :
  g <= 1 -> derivable Σ (j_ty (restriction_domain g) (restriction_codomain g)).
Proof.
  intro gap. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 28 [] _ empty_context).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Local Lemma restriction_template_coherent g :
  g <= 1 -> coherent (restriction_domain g) (restriction_codomain g).
Proof.
  intro gap. apply (coherent_b_sound 16).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Theorem restrict_unary_inverse_typed Σ Γ g W V X k a b e phi comparison :
  definitions_ok Σ -> g <= 1 ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ k (maps [W] V)) ->
  derivable Σ (j_tm Γ a (maps [V] X)) -> derivable Σ (j_tm Γ b (maps [V] X)) ->
  derivable Σ (j_tm Γ e (cell Eq g (maps [V] X) a b)) ->
  derivable Σ (j_tm Γ phi (cell To g (maps [V] X) a b)) ->
  derivable Σ (j_tm Γ comparison (unary_inverse_type g V X a b e phi)) ->
  derivable Σ (j_tm Γ (under Eq g W V X k a b e)
    (cell Eq g (maps [W] X) (thenm W V X k a) (thenm W V X k b))) /\
  derivable Σ (j_tm Γ (restrict_unary_inverse g W V X k a b e phi comparison)
    (restriction_type g W V X k a b e phi)).
Proof.
  intros checked gap W_typed V_typed X_typed k_typed a_typed b_typed e_typed phi_typed comparison_typed.
  split.
  - exact (pre_unary_typed Σ Γ Eq g W V X k a b e checked gap W_typed V_typed X_typed k_typed a_typed b_typed e_typed).
  - set (args := [comparison; phi; e; b; a; k; X; V; W]).
    assert (lowered : lower_ty 9
      (restriction_type g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) = restriction_codomain g).
    { unfold lower_ty. rewrite ren_ty_as_sub, restriction_type_substitution. reflexivity. }
    unfold restrict_unary_inverse, gencoh. fold args (restriction_domain g).
    change (length (restriction_parameters g)) with 9. rewrite lowered.
    assert (instance : (restriction_codomain g)[^ args] = restriction_type g W V X k a b e phi).
    { unfold restriction_codomain. rewrite restriction_type_substitution. reflexivity. }
    rewrite <- instance. apply reflexivity_apply_coherence.
    + now apply restriction_template_formed.
    + now apply restriction_template_coherent.
    + apply substitution_iff. split.
      * exact (type_context _ _ _ (restriction_template_formed Σ g gap)).
      * repeat (apply arguments_ext_iff; split; [|assumption]).
        apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
Qed.

(* A universal groupoid datum restricts along the classifying map of the
   particular lax comma arrow. This comparison has the restricted endpoints. *)
Theorem specialize_groupoid_at_lax_comma Σ Γ v s E X p e comparison :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  let g := gap_at s in let T := comma v s E X p in let W := T 0 in
  let V := cell_object g 1 X in let a := fst (ends g 1 X 0) in let b := snd (ends g 1 X 0) in
  let x := thenm W E X (T 1) p in let y := T 2 in
  let args := match v with Cocart => [T 3; y; x; W] | Cart => [T 3; x; y; W] end in
  let k := lft (cell_sg g 1 X) args 0 in let phi := term (ev g 1 X) in
  derivable Σ (j_tm Γ e (fst (grpd g 1 X))) ->
  derivable Σ (j_tm Γ comparison (snd (grpd g 1 X) e)) ->
  derivable Σ (j_tm Γ (under Eq g W V X k a b e)
    (cell Eq g (maps [W] X) (thenm W V X k a) (thenm W V X k b))) /\
  derivable Σ (j_tm Γ (restrict_unary_inverse g W V X k a b e phi comparison)
    (restriction_type g W V X k a b e phi)).
Proof.
  intros checked E_typed X_typed p_typed g T W V a b x y args k phi e_typed comparison_typed.
  assert (gap : g <= 1) by (unfold g; destruct s; cbn; lia).
  destruct (lax_comma_generators_typed Σ Γ v s E X p checked E_typed X_typed p_typed)
    as (W_typed & _).
  destruct (unary_cell_generators_typed Σ Γ g X checked gap X_typed)
    as (V_typed & a_typed & b_typed & phi_typed).
  exact (restrict_unary_inverse_typed Σ Γ g W V X k _ _ e phi comparison checked gap W_typed V_typed
    X_typed (lax_comma_universal_cell_representative Σ Γ v s E X p checked E_typed X_typed p_typed)
    a_typed b_typed e_typed phi_typed comparison_typed).
Qed.
