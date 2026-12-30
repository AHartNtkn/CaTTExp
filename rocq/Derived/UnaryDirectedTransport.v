(* Moving a directed unary cell along equalities of its two boundary maps. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping
  PasteSubstitution Presupposition RunSound Substitution SubstitutionJudgment TermFormation.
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

Definition map_span W X c A a h d :=
  glue (mH W X) [c; A; a] [(0, 1, h); (0, 2, d)] 1 2.

Lemma map_span_substitution f W X c A a h d :
  sub f (map_span W X c A a h d) =
  map_span (sub f W) (sub f X) (sub f c) (sub f A) (sub f a) (sub f h) (sub f d).
Proof. unfold map_span. now rewrite subst_glue, subst_mH. Qed.

Local Definition left_unit_composite W X a := thenm W W X (id_ob W) a.
Local Definition identity_drop W X a c h :=
  glue (mH W X) [c; left_unit_composite W X a; a] [(0, 1, h); (1, 2, unit_l W X a)] 0 2.
Local Definition identity_whisk g W X a b r :=
  term (pre W (id_ob W) (Cel (view (unary_arrow g W X a b)) r)).

Local Definition move_point_parameters g :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); unary_arrow g (v 0) (v 1) (v 2) (v 3);
   mapT (v 0) (v 1); eqm (v 0) (v 1) (v 5) (left_unit_composite (v 0) (v 1) (v 2));
   eqm (v 0) (v 1) (v 5) (v 2);
   eqq (v 0) (v 1) (v 5) (v 2) (v 7) (identity_drop (v 0) (v 1) (v 2) (v 5) (v 6));
   mapT (v 0) (v 1); eqm (v 0) (v 1) (v 9) (left_unit_composite (v 0) (v 1) (v 3));
   eqm (v 0) (v 1) (v 9) (v 3);
   eqq (v 0) (v 1) (v 9) (v 3) (v 11) (identity_drop (v 0) (v 1) (v 3) (v 9) (v 10));
   unary_arrow g (v 0) (v 1) (left_unit_composite (v 0) (v 1) (v 2)) (left_unit_composite (v 0) (v 1) (v 3));
   unary_arrow_eq g (v 0) (v 1) (left_unit_composite (v 0) (v 1) (v 2)) (left_unit_composite (v 0) (v 1) (v 3))
     (v 13) (identity_whisk g (v 0) (v 1) (v 2) (v 3) (v 4))].

Definition move_point_type g W X a b r c1 h1 d1 c2 h2 d2 q :=
  let A := left_unit_composite W X a in let B := left_unit_composite W X b in
  unary_arrow_eq g W X A B q
    (move_unary_arrow g W X a b A B (map_span W X c1 A a h1 d1) (map_span W X c2 B b h2 d2) r).

Definition move_point g W X a b r c1 h1 d1 p1 c2 h2 d2 p2 q e :=
  gencoh (move_point_parameters g)
    (move_point_type g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 9) (v 10) (v 11) (v 13))
    [W; X; a; b; r; c1; h1; d1; p1; c2; h2; d2; p2; q; e].

Lemma move_point_substitution f g W X a b r c1 h1 d1 p1 c2 h2 d2 p2 q e :
  sub f (move_point g W X a b r c1 h1 d1 p1 c2 h2 d2 p2 q e) =
  move_point g (sub f W) (sub f X) (sub f a) (sub f b) (sub f r) (sub f c1) (sub f h1) (sub f d1)
    (sub f p1) (sub f c2) (sub f h2) (sub f d2) (sub f p2) (sub f q) (sub f e).
Proof. reflexivity. Qed.

Local Lemma move_point_type_substitution f g W X a b r c1 h1 d1 c2 h2 d2 q :
  sub_ty f (move_point_type g W X a b r c1 h1 d1 c2 h2 d2 q) =
  move_point_type g (sub f W) (sub f X) (sub f a) (sub f b) (sub f r) (sub f c1) (sub f h1) (sub f d1)
    (sub f c2) (sub f h2) (sub f d2) (sub f q).
Proof.
  unfold move_point_type, unary_arrow_eq. rewrite subst_eqT.
  rewrite move_unary_arrow_substitution, !map_span_substitution.
  unfold left_unit_composite, unary_arrow. cbn [sub_ty tr_ty]. fold sub.
  now rewrite !subst_thenm, !subst_identity.
Qed.

Local Definition point_domain g := tel_ctx (move_point_parameters g).
Local Definition point_codomain g := move_point_type g (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 5) (v 4) (v 3) (v 1).

Local Lemma move_point_coherent g : g <= 1 -> coherent (point_domain g) (point_codomain g).
Proof.
  intro gap. apply (coherent_b_sound 28).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Local Lemma move_point_template_formed Σ g : g <= 1 -> derivable Σ (j_ty (point_domain g) (point_codomain g)).
Proof.
  intro gap. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 35 [] _ empty_context).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Theorem move_point_typed Σ Γ g W X a b r c1 h1 d1 p1 c2 h2 d2 p2 q e :
  g <= 1 -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ r (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ c1 (mapT W X)) -> derivable Σ (j_tm Γ h1 (eqm W X c1 (left_unit_composite W X a))) ->
  derivable Σ (j_tm Γ d1 (eqm W X c1 a)) -> derivable Σ (j_tm Γ p1 (eqq W X c1 a d1 (identity_drop W X a c1 h1))) ->
  derivable Σ (j_tm Γ c2 (mapT W X)) -> derivable Σ (j_tm Γ h2 (eqm W X c2 (left_unit_composite W X b))) ->
  derivable Σ (j_tm Γ d2 (eqm W X c2 b)) -> derivable Σ (j_tm Γ p2 (eqq W X c2 b d2 (identity_drop W X b c2 h2))) ->
  derivable Σ (j_tm Γ q (unary_arrow g W X (left_unit_composite W X a) (left_unit_composite W X b))) ->
  derivable Σ (j_tm Γ e (unary_arrow_eq g W X (left_unit_composite W X a) (left_unit_composite W X b) q
    (identity_whisk g W X a b r))) ->
  derivable Σ (j_tm Γ (move_point g W X a b r c1 h1 d1 p1 c2 h2 d2 p2 q e)
    (move_point_type g W X a b r c1 h1 d1 c2 h2 d2 q)).
Proof.
  intros gap W_typed X_typed a_typed b_typed r_typed c1_typed h1_typed d1_typed p1_typed c2_typed h2_typed d2_typed p2_typed q_typed e_typed.
  set (args := [e; q; p2; d2; h2; c2; p1; d1; h1; c1; r; b; a; X; W]).
  assert (lowered : lower_ty 15 (move_point_type g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 9) (v 10) (v 11) (v 13)) = point_codomain g).
  { unfold lower_ty. rewrite ren_ty_as_sub, move_point_type_substitution. reflexivity. }
  unfold move_point, gencoh. fold args (point_domain g).
  change (length (move_point_parameters g)) with 15. rewrite lowered.
  assert (instance : (point_codomain g)[^ args] = move_point_type g W X a b r c1 h1 d1 c2 h2 d2 q).
  { unfold point_codomain. rewrite move_point_type_substitution. reflexivity. }
  rewrite <- instance. apply reflexivity_apply_coherence.
  - now apply move_point_template_formed.
  - now apply move_point_coherent.
  - apply substitution_iff. split; [exact (type_context _ _ _ (move_point_template_formed Σ g gap))|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
Qed.
