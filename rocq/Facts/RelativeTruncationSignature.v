(* Def 17, sheet §9: the relative truncation signature at n = −2.
   An inverse over the base carries a coherent pair of triangles. *)
From CaTTExp.Kernel Require Import Judgments Notions Scope.
From CaTTExp.Facts Require Import CompleteSubstitution PasteSubstitution Presupposition
  RelativeTruncation RunSound ScopeReflection SignatureContextSubstitution
  SignaturePlacedContextSubstitution SignatureProjectionTyping SourceSubstitution
  StructurePairSubstitution SubstitutionInduction SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

(* Paste (p ; s) ; p ≡ p ; (s ; p) ≡ p ; 1_B ≡ p ≡ 1_X ; p.
   The outer steps use the inverse of associativity and the inverse of the
   left unit law. This is the base value for e : p ; s ≡ 1_X. *)
Local Definition inverse_over_value X B p s q :=
  let one_B := id_ob B in
  let sp := thenm B X B s p in
  let chain := [comp3 X B X B p s p; thenm X B B p sp;
                thenm X B B p one_B; p; thenm X X B (id_ob X) p] in
  glue (H1 X B) chain [(1,0,assoc X B X B p s p);
                        (1,2,whisk_eq X B B p sp one_B q);
                        (2,3,unit_r X B p); (4,3,unit_l X B p)] 0 4.

Local Definition inverse_over_entries :=
  let X := v 1 in let p := v 2 in let s := v 3 in
  [carrier; proj (v 0); op_ (maps [v 0] X); over (id_ob (v 0));
    op_ (eqm X X (thenm X (v 0) X p s) (id_ob X));
    over (inverse_over_value X (v 0) p s (v 4))].

Definition inverse_over_signature B := sig First 1 inverse_over_entries [B].

Local Lemma inverse_over_generic_typed Σ : derivable Σ (j_tm [star] (gen (inverse_over_signature (v 0)) 0) star).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 32 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.

Local Definition inverse_over_template :=
  Sg First (fold_left (fun prior e =>
    record prior (lower_entry (1 + total entry_size prior) e) :: prior)
    inverse_over_entries []).

Local Lemma inverse_over_template_scoped : scoped_sg 1 inverse_over_template.
Proof. apply check_sg_scope_sound. vm_compute. reflexivity. Qed.

Lemma inverse_over_signature_substitution ρ B :
  sub_sg ρ (inverse_over_signature B) = inverse_over_signature (sub ρ B).
Proof.
  assert (objects : sub ρ (gen (inverse_over_signature B) 0) =
    gen (inverse_over_signature (sub ρ B)) 0).
  { change (sub ρ ((gen inverse_over_template 0)[! [B]]) =
      (gen inverse_over_template 0)[! sub_args ρ [B]]).
    now apply subst_scoped_macro, inverse_over_template_scoped. }
  exact (f_equal (fun t => match t with gen P _ => P | _ => top_sg end) objects).
Qed.

Theorem inverse_over_signature_formed Σ Γ B :
  definitions_ok Σ -> derivable Σ (j_tm Γ B star) ->
  first_signature_over Σ Γ (entries (inverse_over_signature B)).
Proof.
  intros registry base.
  assert (args : derivable Σ (j_sub Γ [B] [star])).
  { apply substitution_iff. split.
    - exact (term_context Σ _ _ _ (inverse_over_generic_typed Σ)).
    - apply arguments_ext_iff. split; [|exact base].
      apply arguments_empty_iff. exact (term_context Σ _ _ _ base). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args
    (inverse_over_generic_typed Σ)) as typed.
  change (derivable Σ (j_tm Γ (gen (sub_sg (at_ [B]) (inverse_over_signature (v 0))) 0) star)) in typed.
  rewrite inverse_over_signature_substitution in typed.
  exact (generated_signature_over Σ Γ (inverse_over_signature B) 0 star typed).
Qed.
(* Work over an equivalence c and a map p identified with |c|. The
   coherence contracts the identification of p first and then c. *)
Local Definition inverse_context :=
 [star;star;Inv1 (v 0) (v 1);maps [v 0] (v 1);Inv2 (v 0) (v 1) (v 3) (v 2)].
Local Definition inverse_args := [v 4;v 3;v 2;v 1;v 0].
Local Definition select_s :=
 gencoh (firstn 3 inverse_context) (maps [v 1] (v 0)) [v 4;v 3;v 2].
Local Definition q_type s := eqm (v 3) (v 3) (thenm (v 3) (v 4) (v 3) s (v 1)) (id_ob (v 3)).
Local Definition e_type s := eqm (v 4) (v 4) (thenm (v 4) (v 3) (v 4) (v 1) s) (id_ob (v 4)).
Local Definition choose (A : ty) := coh (tel_ctx inverse_context) A (rev inverse_args).
Local Definition select_q := choose (q_type select_s).
Local Definition select_e := choose (e_type select_s).
Local Definition over_type s q e :=
 let H := last_gap (view (e_type s)) in
 let c := postc (Cel H e) (v 3) (v 1) in
 eqT (ty_of (hom_of c)) (term c) (inverse_over_value (v 4) (v 3) (v 1) s q).
Local Definition select_over := choose (over_type select_s select_q select_e).

Local Definition selected_arguments := [select_over;select_e;select_q;select_s;v 1;v 4].
Local Lemma selected_arguments_typed Σ :
 derivable Σ (j_args (tel_ctx inverse_context)
   selected_arguments (sg_ctx (entries (inverse_over_signature (v 3))))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 36 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.

Local Lemma negative_two_inverse_arguments Σ Γ X B p c k :
 derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ B star) ->
 derivable Σ (j_tm Γ p (maps [X] B)) ->
 derivable Σ (j_tm Γ c (Inv1 X B)) ->
 derivable Σ (j_tm Γ k (Inv2 X B p c)) ->
 derivable Σ (j_sub Γ [k;p;c;B;X] (tel_ctx inverse_context)).
Proof.
  intros X_typed B_typed p_typed c_typed k_typed.
  apply substitution_iff. split.
  - exact (arguments_source _ _ _ _ (selected_arguments_typed Σ)).
  - repeat (apply arguments_ext_iff; split).
    + apply arguments_empty_iff. exact (term_context _ _ _ _ X_typed).
    + exact X_typed.
    + exact B_typed.
    + exact c_typed.
    + exact p_typed.
    + change (derivable Σ (j_tm Γ k (sub_ty (at_ [p;c;B;X]) (Inv2 (v 3) (v 2) (v 0) (v 1))))).
      now rewrite inv2_substitution.
Qed.

Theorem negative_two_from_inverse Σ Γ X B p c k :
 definitions_ok Σ ->
 derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ B star) ->
 derivable Σ (j_tm Γ p (maps [X] B)) ->
 derivable Σ (j_tm Γ c (Inv1 X B)) ->
 derivable Σ (j_tm Γ k (Inv2 X B p c)) ->
 derivable Σ (j_args Γ (sub_args (at_ [k;p;c;B;X]) selected_arguments)
   (sg_ctx (entries (inverse_over_signature B)))).
Proof.
  intros checked X_typed B_typed p_typed c_typed k_typed.
  pose proof (negative_two_inverse_arguments _ _ _ _ _ _ _ X_typed B_typed p_typed c_typed k_typed) as args.
  set (f := at_ [k;p;c;B;X]).
  set (P := inverse_over_signature (v 3)).
  pose proof (inverse_over_signature_formed Σ (tel_ctx inverse_context) (v 3) checked) as formed.
  assert (B_generic : derivable Σ (j_tm (tel_ctx inverse_context) (v 3) star)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 18 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]. }
  specialize (formed B_generic).
  inversion formed as [es placed premises]; subst es.
  destruct (first_or_last_entries _ placed) as [bz entries_ok].
  pose proof (derivable_substitution_aligned Σ checked _ (selected_arguments_typed Σ)
    (tel_ctx inverse_context) Γ [] f eq_refl (complete_substitution_action _ _ _ _ args)) as instantiated.
  change (derivable Σ (j_args Γ (sub_args (up_sub 0 f) selected_arguments)
     (sub_ctx (up_sub 0 f) (sg_ctx (entries P))))) in instantiated.
  pose proof (placed_signature_context_action (up_sub 0 f) First _ [] [] bz (entries P) entries_ok [] (entries P) eq_refl) as context_action.
  rewrite <- context_action in instantiated.
  change (derivable Σ (j_args Γ (sub_args (up_sub 0 f) selected_arguments)
     (sg_ctx (entries (sub_sg (up_sub 0 f) P))))) in instantiated.
  unfold P in instantiated. rewrite inverse_over_signature_substitution in instantiated.
  assert (base_image : sub (up_sub 0 f) (v 3) = B) by (rewrite (SourceSubstitution.sub_agree (v 3) _ f (SignatureContextSubstitution.up_sub_zero f)); reflexivity).
  rewrite base_image in instantiated.
  replace (sub_args f selected_arguments) with (sub_args (up_sub 0 f) selected_arguments).
  - exact instantiated.
  - apply map_ext. intros t. apply SourceSubstitution.sub_agree, SignatureContextSubstitution.up_sub_zero.
Qed.

(* Raw inverse witnesses can be used to construct coherent inverse data.
   This chooses new witnesses and does not assert a triangle between arbitrary
   specified witnesses. The reverse conversion keeps both chosen triangles. *)
Theorem negative_two_relative_raw_to_signature Σ Γ X B p s equations :
 definitions_ok Σ ->
 derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ B star) ->
 derivable Σ (j_tm Γ p (maps [X] B)) ->
 derivable Σ (j_tm Γ s (fst (trunc_over 0 X B p))) ->
 Forall2 (fun t A => derivable Σ (j_tm Γ t A)) equations (snd (trunc_over 0 X B p) s) ->
 exists o e q r, derivable Σ (j_args Γ [o;e;q;r;p;X]
    (sg_ctx (entries (inverse_over_signature B)))).
Proof.
  intros checked source base projection inverse equations_typed.
  destruct (relative_truncation_inverse_typed Σ Γ 0 X B p s equations
    checked source base projection inverse equations_typed) as (c & k & c_typed & k_typed).
  pose proof (negative_two_from_inverse Σ Γ X B p c k checked source base projection c_typed k_typed) as model.
  do 4 eexists. exact model.
Qed.

Theorem negative_two_signature_to_relative_raw Σ Γ X B p s q e o :
 derivable Σ (j_args Γ [o;e;q;s;p;X] (sg_ctx (entries (inverse_over_signature B)))) ->
 derivable Σ (j_tm Γ s (fst (trunc_over 0 X B p))) /\
 Forall2 (fun t A => derivable Σ (j_tm Γ t A)) [e;q] (snd (trunc_over 0 X B p) s).
Proof.
  intro model.
  apply arguments_ext_iff in model as [model coherent].
  apply arguments_ext_iff in model as [model first_triangle].
  apply arguments_ext_iff in model as [model second_triangle].
  apply arguments_ext_iff in model as [model inverse].
  change (derivable Σ (j_tm Γ s (sub_ty (at_ [p;X]) (maps [wk 2 B] (var 1))))) in inverse.
  change (derivable Σ (j_tm Γ e (sub_ty (at_ [q;s;p;X])
    (eqm (var 3) (var 3) (thenm (var 3) (wk 4 B) (var 3) (var 2) (var 1)) (id_ob (var 3)))))) in first_triangle.
  let post := constr:(postc (map_cel [wk 1 (wk 2 B)] (var 2) (var 0)) (wk 2 (wk 1 B)) (var 1)) in
  change (derivable Σ (j_tm Γ q (sub_ty (at_ [s;p;X])
    (eqT (ty_of (hom_of post)) (term post) (id_ob (wk 3 B)))))) in second_triangle.
  rewrite (wk_add 2 1 B), (wk_add 1 2 B) in second_triangle.
  change (derivable Σ (j_tm Γ q (sub_ty (at_ [s;p;X])
    (eqm (wk 3 B) (wk 3 B) (thenm (wk 3 B) (var 2) (wk 3 B) (var 0) (var 1)) (id_ob (wk 3 B)))))) in second_triangle.
  rewrite !subst_eqm, !subst_thenm, !subst_identity in first_triangle, second_triangle.
  change (derivable Σ (j_tm Γ s (maps [sub (at_ [p;X]) (wk (length [p;X]) B)] X))) in inverse.
  rewrite SourceSubstitution.subst_args_cancel_wk in inverse.
  change (derivable Σ (j_tm Γ e (eqm X X
    (thenm X (sub (at_ [q;s;p;X]) (wk (length [q;s;p;X]) B)) X p s) (id_ob X)))) in first_triangle.
  rewrite SourceSubstitution.subst_args_cancel_wk in first_triangle.
  set (B' := sub (at_ [s;p;X]) (wk (length [s;p;X]) B)).
  change (derivable Σ (j_tm Γ q (eqm B' B' (thenm B' X B' s p) (id_ob B')))) in second_triangle.
  unfold B' in second_triangle. rewrite !SourceSubstitution.subst_args_cancel_wk in second_triangle.
  split; [exact inverse|].
  cbn [trunc_over diagonals snd].
  constructor; [exact first_triangle|].
  constructor; [exact second_triangle|constructor].
Qed.
