(* The last cones used by Fib and by the universal unary cell. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ContractionReflexivityTyping JudgmentPresentations LastCommaCovariance PasteSubstitution Presupposition
  ProductProjectionTyping RenamingSound ResidualFormation SourceSubstitution SubstitutionJudgment TermFormation
  TypedRenaming.
Import ListNotations.

Local Definition legs E S := [maps [var 1] (wk 2 S); maps [var 0] (wk 1 E); star].
Local Definition apex_map X := maps [var 2] (wk 3 X).
Local Definition cone_signature E S X g t u :=
  Sg Last [LastCommaCovariance.canonical_third To g X t u;
    canonical_second S; canonical_first E; carrier].

Local Lemma typed_extension Σ Γ A : derivable Σ (j_ty Γ A) -> derivable Σ (j_ctx (A :: Γ)).
Proof. intro formed. eapply derive; [apply r_ext|now repeat constructor]. Qed.

Local Lemma last_cone_legs Σ Γ E S :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) ->
  let Δ := legs E S ++ Γ in
  derivable Σ (j_ctx Δ) /\
  derivable Σ (j_tm Δ (var 2) star) /\
  derivable Σ (j_tm Δ (var 1) (apex_map E)) /\
  derivable Σ (j_tm Δ (var 0) (apex_map S)).
Proof.
  intros checked E_typed S_typed Δ.
  assert (Γ_formed : derivable Σ (j_ctx Γ)) by exact (term_context _ _ _ _ E_typed).
  assert (apex : derivable Σ (j_ctx (star :: Γ))).
  { apply typed_extension. eapply derive; [apply r_star|now constructor]. }
  assert (first_leg : derivable Σ (j_ctx (maps [var 0] (wk 1 E) :: star :: Γ))).
  { apply typed_extension, maps_formation_iff. split; [exact apex|]. split.
    - exact (weaken_typed_term_aligned Σ Γ [star] E star checked apex E_typed).
    - constructor; [|constructor]. exact (variable_derivable Σ (star :: Γ) 0 star apex eq_refl). }
  assert (both_legs : derivable Σ (j_ctx Δ)).
  { apply typed_extension, maps_formation_iff. split; [exact first_leg|]. split.
    - exact (weaken_typed_term_aligned Σ Γ [maps [var 0] (wk 1 E); star] S star checked first_leg S_typed).
    - constructor; [|constructor].
      exact (variable_derivable Σ (maps [var 0] (wk 1 E) :: star :: Γ) 1 star first_leg eq_refl). }
  split; [exact both_legs|]. split.
  - exact (variable_derivable Σ Δ 2 star both_legs eq_refl).
  - unfold apex_map. split.
    + pose proof (variable_derivable Σ Δ 1 (maps [var 0] (wk 1 E)) both_legs eq_refl) as first.
      change (derivable Σ (j_tm Δ (var 1) (maps [var 2] (wk 2 (wk 1 E))))) in first.
      now rewrite wk_add in first.
    + pose proof (variable_derivable Σ Δ 0 (maps [var 1] (wk 2 S)) both_legs eq_refl) as second.
      change (derivable Σ (j_tm Δ (var 0) (maps [var 2] (wk 1 (wk 2 S))))) in second.
      now rewrite wk_add in second.
Qed.

Local Lemma unary_cell_formed Σ Γ g W X t u :
  g <= 1 -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ t (maps [W] X)) -> derivable Σ (j_tm Γ u (maps [W] X)) ->
  derivable Σ (j_ty Γ (cell To g (maps [W] X) t u)).
Proof.
  intros gap X_typed W_typed t_typed u_typed.
  eapply derive; [apply r_cell|]. constructor.
  - apply maps_formation_iff. split; [exact (term_context _ _ _ _ X_typed)|].
    split; [exact X_typed|now constructor].
  - constructor; [exact t_typed|]. constructor; [exact u_typed|].
    constructor; [|constructor]. eapply derive; [apply r_side|constructor].
    exact (conj (fun _ => I) gap).
Qed.

Local Lemma formed_cell_cone Σ Γ E S X g t u :
  derivable Σ (j_ty (legs E S ++ Γ) (cell To g (apex_map X) t u)) ->
  last_signature_over Σ Γ (entries (cone_signature E S X g t u)).
Proof.
  intro cell_formed. constructor.
  - apply ordinary_signature, placed_last_pair_fields.
    + apply cov_fixed, fixed_over. exists E. reflexivity.
    + apply cov_fixed, fixed_over. exists S. reflexivity.
    + apply cov_fixed, fixed_over. exists X. reflexivity.
  - change (Forall (derivable Σ) [j_ctx (cell To g (apex_map X) t u :: legs E S ++ Γ)]).
    constructor; [now apply typed_extension|constructor].
Qed.

Local Lemma typed_cell_cone_generators Σ Γ E S X g t u :
  let P := cone_signature E S X g t u in
  let W := gen P 0 in let a := gen P 1 in let b := gen P 2 in
  last_signature_over Σ Γ (entries P) ->
  derivable Σ (j_tm Γ W star) /\
  derivable Σ (j_tm Γ a (maps [W] E)) /\
  derivable Σ (j_tm Γ b (maps [W] S)) /\
  derivable Σ (j_tm Γ (gen P 3) (cell To g (maps [W] X) (t[! [b; a; W]]) (u[! [b; a; W]]))).
Proof.
  intros P W a b formed.
  pose proof (generated_structure_typed Σ Γ Last _ formed) as generators.
  change (derivable Σ (j_args Γ [gen P 3; b; a; W]
    (cell To g (apex_map X) t u :: legs E S))) in generators.
  apply arguments_ext_iff in generators as [generators c_typed].
  apply arguments_ext_iff in generators as [generators b_typed].
  apply arguments_ext_iff in generators as [generators a_typed].
  apply arguments_ext_iff in generators as [_ W_typed].
  change (derivable Σ (j_tm Γ a (maps [W] ((wk (length [W]) E)[! [W]])))) in a_typed.
  change (derivable Σ (j_tm Γ b (maps [W] ((wk (length [a; W]) S)[! [a; W]])))) in b_typed.
  change (derivable Σ (j_tm Γ (gen P 3) (cell To g
    (maps [W] ((wk (length [b; a; W]) X)[! [b; a; W]]))
    (t[! [b; a; W]]) (u[! [b; a; W]])))) in c_typed.
  rewrite SourceSubstitution.subst_args_cancel_wk in a_typed, b_typed, c_typed.
  exact (conj W_typed (conj a_typed (conj b_typed c_typed))).
Qed.

Local Lemma unary_cell_signature_shape g X :
  cell_sg g 1 X = cone_signature X X X g (var 1) (var 0).
Proof. reflexivity. Qed.

Theorem unary_cell_signature_formed Σ Γ g X :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) ->
  last_signature_over Σ Γ (entries (cell_sg g 1 X)).
Proof.
  intros checked gap X_typed. rewrite unary_cell_signature_shape.
  apply formed_cell_cone.
  destruct (last_cone_legs Σ Γ X X checked X_typed X_typed) as (formed & W_typed & a_typed & b_typed).
  apply unary_cell_formed; [exact gap| |exact W_typed|exact a_typed|exact b_typed].
  exact (weaken_typed_term_aligned Σ Γ (legs X X) X star checked formed X_typed).
Qed.

Theorem unary_cell_generators_typed Σ Γ g X :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) ->
  let P := cell_object g 1 X in let '(a, b) := ends g 1 X 0 in
  derivable Σ (j_tm Γ P star) /\
  derivable Σ (j_tm Γ a (maps [P] X)) /\
  derivable Σ (j_tm Γ b (maps [P] X)) /\
  derivable Σ (j_tm Γ (term (ev g 1 X)) (ty_of (hom_of (ev g 1 X)))).
Proof.
  intros checked gap X_typed. cbn [cell_object ends ev level_ty].
  pose proof (unary_cell_signature_formed Σ Γ g X checked gap X_typed) as formed.
  rewrite unary_cell_signature_shape in formed |- *.
  exact (typed_cell_cone_generators Σ Γ X X X g (var 1) (var 0) formed).
Qed.

Theorem unary_cell_cone_lift_typed Σ Γ g X W a b r :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (maps [W] X)) -> derivable Σ (j_tm Γ b (maps [W] X)) ->
  derivable Σ (j_tm Γ r (cell To g (maps [W] X) a b)) ->
  derivable Σ (j_tm Γ (lft (cell_sg g 1 X) [r; b; a; W] 0) (maps [W] (cell_object g 1 X))).
Proof.
  intros checked gap X_typed W_typed a_typed b_typed r_typed.
  pose proof (unary_cell_signature_formed Σ Γ g X checked gap X_typed) as signature.
  apply signature_over_iff in signature.
  set (P := cell_sg g 1 X) in *.
  apply (derive Σ _ (j_side (s_signature P) :: sg_ok Γ P ++
    [j_args Γ [r; b; a; W] (sg_ctx (entries P))])).
  - apply r_tm. unfold P. rewrite unary_cell_signature_shape. reflexivity.
  - change (Forall (derivable Σ) ((j_side (s_signature P) :: sg_ok Γ P) ++
      [j_args Γ [r; b; a; W] (sg_ctx (entries P))])).
    apply Forall_app. split; [exact signature|]. constructor; [|constructor].
    unfold P. rewrite unary_cell_signature_shape.
    change (derivable Σ (j_args Γ [r; b; a; W]
      (cell To g (apex_map X) (var 1) (var 0) :: legs X X))).
    apply arguments_ext_iff. split.
    + apply arguments_ext_iff. split.
      * apply arguments_ext_iff. split.
        -- apply arguments_ext_iff. split; [|exact W_typed].
           apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
        -- change (derivable Σ (j_tm Γ a (maps [W] ((wk (length [W]) X)[! [W]])))).
           now rewrite SourceSubstitution.subst_args_cancel_wk.
      * change (derivable Σ (j_tm Γ b (maps [W] ((wk (length [a; W]) X)[! [a; W]])))).
        now rewrite SourceSubstitution.subst_args_cancel_wk.
    + change (derivable Σ (j_tm Γ r (cell To g (maps [W] ((wk (length [b; a; W]) X)[! [b; a; W]])) a b))).
      now rewrite SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Definition comma_composite E X p := thenm (var 2) (wk 3 E) (wk 3 X) (var 1) (wk 3 p).

Local Lemma lax_comma_signature_shape v s E X p :
  comma_sg v s E X p =
  match v with
  | Cocart => cone_signature E X X (gap_at s) (comma_composite E X p) (var 0)
  | Cart => cone_signature E X X (gap_at s) (var 0) (comma_composite E X p)
  end.
Proof. now destruct v, s. Qed.

Theorem lax_comma_signature_formed Σ Γ v s E X p :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  last_signature_over Σ Γ (entries (comma_sg v s E X p)).
Proof.
  intros checked E_typed X_typed p_typed.
  destruct (last_cone_legs Σ Γ E X checked E_typed X_typed) as (formed & W_typed & a_typed & b_typed).
  pose proof (weaken_typed_term_aligned Σ Γ (legs E X) E star checked formed E_typed) as E_under.
  pose proof (weaken_typed_term_aligned Σ Γ (legs E X) X star checked formed X_typed) as X_under.
  pose proof (weaken_typed_term_aligned Σ Γ (legs E X) p (maps [E] X) checked formed p_typed) as p_under.
  assert (left : derivable Σ (j_tm (legs E X ++ Γ) (comma_composite E X p) (apex_map X))).
  { exact (thenm_typed _ _ _ _ _ _ _ W_typed E_under X_under a_typed p_under). }
  assert (gap : gap_at s <= 1) by (destruct s; cbn; lia).
  rewrite lax_comma_signature_shape. destruct v; apply formed_cell_cone, unary_cell_formed; assumption.
Qed.

Theorem lax_comma_generators_typed Σ Γ v s E X p :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  let T := comma v s E X p in
  derivable Σ (j_tm Γ (T 0) star) /\
  derivable Σ (j_tm Γ (T 1) (maps [T 0] E)) /\
  derivable Σ (j_tm Γ (T 2) (maps [T 0] X)) /\
  derivable Σ (j_tm Γ (T 3) (arrv v s (T 0) X (thenm (T 0) E X (T 1) p) (T 2))).
Proof.
  intros checked E_typed X_typed p_typed. cbn zeta.
  pose proof (lax_comma_signature_formed Σ Γ v s E X p checked E_typed X_typed p_typed) as formed.
  unfold comma. rewrite lax_comma_signature_shape in formed |- *.
  destruct v; cbn [arrv cellT] in *.
  - pose proof (typed_cell_cone_generators Σ Γ E X X (gap_at s) (comma_composite E X p) (var 0) formed) as typed.
    cbv zeta in typed. unfold comma_composite in typed. rewrite subst_thenm in typed.
    rewrite !SourceSubstitution.subst_args_cancel_wk in typed. exact typed.
  - pose proof (typed_cell_cone_generators Σ Γ E X X (gap_at s) (var 0) (comma_composite E X p) formed) as typed.
    cbv zeta in typed. unfold comma_composite in typed. rewrite subst_thenm in typed.
    rewrite !SourceSubstitution.subst_args_cancel_wk in typed. exact typed.
Qed.

(* The universal arrow of the lax comma is represented by a map to the
   matching universal unary cell object. No comparison of its legs is assumed. *)
Theorem lax_comma_universal_cell_representative Σ Γ v s E X p :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  let T := comma v s E X p in let C := T 0 in let g := gap_at s in
  let a := thenm C E X (T 1) p in let b := T 2 in
  let args := match v with Cocart => [T 3; b; a; C] | Cart => [T 3; a; b; C] end in
  derivable Σ (j_tm Γ (lft (cell_sg g 1 X) args 0) (maps [C] (cell_object g 1 X))).
Proof.
  intros checked E_typed X_typed p_typed T C g a b args.
  destruct (lax_comma_generators_typed Σ Γ v s E X p checked E_typed X_typed p_typed)
    as (C_typed & first & b_typed & r_typed).
  assert (a_typed : derivable Σ (j_tm Γ a (maps [C] X)))
    by exact (thenm_typed _ _ _ _ _ _ _ C_typed E_typed X_typed first p_typed).
  assert (gap : g <= 1) by (unfold g; destruct s; cbn; lia).
  unfold args. destruct v; apply unary_cell_cone_lift_typed; assumption.
Qed.

(* The first piece of groupoid data is an equality between the actual ends
   of the universal arrow, in either gap. *)
Theorem unary_groupoid_comparison_formed Σ Γ g X :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_ty Γ (fst (grpd g 1 X))).
Proof.
  intros checked gap X_typed.
  destruct (unary_cell_generators_typed Σ Γ g X checked gap X_typed)
    as (C_typed & left & right & _).
  change (derivable Σ (j_ty Γ (cell Eq g (maps [cell_object g 1 X] X)
    (gen (cell_sg g 1 X) 1) (gen (cell_sg g 1 X) 2)))).
  apply reflexivity_cell_formation; [|exact left|exact right|].
  - apply maps_formation_iff. split; [exact (term_context _ _ _ _ X_typed)|].
    split; [exact X_typed|now constructor].
  - split; [discriminate|exact gap].
Qed.
